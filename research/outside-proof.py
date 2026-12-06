#!/usr/bin/env python3
"""Assemble an outside proof and enforce format and exact-statement verification."""

import argparse
import base64
from concurrent.futures import ThreadPoolExecutor
from functools import partial
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import time


REPO = 'open-goat/pequalnp-proofs'
FORK = 'Great-Leader-of-ISLAND/pequalnp-proofs'
ROW_URL = 'https://pequalnp-desk.pequalnp.workers.dev/desk/row?gap='
WORKFLOW = '.github/workflows/claude-verify.yml'
TEMPLATE = Path(__file__).resolve().parents[2] / 'claude-phase3-20261127' / 'verify-repo-template' / WORKFLOW
AUTHORITY = '.github/workflows/authoritative.yml'
# Reaudit its required calls and the shared workflow before accepting a new upstream revision.
REVIEWED_AUTHORITY_SHA256 = 'df375559289cdddaf22733ee8bd3c683fa37b182e2552c630943453d822818c3'
GUARD = '.github/scripts/outside-guard.mjs'
REVIEWED_GUARD_SHA256 = 'cf1164f0a36957bcfd3a535b8532e5631cb7180013ec5222303f56793d4c388f'
CHECKER = 'tools/check-lean.mjs'
REVIEWED_CHECKER_SHA256 = '74efd6f93c3dfe7f2476c040b2c7568dce41e4132b0bdb8ac933f1116624f45a'
STANDARD_MAX_BYTES = 524288
CERTIFICATE_MAX_BYTES = 16777216
SIZE_LIMITS = (STANDARD_MAX_BYTES, CERTIFICATE_MAX_BYTES)
RECEIPT_MARKER = 'PNP_PREFLIGHT_RECEIPT '


def fetch(url, max_bytes=1_000_000):
    return subprocess.check_output([
        'curl', '-fsS', '--proto', '=https', '--max-redirs', '0', '--max-time', '12',
        '--retry', '2', '--retry-delay', '3', '--retry-max-time', '20',
        '--max-filesize', str(max_bytes), url,
    ], timeout=35)


def run_guard(script, mode, *args):
    result = subprocess.run(['node', str(script), mode, *map(str, args)],
                            stdout=subprocess.PIPE, text=True, timeout=20, check=False)
    print(result.stdout, end='', flush=True)
    if result.returncode or result.stdout.splitlines()[-1:] != [f'GUARD OK: {mode}']:
        raise SystemExit(f'Official {mode} preflight did not pass.')


def gh_json(endpoint):
    return json.loads(subprocess.check_output(['gh', 'api', endpoint], timeout=25))


def compare_endpoint(base, head):
    owner = REPO.split('/', 1)[0]
    fork_owner = FORK.split('/', 1)[0]
    return f'repos/{REPO}/compare/{owner}:{base}...{fork_owner}:{head}'


def gh_compare_json(endpoint):
    """Retry one explicit 404 for the same immutable comparison within its original budget."""
    command = ['gh', 'api', endpoint]
    deadline = time.monotonic() + 25
    try:
        return json.loads(subprocess.check_output(command, stderr=subprocess.PIPE, timeout=25))
    except subprocess.CalledProcessError as error:
        if not re.search(rb'\(HTTP 404\)(?:\r?\n|$)', error.stderr or b''):
            raise
        if deadline - time.monotonic() <= 1:
            raise
        time.sleep(1)
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            raise
        return json.loads(subprocess.check_output(command, stderr=subprocess.PIPE, timeout=remaining))


def raw_file(repo, commit, path):
    if not re.fullmatch(r'[0-9a-f]{40}', commit):
        raise SystemExit('Use an immutable commit to read trusted repository content.')
    entry = gh_json(f'repos/{repo}/contents/{path}?ref={commit}')
    if (not isinstance(entry, dict) or entry.get('type') != 'file' or entry.get('path') != path
            or entry.get('encoding') != 'base64' or not isinstance(entry.get('content'), str)
            or type(entry.get('size')) is not int or not 0 <= entry['size'] <= 1_000_000):
        raise SystemExit('GitHub did not return bounded, encoded content for the trusted file.')
    try:
        content = base64.b64decode(''.join(entry['content'].splitlines()), validate=True)
    except ValueError:
        raise SystemExit('GitHub returned invalid encoding for the trusted file.') from None
    if len(content) != entry['size'] or git_blob_sha(content) != entry.get('sha'):
        raise SystemExit('GitHub content does not match the trusted file blob.')
    return content


def proof_content(path):
    with path.open('rb') as file:
        content = file.read(CERTIFICATE_MAX_BYTES + 1)
    if len(content) > CERTIFICATE_MAX_BYTES:
        raise SystemExit('The proof exceeds the maximum 16 MiB ceiling.')
    return content


def remote_proof(head, filename, expected_size):
    path = 'research/' + Path(filename).name
    if expected_size <= STANDARD_MAX_BYTES:
        return raw_file(FORK, head, path)
    # Large certificate-route proof content is outside the base64 contents
    # endpoint's normal size range. Bind bounded raw bytes to the immutable tree.
    def tree_entry(oid, name, mode, kind):
        tree = gh_json(f'repos/{FORK}/git/trees/{oid}')
        matches = [item for item in tree['tree'] if item.get('path') == name]
        if (tree.get('truncated') is not False or len(matches) != 1
                or (matches[0].get('mode'), matches[0].get('type')) != (mode, kind)
                or not re.fullmatch(r'[0-9a-f]{40}', matches[0].get('sha', ''))):
            raise SystemExit('The immutable fork tree does not bind the expected proof file.')
        return matches[0]

    research = tree_entry(head, 'research', '040000', 'tree')
    entry = tree_entry(research['sha'], Path(filename).name, '100644', 'blob')
    if entry.get('size') != expected_size or expected_size > CERTIFICATE_MAX_BYTES:
        raise SystemExit('The fork tree does not bind the expected proof size.')
    content = fetch(f'https://raw.githubusercontent.com/{FORK}/{head}/{path}', expected_size)
    if len(content) != expected_size or git_blob_sha(content) != entry['sha']:
        raise SystemExit('The fork raw proof does not match the immutable proof blob.')
    return content


def independent_reads(*reads):
    with ThreadPoolExecutor(max_workers=len(reads)) as pool:
        pending = [pool.submit(read) for read in reads]
        return tuple(item.result() for item in pending)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def git_blob_sha(data):
    return hashlib.sha1(f'blob {len(data)}\0'.encode() + data).hexdigest()


def read_head_entry(directory, head, files):
    if not re.fullmatch(r'[0-9a-f]{40}', head):
        raise SystemExit('Use the full immutable prospective head.')
    name = files[0].get('filename') if len(files) == 1 and isinstance(files[0], dict) else None
    if not isinstance(name, str) or not re.fullmatch(r'lean/PEqualNP/Outside/[A-Za-z0-9_]+\.lean', name):
        return b''

    repository = directory / 'head'
    git = ['git', '-C', str(repository)]
    env = dict(os.environ, GIT_TERMINAL_PROMPT='0')
    try:
        subprocess.run(['git', 'init', '-q', str(repository)], env=env, check=True, timeout=5)
        subprocess.run([*git, 'remote', 'add', 'origin', f'https://github.com/{FORK}.git'],
                       env=env, check=True, timeout=5)
        subprocess.run([*git, 'fetch', '-q', '--no-tags', '--depth', '1', '--filter=blob:none', 'origin', head],
                       env=env, check=True, timeout=30)
        return subprocess.check_output([
            *git, '--literal-pathspecs', 'ls-tree', '--full-tree', '-l', '-z', head, '--', name,
        ], env=env, timeout=15)
    except (subprocess.CalledProcessError, subprocess.TimeoutExpired):
        raise SystemExit('Could not read the proposed head entry from the fork. Preflight stopped.') from None


def prospective_pr(script, directory, head, author, files, entry, kind='check'):
    # The destination and open state describe the proposed PR. Files and the literal entry come from the actual head.
    draft = {'state': 'open', 'base': {'repo': {'full_name': REPO}, 'ref': 'main'},
             'head': {'sha': head}, 'user': {'login': author}, 'changed_files': len(files)}
    inputs = [directory / 'prospective-pr.json', directory / 'files.json', directory / 'entry.lstree']
    for path, value in zip(inputs[:2], (draft, files)):
        path.write_text(json.dumps(value))
    inputs[2].write_bytes(entry)
    run_guard(script, 'pr', *inputs, REPO, 'main', directory, kind)
    return {key: (directory / f'pr.{key}').read_text().strip() for key in ('file', 'head', 'blob')}


def compared_files(changes, head):
    commits = changes.get('commits', [])
    files = changes.get('files')
    if (changes.get('status') not in ('ahead', 'diverged') or not commits
            or len(commits) != changes.get('total_commits') or commits[-1]['sha'] != head
            or not isinstance(files, list)):
        raise SystemExit('GitHub did not return the complete proposed PR comparison.')
    return files


def checker_manifest(output, module, kind, digest):
    lines = output.splitlines()
    accepted = f'ACCEPTED ({kind}): {module};'
    records = [line[len('MANIFEST '):] for line in lines if line.startswith('MANIFEST ')]
    if not lines or not lines[-1].startswith(accepted) or len(records) != 1:
        raise SystemExit('The original checker did not give a final acceptance and one manifest.')
    if kind == 'reduce' or any(line.startswith('CHILD') for line in lines):
        raise SystemExit('This submission path is for direct proofs, refutations and value files.')
    record = json.loads(records[0])
    targets = [item.get('sha256') for item in record.get('rests_on', []) if item.get('module') == module]
    if targets != [digest]:
        raise SystemExit('The checker manifest does not bind the accepted exact proof bytes.')
    return record


def bind_evidence(live, observed):
    for key in ('gap', 'file', 'kind', 'sha256', 'authority_sha256', 'guard_sha256',
                'statement_sha256', 'imports_sha256', 'checker_sha256', 'max_bytes'):
        if key not in live or live[key] != observed.get(key):
            raise SystemExit(f'The verification belongs to different input: {key}.')
    if type(observed['max_bytes']) is not int or observed['max_bytes'] not in SIZE_LIMITS:
        raise SystemExit('The verification has an invalid max_bytes value.')
    if observed.get('guards') != ['gap', 'imports', 'closure']:
        raise SystemExit('Full upstream source-format checks are missing from the verifier receipt.')
    if not isinstance(observed.get('outside_imports'), list):
        raise SystemExit('The verifier receipt has no outside dependency list.')


def trusted_signature(commit, outside):
    def tree(oid):
        result = gh_json(f'repos/{REPO}/git/trees/{oid}')
        if result.get('truncated'):
            raise SystemExit('GitHub returned an incomplete trusted tree.')
        return {item['path']: (item['mode'], item['sha']) for item in result['tree']}

    root = tree(commit)
    github = tree(root['.github'][1])
    base_verify = tree(github['scripts'][1])['base-verify.mjs']
    lean = tree(root['lean'][1])
    modules = tree(lean.pop('PEqualNP')[1])
    outside_entry = modules.pop('Outside', None)
    outside_tree = tree(outside_entry[1]) if outside else {}
    dependencies = {}
    for name in outside:
        if not re.fullmatch(r'PEqualNP\.Outside\.[A-Za-z0-9_]+', name):
            raise SystemExit('The receipt contains an invalid outside dependency.')
        filename = name.rsplit('.', 1)[1] + '.lean'
        dependencies[name] = outside_tree.get(filename)
        if dependencies[name] is None:
            raise SystemExit(f'The trusted outside dependency is missing: {name}.')
    return root['tools'], base_verify, lean, modules, dependencies


def read_run_receipt(run_id, filename, file):
    if not re.fullmatch(r'[1-9][0-9]*', run_id):
        raise SystemExit('Use the numeric ID of the completed fork check.')
    run = gh_json(f'repos/{FORK}/actions/runs/{run_id}')
    if (run.get('event'), run.get('status'), run.get('conclusion'), run.get('path')) != ('push', 'completed', 'success', WORKFLOW):
        raise SystemExit('The shared exact-statement verification workflow has not succeeded.')
    head = run['head_sha']
    if not re.fullmatch(r'[0-9a-f]{40}', head):
        raise SystemExit('The verification run has no immutable head.')
    content = proof_content(file)
    workflow, driver, proof, metadata_json, output = independent_reads(
        partial(raw_file, FORK, head, WORKFLOW),
        partial(raw_file, FORK, head, 'research/outside-proof.py'),
        partial(remote_proof, head, filename, len(content)),
        partial(raw_file, FORK, head, 'research/verification.json'),
        partial(subprocess.check_output, ['gh', 'run', 'view', run_id, '-R', FORK, '--log'], text=True, timeout=30),
    )
    if workflow != TEMPLATE.read_bytes():
        raise SystemExit(f'The verification run did not use the current shared verifier: {WORKFLOW}.')
    if driver != Path(__file__).read_bytes():
        raise SystemExit('The verification run did not use the current shared verifier: research/outside-proof.py.')
    if proof != content or proof_content(file) != content:
        raise SystemExit('The fork run did not validate these exact source bytes.')
    metadata = json.loads(metadata_json)
    prefix = re.compile(r'^lean\tPublish preflight receipt\t[^\t ]+ ' + re.escape(RECEIPT_MARKER))
    lines = [prefix.sub('', line) for line in output.splitlines() if prefix.match(line)]
    if len(lines) != 1:
        raise SystemExit('The successful fork run has no unique completed preflight receipt.')
    observed = json.loads(lines[0])
    bind_evidence(metadata, observed)
    if len(content) > observed['max_bytes']:
        raise SystemExit('The proof exceeds the verified row size limit.')
    if metadata.get('base') != observed.get('base') or not re.fullmatch(r'[0-9a-f]{40}', observed.get('base', '')):
        raise SystemExit('The fork run did not validate the recorded upstream commit.')
    return observed


def require_run(run_id, live, observed):
    bind_evidence(live, observed)
    if live['base'] != observed['base']:
        outside = observed['outside_imports']
        current, verified = independent_reads(partial(trusted_signature, live['base'], outside),
                                              partial(trusted_signature, observed['base'], outside))
        if current != verified:
            raise SystemExit('Trusted sources changed after Lean validation. Verify again on the current main.')
    print(f'Full official source guard and exact-statement Lean check verified in run {run_id}.', flush=True)


def preflight(unit, filename, proof, upstream, requested_kind, pr_head=None):
    if upstream is None:
        upstream = subprocess.check_output(['gh', 'api', f'repos/{REPO}/commits/main', '--jq', '.sha'],
                                           text=True, timeout=15).strip()
    if not re.fullmatch(r'[0-9a-f]{40}', upstream):
        raise SystemExit('Use a full upstream commit ID.')
    authority_sha = sha256(raw_file(REPO, upstream, AUTHORITY))
    if authority_sha != REVIEWED_AUTHORITY_SHA256:
        raise SystemExit(f'Upstream authoritative.yml changed at {upstream}. '
                         'Review its required calls before using the shared verifier.')
    def read_row():
        try:
            return fetch(ROW_URL + unit)
        except (subprocess.CalledProcessError, subprocess.TimeoutExpired):
            raise SystemExit(f'Could not read the official desk row for {unit}; preflight stopped.') from None

    content = proof_content(proof)
    reads = [partial(raw_file, REPO, upstream, GUARD), partial(raw_file, REPO, upstream, CHECKER), read_row]
    if pr_head:
        if not re.fullmatch(r'[0-9a-f]{40}', pr_head):
            raise SystemExit('Use the full immutable prospective head.')
        reads.extend([partial(gh_compare_json, compare_endpoint(upstream, pr_head)),
                      partial(gh_json, 'user')])
    guard, checker, row, *prospective = independent_reads(*reads)
    guard_sha, checker_sha = sha256(guard), sha256(checker)
    if guard_sha != REVIEWED_GUARD_SHA256:
        raise SystemExit(f'Upstream outside-guard.mjs changed at {upstream}; preflight stopped.')
    if checker_sha != REVIEWED_CHECKER_SHA256:
        raise SystemExit(f'Upstream check-lean.mjs changed at {upstream}; preflight stopped.')
    with TemporaryDirectory(prefix='pnp-outside-preflight-') as work:
        directory = Path(work)
        script = directory / 'outside-guard.mjs'
        gap = directory / 'gap.json'
        frozen = directory / proof.name
        script.write_bytes(guard)
        gap.write_bytes(row)
        frozen.write_bytes(content)
        staged = {}
        if pr_head:
            changes, account = prospective
            if (changes.get('base_commit') or {}).get('sha') != upstream:
                raise SystemExit('GitHub returned a different comparison base.')
            files = compared_files(changes, pr_head)
            entry = read_head_entry(directory, pr_head, files)
            staged = prospective_pr(script, directory, pr_head, account['login'], files, entry,
                                    requested_kind or 'check')
            blob = git_blob_sha(content)
            if staged != {'file': filename, 'head': pr_head, 'blob': blob}:
                raise SystemExit('The proposed PR does not contain the verified file and bytes.')
        extra_kind = [requested_kind] if requested_kind else []
        run_guard(script, 'gap', gap, unit, filename, directory, *extra_kind)
        kind = (directory / 'gap.kind').read_text().strip()
        checker_kind = directory / 'checker.kind'
        if not checker_kind.is_file() or checker_kind.read_text().strip() != kind:
            raise SystemExit('Official guard checker.kind is missing or differs from the requested ordinary proof kind.')
        limit = (directory / 'gap.maxbytes').read_bytes()
        if limit not in (b'524288\n', b'16777216\n'):
            raise SystemExit('The official guard returned an unrecognized row size limit.')
        max_bytes = int(limit)
        if len(content) > max_bytes:
            raise SystemExit(f'The proof exceeds the official row limit of {max_bytes} bytes.')
        run_guard(script, 'imports', frozen, directory / 'imports.json', filename, kind)
        statement_sha = sha256((directory / 'statement.txt').read_bytes())
        imports_sha = sha256((directory / 'imports.json').read_bytes())
    if proof_content(proof) != content:
        raise SystemExit('Proof changed during the preflight.')
    return {'gap': unit, 'kind': kind, 'base': upstream, 'file': filename,
            'sha256': sha256(content), 'authority_sha256': authority_sha,
            'guard_sha256': guard_sha, 'checker_sha256': checker_sha, 'max_bytes': max_bytes,
            'statement_sha256': statement_sha, 'imports_sha256': imports_sha,
            **({'prospective_pr': staged} if staged else {})}


def publish_result(metadata_file, checker_output, outside_imports):
    metadata = json.loads(metadata_file.read_text())
    if (type(metadata.get('max_bytes')) is not int or metadata['max_bytes'] not in SIZE_LIMITS
            or metadata.get('checker_sha256') != REVIEWED_CHECKER_SHA256):
        raise SystemExit('The completed run has no reviewed checker and official row size binding.')
    module = metadata['file'][len('lean/'):-len('.lean')].replace('/', '.')
    manifest = checker_manifest(checker_output.read_text(), module, metadata['kind'], metadata['sha256'])
    statement_digest = metadata.get('statement_sha256')
    if (not isinstance(statement_digest, str) or not re.fullmatch(r'[0-9a-f]{64}', statement_digest)
            or manifest.get('statement_sha256') != statement_digest):
        raise SystemExit('The original checker manifest does not bind the exact preflight statement bytes.')
    result = dict(metadata, guards=['gap', 'imports', 'closure'],
                  outside_imports=outside_imports.read_text().splitlines())
    print(RECEIPT_MARKER + json.dumps(result, separators=(',', ':')))


def assemble(module, source, output):
    """Wrap an unscoped scratch draft while preserving its closing theorem verbatim."""
    if source.resolve() == output.resolve():
        raise SystemExit('Keep the scratch draft separate from the official file.')
    aux = module + '_aux'
    code = source.read_text()
    imports = re.match(r'(?:import [^\s]+\n)+', code)
    theorem = re.search(r'^theorem ' + re.escape(module) + r'(?=[ \t:])', code, re.MULTILINE)
    if not imports or not theorem or imports.end() > theorem.start():
        raise SystemExit('The draft needs plain imports and the final fully qualified theorem.')
    helpers = code[imports.end():theorem.start()].strip()
    statement_and_proof = code[theorem.start():]
    if re.search(r'^namespace PEqualNP\.Outside\.', helpers, re.MULTILINE):
        raise SystemExit('Pass an unscoped draft, or preflight an already scoped candidate.')
    block = f'\nnamespace {aux}\n\n{helpers}\n\nend {aux}\n\nopen {aux} in\n' if helpers else '\n'
    output.write_text(imports.group() + block + statement_and_proof)


if __name__ == '__main__':
    if len(sys.argv) == 5 and sys.argv[1] == 'publish-result':
        publish_result(*map(Path, sys.argv[2:]))
        sys.exit(0)
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('unit')
    cli.add_argument('proof', type=Path)
    cli.add_argument('--draft', type=Path, help='an unscoped scratch draft to assemble first')
    cli.add_argument('--upstream', help='full trusted base repository commit; defaults to current main')
    cli.add_argument('--file', help='official repository-relative filename for a value or reduction')
    cli.add_argument('--kind', choices=['check', 'refute', 'reduce'])
    cli.add_argument('--receipt', type=Path)
    cli.add_argument('--verify-run', help='require the shared successful exact-statement fork workflow')
    cli.add_argument('--pr-head', help='check the shape of an immutable one-file fork head against current main')
    args = cli.parse_args()
    if not re.fullmatch(r'L-[a-z][a-z0-9]*-[0-9]+', args.unit):
        cli.error('expected a desk gap ID, such as L-meta-61299')
    filename = args.file or f'lean/PEqualNP/Outside/{args.unit.replace("-", "_")}.lean'
    if not re.fullmatch(r'lean/PEqualNP/Outside/[A-Za-z0-9_]+\.lean', filename):
        cli.error('expected an official file under lean/PEqualNP/Outside')
    module = filename[len('lean/'):-len('.lean')].replace('/', '.')
    if args.draft:
        if args.verify_run or args.pr_head:
            cli.error('Generate the draft before checking a completed run or proposed commit.')
        if args.draft.resolve() == args.proof.resolve():
            cli.error('keep the scratch draft separate from the official file')
        with TemporaryDirectory(prefix='pnp-assemble-', dir=args.proof.parent) as work:
            candidate = Path(work) / args.proof.name
            assemble(module, args.draft, candidate)
            record = preflight(args.unit, filename, candidate, args.upstream, args.kind)
            candidate.replace(args.proof)
    elif args.verify_run:
        record, observed = independent_reads(
            partial(preflight, args.unit, filename, args.proof, args.upstream, args.kind, args.pr_head),
            partial(read_run_receipt, args.verify_run, filename, args.proof),
        )
        if args.kind is None and record['kind'] == 'check' and observed['kind'] == 'refute':
            # Only a completed, immutable shared verifier receipt may select
            # the alternate kind. The current official guard must still allow it.
            record = preflight(args.unit, filename, args.proof, record['base'], 'refute', args.pr_head)
        require_run(args.verify_run, record, observed)
    else:
        record = preflight(args.unit, filename, args.proof, args.upstream, args.kind, args.pr_head)
    if args.receipt:
        args.receipt.write_text(json.dumps(record) + '\n')
