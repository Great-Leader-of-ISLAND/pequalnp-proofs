"""Derive a historical-only record using the frozen driver's checker parser."""
import hashlib
import json
from pathlib import Path
import re
import runpy
import sys


def audit(meta_path, output_path, driver_path):
    meta=json.loads(meta_path.read_bytes())
    if meta.get('verification_scope')!='historical_replay_only' or meta.get('production_eligibility') is not False:
        raise SystemExit('expected archive replay scope')
    if hashlib.sha256(driver_path.read_bytes()).hexdigest()!=meta['candidate_driver_sha256']:
        raise SystemExit('candidate driver differs from the frozen replay')
    output=output_path.read_text()
    module=meta['file'].removeprefix('lean/').removesuffix('.lean').replace('/','.')
    checker=runpy.run_path(str(driver_path))['checker_manifest']
    manifest=checker(output,module,meta['kind'],meta['sha256'])
    if manifest.get('statement_sha256')!=meta['statement_sha256']:
        raise SystemExit('original checker did not bind the archived statement')
    accept=output.splitlines()[-1]
    axioms=re.match(r'^ACCEPTED \('+meta['kind']+r'\): '+re.escape(module)+r'; axioms \[([\w., ]*)\]; kernel re-checked [1-9][0-9]* constants of \[',accept)
    if axioms is None:
        raise SystemExit('expected the final original Lean kernel acceptance')
    names=list(filter(None,map(str.strip,axioms[1].split(','))))
    if len(names)!=len(set(names)) or not set(names)<={'propext','Quot.sound','Classical.choice'}:
        raise SystemExit('unapproved kernel axiom')
    result=meta|{'scope':'historical_replay_only','kernel_accepted':True,'axioms':sorted(names),
                 'checker_transcript_sha256':hashlib.sha256(output_path.read_bytes()).hexdigest()}
    print('PNP_HISTORICAL_KERNEL '+json.dumps(result,sort_keys=True,separators=(',',':')))


if __name__=='__main__':
    audit(*map(Path,sys.argv[1:]))
