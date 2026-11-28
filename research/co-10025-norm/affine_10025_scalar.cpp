// Exact enumeration of the three full orbits and three fixed boxes of AG(2,5).
#include <algorithm>
#include <array>
#include <cstdint>
#include <ctime>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using M=uint32_t;
using U=uint64_t;
constexpr M ALL=(M(1)<<30)-1, PALL=(M(1)<<25)-1;
constexpr U EXTRA=(U(1)<<60)-1;
int pop(M a){return __builtin_popcount(a);}
int bits(U a){return __builtin_popcountll(a);}
double now(){return double(std::clock())/CLOCKS_PER_SEC;}
struct Flag{
    M p[3]{};
    U e=0;
};
struct Box{
    M a=0,b=0;
    Flag f;
    int size=0,rs=0,cs=0;
};
int radial(int i,int k){return i==5?k:5*k+(i*k)%5;}
int value(int j,int p){int x=p/5,y=p%5;return j==5?x:(y+5-(j*x)%5)%5;}
int times(int s,int p){return 5*((s*(p/5))%5)+(s*(p%5))%5;}
M lm[30]{},inc[25]{};
int scal[4]={1,2,4,3};
using Perm=std::array<std::array<M,256>,4>;
template<class F> Perm lookup(F image){
    Perm t{};
    for(int k=0;k<4;k++)for(int v=1;v<256;v++){
        int i=__builtin_ctz(v), idx=8*k+i;
        t[k][v]=t[k][v&(v-1)]|(idx<25?M(1)<<image(idx):0);
    }
    return t;
}
M applyp(M a,const Perm &p){
    return p[0][a&255]|p[1][(a>>8)&255]|p[2][(a>>16)&255]|p[3][a>>24];
}
std::array<Perm,4> scalar;
M canon(M a){M r=a;for(auto &s:scalar)r=std::min(r,applyp(a,s));return r;}
struct RayTest{int which[6][6]{};int masks[16][16][5]{};};
RayTest setup(){
    RayTest t;
    int n=0;
    for(int i=0;i<6;i++)for(int j=0;j<6;j++)if(i!=j)t.which[i][j]=n++;
    for(int as=1;as<16;as++)for(int bs=1;bs<16;bs++)for(int v=1;v<5;v++)
        for(int d=2;d<=4;d++)for(int k=1;k<5;k++)
            if((as&(1<<(k-1))) && (bs&(1<<((v*d*k)%5-1))))t.masks[as][bs][v]|=1<<(d-2);
    return t;
}
Box fill(M a,M b, const RayTest &t){
    Box box;
    box.a=a;box.b=b;
    int as[6]{},bs[6]{};
    for(int i=0;i<6;i++){
        for(int k=1;k<5;k++)if(a&(M(1)<<radial(i,k)))as[i]|=1<<(k-1);
        bs[i]=(b>>(5*i+1))&15;
        if(as[i])box.rs|=1<<i;
        if(bs[i])box.cs|=1<<i;
        if((a&1)&&bs[i])box.f.e|=U(1)<<(30+i);
        // Same direction, nonzero offset. Quotient representatives have row
        // unit point on ray i; if row k is chosen use the physical offset k*d.
        for(int d=1;d<5;d++)for(int k=1;k<5;k++)
            if((as[i]&(1<<(k-1)))&&(bs[i]&(1<<((d*k)%5-1))))
                box.f.e|=U(1)<<(36+4*i+d-1);
    }
    for(int i=0;i<6;i++)for(int j=0;j<6;j++)if(i!=j){
        int h=t.which[i][j];
        int v=value(j,radial(i,1));
        int profile=t.masks[as[i]][bs[j]][v];
        for(int s=0;s<3;s++)if(profile&(1<<s))box.f.p[s]|=M(1)<<h;
        if(as[i] && ((b>>(5*j))&1))box.f.e|=U(1)<<h;
    }
    for(M w:box.f.p)box.size+=pop(w);
    return box;
}
struct Result{
 std::vector<Box> moves,fixed;
 std::vector<int> heads;
 int closed=0,period2=0,rawfull=0,maxT=0;
};
Result inventory(const RayTest &test){
    // B runs through all finite intersections of the 25 nonneighborhoods.
    std::unordered_set<M> seen;
    std::vector<M> columns{ALL};
    seen.insert(ALL);seen.reserve(300000);
    for(int p=0;p<25;p++){
        size_t before=columns.size();
        for(size_t i=0;i<before;i++){
            M q=columns[i]&~inc[p];
            if(seen.insert(q).second)columns.push_back(q);
        }
    }
    Result d;
    std::unordered_map<M,int> find;
    for(M b:columns){
        if(!b)continue;
        M a=0;
        for(int p=0;p<25;p++)if(!(inc[p]&b))a|=M(1)<<p;
        if(!a)continue;
        d.closed++;
        if(canon(a)!=a)continue;
        Box z=fill(a,b,test);
        if(applyp(a,scalar[1])==a){d.fixed.push_back(z);continue;}
        if(applyp(a,scalar[2])==a){d.period2++;continue;}
        d.rawfull++;
        if(pop(z.f.p[2])>12){std::cerr<<"failed 12-bound\n";std::exit(2);}
        if(pop(z.f.p[2])<6)continue;
        d.maxT=std::max(d.maxT,z.size);
        d.moves.push_back(z);
    }
    d.moves.erase(std::remove_if(d.moves.begin(),d.moves.end(),[&](const Box&b){
        return b.size+2*d.maxT<90;
    }),d.moves.end());
    std::sort(d.moves.begin(),d.moves.end(),[](const Box&x,const Box&y){
        if(x.size!=y.size)return x.size>y.size;
        return x.a<y.a;
    });
    for(size_t i=0;i<d.moves.size();i++)find[d.moves[i].a]=i;
    std::array<Perm,3> gl={lookup([](int p){return 5*(p%5)+p/5;}),
        lookup([](int p){return 5*((p/5+p%5)%5)+p%5;}),
        lookup([](int p){return 5*((2*(p/5))%5)+p%5;})};
    std::vector<bool>done(d.moves.size());
    for(size_t i=0;i<d.moves.size();i++)if(!done[i]&&d.moves[i].size>=30){
        d.heads.push_back(i);done[i]=true;
        std::vector<int> q{int(i)};
        for(size_t pos=0;pos<q.size();pos++)for(auto &v:gl){
            M dst=canon(applyp(d.moves[q[pos]].a,v));
            auto j=find.find(dst);
            if(j==find.end()||d.moves[j->second].size!=d.moves[i].size){
                std::cerr<<"bad GL orbit\n";std::exit(2);
            }
            if(!done[j->second]){done[j->second]=true;q.push_back(j->second);}
        }
    }
    return d;
}
std::vector<int> fixed_repair(const std::vector<Box>&fix,U missing){
    if(!missing)return {-1};
    for(size_t a=0;a<fix.size();a++){
        U r=missing&~fix[a].f.e;
        if(!r)return {int(a)};
        for(size_t b=a+1;b<fix.size();b++){
            U s=r&~fix[b].f.e;
            if(!s)return {int(a),int(b)};
            for(size_t c=b+1;c<fix.size();c++)if(!(s&~fix[c].f.e))
                return {int(a),int(b),int(c)};
        }
    }return {};
}
struct Search{
    const Result& d;
    int words;
    std::array<std::vector<U>,90> supports;
    std::array<int,90> order;
    std::array<int,90> hits{};
    std::unordered_set<U> nofix;
    long pairs=0,triples=0; int completed=0;
    explicit Search(const Result& data):d(data),words((d.moves.size()+63)/64){
        for(auto &v:supports)v.assign(words,0);
        std::iota(order.begin(),order.end(),0);
        for(size_t i=0;i<d.moves.size();i++)for(int f=0;f<90;f++)
            if((d.moves[i].f.p[f/30]>>(f%30))&1){
                supports[f][i/64]|=U(1)<<(i%64);hits[f]++;
            }
        std::sort(order.begin(),order.end(),[&](int a,int b){return hits[a]<hits[b];});
    }
    bool run_case(int index,double stop,std::vector<Box>&sol){
        const Box& a=d.moves[d.heads[index]];
        for(size_t j=0;j<d.moves.size();j++){
            if((j&255)==0 && now()>=stop)return false;
            const auto &b=d.moves[j];
            if(b.size>a.size || (a.rs|b.rs)!=63 || (a.cs|b.cs)!=63)continue;
            M required[3];
            int n=0;
            for(int k=0;k<3;k++){required[k]=ALL&~(a.f.p[k]|b.f.p[k]);n+=pop(required[k]);}
            if(n>b.size || pop(required[2])>12)continue;
            pairs++;
            std::vector<int> fs;
            for(int u:order)if(required[u/30]&(M(1)<<(u%30)))fs.push_back(u);
            if(fs.empty()){std::cerr<<"two orbits cover opposites\n";std::exit(2);}
            for(int w=0;w<words;w++){
                U mask=supports[fs[0]][w];
                for(size_t k=1;mask&&k<fs.size();k++)mask&=supports[fs[k]][w];
                while(mask){
                    int l=64*w+__builtin_ctzll(mask);
                    mask&=mask-1;
                    // The other two can be ordered by descending score, then index.
                    if(size_t(l)<j)continue;
                    const auto& c=d.moves[l];
                    if((a.rs|c.rs)!=63||(a.cs|c.cs)!=63||(b.rs|c.rs)!=63||(b.cs|c.cs)!=63)
                        continue;
                    triples++;
                    U missing=EXTRA&~(a.f.e|b.f.e|c.f.e);
                    if(nofix.count(missing))continue;
                    auto fix=fixed_repair(d.fixed,missing);
                    if(!fix.empty()){
                        sol={a,b,c};
                        for(int f:fix)if(f>=0)sol.push_back(d.fixed[f]);
                        return true;
                    }
                    nofix.insert(missing);
                }
            }
        }completed++;return true;
    }
};
int main(int argc,char**argv){
    double initial=now();
    for(int p=0;p<25;p++){
        M m=0;for(int j=0;j<6;j++){int c=5*j+value(j,p);m|=M(1)<<c;lm[c]|=M(1)<<p;}
        M publicmask;if(!(std::cin>>publicmask)||publicmask!=m){std::cerr<<"public matrix mismatch\n";return 2;}
        inc[p]=m;
    }
    for(int i=0;i<4;i++){int s=scal[i];scalar[i]=lookup([s](int p){return times(s,p);});}
    Result data=inventory(setup());
    std::cout<<"{\"closed\":"<<data.closed<<",\"fixed\":"<<data.fixed.size()
             <<",\"period2\":"<<data.period2<<",\"raw_full\":"<<data.rawfull
             <<",\"eligible_full\":"<<data.moves.size()<<",\"max_transverse\":"<<data.maxT
             <<",\"head_orbits\":"<<data.heads.size()<<",\"catalog_cpu\":"<<now()-initial;
    if(argc==4){
        int from=std::atoi(argv[1]),to=std::atoi(argv[2]);
        if(to<0)to=data.heads.size();
        if(from<0||from>to||size_t(to)>data.heads.size())return 2;
        Search runner(data);
        double end=now()+std::atof(argv[3]);std::vector<Box> sol;
        for(int k=from;k<to;k++)if(!runner.run_case(k,end,sol)||!sol.empty())break;
        std::cout<<",\"from\":"<<from<<",\"to\":"<<to<<",\"completed\":"<<runner.completed
                 <<",\"tested_pairs\":"<<runner.pairs<<",\"transverse_triples\":"<<runner.triples;
        if(!sol.empty()){
            std::cout<<",\"canonical_seeds\":[";
            for(size_t k=0;k<sol.size();k++){if(k)std::cout<<",";
                std::cout<<"["<<sol[k].a<<","<<sol[k].b<<"]";}
            std::cout<<"]";
        }
    }
    std::cout<<",\"cpu_seconds\":"<<now()-initial<<"}\n";
    return 0;
}
