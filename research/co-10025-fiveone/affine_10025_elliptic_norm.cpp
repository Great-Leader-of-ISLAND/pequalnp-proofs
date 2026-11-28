// Finite projected and physical joins for the four norm-paired secant groups.
#define CO_ELLIPTIC_REPAIR_ONLY
#include "affine_10025_elliptic_three.cpp"
#undef CO_ELLIPTIC_REPAIR_ONLY
struct Demand{U cells;unsigned extra;
 bool operator<(const Demand&o)const{return cells!=o.cells?cells<o.cells:extra<o.extra;}
};
Demand removed(Demand a,Demand b){return {a.cells&~b.cells,a.extra&~b.extra};}
Demand merged(Demand a,Demand b){return {a.cells|b.cells,a.extra|b.extra};}
bool empty(Demand a){return !(a.cells|a.extra);}
int weight(Demand a){return bits(a.cells)+__builtin_popcount(a.extra);}
int part(Demand a,int k){return k<8?(a.cells>>(8*k))&255:(a.extra>>(8*(k-8)))&255;}
struct Choice{Demand v;std::vector<int> ids;};
struct Groups{std::vector<Choice> all,front;};
int norm25(int i){int x=i/5,y=i%5;return (x*x+25-x*y+y*y)%5;}
int negpoint(int i){return 5*((5-i/5)%5)+(5-i%5)%5;}
struct ProblemNorm{
 std::array<int,8>sec{},owner{};
 std::array<std::array<int,8>,8>sing{};
 std::array<Cover,8>rc{},cc{};
 std::array<int,25>opp{};
 std::array<int,4>x{};
 ProblemNorm(){
    std::vector<int>orbit;
    for(int i=1;i<25;i++)if(i==std::min({i,G[i],G[G[i]]}))orbit.push_back(i);
    for(int i=1;i<25;i++)for(int j=0;j<30;j++)
        if((inc[G[i]]&inc[G[G[i]]]&(M(1)<<j)))opp[i]=j;
    for(int n=1;n<=4;n++){
       for(int i=1;i<25;i++)if(norm25(i)==n){x[n-1]=i;break;}
    }
    for(int h=0;h<8;h++){
        int i=orbit[h],l=opp[i];owner[h]=norm25(i)-1;sec[h]=Id[i][l];
        std::vector<int>v;
        for(int j=0;j<30;j++)if(Id[i][j]>=0&&Id[i][j]<72){
            rc[h].add(Id[i][j]);if(!Sec[i][j])v.push_back(Id[i][j]);
        }
        if(v.size()!=8)std::exit(2);std::copy(v.begin(),v.end(),sing[h].begin());
        for(int p=0;p<25;p++)if(Id[p][l]>=0&&Id[p][l]<72)cc[h].add(Id[p][l]);
    }
 }
 bool selects(const Tile&t,int a,int b){
    for(int k=0;k<3;k++){
        if((t.a&(M(1)<<a))&&(t.a&(M(1)<<b))&&(t.b&(M(1)<<opp[a]))&&(t.b&(M(1)<<opp[b])))return true;
        a=G[a];b=G[b];
    }return false;
 }
 Groups group(const OrbitCatalog&d,int n,int k){
    int a=x[n],b=negpoint(a);while(k--)b=G[b];
    std::map<Demand,std::vector<int>> ids;
    for(size_t i=0;i<d.moved.size();i++){
        const auto&t=d.moved[i];if(!selects(t,a,b))continue;
        Demand mask{};
        for(int h=0;h<8;h++){
            for(int s=0;s<8;s++){int z=sing[h][s];if(t.c.w[z/64]&(U(1)<<(z%64)))mask.cells|=U(1)<<(8*h+s);}
            if(owner[h]==n)continue;
            if((t.c.w[0]&rc[h].w[0])||(t.c.w[1]&rc[h].w[1]))mask.extra|=1U<<h;
            if((t.c.w[0]&cc[h].w[0])||(t.c.w[1]&cc[h].w[1]))mask.extra|=1U<<(8+h);
        }ids[mask].push_back(i);
    }
    Groups result;
    for(auto&e:ids)result.all.push_back({e.first,std::move(e.second)});
    std::sort(result.all.begin(),result.all.end(),[](const Choice&a,const Choice&b){
        return weight(a.v)!=weight(b.v)?weight(a.v)>weight(b.v):a.v<b.v;});
    for(auto&z:result.all){
        bool dominated=false;
        for(auto&old:result.front)if(empty(removed(z.v,old.v))){dominated=true;break;}
        if(!dominated)result.front.push_back(z);
    }return result;
 }
};
struct FourJoin{
 bool found=false,timeout=false;
 long long ab=0,abc=0,tests=0,covered=0,physical=0;
 std::vector<Tile>solution;
};
FourJoin join4(const OrbitCatalog&d,const std::array<Groups,4>&db,int fixed,bool project,double stop){
    FourJoin out;
    std::array<const std::vector<Choice>*,4> v;
    for(int j=0;j<4;j++)v[j]=project?&db[j].front:&db[j].all;
    std::sort(v.begin(),v.end(),[](auto a,auto b){return a->size()<b->size();});
    auto&A=*v[0],&B=*v[1],&C=*v[2],&D=*v[3];
    std::array<std::array<std::vector<int>,256>,10> post;
    for(size_t i=0;i<D.size();i++)for(int j=0;j<10;j++){
        int mark=part(D[i].v,j);
        for(int u=mark;;u=(u-1)&mark){post[j][u].push_back(i);if(!u)break;}
    }
    std::array<std::array<int,256>,10> supply{};
    const size_t words=(C.size()+63)/64;
    std::array<std::array<std::vector<U>,256>,10> possible_c;
    for(int j=0;j<10;j++)for(int m=0;m<256;m++){
        auto &ok=possible_c[j][m];ok.assign(words,0);
        for(size_t c=0;c<C.size();c++){
            int providers=post[j][m&~part(C[c].v,j)].size();
            supply[j][m]+=providers;
            if(providers)ok[c/64]|=U(1)<<(c%64);
        }
    }
    Demand target{~U(0),65535};Repair repair(d.fixed,stop);
    for(auto&a:A)for(auto&b:B){
        if((++out.ab&31)==0&&now()>=stop){out.timeout=true;return out;}
        Demand need=removed(target,merged(a.v,b.v));
        int few=100000000,prior=0;
        for(int j=0;j<10;j++){int val=supply[j][part(need,j)];if(val<few){few=val;prior=j;}}
        if(!few)continue;
        std::array<const std::vector<U>*,10> permitted;
        for(int j=0;j<10;j++)permitted[j]=&possible_c[j][part(need,j)];
        for(size_t word=0;word<words;word++){
          U viable=(*permitted[prior])[word];
          for(int j=0;j<10&&viable;j++)viable&=(*permitted[j])[word];
          while(viable){
            size_t c_id=64*word+__builtin_ctzll(viable);viable&=viable-1;
            auto &c=C[c_id];out.abc++;Demand r=removed(need,c.v);
            auto*list=&post[prior][part(r,prior)];
            for(int j=0;j<10&&!list->empty();j++){
                auto&opt=post[j][part(r,j)];if(opt.size()<list->size())list=&opt;
            }
            for(int id:*list){
                out.tests++;
                if(!empty(removed(r,D[id].v)))continue;
                out.covered++;out.found=true;
                if(project)return out;
                for(int w:a.ids)for(int x:b.ids)for(int y:c.ids)for(int z:D[id].ids){
                    if((++out.physical&127)==0&&now()>=stop){out.timeout=true;return out;}
                    auto &t=d.moved[w],&u=d.moved[x],&s=d.moved[y],&g=d.moved[z];
                    Cover all=t.c;all.append(u.c);all.append(s.c);all.append(g.c);
                    Ordinary o=ord(all);repair.chosen.clear();
                    if(repair.fit({~o.x,~o.y},fixed)){
                        out.solution={t,u,s,g};for(int f:repair.chosen)out.solution.push_back(d.fixed[f]);return out;
                    }
                    if(repair.timeout){out.timeout=true;return out;}
                }
            }
          }
        }
    }return out;
}
#ifndef CO_NORM_MODEL_ONLY
int main(int argc,char**argv){
 if(argc!=4)return 2;
 std::string pattern=argv[1];int fixed=std::atoi(argv[2]);double limit=std::atof(argv[3]);
 if(pattern.size()!=4||fixed<0||fixed>4||limit<=0)return 2;
 double t=now();
 for(int p=0;p<25;p++){M m=0;
     for(int j=0;j<6;j++){int c=5*j+value(j,p);lm[c]|=M(1)<<p;m|=M(1)<<c;}
     M v;if(!(std::cin>>v)||v!=m)return 2;inc[p]=m;
 }
 make_geometry();auto d=targets();ProblemNorm proof;
 std::array<Groups,4> db;std::cout<<"{\"groups\":[";
 for(int i=0;i<4;i++){
    int k=pattern[i]-'0';if(k<0||k>2)return 2;
    db[i]=proof.group(d,i,k);if(i)std::cout<<",";
    int amt=0;for(auto&m:db[i].all)amt+=m.ids.size();
    std::cout<<"["<<amt<<","<<db[i].all.size()<<","<<db[i].front.size()<<"]";
 }std::cout<<"]";
 double stop=now()+limit;
 auto proj=join4(d,db,fixed,true,stop);
 std::cout<<",\"projected\":"<<(proj.found?"true":"false")<<",\"projected_pairs\":"<<proj.ab
   <<",\"projected_triples\":"<<proj.abc<<",\"projected_tests\":"<<proj.tests;
 bool ended=!proj.timeout&&!proj.found;
 if(proj.found){
    auto r=join4(d,db,fixed,false,stop);
    ended=!r.timeout&&r.solution.empty();
    std::cout<<",\"physical_pairs\":"<<r.ab<<",\"physical_triples\":"<<r.abc
       <<",\"compatible_signatures\":"<<r.covered<<",\"physical_joins\":"<<r.physical;
    if(!r.solution.empty()){
       std::cout<<",\"canonical_seeds\":[";
       for(size_t i=0;i<r.solution.size();i++){if(i)std::cout<<",";
           std::cout<<"["<<r.solution[i].a<<","<<r.solution[i].b<<"]";}
       std::cout<<"],\"best\":200";
    }
 }
 std::cout<<",\"exhausted\":"<<(ended?"true":"false")<<",\"cpu_seconds\":"<<now()-t<<"}\n";return 0;
}
#endif
