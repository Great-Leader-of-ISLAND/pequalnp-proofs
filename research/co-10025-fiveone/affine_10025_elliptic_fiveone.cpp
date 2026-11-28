// One five-secant owner plus three specific singleton owners; restore all
// physical fibers whenever the necessary 64+16-bit projection is feasible.
#define CO_NORM_MODEL_ONLY
#include "affine_10025_elliptic_norm.cpp"
#undef CO_NORM_MODEL_ONLY
#include <set>

struct Provider{Demand m;unsigned sec,rows,cols;};
struct Scope5 {
    std::vector<Provider> flags;std::vector<std::pair<int,int>> anchors;
    std::array<int,8> triads{};
    Scope5(const OrbitCatalog&d,const ProblemNorm&p){
        int u=0;for(int i=1;i<25;i++)if(i==std::min({i,G[i],G[G[i]]}))triads[u++]=i;
        std::map<M,int> locate;std::set<std::pair<M,int>> pending;
        for(size_t k=0;k<d.moved.size();k++){
            auto&t=d.moved[k];Demand w{};unsigned sec=0,rs=0,cs=0;
            for(int h=0;h<8;h++){
                if(t.c.w[p.sec[h]/64]&(U(1)<<(p.sec[h]%64)))sec|=1<<h;
                if((t.c.w[0]&p.rc[h].w[0])||(t.c.w[1]&p.rc[h].w[1]))rs|=1<<h;
                if((t.c.w[0]&p.cc[h].w[0])||(t.c.w[1]&p.cc[h].w[1]))cs|=1<<h;
                for(int j=0;j<8;j++){int id=p.sing[h][j];if(t.c.w[id/64]&(U(1)<<(id%64)))w.cells|=U(1)<<(8*h+j);}
            }flags.push_back({w,sec,rs,cs});
            if(pop(sec)>=5){
              locate[t.a]=k;
              for(unsigned sub=sec;sub;sub=(sub-1)&sec)if(pop(sub)==5)pending.emplace(t.a,sub);
            }
        }
        std::array<Perm,2> transforms;
        int primitive=1;
        auto times=[](int i,int j){
            int a=i/5,b=i%5,c=j/5,d=j%5;return 5*((a*c+25-b*d)%5)+(a*d+b*c+25-b*d)%5;};
        while(primitive<25){int z=5,n=0;do{z=times(z,primitive);n++;}while(z!=5&&n<=24);
            if(n==24)break;primitive++;}
        if(primitive==25)std::exit(2);
        transforms[0]=lookup([&](int i){return times(primitive,i);});
        transforms[1]=lookup([](int i){return 5*((i/5+5-i%5)%5)+(5-i%5)%5;});
        auto rot=lookup([](int i){return G[i];});
        std::array<std::array<int,8>,2> tr{};
        for(int j=0;j<2;j++)for(int h=0;h<8;h++){
            int raw=__builtin_ctz(applyp(M(1)<<triads[h],transforms[j]));
            int r=std::min({raw,G[raw],G[G[raw]]});
            tr[j][h]=std::find(triads.begin(),triads.end(),r)-triads.begin();
            if(tr[j][h]>=8)std::exit(2);
        }
        while(!pending.empty()){
            auto first=*pending.begin();pending.erase(pending.begin());
            anchors.emplace_back(locate.at(first.first),first.second);
            std::vector<std::pair<M,int>> stack{first};
            for(size_t q=0;q<stack.size();q++)for(int j=0;j<2;j++){
                auto seed=stack[q];M rs=applyp(seed.first,transforms[j]),r2=applyp(rs,rot),r3=applyp(r2,rot);
                M canon=std::min({rs,r2,r3});int f=0;for(int h=0;h<8;h++)if(seed.second&(1<<h))f|=1<<tr[j][h];
                if((flags[locate.at(canon)].sec&f)!=unsigned(f))std::exit(2);
                auto key=std::make_pair(canon,f);
                if(pending.erase(key))stack.push_back(key);
            }
        }
    }
    Demand mark(int id,unsigned owned)const{
        auto &f=flags[id];return {f.m.cells,(f.rows&~owned)|((f.cols&~owned)<<8)};
    }
};

using Feature5=std::array<unsigned char,20>;
unsigned char cmap5[10][8][256]{};
void setup_features5(const ProblemNorm&p,const std::array<int,8>&triads){
    std::map<int,int> name;int counter[10]{};
    for(int row=0;row<8;row++)for(int b=0;b<8;b++){
        int c=0;while(c<30&&Id[triads[row]][c]!=p.sing[row][b])c++;
        if(c==30)std::exit(2);
        int orbit=std::min({c,H[c],H[H[c]]});
        if(!name.count(orbit)){int n=name.size();name[orbit]=n;}
        int family=name[orbit],idx=counter[family]++;
        if(idx>=8)std::exit(2);
        for(int m=0;m<256;m++)if(m&(1<<b))cmap5[family][row][m]|=1<<idx;
    }
    if(name.size()!=10)std::exit(2);
}
Feature5 features5(Demand x){
    Feature5 f{};for(int j=0;j<10;j++)f[j]=part(x,j);
    for(int c=0;c<10;c++)for(int r=0;r<8;r++)f[10+c]|=cmap5[c][r][f[r]];
    return f;
}
struct Three5{long long ab=0,test=0,quads=0,physical=0,antiSkip=0;
   bool hit=false,time=false;std::vector<Tile>sol;};

bool supers(const Demand&a,const Demand&b){return !(a.cells&~b.cells)&&!(a.extra&~b.extra);}
std::vector<Choice> maxima5(const std::vector<Choice>&set){
    std::vector<Choice>result;
    std::array<std::array<std::vector<int>,256>,10> tables;
    for(auto &v:set){
        const std::vector<int>*shortest=nullptr;
        for(int j=0;j<10;j++){auto &z=tables[j][part(v.v,j)];if(!shortest||z.size()<shortest->size())shortest=&z;}
        bool dominated=false;for(int i:*shortest)if(supers(v.v,result[i].v)){dominated=true;break;}
        if(dominated)continue;
        int id=result.size();result.push_back({v.v,{}});
        for(int j=0;j<10;j++){
            int m=part(v.v,j);for(int s=m;;s=(s-1)&m){tables[j][s].push_back(id);if(!s)break;}
        }
    }return result;
}
Three5 join3five(const OrbitCatalog&d,const std::array<Groups,3>&slots,Demand need,int anchor,
                 bool proj,int fixed,double until,Ordinary anti){
    Three5 s;
    std::array<const std::vector<Choice>*,3> p;
    for(int j=0;j<3;j++)p[j]=proj?&slots[j].front:&slots[j].all;
    std::sort(p.begin(),p.end(),[](auto a,auto b){return a->size()<b->size();});
    auto&A=*p[0],&B=*p[1],&C=*p[2];if(A.empty()||B.empty()||C.empty())return s;
    std::array<std::array<std::vector<int>,256>,20>post;
    for(size_t i=0;i<C.size();i++){auto f=features5(C[i].v);
       for(int k=0;k<20;k++){int m=f[k];
          for(int t=m;;t=(t-1)&m){post[k][t].push_back(i);if(!t)break;}}}
    std::vector<Feature5> bf;for(auto&b:B)bf.push_back(features5(b.v));
    const size_t words=(B.size()+63)/64;
    std::array<std::array<std::vector<U>,256>,20> possible;
    int maxC=weight(C.front().v);Repair repair(d.fixed,until);
    for(auto&a:A){
        if(now()>=until){s.time=true;return s;}
        Demand after=removed(need,a.v);auto pattern=features5(after);
        std::array<const std::vector<U>*,20> restricts;
        for(int k=0;k<20;k++){int m=pattern[k];auto &ok=possible[k][m];
            if(ok.empty()){
                ok.assign(words,0);
                for(size_t i=0;i<B.size();i++)if(!post[k][m&~bf[i][k]].empty())ok[i/64]|=U(1)<<(i%64);
            }
            restricts[k]=&ok;
        }
        for(size_t word=0;word<words;word++){
          U valid=(*restricts[0])[word];
          for(int k=1;k<20&&valid;k++)valid&=(*restricts[k])[word];
          while(valid){
            size_t bi=64*word+__builtin_ctzll(valid);valid&=valid-1;auto &b=B[bi];s.ab++;
            if(weight(after)>weight(b.v)+maxC){valid=0;word=words;break;}
            Demand r=removed(after,b.v);if(weight(r)>maxC)continue;
            const std::vector<int>*few=nullptr;for(int k=0;k<20;k++){
               auto&v=post[k][pattern[k]&~bf[bi][k]];if(!few||v.size()<few->size())few=&v;}
            for(int j:*few){
                s.test++;if(!supers(r,C[j].v))continue;
                s.quads++;s.hit=true;if(proj)return s;
                for(int x:a.ids)for(int y:b.ids)for(int z:C[j].ids){
                    if((++s.physical&255)==0&&now()>=until){s.time=true;return s;}
                    auto &h=d.moved[anchor],&u=d.moved[x],&v=d.moved[y],&w=d.moved[z];
                    Cover all=h.c;all.append(u.c);all.append(v.c);all.append(w.c);
                    auto covered=ord(all);Ordinary miss={~covered.x,~covered.y};
                    if(bits(miss.x&anti.x)+bits(miss.y&anti.y)>3*fixed){s.antiSkip++;continue;}
                    repair.chosen.clear();if(repair.fit(miss,fixed)){
                         s.sol={h,u,v,w};for(int f:repair.chosen)s.sol.push_back(d.fixed[f]);return s;
                    }
                    if(repair.timeout){s.time=true;return s;}
                }
            }
          }
        }
    }return s;
}
int main(int argc,char**argv){
 bool control=argc==2&&std::string(argv[1])=="--join-control";
 if(!control&&argc!=5)return 2;
 int start=control?0:std::atoi(argv[1]),end=control?0:std::atoi(argv[2]),fx=control?0:std::atoi(argv[3]);
 double allowance=control?1.0:std::atof(argv[4]);if(fx<0||fx>4||start<0||allowance<=0)return 2;
 double t=now();for(int i=0;i<25;i++){M m=0;for(int j=0;j<6;j++){
     int c=5*j+value(j,i);lm[c]|=M(1)<<i;m|=M(1)<<c;}M v;if(!(std::cin>>v)||v!=m)return 2;inc[i]=m;}
 make_geometry();ProblemNorm block;
 if(control){
    std::array<int,8>triads{};int v=0;
    for(int i=1;i<25;i++)if(i==std::min({i,G[i],G[G[i]]}))triads[v++]=i;
    setup_features5(block,triads);
    std::array<Groups,3> toy;Demand target{};
    for(int j=0;j<3;j++){Demand m{(U(1)<<(7*j))|(U(1)<<(55+j)),unsigned(1U<<(2*j))};
       toy[j].front.push_back({m,{}});target=merged(target,m);}
    OrbitCatalog empty_geometry;double stop=now()+1.0;
    auto yes=join3five(empty_geometry,toy,target,0,true,0,stop,{0,0});
    target.cells|=U(1)<<44;
    auto no=join3five(empty_geometry,toy,target,0,true,0,stop,{0,0});
    if(!yes.hit||yes.time||no.hit||no.time)return 2;
    std::cout<<"{\"synthetic_projected_positive\":true,\"synthetic_projected_negative\":true}\n";return 0;
 }
 auto d=targets();Scope5 scope(d,block);setup_features5(block,scope.triads);
 Cover antiCover;
 for(int i=1;i<25;i++){int ni=5*((5-i/5)%5)+(5-i%5)%5;for(int j=0;j<30;j++){
    int id=Id[i][j];if(id>=72&&(inc[ni]&(M(1)<<j)))antiCover.add(id);}}
 Ordinary anti=ord(antiCover);if(anti.card()!=24)std::exit(2);
 if(end<0)end=scope.anchors.size();if(end>int(scope.anchors.size())||start>end)return 2;
 std::cout<<"{\"heads\":"<<scope.anchors.size()<<",\"start\":"<<start<<",\"stop\":"<<end<<",\"results\":[";
 bool timeout=false;std::vector<Tile>solution;int exhausted=0;
 double deadline=now()+allowance;
 for(int j=start;j<end&&!timeout&&solution.empty();j++){
    if(now()>=deadline){timeout=true;break;}
    auto [head,S]=scope.anchors[j];
    Demand need=removed({~U(0),65535},scope.mark(head,S));std::array<int,3>left;int remaining=0;
    for(int i=0;i<8;i++)if(!(S&(1<<i)))left[remaining++]=i;
    std::array<Groups,3>sets;std::array<int,3>maxw{};std::array<std::map<Demand,std::vector<int>>,3>raw;
    for(int g=0;g<3;g++)for(size_t i=0;i<d.moved.size();i++){
        unsigned own=1U<<left[g];if(i==size_t(head)||!(scope.flags[i].sec&own))continue;
        Demand z=scope.mark(i,own);z={z.cells&need.cells,z.extra&need.extra};
        maxw[g]=std::max(maxw[g],weight(z));raw[g][z].push_back(i);
    }
    for(int g=0;g<3;g++){
        int low=weight(need)-maxw[(g+1)%3]-maxw[(g+2)%3];
        for(auto&e:raw[g])if(weight(e.first)>=low)sets[g].all.push_back({e.first,std::move(e.second)});
        std::sort(sets[g].all.begin(),sets[g].all.end(),[](const Choice&a,const Choice&b){
            return weight(a.v)!=weight(b.v)?weight(a.v)>weight(b.v):a.v<b.v;});
        sets[g].front=maxima5(sets[g].all);
    }
    auto p=join3five(d,sets,need,head,true,fx,deadline,anti);
    Three5 phys;
    if(p.hit&&!p.time)phys=join3five(d,sets,need,head,false,fx,deadline,anti);
    if(j>start)std::cout<<",";
    std::cout<<"{\"head\":"<<j<<",\"phase_rows\":"<<d.moved[head].a
             <<",\"five_mask\":"<<S<<",\"required\":"<<weight(need)
             <<",\"projected\":"<<(p.hit?"true":"false")<<",\"projected_pairs\":"<<p.ab
             <<",\"physical_joins\":"<<phys.physical<<",\"anti_skips\":"<<phys.antiSkip<<"}";
    solution=std::move(phys.sol);timeout=p.time||phys.time;
    if(!timeout&&solution.empty())exhausted++;
 }
 std::cout<<"],\"completed\":"<<exhausted<<",\"exhausted\":"<<
    (!timeout&&solution.empty()&&start==0&&end==int(scope.anchors.size())?"true":"false");
 if(!solution.empty()){
    std::cout<<",\"canonical_seeds\":[";
    for(size_t j=0;j<solution.size();j++){if(j)std::cout<<",";
        std::cout<<"["<<solution[j].a<<","<<solution[j].b<<"]";}std::cout<<"],\"best\":200";}
 std::cout<<",\"cpu_seconds\":"<<now()-t<<"}\n";return 0;
}
