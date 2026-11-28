// Targeted 72=3*24 partition test and exact invariant completion below 16.
#define CO_ELLIPTIC_GEOM_ONLY
#include "affine_10025_elliptic.cpp"
#undef CO_ELLIPTIC_GEOM_ONLY
#include <map>
struct K72{
 U lo;unsigned hi;
 bool operator<(const K72&o)const{return lo!=o.lo?lo<o.lo:hi<o.hi;}
};
struct Ordinary{
 U x=0,y=0;
 bool operator==(const Ordinary&o)const{return x==o.x&&y==o.y;}
 bool empty()const{return !(x|y);}
 int card()const{return bits(x)+bits(y);}
 Ordinary minus(Ordinary b)const{return {x&~b.x,y&~b.y};}
};
struct HashOrd{size_t operator()(Ordinary a)const{
 auto mix=[](U x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;return x;};
 return mix(a.x)^mix(a.y+0x9e3779b97f4a7c15ULL);
}};
Ordinary ord(const Cover&z){return {(z.w[1]>>8)|(z.w[2]<<56),(z.w[2]>>8)|(z.w[3]<<56)};}
struct Repair{
 std::vector<Ordinary> tiles;
 std::array<U,128> by{};
 std::array<int,128> order{};
 std::unordered_map<Ordinary,int,HashOrd> failed;
 std::vector<int> chosen;
 long long nodes=0;
 double stop;
 bool timeout=false;
 Repair(const std::vector<Tile>&fx,double deadline):stop(deadline){
    if(fx.size()>64)std::exit(2);
    for(auto&b:fx)tiles.push_back(ord(b.c));
    for(int k=0;k<128;k++)for(size_t t=0;t<tiles.size();t++)
      if(((k<64?tiles[t].x:tiles[t].y)>>(k%64))&1)by[k]|=U(1)<<t;
    std::iota(order.begin(),order.end(),0);
    std::sort(order.begin(),order.end(),[&](int a,int b){return bits(by[a])<bits(by[b]);});
 }
 bool fit(Ordinary r,int left){
    if(r.empty())return true;
    if(!left)return false;
    if((++nodes&1023)==0&&now()>=stop){timeout=true;return false;}
    auto seen=failed.find(r);if(seen!=failed.end()&&seen->second>=left)return false;
    int needed=r.card(),best=0;
    for(auto v:tiles)best=std::max(best,needed-r.minus(v).card());
    if(best*left<needed)return false;
    int pivot=-1;
    for(int k:order)if((((k<64?r.x:r.y)>>(k%64))&1)){pivot=k;break;}
    U opts=by.at(pivot);
    while(opts){
        int j=__builtin_ctzll(opts);opts&=opts-1;
        if(fit(r.minus(tiles[j]),left-1)){chosen.push_back(j);return true;}
        if(timeout)return false;
    }
    auto where=failed.emplace(r,left);where.first->second=std::max(where.first->second,left);
    return false;
 }
};
#ifndef CO_ELLIPTIC_REPAIR_ONLY
int main(int argc,char**argv){
 if(argc!=3)return 2;
 int fx=std::atoi(argv[1]);double allowance=std::atof(argv[2]);
 if(fx<0||fx>7||allowance<=0)return 2;
 double start=now();
 for(int p=0;p<25;p++){
   M row=0;for(int j=0;j<6;j++){int c=5*j+value(j,p);row|=M(1)<<c;lm[c]|=M(1)<<p;}
   M provided;if(!(std::cin>>provided)||provided!=row)return 2;inc[p]=row;
 }
 make_geometry();auto d=targets();if(d.mforce!=24)std::exit(2);
 std::map<K72,std::vector<int>> groups;
 int max_boxes=0;
 for(size_t i=0;i<d.moved.size();i++){
    auto &s=d.moved[i].c;
    if(s.forced()==24){groups[{s.w[0],unsigned(s.w[1]&255)}].push_back(i);max_boxes++;}
 }
 int tested_pairs=0,systems=0;long long physical=0;
 std::vector<Tile>solution;
 double stop=now()+allowance;
 Repair repair(d.fixed,stop);
 bool timeout=false;
 for(auto a=groups.begin();a!=groups.end()&&!timeout&&solution.empty();a++){
    for(auto b=std::next(a);b!=groups.end()&&!timeout&&solution.empty();b++){
        if((++tested_pairs&4095)==0&&now()>=stop){timeout=true;break;}
        auto X=a->first,Y=b->first;
        if((X.lo&Y.lo)||(X.hi&Y.hi))continue;
        K72 Z{~(X.lo|Y.lo),255U&~(X.hi|Y.hi)};
        if(!(Y<Z))continue;
        auto c=groups.find(Z);if(c==groups.end())continue;
        systems++;
        for(int i:a->second)for(int j:b->second)for(int k:c->second){
            if(!solution.empty()||timeout)continue;
            physical++;
            if((physical&255)==0&&now()>=stop){timeout=true;continue;}
            const auto& A=d.moved[i];const auto& B=d.moved[j];const auto& C=d.moved[k];
            Cover sum=A.c;sum.append(B.c);sum.append(C.c);
            Ordinary v=ord(sum);repair.chosen.clear();
            if(repair.fit({~v.x,~v.y},fx)){
                solution={A,B,C};
                for(int n:repair.chosen)solution.push_back(d.fixed[n]);
            }
            if(repair.timeout)timeout=true;
        }
    }
 }
 std::cout<<"{\"max_mandatory\":"<<d.mforce<<",\"max_physical_orbits\":"<<max_boxes
   <<",\"max_signatures\":"<<groups.size()<<",\"tested_signature_pairs\":"<<tested_pairs
   <<",\"partition_systems\":"<<systems<<",\"physical_triples\":"<<physical
   <<",\"repair_nodes\":"<<repair.nodes<<",\"fixed_budget\":"<<fx
   <<",\"exhausted\":"<<(!timeout&&solution.empty()?"true":"false");
 if(!solution.empty()){
   std::cout<<",\"canonical_seeds\":[";
   for(size_t k=0;k<solution.size();k++){if(k)std::cout<<",";std::cout<<"["<<solution[k].a<<","<<solution[k].b<<"]";}
   std::cout<<"],\"best\":200";
 }
 std::cout<<",\"cpu_seconds\":"<<now()-start<<"}\n";return 0;
}
#endif
