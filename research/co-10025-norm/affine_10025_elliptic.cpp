// Closed zero rectangles for the elliptic order-three action in AG(2,5).
#define main archived_scalar_main
#include "affine_10025_scalar.cpp"
#undef main
#include <random>
#include <string>
struct Cover{
    std::array<U,4>w{};
    void add(int pos){w[pos/64]|=U(1)<<(pos%64);}
    int cardinal()const{int n=0;for(auto v:w)n+=bits(v);return n;}
    int forced()const{return bits(w[0])+bits(w[1]&255);}
    void append(const Cover&z){for(int i=0;i<4;i++)w[i]|=z.w[i];}
    int gain(const Cover&old)const{int n=0;for(int k=0;k<4;k++)n+=bits(w[k]&~old.w[k]);return n;}
    int forced_gain(const Cover&old)const{return bits(w[0]&~old.w[0])+bits(w[1]&255&~old.w[1]);}
};
struct Tile{M a,b;Cover c;};
int G[25],H[30],Id[25][30],Sec[25][30];
int tri(int p){int x=p/5,y=p%5;return 5*((5-y)%5)+(x+5-y)%5;}
void make_geometry(){
    for(int i=0;i<25;i++)G[i]=tri(i);
    for(int j=0;j<30;j++){
        M z=0;for(int p=0;p<25;p++)if(lm[j]&(M(1)<<p))z|=M(1)<<G[p];
        H[j]=std::find(lm,lm+30,z)-lm;if(H[j]>=30)std::exit(2);
    }
    int f=0,ord=72,secants=0;
    for(int p=0;p<25;p++)for(int j=0;j<30;j++){
        if(inc[p]&(M(1)<<j)){Id[p][j]=-1;continue;}
        int a=30*p+j,b=30*G[p]+H[j],c=30*G[G[p]]+H[H[j]];
        if(!(a<b&&a<c))continue;
        int multiplicity=!!(inc[G[p]]&(M(1)<<j))+!!(inc[G[G[p]]]&(M(1)<<j));
        int idx=multiplicity?f++:ord++;
        Id[p][j]=Id[G[p]][H[j]]=Id[G[G[p]]][H[H[j]]]=idx;
        Sec[p][j]=Sec[G[p]][H[j]]=Sec[G[G[p]]][H[H[j]]]=multiplicity==2;
        secants+=multiplicity==2;
    }
    if(f!=72||ord!=200||secants!=8)std::exit(2);
}
struct OrbitCatalog{std::vector<Tile>fixed,moved;int nclosed=0,mraw=0,mforce=0,msec=0;};
OrbitCatalog targets(){
    OrbitCatalog d;
    std::vector<M>columns{ALL};
    std::unordered_set<M>dense{ALL};dense.reserve(400000);
    for(M r:inc){
        size_t n=columns.size();
        for(size_t i=0;i<n;i++){
            M x=columns[i]&~r;
            if(dense.insert(x).second)columns.push_back(x);
        }
    }
    Perm g=lookup([](int i){return G[i];});
    for(M b:columns)if(b){
        M a=0;for(int i=0;i<25;i++)if(!(inc[i]&b))a|=M(1)<<i;
        if(!a)continue;
        d.nclosed++;
        M ar=applyp(a,g),ar2=applyp(ar,g);
        if(a>ar||a>ar2)continue;
        Tile t{a,b,{}};
        Cover sc;
        for(M u=a;u;u&=u-1){int i=__builtin_ctz(u);
            for(M v=b;v;v&=v-1){int j=__builtin_ctz(v),k=Id[i][j];
                if(k<0||k>=200)std::exit(2);
                t.c.add(k);if(Sec[i][j])sc.add(k);
            }
        }
        if(ar==a){
            if(t.c.forced())std::exit(2);
            d.fixed.push_back(t);
        }else{
            d.mraw=std::max(d.mraw,t.c.cardinal());d.msec=std::max(d.msec,sc.cardinal());
            d.mforce=std::max(d.mforce,t.c.forced());d.moved.push_back(t);
        }
    }
    return d;
}
std::vector<int> pool(const std::vector<Tile>&tiles,int cap,std::mt19937&rng){
    std::vector<int>ids(tiles.size());std::iota(ids.begin(),ids.end(),0);
    if(int(ids.size())<=cap)return ids;
    std::shuffle(ids.begin(),ids.end(),rng);
    // Include a high-area and a high-mandatory-coverage component, while
    // keeping a uniformly sampled component that can repair uncommon holes.
    std::vector<int> result(ids.begin(),ids.begin()+cap/3);
    for(bool mandatory:{false,true}){
        int top=cap/3;
        std::nth_element(ids.begin(),ids.begin()+top,ids.end(),[&](int i,int j){
            auto v=[&](int x){auto&c=tiles[x].c;return (mandatory?2*c.forced():0)+c.cardinal();};
            return v(i)>v(j);
        });
        result.insert(result.end(),ids.begin(),ids.begin()+top);
    }
    std::sort(result.begin(),result.end());result.erase(std::unique(result.begin(),result.end()),result.end());
    return result;
}
struct Trial{int best=0,forced=0;long visits=0;std::vector<Tile> boxes;};
Trial explore(const OrbitCatalog&d,int moving,int fixed,int seed,long cap){
    Trial t;
    std::mt19937 rng(seed);
    int n=moving+fixed;
    auto get=[&](int k,int v)->const Tile&{return k<moving?d.moved[v]:d.fixed[v];};
    while(t.visits<cap&&t.best<200){
        auto active=pool(d.moved,1800,rng);
        auto fixedpool=pool(d.fixed,1800,rng);
        std::vector<int> ix(n,-1),order(n);std::iota(order.begin(),order.end(),0);
        std::shuffle(order.begin(),order.end(),rng);
        // An additional pass can replace each entire orbit after seeing its peers.
        int force_weight=int(rng()%3);
        bool finished=false;
        for(int pass=0;pass<5&&!finished;pass++){
            bool changed=false;
            if(pass)std::shuffle(order.begin(),order.end(),rng);
            for(int k:order){
                Cover others;
                for(int j=0;j<n;j++)if(j!=k&&ix[j]>=0)others.append(get(j,ix[j]).c);
                int value=-1,picked=-1;unsigned ties=0;
                for(int id:k<moving?active:fixedpool){
                    auto &c=get(k,id).c;
                    int v=3*c.gain(others)+(pass<2?force_weight:0)*c.forced_gain(others);
                    t.visits++;
                    if(v>value){value=v;picked=id;ties=1;}
                    else if(v==value&&rng()%(++ties)==0)picked=id;
                }
                changed|=ix[k]!=picked;ix[k]=picked;
                bool complete=std::find(ix.begin(),ix.end(),-1)==ix.end();
                if(complete){
                    Cover all=others;all.append(get(k,picked).c);
                    if(all.cardinal()>t.best){
                        t.best=all.cardinal();t.forced=all.forced();t.boxes.clear();
                        for(int j=0;j<n;j++)t.boxes.push_back(get(j,ix[j]));
                    }
                }
                if((t.visits>=cap&&t.best)||t.best==200){finished=true;break;}
            }
            if(!changed)break;
        }
    }
    return t;
}
#ifndef CO_ELLIPTIC_GEOM_ONLY
int main(int argc,char**argv){
    if(argc!=5)return 2;
    int m=std::atoi(argv[1]),f=std::atoi(argv[2]);long cap=std::atol(argv[3]);
    int seed=std::atoi(argv[4]);if(m<1||f<0||3*m+f>16||cap<0)return 2;
    double start=now();
    for(int p=0;p<25;p++){
        M row=0;for(int j=0;j<6;j++){int c=5*j+value(j,p);row|=M(1)<<c;lm[c]|=M(1)<<p;}
        M provided;if(!(std::cin>>provided)||provided!=row)return 2;inc[p]=row;
    }
    make_geometry();auto d=targets();
    std::cout<<"{\"closed\":"<<d.nclosed<<",\"fixed\":"<<d.fixed.size()<<",\"moving\":"<<d.moved.size()
             <<",\"max_mandatory\":"<<d.mforce<<",\"max_secants\":"<<d.msec
             <<",\"max_total\":"<<d.mraw<<",\"catalog_cpu\":"<<now()-start;
    if(cap){
        auto result=explore(d,m,f,seed,cap);
        std::cout<<",\"best\":"<<result.best<<",\"forced_in_best\":"<<result.forced
                 <<",\"visits\":"<<result.visits<<",\"canonical_seeds\":[";
        for(size_t k=0;k<result.boxes.size();k++){if(k)std::cout<<",";
            std::cout<<"["<<result.boxes[k].a<<","<<result.boxes[k].b<<"]";}
        std::cout<<"]";
    }
    std::cout<<",\"cpu_seconds\":"<<now()-start<<"}\n";return 0;
}
#endif
