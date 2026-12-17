// One generator of I Q^bit per ideal I, with Q a fixed prime of norm q0.
#include "join.hpp"
#include <fstream>
#include <tuple>
using namespace std;
using Z=int64_t;
int d,t,c,root,q0;
I cap;
struct V {
    Z a,b;
    V bar() const { return {a+t*b,-b}; }
    V neg() const { return {-a,-b}; }
    I norm() const { return I(a)*a+I(t)*a*b+I(c)*b*b; }
    V operator*(V y) const {
        I h=I(a)*y.a-I(c)*b*y.b, j=I(a)*y.b+I(b)*(y.a+t*y.b);
        check(h>-(I(1)<<56)&&h<(I(1)<<56)&&j>-(I(1)<<56)&&j<(I(1)<<56));
        return {Z(h),Z(j)};
    }
    V removeSquare() const {
        // Q^2 = (theta) for d=15 or 35 and (2) otherwise.
        if(t){check(a%c==0);return {a/c+b,-(a/c)};}
        check(a%2==0&&b%2==0);
        return {a/2,b/2};
    }
    U hash() const { return U(a)*0x9e3779b1u+U(b)*0xb5297a4du; }
    bool zero(V y,V z) const {return a+y.a+z.a==0&&b+y.b+z.b==0;}
};
struct Factor { V g; int q,bit; I fifth; };
vector<Factor> factors;
struct Test {int p,r,high;bool ram;};
vector<Test> tests;
int mandatory;
int residue(Z z,int q){return int((z%q+q)%q);}
int maskOf(V x){
    int m=0;
    for(size_t i=0;i<tests.size();i++)
        if((x.a+tests[i].r*x.b)%tests[i].p==0)m|=1<<i;
    return m;
}
int key(V x,int mask){
    int k=0;
    for(auto [p,r,h,ram]:tests){
        if(mask&1){
            int p2=p*p,p3=p2*p;
            if(ram) k=(k*p3+residue(x.a+r*x.b,p3))*p2+residue(x.b,p2);
            else k=k*p2*p3+residue(x.a+h*x.b,p2*p3);
        }
        mask>>=1;
    }
    return k;
}
void makeTests(){
    mandatory=0;
    for(int p:{2,3}){
        for(int r=0;r<p;r++)if((r*r-t*r+c)%p==0){
            int h=r;
            bool ram=d%p==0;
            if(!ram)while((Z(h)*h-t*h+c)%power(p,5)) {h+=p;check(h<power(p,5));}
            if(p==2)mandatory|=1<<tests.size();
            tests.push_back({p,r,h,ram});
        }
    }
    check((mandatory>0||d==35)&&tests.size()<=3);
}
vector<V> bucket[8];
W allIdeals,principal,checksum;
ofstream dump;
void generate(size_t i,I norm,V x,int bit) {
    ++allIdeals;
    check(x.norm()==norm*(bit?q0:1));
    if(!bit){
        ++principal;
        checksum+=W(norm);
        if(x.a<0||(x.a==0&&x.b<0))x=x.neg();
        int m=maskOf(x);
        check(key(x,m)==0);
        bucket[m].push_back(x);
        dump.write(reinterpret_cast<const char*>(&x.a),sizeof(Z));
        dump.write(reinterpret_cast<const char*>(&x.b),sizeof(Z));
    }
    I room=cap/norm;
    for(;i<factors.size()&&factors[i].fifth<=room;i++){
        auto [g,q,b,f]=factors[i];
        V y=x;
        int state=bit;
        I n=norm;
        for(int j=1;n<=cap/q;j++){
            y=y*g;
            if(state&&b)y=y.removeSquare();
            state^=b;
            n*=q;
            if(j>=5)generate(i+1,n,y,state);
        }
    }
}
int symbol(int p){
    if(d%p==0)return 0;
    if(p==2)return d==35?-1:1;
    Z v=1,a=residue(-d,p);
    for(int n=p/2;n;n/=2,a=a*a%p)if(n%2)v=v*a%p;
    check(v==1||v==p-1);
    return v==1?1:-1;
}
void setup(){
    int l=1;
    while(power(l+1,5)<=cap)++l;
    vector<int> prime(l+1,1);
    prime[0]=prime[1]=0;
    for(int p=2;p*p<=l;p++)if(prime[p])for(int j=p*p;j<=l;j+=p)prime[j]=0;
    vector<vector<Factor>> byNorm(l+1);
    int limit=1;
    while(limit*limit<4*l)++limit;
    for(int bit=0;bit<=1;bit++)for(int b=0;d*b*b<=4*q0*l;b++){
        for(int a=-limit;a<=limit;a++){
            V g{a,b};
            I n=g.norm();
            int scale=bit?q0:1;
            if(n<=0||n>scale*l||n%scale||(b==0&&a<0))continue;
            int p=int(n/scale);
            if(!prime[p]||(bit&&(a+root*b)%q0))continue;
            byNorm[p].push_back({g,p,bit,power(p,5)});
        }
    }
    for(int p=2;p<=l;p++)if(prime[p]){
        int s=symbol(p);
        auto &v=byNorm[p];
        check(int(v.size())==s+1);
        for(auto f:v)factors.push_back(f);
        if(s<0&&p<=l/p)factors.push_back({{p,0},p*p,0,power(p*p,5)});
    }
    sort(factors.begin(),factors.end(),[](auto u,auto v){return u.q<v.q;});
    generate(0,1,{1,0},0);
}
void record(V x,V y,V z){
    I g=gcd128(x.norm(),y.norm());
    g=gcd128(g,I(x.a)*y.b-I(x.b)*y.a);
    g=gcd128(g,I(x.a)*(y.a+t*y.b)+I(c)*x.b*y.b);
    if(g!=1)return;
    ++primitive;
    cout<<"hit "<<x.a<<" "<<x.b<<" "<<y.a<<" "<<y.b<<" "<<z.a<<" "<<z.b<<"\n";
}
void solve(){
    vector<pair<int,int>> jobs[8];
    int end=1<<tests.size();
    auto score=[](int h){
        W n=bucket[h].size();
        for(auto u:tests){
            if(h&1)n*=power(u.p,5);
            h>>=1;
        }
        return n;
    };
    for(int i=0;i<end;i++)for(int j=i;j<end;j++)for(int h=j;h<end;h++){
        if((i&j)||(i&h)||(j&h)||((i|j|h)&mandatory)!=mandatory)continue;
        if(bucket[i].empty()||bucket[j].empty()||bucket[h].empty())continue;
        array<int,3> a{i,j,h};
        sort(a.begin(),a.end(),[&](int r,int s){return make_pair(score(r),r)<make_pair(score(s),s);});
        jobs[a[2]].push_back({a[0],a[1]});
    }
    for(int h=0;h<end;h++)if(!jobs[h].empty()){
        U shift=0;
        while((bucket[h].size()>>shift)>4096)++shift;
        U size=1u<<shift,mask=size-1;
        vector<vector<V>> groups(size);
        for(auto z:bucket[h])for(auto u:{z,z.neg()})groups[u.hash()&mask].push_back(u);
        vector<Index<V>> table;
        for(auto& g:groups)table.emplace_back(g);
        for(auto [i,j]:jobs[h]){
            struct Block { vector<V> x,y; };
            map<int,Block> B;
            for(auto x:bucket[i])B[key(x,h)].x.push_back(x);
            for(auto y:bucket[j])for(auto u:{y,y.neg()}){
                auto it=B.find(key(u.neg(),h));
                if(it!=B.end())it->second.y.push_back(u);
            }
            vector<vector<V>> X(size),Y(size);
            vector<vector<U>> codes(size);
            vector<U> L,M;
            for(auto& item:B){
                auto& bl=item.second;
                if(bl.y.empty())continue;
                for(auto x:bl.x){
                    U a=x.hash()&mask;
                    if(X[a].empty())L.push_back(a);
                    X[a].push_back(x);
                }
                for(auto y:bl.y){
                    U a=y.hash()&mask;
                    if(Y[a].empty())M.push_back(a);
                    Y[a].push_back(y);codes[a].push_back(y.hash());
                }
                for(auto u:L)for(auto v:M){
                    auto& index=table[(0u-u-v)&mask];
                    for(auto x:X[u])index.row(x,Y[v],codes[v],Y[v].size(),record);
                }
                for(auto u:L)X[u].clear();
                for(auto v:M){Y[v].clear();codes[v].clear();}
                L.clear();M.clear();
            }
        }
    }
}
int main(int argc,char** argv){
    check(argc==4);
    d=atoi(argv[1]);int b=atoi(argv[2]);
    check((d==15||d==20||d==24||d==35||d==40||d==52)&&b>=5&&b<=(d==35?37:42));
    cap=I(1)<<(2*b);
    q0=d==35?3:2;t=d%2;c=(d+t)/4;root= t?0:c%2;
    dump.exceptions(ios::badbit|ios::failbit);
    dump.open(argv[3],ios::binary);
    makeTests();setup();dump.close();
    solve();
    cout<<"join "<<d<<" 5 "<<b<<" "<<factors.size()<<" "<<allIdeals<<" "<<principal<<" "<<checksum<<" "<<pairs_tested<<" "<<hits<<" "<<primitive<<endl;
}
