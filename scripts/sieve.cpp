// Independent outward sieve for Theorem 1. Standard C++20.
// Rather than intersecting exact rational beta intervals, project each
// CLOSED interval to all possible floor(10^12 beta) indices and intersect
// these integer sets. This relaxation can only make exclusion harder.
// Input is a list of outward boxes validated separately in check_boxes.py.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <set>
#include <vector>
#include <iostream>
#include <utility>
#ifdef NDEBUG
#error Assertions are part of the certificate checker
#endif
using i64 = std::int64_t;
using Range = std::pair<i64,i64>;
using Set = std::vector<Range>;
constexpr i64 H=10000000, N=4096, Q=1000000000000LL;

// All inputs are at most 4*N*127, with a scale of at most 2*H.
// Three base-10000 digits keep every intermediate below 2^63.
static i64 index_floor(i64 n, i64 d) {
    assert(d!=0);
    if(d<0){n=-n;d=-d;}
    assert(d<=100000000000000LL && -100000000000000LL<=n && n<=100000000000000LL);
    const i64 m=n<0?-n:n;
    i64 a=m/d, rem=m%d;
    assert(a<(1LL<<22));
    for(int i=0;i<3;i++){
        rem*=10000;
        a=a*10000+rem/d;
        rem%=d;
    }
    return n<0 ? -a-(rem!=0) : a;
}
static void union_insert(Set& dest,Range r) {
    if(r.first>r.second) return;
    if(dest.empty() || dest.back().second+1<r.first) dest.push_back(r);
    else dest.back().second=std::max(dest.back().second,r.second);
}
static Set intersect(const Set& left,const Set& right) {
    Set out;
    size_t a=0,b=0;
    while(a<left.size() && b<right.size()){
        const auto [l,r]=left[a];
        const auto [x,y]=right[b];
        union_insert(out,{std::max(l,x),std::min(r,y)});
        if(r<=y)a++;
        if(y<=r)b++;
    }
    return out;
}
static Range clip(Range R,Range T) {
    return {std::max(R.first,T.first),std::min(R.second,T.second)};
}
struct Box {
    int i,theta;
    i64 plo,phi,qr,lo,hi;
};
static Set allowed(const Set& beta,const Box& x,i64 z,i64 tol,
        const std::vector<i64>& pGrid,const std::vector<i64>& qGrid) {
    const auto pb=std::lower_bound(pGrid.begin(),pGrid.end(),(z*x.plo+H-1)/H);
    const auto qb=std::lower_bound(qGrid.begin(),qGrid.end(),(z*(H-x.qr)+H-1)/H);
    const i64 pt=z*x.phi, qt=z*(H+x.qr);
    Set intervals;
    for(auto ip=pb;ip!=pGrid.end() && *ip*H<=pt;ip++){
        const i64 p=*ip;
        for(auto iq=qb;iq!=qGrid.end() && *iq*H<=qt;iq++){
            const i64 q=*iq, diff=q-p;
            if(diff==0){
                if(z*(H-tol)<=p*H && p*H<=z*(H+tol) && x.lo<=H && H<=x.hi)
                    return beta;
                continue;
            }
            const i64 left=(z-p)*H-z*tol, right=(z-p)*H+z*tol;
            Range r={index_floor(diff>0?left:right,H*diff),
                     index_floor(diff>0?right:left,H*diff)};
            if(r.first>beta.back().second || r.second<beta.front().first)continue;
            const i64 aa=index_floor(p*(H-x.hi),x.hi*diff);
            const i64 bb=index_floor(p*(H-x.lo),x.lo*diff);
            r=clip(r,{std::min(aa,bb),std::max(aa,bb)});
            if(r.first<=r.second)intervals.push_back(r);
        }
    }
    std::sort(intervals.begin(),intervals.end());
    Set merged;
    for(auto r:intervals)union_insert(merged,r);
    return intersect(beta,merged);
}
struct Order {
    bool operator()(Range a,Range b) const noexcept {
        return a.first*b.second<b.first*a.second;
    }
};
int main(){
    int t=0;
    i64 tol=0;
    if(!(std::cin>>t>>tol))return 2;
    assert(t>=3 && t<=7 && 0<tol && tol<H);
    const i64 m=1LL<<(t-1);
    // The first midpoint excludes q=p. Since q-p is an integer in
    // scaled coordinates, that test implies |beta| < 2^22.
    assert(tol*(2*m+1)<H && 4*N*(2*m-1)<(1LL<<22));
    std::vector<Box> boxes;
    Box x{};
    while(std::cin>>x.i>>x.theta>>x.plo>>x.phi>>x.qr>>x.lo>>x.hi) {
        assert(x.i*16+x.theta==int(boxes.size()));
        assert(x.qr==0 || (x.i>0 && 0<x.lo && x.lo<=H && H<=x.hi && x.hi<=2*H));
        boxes.push_back(x);
    }
    assert(boxes.size()==512);
    std::set<Range,Order> phases;
    for(i64 i=m;i<2*m;i++)for(i64 j=m;j<2*m;j++){
        const i64 a=(i>=j?i:2*i),b=j,g=std::gcd(a,b);
        phases.insert({a/g,b/g});
    }
    std::cout<<"gamma";
    for(int j=0;j<512;j++)std::cout<<",b"<<j;
    std::cout<<"\n";
    for(auto [num,den]:phases){
        // A gamma numerator can be as large as twice the denominator.
        // Grid values are clipped to the physical target interval below.
        std::vector<i64> P,V;
        for(int k=0;k<6;k++)for(i64 n=m;n<2*m;n++){
            const i64 y=(n*(N/(16*m)))<<k;
            P.push_back(y*den);
            if(y*num<4*N*den)V.push_back(y*num);
        }
        std::cout<<num<<"/"<<den;
        for(auto b:boxes){
            if(b.qr==0){std::cout<<",0";continue;}
            const int i=b.i;
            const i64 negative=(i==31 ? -(1LL<<22)*Q : index_floor(-(i+1),31-i));
            Set current={{negative,index_floor(-i,32-i)},
                         {index_floor(i,32+i),index_floor(i+1,33+i)}};
            int cnt=0;
            for(int k=-1;k<N && !current.empty();k++){
                const i64 j=(k<0 ? N/(2*m) : k*1597%N);
                const i64 z=(N+j)*den;
                current=allowed(current,b,z,tol,P,V);
                cnt++;
            }
            if(!current.empty()){
                std::cerr<<"Undecided cell "<<t<<" "<<num<<"/"<<den<<" "<<b.i<<" "<<b.theta<<"\n";
                return 1;
            }
            std::cout<<","<<cnt;
        }
        std::cout<<"\n";
    }
    return std::cout.good()?0:3;
}
