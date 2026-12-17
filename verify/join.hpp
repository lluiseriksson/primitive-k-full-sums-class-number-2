#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>
using I = __int128_t;
using U = uint32_t;
using W = uint64_t;
inline void check(bool b) { if(!b) throw std::runtime_error("range or consistency error"); }
inline I power(I n,int e) { I a=1; while(e--) a*=n; return a; }
inline I gcd128(I a,I b) {
    while(b) { I c=a%b; a=b; b=c; }
    return a<0?-a:a;
}
inline W pairs_tested, hits, primitive;
template<class V> struct Index {
    const std::vector<V>& data;
    std::vector<U> head, next, bits;
    U mask, shift;
    explicit Index(const std::vector<V>& in):data(in),shift(22) {
        check(in.size() < (1u<<27));
        U sz=1024;
        while(sz < 160*in.size() && sz<(1u<<27)) {sz*=2; --shift;}
        mask=sz-1;
        head.resize(sz/32,U(in.size()));
        next.resize(in.size());
        bits.resize(sz/32);
        for(U j=0;j<in.size();++j) {
            U h=((-in[j].hash())>>shift)&mask;
            bits[h>>5]|=1u<<(h&31);
            next[j]=head[h>>5];
            head[h>>5]=j;
        }
    }
    template<class Handler>
    void row(const V& x, const std::vector<V>& y, const std::vector<U>& codes,
             size_t n, Handler hit) const {
        pairs_tested+=n;
        U a=x.hash();
        for(size_t j=0;j<n;++j) {
            U h=((a+codes[j])>>shift)&mask;
            if(!((bits[h>>5]>>(h&31))&1u)) continue;
            for(U k=head[h>>5];k<data.size();k=next[k])
                if(x.zero(y[j],data[k])) {
                    ++hits;
                    hit(x,y[j],data[k]);
                }
        }
    }
};
