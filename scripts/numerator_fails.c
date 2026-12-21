// Program B, numerator controls. Build: gcc -O2 -o numerator_fails scripts/numerator_fails.c
// Run: ./numerator_fails M NMAX   prints the primes n <= NMAX (n not dividing M, 3n >= M) with no solution.
// For numerator m and each prime n <= NMAX with n not dividing m: is m/n = 1/x+1/y+1/z solvable in positive integers?
// x ranges over n/m < x <= 3n/m; a/b = m/n - 1/x reduced; solvable iff b^2 has a divisor d with d = -b mod a.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned long long u64;
static int *spf; static u64 NMAX;
static u64 gcd64(u64 a,u64 b){while(b){u64 t=a%b;a=b;b=t;}return a;}
static int twoterm(u64 a, u64 x, u64 n, u64 g){
  // b = n*x/g, a>1 coprime to b. primes of b: those of x and n (n prime), minus g's.
  u64 ps[32]; int es[32]; int k=0; u64 t=x;
  while(t>1){ u64 p=spf[t]; int e=0; while(t%p==0){t/=p;e++;} ps[k]=p; es[k]=e; k++; }
  { int found=0; for(int i=0;i<k;i++) if(ps[i]==n){es[i]++;found=1;} if(!found){ps[k]=n;es[k]=1;k++;} }
  t=g; while(t>1){ u64 p=(t<=3*NMAX+1)?spf[t]:0; if(!p){ /* g | gcd(mx-n, nx): g's primes divide n*x */ for(int i=0;i<k;i++){ while(t%ps[i]==0 && es[i]>0){t/=ps[i];es[i]--;} } break;} int e=0; while(t%p==0){t/=p;e++;} for(int i=0;i<k;i++) if(ps[i]==p) es[i]-=e; }
  if(a==1) return 1;
  u64 bmod=1; for(int i=0;i<k;i++) for(int j=0;j<es[i];j++) bmod=(unsigned __int128)bmod*(ps[i]%a)%a;
  u64 target=(a-bmod)%a;
  // enumerate divisors of b^2 modulo a
  static u64 cur[1<<20]; u64 cnt=1; cur[0]=1%a;
  for(int i=0;i<k;i++){ if(es[i]<=0) continue; u64 base=cnt; u64 pw=1; 
    for(int j=1;j<=2*es[i];j++){ pw=(unsigned __int128)pw*(ps[i]%a)%a; 
      for(u64 q=0;q<base;q++){ u64 v=(unsigned __int128)cur[q]*pw%a; if(v==target) return 1; if(cnt<(1<<20)) cur[cnt++]=v; else return -1; } } }
  for(u64 q=0;q<1 && cnt==1;q++) if(cur[0]==target) return 1;
  return 0;
}
int main(int argc,char**argv){
  u64 m=strtoull(argv[1],0,10); NMAX=strtoull(argv[2],0,10); u64 S=3*NMAX+2;
  spf=calloc(S+1,sizeof(int)); for(u64 i=2;i<=S;i++) if(!spf[i]) for(u64 j=i;j<=S;j+=i) if(!spf[j]) spf[j]=i;
  u64 nf=0,last=0; 
  for(u64 n=3;n<=NMAX;n++){ if(spf[n]!=(int)n) continue; if(m%n==0) continue; if(3*n<m) continue;
    int ok=0;
    for(u64 x=n/m+1; x<=3*n/m && !ok; x++){ u64 a=m*x-n; if(a==0) continue; u64 b=n*x; u64 g=gcd64(a,b); int r=twoterm(a/g,x,n,g); if(r<0){fprintf(stderr,"overflow\n");return 1;} if(r) ok=1; }
    if(!ok){ nf++; last=n; printf("%llu ",n); fflush(stdout);} }
  printf("\n# m=%llu NMAX=%llu failures=%llu largest=%llu\n",m,NMAX,nf,last); return 0; }
