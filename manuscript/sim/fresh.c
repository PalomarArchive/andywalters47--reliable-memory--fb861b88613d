// Growth of germs from a fresh start under the comparison printed on p.137 of math/0003117v2, or by the number of digits of the size in base 4 and then by the bit.
// One growth period, no noise, a ring of N cells, all germs of one cell at time 0. Homes have their own stages (length R*size).
// usage: fresh Q N stages rule tie runs seed drift ; rule 0 printed, 1 ordered (digits of size, then bit) ; tie 0 literal, 1 "choose an incomplete side"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64; static u64 s0;
static u64 rnd(void){u64 z=(s0+=0x9e3779b97f4a7c15ULL);z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;z=(z^(z>>27))*0x94d049bb133111ebULL;return z^(z>>31);}
typedef struct{int l,r;      // arms: cells to the left and right of the centre
 double st,len;int L,R,sz,dom,dir;int comp;int wl,wr;int p,n;int c;double rate,age;}H;
enum{RR=40,DD=2,MM=4};
static int LL,AA,rule,tie,keep; static H*h;static int*fr,nf,*sp;
static int dig(int x){int k=0;while(x>0){x>>=2;k++;}return k;}
static int full(H*a){return a->l==LL&&a->r==AA;}
static void record(H*a){a->L=a->l;a->R=a->r;a->sz=a->l+a->r+1;a->dom=rnd()>>63;
 a->dir=a->L<a->R?-1:1; if(tie){if(a->R==AA&&a->L<LL)a->dir=-1;else if(a->L==LL&&a->R<AA)a->dir=1;}
 a->len=(double)RR*a->sz;}
static int growing(H*a){double x=a->age-a->st;return x>=0.1*a->len&&x<a->len;}
// b attacks a; j=+1 when b stands to the right of a
static int less(int j,H*a,H*b){ if(!growing(b)||!growing(a))return 0;
 if(rule){int A=full(a)?99:dig(a->sz),B=full(b)?99:dig(b->sz);return A<B||(A==B&&A<99&&!a->dom&&b->dom);}
 int ar=j>0?a->L==LL:a->R==AA, br=j>0?b->R==AA:b->L==LL;
 if(!ar&&(br||5*a->sz<4*b->sz))return 1;
 return !a->dom&&b->dom&&((ar&&br)||(!ar&&4*a->sz<=5*b->sz));}
static int active(H*a,int j){int d=j>0?a->r:a->l;double x=a->age-a->st;
 return a->dir==j&&d<a->sz&&d<(j>0?AA:LL)&&x>=0.1*a->len&&x<0.9*a->len+MM*d;}
static int passive(H*a,int d){double x=a->age-a->st;return x>=0.1*a->len&&x<a->len-MM*d;}
int main(int c,char**v){int Q=atoi(v[1]),N=atoi(v[2]);double M=atof(v[3]);rule=atoi(v[4]);tie=atoi(v[5]);int runs=atoi(v[6]);s0=atoll(v[7]);double drift=c>8?atof(v[8]):0;
 keep=c>9;LL=5*Q/2;AA=LL-1;double E=M*RR*5*Q;h=malloc(sizeof(H)*N);fr=malloc(4*N+4);sp=malloc(8*N+8);
 int never=0,nf0=0,none=0,frozen=0;long hist[12]={0},cnt=0;double firstsum=0;int firsts=0;
 for(int q=0;q<runs;q++){
  for(int i=0;i<N;i++){H*a=h+i;memset(a,0,sizeof*a);a->p=(i+N-1)%N;a->n=(i+1)%N;a->rate=1+drift*(rnd()%1000)/1000.;record(a);}
  int head=0,alive=N;nf=0;double first=-1;long last=0;
  for(long t=0;t<E;t++){
   int k=head,z=0,m=alive;
   do{if(alive<2)break;z++;H*a=h+k;int nx=a->n;
    a->age+=a->rate;if(a->age>=a->st+a->len){a->st+=a->len;record(a);if(drift>0)a->rate=1+drift*(rnd()%1000)/1000.;}
    for(int j=-1;j<=1;j+=2){int*w=j>0?&a->wr:&a->wl;int vi=j>0?a->n:a->p;H*b=h+vi;if(b==a){*w=0;continue;}
     int d=j>0?b->l:b->r; int ok=active(a,j)&&passive(b,d)&&less(-j>0?1:-1,b,a);
     // j=+1: a stands to the left of its victim b, so a is in direction -1 from b
     if(ok&&b->l+b->r==0){H*e=h+(j>0?b->n:b->p);if(e!=a&&!less(-j>0?1:-1,e,a))ok=0;}
     if(!ok){*w=0;continue;}
     if(++*w<DD)continue;*w=0;last=t;sp[vi*2]=b->p;sp[vi*2+1]=b->n;
     if(j>0)a->r++;else a->l++;
     if(d==0){ // the centre is taken: the other cells of the home dissolve and start again as germs of one cell
      int rest=j>0?b->r:b->l,c=vi;
      if(!rest){h[b->p].n=b->n;h[b->n].p=b->p;if(head==vi)head=k;if(nx==vi)nx=b->n;alive--;fr[nf++]=vi;}
      else{memset(b,0,sizeof(H)-0);b->p=0;b->n=0;
       int P,Nn;P=sp[vi*2];Nn=sp[vi*2+1];int prev=j>0?k:P,last_=j>0?Nn:k;
       if(j<0)prev=P;
       int cur=vi;
       for(int y=0;y<rest;y++){if(y){cur=fr[--nf];memset(h+cur,0,sizeof(H));alive++;}
        H*o=h+cur;o->rate=1;record(o);o->p=prev;h[prev].n=cur;prev=cur;}
       h[prev].n=last_;h[last_].p=prev; if(j>0)nx=a->n; }
     }else{if(j>0)b->l--;else b->r--;}
     if(first<0&&full(a))first=t/(RR*5.*Q);
    }
    k=nx;}while(k!=head&&z<2*N);
   if(first>=0&&!keep)break;
   if(!(t&4095)){int tot=0,q2=head;for(int y=0;y<alive;y++){tot+=h[q2].l+h[q2].r+1;q2=h[q2].n;}if(tot!=N||q2!=head){printf("BAD %d %d\n",tot,N);exit(1);}}
  }
  if(first<0){never++;if(E-last>3*RR*5*Q)nf0++;}
  int f=0,k=head;for(int z=0;z<alive;z++){f+=full(h+k);k=h[k].n;}
  if(alive==1&&h[head].l+h[head].r+1<N&&!full(h+head)){}
  if(!f){none++;if(E-last>3*RR*5*Q)frozen++;}
  if(first>=0){firstsum+=first;firsts++;}
  cnt+=alive;}
 printf("Q=%d homes=%.2f stages=%.0f %s tie=%d drift=%.2f runs=%d never_count=%d  never full: %.4f (of these static: %.4f)  mean time to full: %.1f stages\n",Q,N/(5.*Q),M,rule?"ordered":"printed",tie,drift,runs,never,never/(double)runs,nf0/(double)runs,firsts?firstsum/firsts:-1);
}
