module

public import Shoal23.Fence23

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Shoal
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Fence Gap15 Seventeen.Locus
open scoped Classical ENNReal Control
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New} {x y : ℤ}
local notation "H" => j.M.P.upper
local notation "B₀" => (j.M.B:ℤ)
variable {a t b u v w : Time}
variable {l k n : ℕ}
variable {r : Soundings.Row j e}
open Seventeen in
theorem laggedSplit {s : Level} {S D : Type} {A : Scene s S D} (q : Ground A) (c : viewed A x t)
    (m : (atCell A ⟨x,t⟩).kind.live) (e : A.M.P.upper ≤ t) :
    ∃ u, u+A.M.P.lower/4 ≤ t ∧ t < u+2*A.M.P.upper ∧ producedAt A x u t ∧
      ∀ v, u ≤ v → v ≤ t → A.h x v = A.h x u ∨ A.h x v = A.h x t := by
  obtain ⟨f,l,f₀,z⟩ := Gap15.recent_live q c m e
  obtain ⟨b,k,sw,eq,last₀⟩ := latest q.regular.right q.regular.finite x t
  have recent := f₀.trans_le (add_le_add_left (last₀ f l z) _)
  have pos : 0 < b := by
    by_contra! y
    exact recent.not_ge ((add_le_add_left y _).trans (by simpa))
  obtain ⟨w,b₀,wb,_⟩ := prior q.regular.finite pos sw
  obtain ⟨test,act⟩ := c b k recent
  have live : (atCell A ⟨x,b⟩).kind.live := by
    change (A.F (A.h x t)).kind.live at m
    rw [eq] at m
    exact m
  have old : A.M.L.present (A.h x w) := by
    rcases Fifteen.prior_live A q test live with ⟨d,_⟩|⟨y,j,yp⟩
    · exact (pos.ne' d).elim
    have pre : leftValue A.h x b (A.h x w) :=
      ⟨w,wb.1,fun _ i d => throughout q.regular.right wb i.le d⟩
    rwa [left_unique pre j]
  obtain ⟨u,wu,lag,age,same,r⟩ := observation q.tests q.regular.right q.regular.finite b₀ wb old act
  have short : t < u+2*A.M.P.upper := by
    rw [two_mul,←add_assoc]; exact recent.trans (add_lt_add_left age _)
  refine ⟨u,lag.trans k,short,by unfold producedAt; rwa [eq],?_⟩
  intro v up vt
  rcases lt_or_ge v b with lo|hi
  · left; rw [same]
    exact throughout q.regular.right wb (wu.le.trans up) lo
  right; symm
  by_contra miss
  obtain ⟨i,vi,it,si⟩ := change_between q.regular.right vt miss
  exact vi.not_ge ((last₀ i it si).trans hi)
theorem backSplit (here : belonging j.A r.o x t) (stop : t ≤ r.T)
    (date : a+20*H=r.z) (after : a < t) (off : ¬scar r x ∨ r.z+20*H ≤ t) :
    ∃ u, u+j.M.P.lower/4 ≤ t ∧ t < u+2*H ∧ Control.Follows (j.inputAt x u) (j.data x t) ∧
      ∀ v, u ≤ v → v ≤ t → j.h x v = j.h x u ∨ j.h x v = j.h x t := by
  have warm := warmUp r
  have pos : 0 < H := Damage.positive j.s
  have high : H ≤ t := by rify at warm date after pos ⊢;linarith only [warm,date,after,pos,NNReal.coe_nonneg e.a]
  have seen : viewed j.A x t := by
    intro v vt near
    change t < v+H at near
    have low : e.a+10*H < v := by
      rify at warm date after near pos ⊢;linarith only [warm,date,after,near,pos]
    have fine : guard j.M j.h x v true := by
      apply checked here low (vt.trans stop)
      rcases off with q|q
      · exact .inl q
      right; rify at q near ⊢;linarith only [q,near]
    have warmV : H < v := by rify at low pos ⊢;linarith only [low,pos,NNReal.coe_nonneg e.a]
    exact ⟨⟨fun _ f => (warmV.not_ge f).elim,fun _ => fine⟩,fine⟩
  obtain ⟨u,early,near,hit,splitAtRead⟩ := laggedSplit j.ground seen (by rw [here.2];trivial) high
  exact ⟨u,early,near,j.physical _ _ _ hit,splitAtRead⟩


def Bounded (r : Soundings.Row j e) (l k : ℕ) :=
  ∀ x t (n : ℕ), r.z+68*H ≤ t → t ≤ r.z+10000*H → t ≤ r.T →
    100000 ≤ n → hot r l k n x t → Held r x t

theorem bounded (date : a+20*H=r.z) (thin : Thin r) (km : 3 ≤ k)
    (seed : ∀ t x, a ≤ t+2*H → t ≤ a → ¬hot r l k 0 x t) :
    Bounded r l k := by
  intro x t n left right finish cap mem
  have pos : 0 < H := Damage.positive j.s
  have early : a ≤ t := by rify at pos date left ⊢;linarith only [pos,date,left]
  refine escape r l k a thin date km seed n t x finish (early.trans le_self_add) ?_ mem
  have bound := (limits j.s).2.2.2.2
  change 2*H ≤ 3*j.M.P.lower at bound
  apply lt_of_lt_of_le (b:=a+100000*(j.M.P.lower/4))
  · rify at bound date right pos ⊢; linarith only [bound,date,right,pos]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast cap) zero_le) _

theorem carry {q : ℕ} (mem : hot r l k n x t) (lim : q ≤ n) (eq : j.h x v = j.h x t) :
    hot r l k q x v ∧ (j.data x v).core.val.addr = (j.data x t).core.val.addr := by
  have same : j.data x v = j.data x t := congrArg (fun h => (j.cell h).2) eq
  obtain ⟨here,age⟩ := mem
  have home : x-(j.data x t).core.val.addr.val*j.s.B = r.o := here.1
  have ok : (j.data x t).kind = .member := here.2
  rw [←same] at home ok age
  exact ⟨⟨⟨home,ok⟩,by unfold mid at age ⊢;omega⟩,congrArg (fun d => d.core.val.addr) same⟩


theorem rollback (date : a+20*H=r.z) (wall : Bounded r l k) (deep : 100000 ≤ n)
    (t₀ : r.z+70*H ≤ v) (t₁ : t ≤ r.z+10000*H) (vt : v ≤ t) (stop : t ≤ r.T)
    (d : ℕ) (budget : t ≤ v+(d:Time)*(j.M.P.lower/4)) (age : hot r l k (n+d) x t) :
    hot r l k n x v ∧ (j.data x v).core.val.addr = (j.data x t).core.val.addr := by
  induction d generalizing t with
  | zero =>
    have eq := vt.antisymm (by simpa using budget)
    subst t; exact ⟨age,rfl⟩
  | succ d ih =>
    have pos : 0 < H := Damage.positive j.s
    have late := t₀.trans vt
    obtain ⟨u,lag,near,f,col⟩ := backSplit age.1 stop date
      (by rify at date pos late ⊢;linarith only [date,pos,late])
      (.inr (by rify at pos late ⊢;linarith only [pos,late]))
    have ut : u ≤ t := le_self_add.trans lag
    have member : (j.data x t).kind = .member := age.1.2
    rw [← Nat.add_assoc] at age
    rcases oldOrGrant (s:=j.s) f member age.2 with ⟨was,same,lo,hi⟩|⟨_,_,side,adj,mem,addr,h,wish⟩
    · have prev : hot r l k (n+d) x u := by
        refine ⟨⟨?_,was⟩,?_⟩
        · change x-(j.inputAt x u).center.2.core.val.addr.val*j.s.B = r.o
          rw [same]; exact age.1.1
        change mid j.s l k (n+d) (j.inputAt x u).center.2.core.val.age.val
        unfold mid;omega
      have link : (j.data x u).core.val.addr = (j.data x t).core.val.addr := same
      rcases le_or_gt v u with prior|later
      · rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at budget
        obtain ⟨point,eq⟩ := ih (ut.trans t₁) prior (ut.trans stop)
          (le_of_add_le_add_right (lag.trans budget)) prev
        exact ⟨point,eq.trans link⟩
      rcases col v later.le vt with old|new
      · obtain ⟨point,eq⟩ := carry prev (Nat.le_add_right n d) old
        exact ⟨point,eq.trans link⟩
      exact carry age (by omega) new
    have prior : mid j.s l k (n+d) ((j.inputAt x u).side side).2.core.val.age.val := by
      rw [h]; have hot₀ := age.2
      unfold mid at hot₀ ⊢;omega
    have long : r.z+68*H ≤ u := by rify at late near ⊢;linarith only [late,near]
    have now := sideAt adj mem addr prior age.1
    rw [(j.nearby adj).2] at wish
    exact ((wall _ u _ long (ut.trans t₁) (ut.trans stop) (by omega) now).closed
      long _ wish).elim


theorem suffix (date : a+20*H=r.z) (wall : Bounded r l k) (deep : 100000+1900 ≤ n)
    (t₀ : r.z+70*H ≤ v) (t₁ : t ≤ r.z+10000*H) (vt : v ≤ t) (stop : t ≤ r.T)
    (budget : t ≤ v+266*H) (age : hot r l k n x t) :
    hot r l k (n-1900) x v ∧ (j.data x v).core.val.addr = (j.data x t).core.val.addr := by
  refine rollback date wall (by omega) t₀ t₁ vt stop 1900 ?_ (by rwa [Nat.sub_add_cancel (by omega)])
  apply budget.trans
  apply add_le_add_right
  have cost := (limits j.s).2.2.2.2
  change 2*H ≤ 3*j.M.P.lower at cost
  have pos : 0 < H := Damage.positive j.s
  norm_num
  rify at cost pos ⊢;linarith only [cost,pos]

end
end Gacs.Paper.Frontier.Cradle.Glass.Shoal
