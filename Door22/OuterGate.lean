module

public import Cut22.Result
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {a b s t u v w T : Time} {i k n m N : ℕ} {x y z O : ℤ}
  {r : Rims j.s}
namespace Urgent
variable (q : e.Urgent i v a b)
include q
/-- The pen with one full wall on a range of sites next to our row. -/
def bankRange (f : funded j.s) (c : Bool) {lo hi : ℤ} {b' : Time} (low : e.y-21*(j.s.B:ℤ) ≤ lo)
    (high : hi ≤ e.y+((j.s.Q:ℤ)+21)*j.s.B) (small : hi ≤ lo+21*(j.s.B:ℤ)) (last : T ≤ v+60000000*j.s.high)
    (full : ∀ x ∈ Set.Ico lo hi, Gap15.near j.A x c ∉ Set.Ico lo hi → ∀ u ∈ Set.Icc (v+22*j.s.high) T,
      ¬hosted j.A O (Gap15.near j.A x c) u)
    (stuck : ∀ x ∈ Set.Ico lo hi, ∀ u, hosted j.A O x u → ¬endCell (!c) (atCell j.A ⟨x,u⟩).toHead)
    (bT : b' ≤ T) (wall : ∀ x ∈ Set.Ico lo hi, Gap15.near j.A x (!c) ∉ Set.Ico lo hi →
      ∀ u ∈ Set.Icc (v+22*j.s.high) b', hosted j.A O (Gap15.near j.A x (!c)) u →
      ¬Seventeen.durable (atCell j.A ⟨Gap15.near j.A x (!c),u⟩) 40000) :
    SidePen j.fields (Set.Ico lo hi) c O (v+20*j.s.high) (v+22*j.s.high) b' := by
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have area := near_area (by omega : 4000 ≤ j.s.Q) q.hit q.room
  have ready : 2*j.A.M.P.upper ≤ v+20*j.s.high :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 20) zero_le) le_add_self
  have up : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have wide (y : ℤ) (h : y ∈ Set.Icc (e.y-22*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+22)*j.s.B)) :
      y ∈ Set.Icc (e.y-40*j.M.B) (e.y+((j.s.Q:ℤ)+40)*j.M.B) := by
    change y ∈ Set.Icc (e.y-40*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+40)*j.s.B)
    rw [Set.mem_Icc,add_mul] at h ⊢
    omega
  have by₁ (y : ℤ) (h : y ∈ Set.Icc (e.y-21*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+21)*j.s.B)) (c : Bool) :
      Gap15.near j.A y c ∈ Set.Icc (e.y-22*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+22)*j.s.B) := by
    rw [Set.mem_Icc,add_mul] at h ⊢
    have step : Gap15.near j.A y c = if c then y+j.s.B else y-j.s.B := rfl
    rw [step]
    cases c <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  have mid (y : ℤ) (h : y ∈ Set.Icc (e.y-21*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+21)*j.s.B)) :
      y ∈ Set.Icc (e.y-22*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+22)*j.s.B) := by
    rw [Set.mem_Icc,add_mul] at h ⊢; omega
  have inI (y : ℤ) (h : y ∈ Set.Ico lo hi) : y ∈ Set.Icc (e.y-21*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+21)*j.s.B) :=
    ⟨low.trans h.1,h.2.le.trans high⟩
  have seen (y : ℤ) (h : y ∈ Set.Icc (e.y-22*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+22)*j.s.B)) (z : Time)
      (l : v+20*j.s.high < z+j.s.high) (r₀ : z ≤ T) :
      Fifteen.tested j.A ⟨y,z⟩ ∧ guard j.A.M j.A.h y z true :=
    area.testedAt ready (wide y h) l (r₀.trans last)
  have col (y : ℤ) (h : y ∈ Set.Icc (e.y-21*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+21)*j.s.B)) (b : Time) (bT : b ≤ T) :
      Locus.Column j.A y (v+20*j.s.high) b := by
    refine ⟨j.ground,rfl,rfl,rfl,?_,?_,?_⟩
    · rw [two_mul] at ready
      exact le_self_add.trans ready
    · exact fun u k _ => (seen y (mid y h) u (k.1.trans_le le_self_add) (k.2.trans bT))
    intro c u k z l r₀
    exact seen _ (by₁ y h c) z (k.1.trans_lt r₀) (l.trans (k.2.trans bT))
  have lag : 3*j.A.M.P.upper ≤ 46*j.A.M.P.upper := by gcongr; norm_num
  have hot : v+20*j.s.high+j.s.high < v+22*j.s.high := by
    rw [add_assoc,←add_one_mul]
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) up) _
  have reach : T ≤ v+20*j.s.high+Locus.reachSpan j.s := by
    refine last.trans (add_le_add le_self_add ?_)
    unfold Locus.reachSpan
    exact mul_le_mul_of_nonneg_right (by
      have s₀ : (6:Time) ≤ j.s.Q := by exact_mod_cast (show 6 ≤ j.s.Q by omega)
      exact le_trans (by norm_num : (60000000:Time) ≤ 10000000*6)
        (mul_le_mul_of_nonneg_left s₀ (by norm_num))) zero_le
  have big : 100000 ≤ j.s.Q := (show 100000 ≤ 100000000000 by decide).trans size
  have pen (b : Time) (bT : b ≤ T) (wall : ∀ x ∈ Set.Ico lo hi, Gap15.near j.A x (!c) ∉ Set.Ico lo hi →
      ∀ u ∈ Set.Icc (v+22*j.s.high) b, hosted j.A O (Gap15.near j.A x (!c)) u →
      ¬Seventeen.durable (atCell j.A ⟨Gap15.near j.A x (!c),u⟩) 40000) :
      SidePen j.fields (Set.Ico lo hi) c O (v+20*j.s.high) (v+22*j.s.high) b := by
    refine ⟨⟨⟨⟨j.ground,?_,fun y h z l r₀ => seen y (mid y (inI y h)) z (l.trans_lt (lt_add_of_pos_right _ up))
        (r₀.trans bT)⟩,fun y h => ⟨lag.trans le_add_self,?_⟩⟩,j.protocol f,actualStrict j,j.orders,rfl,
      (limits j.s).2.2.2.2,big⟩,hot,bT.trans reach,fun y h => col y (inI y h) b bT,?_,
      fun y h out u hu => full y h out u ⟨hu.1,hu.2.trans bT⟩,wall,stuck⟩
    · rintro y ⟨r₀,r₁⟩ z ⟨u₀,u₁⟩
      change |y-z| < 21*(j.s.B:ℤ)
      rw [abs_lt]
      omega
    · intro z touch w prev stop
      have after : v+20*j.s.high < w := lt_of_add_lt_add_right ((add_le_add_right lag _).trans_lt prev)
      refine seen z ?_ w (after.trans_le le_self_add) (stop.trans bT)
      rcases touch with rfl|⟨c,rfl⟩
      · exact mid _ (inI _ h)
      exact by₁ y (inI y h) c
    intro y h c z k
    exact area.viewAt ready (wide _ (by₁ y (inI y h) c)) ⟨k.1,k.2.trans (bT.trans last)⟩
  exact pen b' bT wall
end Urgent
set_option maxHeartbeats 1000000 in
/-- One protected pitch excludes every foreign column at distance strictly below B. -/
theorem Urgent.kept_bank (q : e.Urgent i v a b) (f : funded j.s)
    (cover : e.nearClear r) (last : T ≤ v+60000000*j.s.high)
    (seen : e.planted r a T) (side : flank (j:=j) r k)
    (date : t ∈ Set.Icc (v+22*j.s.high) T)
    (close : |x-Nineteen.place j.s e.y k| < (j.s.B:ℤ)) (diff : O ≠ e.y) : ¬hosted j.A O x t := by
  intro other
  have start : a ≤ t := le_self_add.trans
    (q.land.near.le.trans (q.land.drySide.le.trans (le_self_add.trans date.1)))
  have held := q.near_standing cover side ⟨start,date.2.trans (last.trans q.room.le)⟩
    (fun i g w d => seen i g w ⟨d.1,d.2.trans date.2⟩)
  have live : (j.A.F (j.A.h (Nineteen.place j.s e.y k) t)).kind.live := by
    rw [show (j.A.F _).kind = .member from held.live t ⟨start,le_rfl⟩];trivial
  have room := j.ground.regular.legal t _ _ (j.ground.letters _ live).1 (j.ground.letters _ other.1).1
  have reverse := j.ground.regular.legal t _ _ (j.ground.letters _ other.1).1 (j.ground.letters _ live).1
  dsimp only at room reverse
  change |x-Nineteen.place j.s e.y k| < (j.A.M.B:ℤ) at close
  rw [abs_lt] at close
  have eq : x = Nineteen.place j.s e.y k := by omega
  subst x
  have name := q.still_at f side.1 held
  apply diff
  rw [←other.2]
  change e.y+(k:ℤ)*j.s.B -
    ((j.markAt (Nineteen.place j.s e.y k) t).addr.val % (j.s.Q:ℤ))*j.s.B = e.y
  have := side.1
  rw [name,Int.emod_eq_of_lt (by omega) (by omega),add_sub_cancel_right]

set_option maxHeartbeats 1600000 in
/-- The outer end can lie in the range. In that case use that end itself as
 the full wall. No interior connectedness assumption is needed. -/
theorem Urgent.banked (q : e.Urgent i v a b) (f : funded j.s) (c : Bool) {lo hi : ℤ}
    (low : e.y-21*(j.s.B:ℤ) ≤ lo) (high : hi ≤ e.y+((j.s.Q:ℤ)+21)*j.s.B)
    (small : hi ≤ lo+21*(j.s.B:ℤ)) (last : T ≤ v+60000000*j.s.high)
    (full : ∀ x ∈ Set.Ico lo hi, Gap15.near j.A x c ∉ Set.Ico lo hi → ∀ u ∈ Set.Icc (v+22*j.s.high) T,
      ¬hosted j.A O (Gap15.near j.A x c) u)
    (wall : ∀ x ∈ Set.Ico lo hi, Gap15.near j.A x (!c) ∉ Set.Ico lo hi →
      ∀ u ∈ Set.Icc (v+22*j.s.high) T, hosted j.A O (Gap15.near j.A x (!c)) u →
      ¬Seventeen.durable (atCell j.A ⟨Gap15.near j.A x (!c),u⟩) 40000)
    (pt : x ∈ Set.Ico lo hi) (day : t ∈ Set.Icc (v+22*j.s.high+6596*j.s.high) T)
    (who : hosted j.A O x t) (mem : member j.A x t) : False := by
  by_cases stuck : ∀ z ∈ Set.Ico lo hi, ∀ u, hosted j.A O z u → ¬endCell (!c) (atCell j.A ⟨z,u⟩).toHead
  · exact (q.bankRange f c low high small last full stuck le_rfl wall).cleared
      (actualPurge j) pt day.1 day.2 who (.inl mem)
  push Not at stuck
  obtain ⟨z,loc,u,h,snap⟩ := stuck
  have zz : z-index (atCell j.A ⟨z,u⟩).toHead*j.s.B = O := h.2
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have size := q.core.size
  have deep : 100*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have lt : (0:ℤ) < j.s.Q := by omega
  rw [Set.mem_Ico] at loc
  have reverse : ∀ y ∈ Set.Ico lo hi, Gap15.near j.A y (!c) ∉ Set.Ico lo hi →
      ∀ w ∈ Set.Icc (v+22*j.s.high) T, ¬hosted j.A O (Gap15.near j.A y (!c)) w := by
    intro y inside off w _ found
    have step : Gap15.near j.A y (!c) = if c then y-j.s.B else y+j.s.B := by cases c <;> rfl
    generalize Gap15.near j.A y (!c) = Y at *
    rw [Set.mem_Ico] at inside off
    cases c
    · have ep : index (atCell j.A ⟨z,u⟩).toHead = (j.s.Q:ℤ)-1 := snap
      have top := hosted_top found
      rw [ep,sub_mul,one_mul] at zz
      rw [sub_mul,one_mul] at top
      simp only [Bool.false_eq_true,ite_false] at step
      omega
    have ep : index (atCell j.A ⟨z,u⟩).toHead = 0 := snap
    have addr : Y-index (atCell j.A ⟨Y,w⟩).toHead*j.s.B = O := found.2
    have : 0 ≤ index (atCell j.A ⟨Y,w⟩).toHead := Int.emod_nonneg _ lt.ne'
    have := mul_nonneg this pos.le
    rw [ep,zero_mul] at zz
    simp only [ite_true] at step
    omega
  have other : ∀ y ∈ Set.Ico lo hi, ∀ w, hosted j.A O y w → ¬endCell (!(!c)) (atCell j.A ⟨y,w⟩).toHead := by
    intro y inside w found stop
    have addr : y-index (atCell j.A ⟨y,w⟩).toHead*j.s.B = O := found.2
    rw [Set.mem_Ico] at inside
    cases c
    · have ep : index (atCell j.A ⟨z,u⟩).toHead = (j.s.Q:ℤ)-1 := snap
      have fin : index (atCell j.A ⟨y,w⟩).toHead = 0 := stop
      rw [ep,sub_mul,one_mul] at zz
      rw [fin,zero_mul] at addr
      omega
    have ep : index (atCell j.A ⟨z,u⟩).toHead = 0 := snap
    have fin : index (atCell j.A ⟨y,w⟩).toHead = (j.s.Q:ℤ)-1 := stop
    rw [ep,zero_mul] at zz
    rw [fin,sub_mul,one_mul] at addr
    omega
  have pen := q.bankRange f (!c) low high small last reverse other le_rfl (by
    rw [Bool.not_not]
    exact fun y l o w d occ => (full y l o w d occ).elim)
  exact pen.cleared (actualPurge j) pt day.1 day.2 who (.inl mem)

/-- Only exterior points beyond a 21-pitch clearance band.
No assumptions on the damaged portion itself. -/
def OuterGate (e : j.RecoveryWindow) (r : Rims j.s) (v T : Time) : Prop :=
  ∀ O : ℤ, ∀ z ∈ Set.Icc (e.y-22*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+21)*j.s.B),
    ((O < e.y ∧ e.y < O+(j.s.Q:ℤ)*j.s.B ∧ r.L ≤ 2 ∧
       ¬e.LeeLeft r O ∧ ¬e.ClearLeft O ∧ ¬e.FlankLeft r O ∧ ¬e.SlimLeft r O ∧
       z ≤ e.y+((r.R:ℤ)-22)*j.s.B) ∨
     (e.y < O ∧ O < e.y+(j.s.Q:ℤ)*j.s.B ∧ j.s.Q ≤ r.R+2 ∧
       ¬e.LeeRight r O ∧ ¬e.ClearRight O ∧ ¬e.FlankRight r O ∧ ¬e.SlimRight r O ∧
       e.y+((r.L:ℤ)+21)*j.s.B ≤ z)) →
      ∀ t ∈ Set.Icc (v+22*j.s.high) T, hosted j.A O z t →
        ¬Seventeen.durable (atCell j.A ⟨z,t⟩) 40000

set_option maxHeartbeats 4000000 in
theorem Urgent.pulse_of_gate (q : e.Urgent i v a b) (f : funded j.s)
    (short : r.length ≤ 21) (cover : e.nearClear r)
    (first : v+22*j.s.high+6596*j.s.high ≤ s) (last : T ≤ v+60000000*j.s.high)
    (seen : e.planted r a T) (gate : e.OuterGate r v T) : e.EndPulse r s T := by
  intro t date n l h x near mem
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have size := q.core.size
  have ends := r.inside
  unfold Rims.length at short
  have day : t ∈ Set.Icc (v+22*j.s.high+6596*j.s.high) T := ⟨first.trans date.1,date.2⟩
  have warm : v+22*j.s.high ≤ t := le_self_add.trans day.1
  have own : belonging j.A (Fifteen.baseAt j.A ⟨x,t⟩) x t := ⟨rfl,mem⟩
  change |x-(e.y+(n:ℤ)*j.s.B)| ≤ _ at near
  rw [abs_le] at near
  have low : (r.L:ℤ)*j.s.B ≤ (n:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have high : ((n:ℤ)+1)*j.s.B ≤ (r.R:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have deep : 100*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have zeroL : 0 ≤ (r.L:ℤ)*j.s.B := by positivity
  have oneR : 1*(j.s.B:ℤ) ≤ (r.R:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have top : (r.R:ℤ)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have topL : ((r.L:ℤ)+1)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [add_mul,one_mul] at high topL
  have host := (q.near_named (x:=x) (t:=t) f warm (date.2.trans last)
    ⟨by omega,by rw [add_mul]; omega⟩ mem).2 own
  refine ⟨fun lt over edge lee clear fl sl _ => ?_,fun lt over edge lee clear fl sl _ => ?_⟩
  · have wide : (r.R:ℤ)*j.s.B ≤ 23*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
    have stop (z : ℤ) (first' : e.y+(r.R:ℤ)*j.s.B-(j.s.B:ℤ) < z)
        (last' : z < e.y+(j.s.Q:ℤ)*j.s.B) (u : Time) (hu : u ∈ Set.Icc (v+22*j.s.high) T) :
        ¬hosted j.A (Fifteen.baseAt j.A ⟨x,t⟩) z u := by
      by_cases mid : z ≤ e.y+(r.R:ℤ)*j.s.B
      · apply q.kept_bank (k:=r.R) f cover last seen ⟨by omega,.inr le_rfl⟩ hu _ lt.ne
        unfold Nineteen.place
        rw [abs_lt]
        omega
      intro bad
      exact q.near_none f cover last seen ⟨by omega,last'⟩ (fun loc => mid loc.2.le)
        u hu ⟨bad.1,fun eq => lt.ne (bad.2.symm.trans eq)⟩
    have far (z : ℤ) (hz : z ≤ e.y+(r.R:ℤ)*j.s.B-22*j.s.B) (valid : e.y-22*(j.s.B:ℤ) ≤ z) :=
      gate (Fifteen.baseAt j.A ⟨x,t⟩) z ⟨valid,by rw [add_mul]; omega⟩
        (.inl ⟨lt,over,edge,lee,clear,fl,sl,by rw [sub_mul]; omega⟩)
    rcases lt_or_ge (e.y+(r.R:ℤ)*j.s.B-(j.s.B:ℤ)) x with outside|inside
    · exact stop x outside (by omega) t ⟨warm,day.2⟩ host
    rcases le_or_gt x (e.y+(r.R:ℤ)*j.s.B-22*j.s.B) with before|here
    · exact far x before (by omega) t ⟨warm,day.2⟩ host (.inl mem)
    apply q.banked f true (lo:=e.y+(r.R:ℤ)*j.s.B-22*j.s.B+1)
      (hi:=e.y+(r.R:ℤ)*j.s.B-j.s.B+1) (by omega)
      (by rw [add_mul]; omega) (by omega) last _ _ ⟨by omega,by omega⟩ day host mem
    · intro y loc off
      change y+(j.s.B:ℤ) ∉ _ at off
      rw [Set.mem_Ico] at loc off
      exact stop (y+(j.s.B:ℤ)) (by omega) (by omega)
    intro y loc off
    change y-(j.s.B:ℤ) ∉ _ at off
    rw [Set.mem_Ico] at loc off
    exact far (y-(j.s.B:ℤ)) (by omega) (by omega)
  have wide : (j.s.Q:ℤ)*j.s.B ≤ ((r.L:ℤ)+23)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [add_mul] at wide
  have stop (z : ℤ) (first' : e.y ≤ z)
      (last' : z < e.y+(r.L:ℤ)*j.s.B) (u : Time) (hu : u ∈ Set.Icc (v+22*j.s.high) T) :
      ¬hosted j.A (Fifteen.baseAt j.A ⟨x,t⟩) z u := by
    intro bad
    exact q.near_none f cover last seen ⟨first',by change z < e.y+(j.s.Q:ℤ)*j.s.B; omega⟩
      (fun loc => last'.not_ge loc.1) u hu ⟨bad.1,fun eq => lt.ne' (bad.2.symm.trans eq)⟩
  have far (z : ℤ) (hz : e.y+(r.L:ℤ)*j.s.B+21*j.s.B ≤ z) (valid : z ≤ e.y+((j.s.Q:ℤ)+21)*j.s.B) :=
    gate (Fifteen.baseAt j.A ⟨x,t⟩) z ⟨by omega,valid⟩
      (.inr ⟨lt,over,edge,lee,clear,fl,sl,by rw [add_mul]; omega⟩)
  rcases lt_or_ge x (e.y+(r.L:ℤ)*j.s.B) with outside|inside
  · exact stop x (by omega) outside t ⟨warm,day.2⟩ host
  rcases le_or_gt (e.y+(r.L:ℤ)*j.s.B+21*j.s.B) x with before|here
  · exact far x before (by rw [add_mul]; omega) t ⟨warm,day.2⟩ host (.inl mem)
  apply q.banked f false (lo:=e.y+(r.L:ℤ)*j.s.B) (hi:=e.y+(r.L:ℤ)*j.s.B+21*j.s.B)
    (by omega) (by rw [add_mul]; omega) (by omega) last _ _ ⟨inside,here⟩ day host mem
  · intro y loc off
    change y-(j.s.B:ℤ) ∉ _ at off
    rw [Set.mem_Ico] at loc off
    exact stop (y-(j.s.B:ℤ)) (by omega) (by omega)
  intro y loc off
  change y+(j.s.B:ℤ) ∉ _ at off
  rw [Set.mem_Ico] at loc off
  exact far (y+(j.s.B:ℤ)) (by omega) (by rw [add_mul]; omega)

end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
