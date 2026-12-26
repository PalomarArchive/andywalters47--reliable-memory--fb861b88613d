module

public import Mine.ShoreRim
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

/-! `EndOver` for colonies with their centre 200 or more pitches inside our row. What is left of `EndOver` are the
colonies with their centre close to the reached end, and strikes less than five pitches from that end. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {a b s t u v w T : Time} {i k n m : ℕ} {x O : ℤ}
  {r : Rims j.s}

/-- The centre of O is 200 or more pitches to the right of our left end, and the strike keeps six pitches from that end. -/
def DeepLeft (e : j.RecoveryWindow) (O : ℤ) : Prop :=
  e.y ≤ O+(center j.s-200)*j.s.B ∧ ∀ z w, hitAt j.s j.L j.h e.y e.a false z w → e.y+6*(j.s.B:ℤ) ≤ z

/-- The mirror statement for the right end. -/
def DeepRight (e : j.RecoveryWindow) (O : ℤ) : Prop :=
  O+(center j.s+200)*j.s.B ≤ e.y+((j.s.Q:ℤ)-1)*j.s.B ∧
    ∀ z w, hitAt j.s j.L j.h e.y e.a false z w → z < e.y+((j.s.Q:ℤ)-6)*j.s.B

/-- `EndOver` asked only of colonies whose centre is close to the reached end, or of any when the strike comes within six
pitches of that end. -/
def EndMid (e : j.RecoveryWindow) (r : Rims j.s) (a b : Time) : Prop :=
  ∀ t ∈ Set.Icc a b, ∀ x, member j.A x t →
    (r.L = 0 → Fifteen.baseAt j.A ⟨x,t⟩ < e.y → e.y < Fifteen.baseAt j.A ⟨x,t⟩+(j.s.Q:ℤ)*j.s.B →
      ¬e.FarLeft (Fifteen.baseAt j.A ⟨x,t⟩) → ¬e.DeepLeft (Fifteen.baseAt j.A ⟨x,t⟩) →
      ¬(e.y-3*(j.s.B:ℤ) ≤ x ∧ x < e.y+(r.R:ℤ)*j.s.B)) ∧
    (r.R = j.s.Q → e.y < Fifteen.baseAt j.A ⟨x,t⟩ → Fifteen.baseAt j.A ⟨x,t⟩ < e.y+(j.s.Q:ℤ)*j.s.B →
      ¬e.FarRight (Fifteen.baseAt j.A ⟨x,t⟩) → ¬e.DeepRight (Fifteen.baseAt j.A ⟨x,t⟩) →
      ¬(e.y+(r.L:ℤ)*j.s.B ≤ x ∧ x < e.y+((j.s.Q:ℤ)+3)*j.s.B))

theorem on_lattice (mem : belonging j.A O x t) : ∃ g : ℤ, x = O+g*j.s.B :=
  ⟨addrAt j.A ⟨x,t⟩,sub_eq_iff_eq_add.mp mem.1⟩

namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- Left end: such a colony has no member in the opening or within three pitches beyond our end. -/
theorem deep_left_none (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) (cover : e.nearClear r)
    (tip : r.L = 0) (wide : 22 ≤ r.R) (tight : ∀ k < j.s.Q, e.scar k → r.R ≤ k+21) (low : O < e.y)
    (deep : e.DeepLeft O) (last : T ≤ v+60000000*j.s.high) (seen : e.planted r a T) (lo : e.y-3*(j.s.B:ℤ) ≤ x)
    (hi : x < e.y+(r.R:ℤ)*j.s.B) (ht : t ∈ Set.Icc (v+22*j.s.high+6596*j.s.high) T) : ¬belonging j.A O x t := by
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have center₀ : center j.s = (j.s.Q:ℤ)/2 := rfl
  have room : 22*(j.s.B:ℤ) ≤ (r.R:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  obtain ⟨n,n₀,n₁⟩ : ∃ n : ℕ, e.y ≤ O+(n:ℤ)*j.s.B ∧ O+(n:ℤ)*j.s.B < e.y+j.s.B := by
    have rem₀ := Int.emod_nonneg (O-e.y) pos.ne'
    have rem₁ := Int.emod_lt_of_pos (O-e.y) pos
    have split₀ := Int.mul_ediv_add_emod (O-e.y) j.s.B
    have neg : (O-e.y)/j.s.B < 0 := Int.ediv_neg_of_neg_of_pos (by omega) pos
    refine ⟨(-((O-e.y)/j.s.B)).toNat,?_⟩
    rw [Int.toNat_of_nonneg (by omega),neg_mul,mul_comm]
    omega
  have edge : (n:ℤ)+200 ≤ center j.s := by
    have : (n:ℤ)*j.s.B < (center j.s-200+1)*j.s.B := by rw [add_mul]; have := deep.1; omega
    have := lt_of_mul_lt_mul_right this pos.le
    omega
  have near : |Nineteen.place j.s e.y (if true then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ) := by
    simp only [ite_true,Nineteen.place,Nat.cast_zero,zero_mul,add_zero]
    rw [abs_lt]; omega
  have line (m : ℕ) : O+((n:ℤ)-(m:ℤ)*sign true)*(j.s.B:ℤ) = O+(n:ℤ)*j.s.B-(m:ℤ)*j.s.B := by
    simp only [sign,ite_true]; ring
  have spot {y : ℤ} {w : Time} (y₀ : e.y-3*(j.s.B:ℤ) ≤ y) (y₁ : y < e.y) (own : belonging j.A O y w) :
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ 3 ∧ (e.y-j.s.B ≤ y → m = 1) ∧ y = O+((n:ℤ)-(m:ℤ)*sign true)*j.s.B := by
    obtain ⟨g,eq⟩ := on_lattice own
    have a₀ : 0 < (n:ℤ)-g := pos_of_mul_pos_left (b:=(j.s.B:ℤ)) (by rw [sub_mul]; omega) pos.le
    have a₁ : (n:ℤ)-g < 4 := lt_of_mul_lt_mul_right (a:=(j.s.B:ℤ)) (by rw [sub_mul]; omega) pos.le
    refine ⟨((n:ℤ)-g).toNat,by omega,by omega,fun h => ?_,?_⟩
    · have : (n:ℤ)-g < 2 := lt_of_mul_lt_mul_right (a:=(j.s.B:ℤ)) (by rw [sub_mul]; omega) pos.le
      omega
    rw [line,Int.toNat_of_nonneg a₀.le,sub_mul]
    omega
  have none' (u : Time) (l : b ≤ u) (uT : u ≤ T) (m : ℕ) (one : 1 ≤ m) (three : m ≤ 3) :
      ¬belonging j.A O (O+((n:ℤ)-(m:ℤ)*sign true)*j.s.B) u := by
    refine q.rim_none f init big (c:=true) low.ne' (by omega) near (by simpa using edge)
      (fun h => by have := tight 0 (by omega) (by simpa using h); omega) ?_ last ?_ (l.trans le_self_add) uT one (by omega)
    · intro z s h
      have := deep.2 z s h
      rw [line]
      simp only [sign,ite_true]
      push_cast
      omega
    intro u hu calm
    refine (q.stub_left_all f cover tip wide tight low.ne (hu.2.trans last)
      (fun k o z y => seen k o z ⟨y.1,y.2.trans hu.2⟩) ?_).1 _ n₀ (by omega) u
      ⟨(add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans hu.1,le_rfl⟩
    intro y y₀ y₁ w hw own
    obtain ⟨m,_,_,is,eq⟩ := spot (by omega) y₁ own
    rw [eq,is y₀] at own
    exact calm w hw own
  have early (u : Time) (h : v+22*j.s.high ≤ u) : b ≤ u := (q.land.drySide.le.trans le_self_add).trans h
  by_cases side : x < e.y
  · intro own
    obtain ⟨m,one,three,_,eq⟩ := spot lo side own
    rw [eq] at own
    exact none' t (early t (le_self_add.trans ht.1)) ht.2 m one three own
  refine q.stub_left f cover tip wide tight low.ne last seen ?_ (by omega) hi ht
  intro y y₀ y₁ w hw own
  obtain ⟨m,one,three,_,eq⟩ := spot (by omega) y₁ own
  rw [eq] at own
  exact none' w (early w hw.1) hw.2 m one three own

/-- Right end, the mirror statement. -/
theorem deep_right_none (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) (cover : e.nearClear r)
    (tip : r.R = j.s.Q) (wide : r.L+22 ≤ j.s.Q) (tight : ∀ k < j.s.Q, e.scar k → k < r.L+21) (high : e.y < O)
    (deep : e.DeepRight O) (last : T ≤ v+60000000*j.s.high) (seen : e.planted r a T) (lo : e.y+(r.L:ℤ)*j.s.B ≤ x)
    (hi : x < e.y+((j.s.Q:ℤ)+3)*j.s.B) (ht : t ∈ Set.Icc (v+22*j.s.high+6596*j.s.high) T) :
    ¬belonging j.A O x t := by
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have center₀ : center j.s = (j.s.Q:ℤ)/2 := rfl
  have room : ((r.L:ℤ)+22)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [add_mul] at room hi
  obtain ⟨E,hE⟩ : ∃ E, E = e.y+(j.s.Q:ℤ)*j.s.B-j.s.B := ⟨_,rfl⟩
  have far := deep.1
  rw [sub_mul,one_mul] at far
  have half : 0 ≤ (center j.s+200)*(j.s.B:ℤ) := mul_nonneg (by omega) pos.le
  obtain ⟨n,n₀,n₁⟩ : ∃ n : ℕ, E ≤ O+(n:ℤ)*j.s.B ∧ O+(n:ℤ)*j.s.B < E+j.s.B := by
    have rem₀ := Int.emod_nonneg (O-E) pos.ne'
    have rem₁ := Int.emod_lt_of_pos (O-E) pos
    have split₀ := Int.mul_ediv_add_emod (O-E) j.s.B
    have neg : (O-E)/j.s.B < 1 := (Int.ediv_lt_iff_lt_mul pos).mpr (by omega)
    refine ⟨(-((O-E)/j.s.B)).toNat,?_⟩
    rw [Int.toNat_of_nonneg (by omega),neg_mul,mul_comm]
    omega
  have edge : center j.s+200 ≤ (n:ℤ) := le_of_mul_le_mul_right (a:=(j.s.B:ℤ)) (by omega) pos
  have on : n < j.s.Q := by
    have : (n:ℤ) < j.s.Q := lt_of_mul_lt_mul_right (a:=(j.s.B:ℤ)) (by omega) pos.le
    omega
  have near : |Nineteen.place j.s e.y (if false then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ) := by
    simp only [Bool.false_eq_true,ite_false,Nineteen.place]
    rw [Nat.cast_sub (by omega : 1 ≤ j.s.Q),Nat.cast_one,sub_mul,one_mul,abs_lt]
    omega
  have line (m : ℕ) : O+((n:ℤ)-(m:ℤ)*sign false)*(j.s.B:ℤ) = O+(n:ℤ)*j.s.B+(m:ℤ)*j.s.B := by
    simp only [sign,Bool.false_eq_true,ite_false]; ring
  have spot {y : ℤ} {w : Time} (y₀ : E+j.s.B ≤ y) (y₁ : y < E+4*j.s.B) (own : belonging j.A O y w) :
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ 3 ∧ (y < E+2*j.s.B → m = 1) ∧ y = O+((n:ℤ)-(m:ℤ)*sign false)*j.s.B := by
    obtain ⟨g,eq⟩ := on_lattice own
    have a₀ : 0 < g-(n:ℤ) := pos_of_mul_pos_left (b:=(j.s.B:ℤ)) (by rw [sub_mul]; omega) pos.le
    have a₁ : g-(n:ℤ) < 4 := lt_of_mul_lt_mul_right (a:=(j.s.B:ℤ)) (by rw [sub_mul]; omega) pos.le
    refine ⟨(g-(n:ℤ)).toNat,by omega,by omega,fun h => ?_,?_⟩
    · have : g-(n:ℤ) < 2 := lt_of_mul_lt_mul_right (a:=(j.s.B:ℤ)) (by rw [sub_mul]; omega) pos.le
      omega
    rw [line,Int.toNat_of_nonneg a₀.le,sub_mul]
    omega
  have none' (u : Time) (l : b ≤ u) (uT : u ≤ T) (m : ℕ) (one : 1 ≤ m) (three : m ≤ 3) :
      ¬belonging j.A O (O+((n:ℤ)-(m:ℤ)*sign false)*j.s.B) u := by
    refine q.rim_none f init big (c:=false) high.ne on near (by simpa using edge)
      (fun h => by have := tight (j.s.Q-1) (by omega) (by simpa using h); omega) ?_ last ?_ (l.trans le_self_add) uT one
      (by omega)
    · intro z s h
      have := deep.2 z s h
      rw [sub_mul] at this
      rw [line]
      simp only [sign,Bool.false_eq_true,ite_false]
      push_cast
      omega
    intro u hu calm
    refine (q.stub_right_all f cover tip wide tight high.ne' (hu.2.trans last)
      (fun k o z y => seen k o z ⟨y.1,y.2.trans hu.2⟩) ?_).1 _ (by change _ ≤ O+(n:ℤ)*j.s.B; omega)
      (by change O+(n:ℤ)*j.s.B < _; omega) u
      ⟨(add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans hu.1,le_rfl⟩
    intro y y₀ y₁ w hw own
    obtain ⟨m,_,_,is,eq⟩ := spot (by omega) (by omega) own
    rw [eq,is (by omega)] at own
    exact calm w hw own
  have early (u : Time) (h : v+22*j.s.high ≤ u) : b ≤ u := (q.land.drySide.le.trans le_self_add).trans h
  by_cases side : e.y+(j.s.Q:ℤ)*j.s.B ≤ x
  · intro own
    obtain ⟨m,one,three,_,eq⟩ := spot (by omega) (by omega) own
    rw [eq] at own
    exact none' t (early t (le_self_add.trans ht.1)) ht.2 m one three own
  refine q.stub_right f cover tip wide tight high.ne' last seen ?_ lo (by omega) ht
  intro y y₀ y₁ w hw own
  obtain ⟨m,one,three,_,eq⟩ := spot (by omega) (by omega) own
  rw [eq] at own
  exact none' w (early w hw.1) hw.2 m one three own

/-- `EndOver` from what is left over. -/
theorem over_of_mid (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) (cover : e.nearClear r)
    (deep : 22 ≤ r.length) (snug : e.Snug r) (first : v+22*j.s.high+6596*j.s.high ≤ s)
    (last : T ≤ v+60000000*j.s.high) (seen : e.planted r a T) (rest : e.EndMid r s T) : e.EndOver r s T := by
  intro t ht x mem
  obtain ⟨one,two⟩ := rest t ht x mem
  have day : t ∈ Set.Icc (v+22*j.s.high+6596*j.s.high) T := ⟨first.trans ht.1,ht.2⟩
  have inside := r.inside
  unfold Rims.length at deep
  constructor
  · intro tip lt right far place
    by_cases near : e.DeepLeft (Fifteen.baseAt j.A ⟨x,t⟩)
    · exact q.deep_left_none f init big cover tip (by omega) (snug.1 tip) lt near last seen place.1 place.2 day ⟨rfl,mem⟩
    exact one tip lt right far near place
  intro tip gt left far place
  by_cases near : e.DeepRight (Fifteen.baseAt j.A ⟨x,t⟩)
  · exact q.deep_right_none f init big cover tip (by omega) (snug.2 tip) gt near last seen place.1 place.2 day ⟨rfl,mem⟩
  exact two tip gt left far near place
end Urgent
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15 Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false

/-- `NearReachOver` with `EndOver` asked only of colonies in `EndMid`. -/
def NearReachMid : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      ¬offEnds e → ¬brink e → ∃ r' : Rims j.s, e.nearClear r' ∧ (r'.L = 0 ∨ r'.R = j.s.Q) ∧ e.Snug r' ∧
        ∃ n < 1000, e.Still r' a v n ∧ e.Still r' a v (n+1) ∧
          e.EndMid r' (slot j v n+3700*j.s.high) (slot j v (n+2)+3700*j.s.high) ∧
          ¬j.RimLate e.y (slot j v n+3700*j.s.high) (slot j v (n+2)+3700*j.s.high) ∧
          ((∀ t ∈ Set.Icc (j.observeAt (slot j v n) r') (j.warmEnd (slot j v n) r'), ∀ m, m+1 < j.s.Q → joint j.A e.y t m) →
            j.EndTurned e.y r' (j.observeAt (slot j v n) r') (j.warmEnd (slot j v n) r'))

theorem near_over_of_mid (h : NearReachMid) : NearReachOver := by
  intro g j init e req i v a b r rem tip dark off near
  obtain ⟨r',clear,edge,snug,n,idx,one,two,mid,lost,turned⟩ := h g j init e req rem tip dark off near
  refine ⟨r',clear,edge,snug,n,idx,one,two,?_,lost,turned⟩
  have q := rem.toUrgent
  have large := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  have deep : 22 ≤ r'.length := by
    unfold brink at near
    push Not at near
    obtain ⟨⟨k,on,hit,far⟩,l,on',hit',far'⟩ := near
    have low : ¬(k < r'.L ∨ r'.R ≤ k) := fun h => clear k on h hit
    have low' : ¬(l < r'.L ∨ r'.R ≤ l) := fun h => clear l on' h hit'
    unfold Rims.length
    rcases edge with g|g <;> omega
  refine q.over_of_mid (Stage.paid (Assembly.receiver.room g) j) init large clear deep snug ?_ ?_ two.outside mid
  · unfold Stage.RecoveryWindow.slot
    rw [add_assoc,add_assoc,add_assoc,←add_mul]
    exact add_le_add_right ((mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans le_self_add) _
  refine (add_le_add_left (slot_mono j v (show n+2 ≤ 1001 by omega)) _).trans ?_
  unfold Stage.RecoveryWindow.slot
  rw [show v+45490*j.s.high+((1001:ℕ):Time)*(54475*j.s.high)+3700*j.s.high = v+54578665*j.s.high by push_cast; ring]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

/-- `actual_of_over` with `EndOver` asked only of the colonies in `EndMid`. -/
theorem actual_of_mid (work : BayTied) (duel : EndDuel) (tight : NearBrinkArm) (reach : NearReachMid)
    (c : NearGaps) (d : NearEndSeams) : actualOn ‹_› :=
  actual_of_over work duel tight (near_over_of_mid reach) c d
end
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.GTargets.actual_of_mid
