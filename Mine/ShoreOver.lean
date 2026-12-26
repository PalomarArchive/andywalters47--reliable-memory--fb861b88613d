module

public import Mine.ShoreSole
public import Mine.ShoreArm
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

/-! `NearReachStill` without `Sole`. Colonies that overlap our row from the inner side are excluded, and so are those that
cover the reached end from outside with their centre 301 pitches or more away. Only the others remain an input. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x z o O : ℤ} {i m n k : ℕ}
  {a b c g s t u v w T : Time} {r : Rims j.s}
namespace RecoveryWindow
variable {e : j.RecoveryWindow}

/-- The centre of O is 301 or more pitches to the left of our row, and the strike keeps six pitches from our left end. -/
def FarLeft (e : j.RecoveryWindow) (O : ℤ) : Prop :=
  O+(center j.s+301)*j.s.B ≤ e.y ∧ ∀ z w, hitAt j.s j.L j.h e.y e.a false z w → e.y+6*(j.s.B:ℤ) ≤ z

/-- The mirror statement for the right end. -/
def FarRight (e : j.RecoveryWindow) (O : ℤ) : Prop :=
  e.y+(j.s.Q:ℤ)*j.s.B ≤ O+(center j.s-300)*j.s.B ∧
    ∀ z w, hitAt j.s j.L j.h e.y e.a false z w → z < e.y+((j.s.Q:ℤ)-6)*j.s.B

/-- A colony that covers the reached end from outside and is not far has no member in the opening or within three pitches
beyond that end. -/
def EndOver (e : j.RecoveryWindow) (r : Rims j.s) (a b : Time) : Prop :=
  ∀ t ∈ Set.Icc a b, ∀ x, member j.A x t →
    (r.L = 0 → Fifteen.baseAt j.A ⟨x,t⟩ < e.y → e.y < Fifteen.baseAt j.A ⟨x,t⟩+(j.s.Q:ℤ)*j.s.B →
      ¬e.FarLeft (Fifteen.baseAt j.A ⟨x,t⟩) → ¬(e.y-3*(j.s.B:ℤ) ≤ x ∧ x < e.y+(r.R:ℤ)*j.s.B)) ∧
    (r.R = j.s.Q → e.y < Fifteen.baseAt j.A ⟨x,t⟩ → Fifteen.baseAt j.A ⟨x,t⟩ < e.y+(j.s.Q:ℤ)*j.s.B →
      ¬e.FarRight (Fifteen.baseAt j.A ⟨x,t⟩) → ¬(e.y+(r.L:ℤ)*j.s.B ≤ x ∧ x < e.y+((j.s.Q:ℤ)+3)*j.s.B))

/-- The strike touches only the 21 pitches of the opening next to its inner rim. -/
def Snug (e : j.RecoveryWindow) (r : Rims j.s) : Prop :=
  (r.L = 0 → ∀ k < j.s.Q, e.scar k → r.R ≤ k+21) ∧ (r.R = j.s.Q → ∀ k < j.s.Q, e.scar k → k < r.L+21)

namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- A far colony over our left end has no member beyond it. -/
theorem far_left_none (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) (low : O < e.y)
    (over : e.y < O+(j.s.Q:ℤ)*j.s.B) (far : e.FarLeft O) (lo : e.y-30*(j.s.B:ℤ) ≤ x) (hi : x < e.y)
    (ht : t ∈ Set.Icc (v+22*j.s.high) (v+60000000*j.s.high)) : ¬belonging j.A O x t := by
  intro mem
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have center₀ : center j.s = (j.s.Q:ℤ)/2 := rfl
  have start : b ≤ t := (q.land.drySide.le.trans le_self_add).trans ht.1
  have rem₀ := Int.emod_nonneg (e.y-O) pos.ne'
  have rem₁ := Int.emod_lt_of_pos (e.y-O) pos
  have split₀ := Int.mul_ediv_add_emod (e.y-O) j.s.B
  have n₀ : center j.s+301 ≤ (e.y-O)/j.s.B := (Int.le_ediv_iff_mul_le pos).mpr (by have := far.1; omega)
  have n₁ : (e.y-O)/j.s.B < j.s.Q := (Int.ediv_lt_iff_lt_mul pos).mpr (by omega)
  obtain ⟨n,nc⟩ : ∃ n : ℕ, (n:ℤ) = (e.y-O)/j.s.B := ⟨_,Int.toNat_of_nonneg (by omega)⟩
  rw [←nc] at n₀ n₁ split₀
  rw [mul_comm] at split₀
  have near : |Nineteen.place j.s e.y (if true then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ) := by
    simp only [ite_true,Nineteen.place,Nat.cast_zero,zero_mul,add_zero]
    rw [abs_lt]
    omega
  have wide : 0 ≤ (j.s.Q:ℤ)*j.s.B := by positivity
  have h := (q.near_named (x:=x) (t:=t) (O:=O) f ht.1 ht.2 ⟨by omega,by rw [add_mul]; omega⟩ mem.2).2 mem
  obtain ⟨m,m₀,eq⟩ : ∃ m : ℕ, m ≤ 35 ∧ x = O+((n:ℤ)-(m:ℤ)*sign true)*j.s.B := by
    have eq : x-((atCell j.A ⟨x,t⟩).addr.val % (j.s.Q:ℤ))*j.s.B = O := h.2
    generalize (atCell j.A ⟨x,t⟩).addr.val % (j.s.Q:ℤ) = G at eq
    have up : G < n+1 := lt_of_mul_lt_mul_right (a:=(j.s.B:ℤ)) (by rw [add_mul]; omega) pos.le
    have down : (n:ℤ)-36 < G := lt_of_mul_lt_mul_right (a:=(j.s.B:ℤ)) (by rw [sub_mul]; omega) pos.le
    refine ⟨((n:ℤ)-G).toNat,by omega,?_⟩
    rw [Int.toNat_of_nonneg (by omega)]
    simp only [sign,ite_true]
    rw [show (n:ℤ)-(n-G)*1 = G by ring]
    omega
  subst eq
  refine q.near_lee_none f init big (c:=true) low.ne' (by omega) near m₀ (by simp only [ite_true]; omega) mem
    start ht.2 ?_
  intro z w hit
  have away := far.2 z w hit
  generalize O+((n:ℤ)-(m:ℤ)*sign true)*(j.s.B:ℤ) = X at hi ⊢
  simp only [sign,ite_true]
  omega

/-- The mirror statement for the right end. -/
theorem far_right_none (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) (high : e.y < O)
    (over : O < e.y+(j.s.Q:ℤ)*j.s.B) (far : e.FarRight O) (lo : e.y+(j.s.Q:ℤ)*j.s.B ≤ x)
    (hi : x < e.y+(j.s.Q:ℤ)*j.s.B+30*j.s.B)
    (ht : t ∈ Set.Icc (v+22*j.s.high) (v+60000000*j.s.high)) : ¬belonging j.A O x t := by
  intro mem
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have center₀ : center j.s = (j.s.Q:ℤ)/2 := rfl
  have start : b ≤ t := (q.land.drySide.le.trans le_self_add).trans ht.1
  obtain ⟨E,hE⟩ : ∃ E, E = e.y+(j.s.Q:ℤ)*j.s.B-j.s.B := ⟨_,rfl⟩
  have rem₀ := Int.emod_nonneg (O-E) pos.ne'
  have rem₁ := Int.emod_lt_of_pos (O-E) pos
  have split₀ := Int.mul_ediv_add_emod (O-E) j.s.B
  have n₀ : (O-E)/j.s.B < 1 := (Int.ediv_lt_iff_lt_mul pos).mpr (by omega)
  obtain ⟨n,nc⟩ : ∃ n : ℕ, (n:ℤ) = -((O-E)/j.s.B) := ⟨_,Int.toNat_of_nonneg (by omega)⟩
  rw [show (O-E)/j.s.B = -(n:ℤ) by omega,mul_neg,mul_comm] at split₀
  have n₁ : (n:ℤ)+300 ≤ center j.s := by
    have : ((n:ℤ)+300)*j.s.B < (center j.s+1)*j.s.B := by
      have far := far.1
      rw [sub_mul] at far
      rw [add_mul,add_mul]
      omega
    have := lt_of_mul_lt_mul_right this pos.le
    omega
  have near : |Nineteen.place j.s e.y (if false then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ) := by
    simp only [Bool.false_eq_true,ite_false,Nineteen.place]
    rw [Nat.cast_sub (by omega : 1 ≤ j.s.Q),Nat.cast_one,sub_mul,one_mul,abs_lt]
    omega
  have wide : 0 ≤ (j.s.Q:ℤ)*j.s.B := by positivity
  have h := (q.near_named (x:=x) (t:=t) (O:=O) f ht.1 ht.2 ⟨by omega,by rw [add_mul]; omega⟩ mem.2).2 mem
  obtain ⟨m,m₀,eq⟩ : ∃ m : ℕ, m ≤ 35 ∧ x = O+((n:ℤ)-(m:ℤ)*sign false)*j.s.B := by
    have eq : x-((atCell j.A ⟨x,t⟩).addr.val % (j.s.Q:ℤ))*j.s.B = O := h.2
    generalize (atCell j.A ⟨x,t⟩).addr.val % (j.s.Q:ℤ) = G at eq
    have up : (n:ℤ) < G := lt_of_mul_lt_mul_right (a:=(j.s.B:ℤ)) (by omega) pos.le
    have down : G < (n:ℤ)+36 := lt_of_mul_lt_mul_right (a:=(j.s.B:ℤ)) (by rw [add_mul]; omega) pos.le
    refine ⟨(G-(n:ℤ)).toNat,by omega,?_⟩
    rw [Int.toNat_of_nonneg (by omega)]
    simp only [sign,Bool.false_eq_true,ite_false]
    rw [show (n:ℤ)-(G-n)*(-1) = G by ring]
    omega
  subst eq
  refine q.near_lee_none f init big (c:=false) high.ne (by omega) near m₀
    (by simp only [Bool.false_eq_true,ite_false]; omega) mem start ht.2 ?_
  intro z w hit
  have away := far.2 z w hit
  rw [sub_mul] at away
  generalize O+((n:ℤ)-(m:ℤ)*sign false)*(j.s.B:ℤ) = X at lo ⊢
  simp only [sign,Bool.false_eq_true,ite_false]
  omega

/-- `Sole` from what is left over. -/
theorem sole_of_over (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) (cover : e.nearClear r)
    (tip : r.L = 0 ∨ r.R = j.s.Q) (deep : 22 ≤ r.length) (snug : e.Snug r)
    (first : v+22*j.s.high+6596*j.s.high ≤ s) (last : T ≤ v+60000000*j.s.high) (seen : e.planted r a T)
    (rest : e.EndOver r s T) : e.Sole r s T := by
  intro t ht n l h x near side mem
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have ends := r.ends
  have inside := r.inside
  unfold delta at ends
  unfold Rims.length at deep
  obtain ⟨O,hO⟩ : ∃ O, O = Fifteen.baseAt j.A ⟨x,t⟩ := ⟨_,rfl⟩
  have own : belonging j.A O x t := ⟨hO.symm,mem⟩
  obtain ⟨one,two⟩ := rest t ht x mem
  rw [←hO] at one two ⊢
  by_contra! no
  obtain ⟨diff,right,left⟩ := no
  have day : t ∈ Set.Icc (v+22*j.s.high) (v+60000000*j.s.high) :=
    ⟨le_self_add.trans (first.trans ht.1),ht.2.trans last⟩
  have day' : t ∈ Set.Icc (v+22*j.s.high+6596*j.s.high) T := ⟨first.trans ht.1,ht.2⟩
  change |x-(e.y+(n:ℤ)*j.s.B)| ≤ _ at near
  rw [abs_le] at near
  have low : (r.L:ℤ)*j.s.B ≤ (n:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have high : ((n:ℤ)+1)*j.s.B ≤ (r.R:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have top : (r.R:ℤ)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have zero : 0 ≤ (r.L:ℤ)*j.s.B := by positivity
  rw [add_mul] at high
  have loc (y₀ : e.y ≤ x) (y₁ : x < e.y+(j.s.Q:ℤ)*j.s.B) :
      e.y+(r.L:ℤ)*j.s.B ≤ x ∧ x < e.y+(r.R:ℤ)*j.s.B := side ⟨y₀,y₁⟩
  have name (y : ℤ) (lo : e.y-30*(j.s.B:ℤ) ≤ y) (hi : y < e.y+(j.s.Q:ℤ)*j.s.B+30*j.s.B) (u : Time)
      (hu : u ∈ Set.Icc (v+22*j.s.high) T) (own : belonging j.A O y u) : O ≤ y ∧ y < O+(j.s.Q:ℤ)*j.s.B :=
    near_hosted_body ((q.near_named (x:=y) (t:=u) (O:=O) f hu.1 (hu.2.trans last)
      ⟨by omega,by rw [add_mul]; omega⟩ own.2).2 own)
  have body := name x (by omega) (by omega) t ⟨day.1,ht.2⟩ own
  rcases tip with atL|atR
  · have wide : ((r.R:ℤ)+3)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
    rw [add_mul] at wide
    have cap : x < e.y+(r.R:ℤ)*j.s.B := by
      by_cases y₀ : e.y ≤ x
      · exact (loc y₀ (by omega)).2
      omega
    have far (lt : O < e.y) : e.FarLeft O := by
      by_contra close
      refine one atL lt right close ⟨?_,cap⟩
      have : 0 ≤ (n:ℤ)*j.s.B := by positivity
      omega
    by_cases y₀ : e.y ≤ x
    · refine q.stub_left f cover atL (by omega) (snug.1 atL) diff last seen ?_ y₀ cap day' own
      intro y y₁ y₂ u hu mem'
      rcases lt_or_gt_of_ne diff with lt|gt
      · exact q.far_left_none f init big lt right (far lt) (by omega) y₂ ⟨hu.1,hu.2.trans last⟩ mem'
      have := (name y (by omega) (by omega) u hu mem').1
      omega
    exact q.far_left_none f init big (by omega) right (far (by omega)) (by omega) (by omega) day own
  have wide : 1*(j.s.B:ℤ) ≤ (r.L:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have wide' : 3*(j.s.B:ℤ) ≤ (r.L:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have cap : e.y+(r.L:ℤ)*j.s.B ≤ x := by
    by_cases y₁ : x < e.y+(j.s.Q:ℤ)*j.s.B
    · exact (loc (by omega) y₁).1
    omega
  have far (gt : e.y < O) : e.FarRight O := by
    by_contra close
    exact two atR gt left close ⟨cap,by rw [add_mul]; omega⟩
  by_cases y₁ : x < e.y+(j.s.Q:ℤ)*j.s.B
  · refine q.stub_right f cover atR (by omega) (snug.2 atR) diff last seen ?_ cap y₁ day' own
    intro y y₂ y₃ u hu mem'
    rcases lt_or_gt_of_ne diff with lt|gt
    · have := (name y (by omega) (by omega) u hu mem').2
      omega
    exact q.far_right_none f init big gt left (far gt) y₂ (by omega) ⟨hu.1,hu.2.trans last⟩ mem'
  exact q.far_right_none f init big (by omega) left (far (by omega)) (by omega) (by omega) day own
end Urgent
end RecoveryWindow
end
end Gacs.Paper.Frontier.Stage

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15 Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false

/-- `NearReachStill` with the opening ending at the scar and `Sole` asked only of colonies in `EndOver`. -/
def NearReachOver : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      ¬offEnds e → ¬brink e → ∃ r' : Rims j.s, e.nearClear r' ∧ (r'.L = 0 ∨ r'.R = j.s.Q) ∧ e.Snug r' ∧
        ∃ n < 1000, e.Still r' a v n ∧ e.Still r' a v (n+1) ∧
          e.EndOver r' (slot j v n+3700*j.s.high) (slot j v (n+2)+3700*j.s.high) ∧
          ¬j.RimLate e.y (slot j v n+3700*j.s.high) (slot j v (n+2)+3700*j.s.high) ∧
          ((∀ t ∈ Set.Icc (j.observeAt (slot j v n) r') (j.warmEnd (slot j v n) r'), ∀ m, m+1 < j.s.Q → joint j.A e.y t m) →
            j.EndTurned e.y r' (j.observeAt (slot j v n) r') (j.warmEnd (slot j v n) r'))

theorem near_reach_of_over (h : NearReachOver) : NearReachStill := by
  intro g j init e req i v a b r rem tip dark off near
  obtain ⟨r',clear,edge,snug,n,idx,one,two,over,lost,turned⟩ := h g j init e req rem tip dark off near
  refine ⟨r',clear,edge,n,idx,one,two,?_,lost,turned⟩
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
  refine q.sole_of_over (Stage.paid (Assembly.receiver.room g) j) init large clear edge deep snug ?_ ?_
    two.outside over
  · unfold Stage.RecoveryWindow.slot
    rw [add_assoc,add_assoc,add_assoc,←add_mul]
    exact add_le_add_right ((mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans le_self_add) _
  refine (add_le_add_left (slot_mono j v (show n+2 ≤ 1001 by omega)) _).trans ?_
  unfold Stage.RecoveryWindow.slot
  rw [show v+45490*j.s.high+((1001:ℕ):Time)*(54475*j.s.high)+3700*j.s.high = v+54578665*j.s.high by push_cast; ring]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

/-- `actual_of_shore` with the smaller input for openings longer than 21 pitches. -/
theorem actual_of_over (work : BayTied) (duel : EndDuel) (tight : NearBrinkArm) (reach : NearReachOver)
    (c : NearGaps) (d : NearEndSeams) : actualOn ‹_› :=
  actual_of_shore work duel tight (near_reach_of_over reach) c d
end
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.GTargets.actual_of_over
