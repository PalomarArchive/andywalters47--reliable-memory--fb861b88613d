module

public import Mine.NearLeeClear
public import Mine.NearSidePen
public import Mine.NearEndTurn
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

/-! `EndClear` for a covering colony with its centre on the far side of our end, without any condition on letters of age
zero: on the inner side of the opening no letter of that colony stands at all. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x z o O : ℤ} {i m n k : ℕ} {a b c g s t u v w : Time} {r : Rims j.s}
namespace RecoveryWindow
variable {e : j.RecoveryWindow}
namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- A range with a full wall on the side c. -/
theorem near_range_side (f : funded j.s) (c : Bool) {lo hi : ℤ} (low : e.y-20*(j.s.B:ℤ) ≤ lo)
    (high : hi ≤ e.y+((j.s.Q:ℤ)+20)*j.s.B) (small : hi ≤ lo+21*(j.s.B:ℤ))
    (warm : v+22*j.s.high ≤ s) (last : t ≤ v+60000000*j.s.high)
    (full : ∀ x ∈ Set.Ico lo hi, Gap15.near j.A x c ∉ Set.Ico lo hi → ∀ u ∈ Set.Icc s t,
      ¬hosted j.A O (Gap15.near j.A x c) u)
    (wall : ∀ x ∈ Set.Ico lo hi, Gap15.near j.A x (!c) ∉ Set.Ico lo hi → ∀ u ∈ Set.Icc s t,
      hosted j.A O (Gap15.near j.A x (!c)) u → ¬Seventeen.durable (atCell j.A ⟨Gap15.near j.A x (!c),u⟩) 40000)
    (stuck : ∀ x ∈ Set.Ico lo hi, ∀ u, hosted j.A O x u → ¬endCell (!c) (atCell j.A ⟨x,u⟩).toHead)
    (loc : x ∈ Set.Ico lo hi) (late : s+6596*j.s.high ≤ t) : ¬belonging j.A O x t := by
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have area := near_area (by omega : 4000 ≤ j.s.Q) q.hit q.room
  have ready : 2*j.A.M.P.upper ≤ v+20*j.s.high :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 20) zero_le) le_add_self
  have zone (y : ℤ) (h : y ∈ Set.Ico (lo-2*j.s.B) (hi+2*j.s.B)) :
      y ∈ Set.Icc (e.y-40*j.M.B) (e.y+((j.s.Q:ℤ)+40)*j.M.B) := by
    change y ∈ Set.Icc (e.y-40*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+40)*j.s.B)
    rw [add_mul] at high
    rw [Set.mem_Ico] at h
    rw [Set.mem_Icc,add_mul]
    omega
  have by₁ (y : ℤ) (h : y ∈ Set.Ico lo hi) (c : Bool) : Gap15.near j.A y c ∈ Set.Ico (lo-j.s.B) (hi+j.s.B) := by
    rw [Set.mem_Ico] at h ⊢
    have step : Gap15.near j.A y c = if c then y+j.s.B else y-j.s.B := rfl
    rw [step]
    cases c <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  have grow (y : ℤ) (h : y ∈ Set.Ico (lo-j.s.B) (hi+j.s.B)) : y ∈ Set.Ico (lo-2*j.s.B) (hi+2*j.s.B) := by
    rw [Set.mem_Ico] at h ⊢; omega
  have up : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have seen (y : ℤ) (h : y ∈ Set.Ico (lo-j.s.B) (hi+j.s.B)) (z : Time) (l : v+20*j.s.high < z+j.s.high)
      (r₀ : z ≤ t) : Fifteen.tested j.A ⟨y,z⟩ ∧ guard j.A.M j.A.h y z true :=
    area.testedAt ready (zone y (grow y h)) l (r₀.trans last)
  have inner (y : ℤ) (h : y ∈ Set.Ico lo hi) : y ∈ Set.Ico (lo-j.s.B) (hi+j.s.B) := by
    rw [Set.mem_Ico] at h ⊢; omega
  have col (y : ℤ) (h : y ∈ Set.Ico lo hi) : Locus.Column j.A y (v+20*j.s.high) t := by
    refine ⟨j.ground,rfl,rfl,rfl,?_,?_,?_⟩
    · rw [two_mul] at ready
      exact le_self_add.trans ready
    · exact fun u k _ => (seen y (inner y h) u (k.1.trans_le le_self_add) k.2)
    intro c u k z l r₀
    exact seen _ (by₁ y h c) z (k.1.trans_lt r₀) (l.trans k.2)
  have lag : 3*j.A.M.P.upper ≤ 46*j.A.M.P.upper := by gcongr; norm_num
  have pen : SidePen j.fields (Set.Ico lo hi) c O (v+20*j.s.high) s t := by
    refine ⟨⟨⟨⟨j.ground,?_,fun y h z l r₀ => seen y (inner y h) z (l.trans_lt (lt_add_of_pos_right _ up)) r₀⟩,
      fun y h => ⟨lag.trans le_add_self,?_⟩⟩,j.protocol f,actualStrict j,j.orders,rfl,
      (limits j.s).2.2.2.2,(show 100000 ≤ 100000000000 by decide).trans size⟩,?_,?_,col,?_,full,wall,stuck⟩
    · rintro y ⟨r₀,r₁⟩ z ⟨u₀,u₁⟩
      change |y-z| < 21*(j.s.B:ℤ)
      rw [abs_lt]
      omega
    · intro z touch w prev stop
      have after : v+20*j.s.high < w := lt_of_add_lt_add_right ((add_le_add_right lag _).trans_lt prev)
      refine seen z ?_ w (after.trans_le le_self_add) stop
      rcases touch with rfl|⟨c,rfl⟩
      · exact inner _ h
      exact by₁ y h c
    · change v+20*j.s.high+j.s.high < s
      refine lt_of_lt_of_le ?_ warm
      rw [add_assoc,←add_one_mul]
      exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) up) _
    · refine last.trans (add_le_add le_self_add ?_)
      unfold Locus.reachSpan
      exact mul_le_mul_of_nonneg_right (by
        have s₀ : (6:Time) ≤ j.s.Q := by exact_mod_cast (show 6 ≤ j.s.Q by omega)
        exact le_trans (by norm_num : (60000000:Time) ≤ 10000000*6)
          (mul_le_mul_of_nonneg_left s₀ (by norm_num))) zero_le
    intro y h c z k
    exact area.viewAt ready (zone _ (grow _ (by₁ y h c))) ⟨k.1,k.2.trans last⟩
  intro mem
  have live : (atCell j.A ⟨x,t⟩).kind.live := by rw [mem.2]; trivial
  have legal := pen.toScan.head_ok (pen.surveyed loc (pen.warm.le.trans (le_self_add.trans late)) le_rfl)
    (le_add_self.trans (pen.warm.le.trans (le_self_add.trans late))) live
  exact pen.cleared (actualPurge j) loc late le_rfl ⟨live,((Twelve.placed _ _ legal).1 mem.2).trans mem.1⟩ (.inl mem.2)

/-- Left end. O covers our first pitch, its centre at least 301 pitches to the left, and the strike keeps five pitches
from the left end of the 21 pitches that end at the inner rim. Then no member of O is left at those pitches or up to 14
pitches further out. -/
theorem near_side_left (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) (short : r.length ≤ 21)
    (cover : e.nearClear r) (edge : r.L ≤ 2) (some' : 1 ≤ r.R) (low : O < e.y)
    (far : O+(center j.s+301)*j.s.B ≤ e.y) (over : e.y < O+(j.s.Q:ℤ)*j.s.B) (seen : e.planted r a t)
    (last : t ≤ v+60000000*j.s.high)
    (apart : ∀ z w, hitAt j.s j.L j.h e.y e.a false z w → e.y+((r.R:ℤ)-15)*j.s.B ≤ z)
    (warm : v+22*j.s.high ≤ s) (late : s+6596*j.s.high ≤ t)
    (lo : e.y+((r.R:ℤ)-35)*j.s.B ≤ x) (hi : x < e.y+(r.R:ℤ)*j.s.B) : ¬belonging j.A O x t := by
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have center₀ : center j.s = (j.s.Q:ℤ)/2 := rfl
  have rl := r.le
  have len : r.R ≤ r.L+21 := by unfold Rims.length at short; omega
  have ends := r.inside
  have start : b ≤ s := (q.land.drySide.le.trans le_self_add).trans warm
  have rem₀ := Int.emod_nonneg (e.y-O) pos.ne'
  have rem₁ := Int.emod_lt_of_pos (e.y-O) pos
  have split₀ := Int.mul_ediv_add_emod (e.y-O) j.s.B
  have n₀ : center j.s+301 ≤ (e.y-O)/j.s.B := (Int.le_ediv_iff_mul_le pos).mpr (by omega)
  have n₁ : (e.y-O)/j.s.B < j.s.Q := (Int.ediv_lt_iff_lt_mul pos).mpr (by omega)
  obtain ⟨n,nc⟩ : ∃ n : ℕ, (n:ℤ) = (e.y-O)/j.s.B := ⟨_,Int.toNat_of_nonneg (by omega)⟩
  rw [←nc] at n₀ n₁ split₀
  rw [mul_comm] at split₀
  have near : |Nineteen.place j.s e.y (if true then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ) := by
    simp only [ite_true,Nineteen.place,Nat.cast_zero,zero_mul,add_zero]
    rw [abs_lt]
    omega
  -- a letter of O left of our row, by its pitch
  have spot (y : ℤ) (u : Time) (h : hosted j.A O y u) (l₀ : e.y-35*(j.s.B:ℤ) ≤ y) (h₀ : y < e.y) :
      ∃ m : ℕ, m ≤ 35 ∧ y = O+((n:ℤ)-(m:ℤ)*sign true)*j.s.B := by
    have eq : y-((atCell j.A ⟨y,u⟩).addr.val % (j.s.Q:ℤ))*j.s.B = O := h.2
    generalize (atCell j.A ⟨y,u⟩).addr.val % (j.s.Q:ℤ) = G at eq
    have up : G < n+1 := lt_of_mul_lt_mul_right (a:=(j.s.B:ℤ)) (by rw [add_mul]; omega) pos.le
    have down : (n:ℤ)-36 < G := lt_of_mul_lt_mul_right (a:=(j.s.B:ℤ)) (by rw [sub_mul]; omega) pos.le
    refine ⟨((n:ℤ)-G).toNat,by omega,?_⟩
    rw [Int.toNat_of_nonneg (by omega)]
    simp only [sign,ite_true]
    rw [show (n:ℤ)-(n-G)*1 = G by ring]
    omega
  have safe (m : ℕ) (left : O+((n:ℤ)-(m:ℤ)*sign true)*j.s.B < e.y+((r.R:ℤ)-21)*j.s.B) :
      ∀ z w, hitAt j.s j.L j.h e.y e.a false z w →
        6*(j.s.B:ℤ) < (z-(O+((n:ℤ)-(m:ℤ)*sign true)*j.s.B))*sign true := by
    intro z w h
    have away := apart z w h
    generalize O+((n:ℤ)-(m:ℤ)*sign true)*(j.s.B:ℤ) = X at left ⊢
    simp only [sign,ite_true,mul_one]
    rw [sub_mul] at left away
    omega
  have gap (y : ℤ) (u : Time) (hu : u ∈ Set.Icc s t) (inside : e.y ≤ y) (out : y < e.y+((r.R:ℤ)-21)*j.s.B) :
      ¬hosted j.A O y u := by
    intro h
    have wide : ((r.R:ℤ)-21)*j.s.B ≤ (r.L:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
    have top : (r.L:ℤ)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
    refine q.near_none f cover last seen ⟨inside,?_⟩ ?_ u ⟨warm.trans hu.1,hu.2⟩
      ⟨h.1,fun g => low.ne (h.2.symm.trans g)⟩
    · change y < e.y+(j.s.Q:ℤ)*j.s.B; omega
    · intro g₀
      have : e.y+(r.L:ℤ)*j.s.B ≤ y := g₀.1
      omega
  have bound (c : ℤ) (h : c ≤ r.R) : c*(j.s.B:ℤ) ≤ (r.R:ℤ)*j.s.B := mul_le_mul_of_nonneg_right h pos.le
  have floor : 1*(j.s.B:ℤ) ≤ (r.R:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have ceil : (r.R:ℤ)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have small : (r.R:ℤ)*j.s.B ≤ 23*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have wideQ : 100*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [sub_mul] at lo
  intro mem
  have host : hosted j.A O x t := (q.near_named (x:=x) (t:=t) (O:=O) f (warm.trans (le_self_add.trans late)) last
    ⟨by omega,by rw [add_mul]; omega⟩ mem.2).2 mem
  by_cases out : x < e.y+((r.R:ℤ)-21)*j.s.B
  · by_cases inside : e.y ≤ x
    · exact gap x t ⟨le_self_add.trans late,le_rfl⟩ inside out host
    obtain ⟨m,m₀,eq⟩ := spot x t host (by omega) (by omega)
    rw [eq] at out mem
    exact q.near_lee_none f init big (c:=true) low.ne' (by omega) near m₀ (by simp only [ite_true]; omega) mem
      (start.trans (le_self_add.trans late)) last (safe m out)
  refine q.near_range_side f true (O:=O) (lo:=e.y+((r.R:ℤ)-21)*j.s.B) (hi:=e.y+(r.R:ℤ)*j.s.B) (s:=s) (t:=t) (x:=x)
    (by rw [sub_mul]; omega) (by rw [add_mul]; omega) (by rw [sub_mul]; omega) warm last ?_ ?_ ?_ ⟨by omega,hi⟩ late mem
  · intro y hy outside u hu h
    have step : Gap15.near j.A y true = y+j.s.B := rfl
    generalize Gap15.near j.A y true = Y at *
    rw [Set.mem_Ico,sub_mul] at hy outside
    refine q.near_none f cover last seen ⟨by omega,?_⟩ ?_ u ⟨warm.trans hu.1,hu.2⟩
      ⟨h.1,fun g => low.ne (h.2.symm.trans g)⟩
    · change Y < e.y+(j.s.Q:ℤ)*j.s.B
      omega
    · intro g₀
      have : Y < e.y+(r.R:ℤ)*j.s.B := g₀.2
      omega
  · intro y hy outside u hu h old
    have step : Gap15.near j.A y (!true) = y-j.s.B := rfl
    generalize Gap15.near j.A y (!true) = Y at *
    rw [Set.mem_Ico,sub_mul] at hy outside
    have left : Y < e.y+((r.R:ℤ)-21)*j.s.B := by rw [sub_mul]; omega
    by_cases inside : e.y ≤ Y
    · exact gap Y u hu inside left h
    obtain ⟨m,m₀,eq⟩ := spot Y u h
      (by omega) (by omega)
    subst eq
    have when₀ := start.trans hu.1
    have stop := hu.2.trans last
    by_cases mem' : member j.A (O+((n:ℤ)-(m:ℤ)*sign true)*j.s.B) u
    · exact q.near_lee_none f init big (c:=true) low.ne' (by omega) near m₀ (by simp only [ite_true]; omega)
        ((q.near_named f (warm.trans hu.1) stop ⟨by omega,by rw [add_mul]; omega⟩ mem').1 h) when₀ stop (safe m left)
    exact q.near_lee_old f init big (c:=true) low.ne' (by omega) near (by omega) when₀ stop (safe m left) h mem'
      (old.more (by omega))
  intro y hy u h stuck
  have eq : y-index (atCell j.A ⟨y,u⟩).toHead*j.s.B = O := h.2
  have zero : index (atCell j.A ⟨y,u⟩).toHead = 0 := stuck
  rw [zero,zero_mul,sub_zero] at eq
  have := hy.1
  have mid : 100*(j.s.B:ℤ) ≤ (center j.s+301)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [sub_mul] at this
  omega

/-- Right end, the mirror statement. -/
theorem near_side_right (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) (short : r.length ≤ 21)
    (cover : e.nearClear r) (edge : j.s.Q ≤ r.R+2) (some' : r.L < j.s.Q) (high : e.y < O)
    (far : e.y+(j.s.Q:ℤ)*j.s.B ≤ O+(center j.s-300)*j.s.B) (over : O < e.y+(j.s.Q:ℤ)*j.s.B) (seen : e.planted r a t)
    (last : t ≤ v+60000000*j.s.high)
    (apart : ∀ z w, hitAt j.s j.L j.h e.y e.a false z w → z < e.y+((r.L:ℤ)+15)*j.s.B)
    (warm : v+22*j.s.high ≤ s) (late : s+6596*j.s.high ≤ t)
    (lo : e.y+(r.L:ℤ)*j.s.B ≤ x) (hi : x < e.y+((r.L:ℤ)+35)*j.s.B) : ¬belonging j.A O x t := by
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have center₀ : center j.s = (j.s.Q:ℤ)/2 := rfl
  have rl := r.le
  have len : r.R ≤ r.L+21 := by unfold Rims.length at short; omega
  have ends := r.inside
  have start : b ≤ s := (q.land.drySide.le.trans le_self_add).trans warm
  obtain ⟨E,hE⟩ : ∃ E, E = e.y+(j.s.Q:ℤ)*j.s.B-j.s.B := ⟨_,rfl⟩
  have rem₀ := Int.emod_nonneg (O-E) pos.ne'
  have rem₁ := Int.emod_lt_of_pos (O-E) pos
  have split₀ := Int.mul_ediv_add_emod (O-E) j.s.B
  have n₀ : (O-E)/j.s.B < 1 := (Int.ediv_lt_iff_lt_mul pos).mpr (by omega)
  obtain ⟨n,nc⟩ : ∃ n : ℕ, (n:ℤ) = -((O-E)/j.s.B) := ⟨_,Int.toNat_of_nonneg (by omega)⟩
  rw [show (O-E)/j.s.B = -(n:ℤ) by omega,mul_neg,mul_comm] at split₀
  have n₁ : (n:ℤ)+300 ≤ center j.s := by
    have : ((n:ℤ)+300)*j.s.B < (center j.s+1)*j.s.B := by
      rw [sub_mul] at far
      rw [add_mul,add_mul]
      omega
    have := lt_of_mul_lt_mul_right this pos.le
    omega
  have near : |Nineteen.place j.s e.y (if false then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ) := by
    simp only [Bool.false_eq_true,ite_false,Nineteen.place]
    rw [Nat.cast_sub (by omega : 1 ≤ j.s.Q),Nat.cast_one,sub_mul,one_mul,abs_lt]
    omega
  have spot (y : ℤ) (u : Time) (h : hosted j.A O y u) (l₀ : e.y+(j.s.Q:ℤ)*j.s.B ≤ y)
      (h₀ : y < e.y+(j.s.Q:ℤ)*j.s.B+34*j.s.B) :
      ∃ m : ℕ, m ≤ 35 ∧ y = O+((n:ℤ)-(m:ℤ)*sign false)*j.s.B := by
    have eq : y-((atCell j.A ⟨y,u⟩).addr.val % (j.s.Q:ℤ))*j.s.B = O := h.2
    generalize (atCell j.A ⟨y,u⟩).addr.val % (j.s.Q:ℤ) = G at eq
    have up : (n:ℤ) < G := lt_of_mul_lt_mul_right (a:=(j.s.B:ℤ)) (by omega) pos.le
    have down : G < (n:ℤ)+36 := lt_of_mul_lt_mul_right (a:=(j.s.B:ℤ)) (by rw [add_mul]; omega) pos.le
    refine ⟨(G-(n:ℤ)).toNat,by omega,?_⟩
    rw [Int.toNat_of_nonneg (by omega)]
    simp only [sign,Bool.false_eq_true,ite_false]
    rw [show (n:ℤ)-(G-n)*(-1) = G by ring]
    omega
  have safe (m : ℕ) (right : e.y+((r.L:ℤ)+21)*j.s.B ≤ O+((n:ℤ)-(m:ℤ)*sign false)*j.s.B) :
      ∀ z w, hitAt j.s j.L j.h e.y e.a false z w →
        6*(j.s.B:ℤ) < (z-(O+((n:ℤ)-(m:ℤ)*sign false)*j.s.B))*sign false := by
    intro z w h
    have away := apart z w h
    generalize O+((n:ℤ)-(m:ℤ)*sign false)*(j.s.B:ℤ) = X at right ⊢
    simp only [sign,Bool.false_eq_true,ite_false]
    rw [add_mul] at right away
    omega
  have gap (y : ℤ) (u : Time) (hu : u ∈ Set.Icc s t) (inside : y < e.y+(j.s.Q:ℤ)*j.s.B)
      (out : e.y+((r.L:ℤ)+21)*j.s.B ≤ y) : ¬hosted j.A O y u := by
    intro h
    have wide : (r.R:ℤ)*j.s.B ≤ ((r.L:ℤ)+21)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
    have zero : 0 ≤ ((r.L:ℤ)+21)*j.s.B := mul_nonneg (by omega) pos.le
    refine q.near_none f cover last seen ⟨?_,inside⟩ ?_ u ⟨warm.trans hu.1,hu.2⟩
      ⟨h.1,fun g => high.ne' (h.2.symm.trans g)⟩
    · omega
    · intro g₀
      have : y < e.y+(r.R:ℤ)*j.s.B := g₀.2
      omega
  have floor : 0 ≤ (r.L:ℤ)*j.s.B := by positivity
  have ceil : ((r.L:ℤ)+1)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have small : (j.s.Q:ℤ)*j.s.B ≤ ((r.L:ℤ)+23)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [add_mul] at ceil small
  rw [add_mul] at hi
  have deep : 100*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  intro mem
  have host : hosted j.A O x t := (q.near_named (x:=x) (t:=t) (O:=O) f (warm.trans (le_self_add.trans late)) last
    ⟨by omega,by rw [add_mul]; omega⟩ mem.2).2 mem
  by_cases out : e.y+((r.L:ℤ)+21)*j.s.B ≤ x
  · by_cases inside : x < e.y+(j.s.Q:ℤ)*j.s.B
    · exact gap x t ⟨le_self_add.trans late,le_rfl⟩ inside out host
    obtain ⟨m,m₀,eq⟩ := spot x t host (by omega) (by omega)
    rw [eq] at out mem
    exact q.near_lee_none f init big (c:=false) high.ne (by omega) near m₀
      (by simp only [Bool.false_eq_true,ite_false]; omega) mem
      (start.trans (le_self_add.trans late)) last (safe m out)
  refine q.near_range_side f false (O:=O) (lo:=e.y+(r.L:ℤ)*j.s.B) (hi:=e.y+((r.L:ℤ)+21)*j.s.B) (s:=s) (t:=t) (x:=x)
    (by omega) (by rw [add_mul,add_mul]; omega) (by rw [add_mul]; omega) warm last ?_ ?_ ?_ ⟨lo,by omega⟩ late mem
  · intro y hy outside u hu h
    have step : Gap15.near j.A y false = y-j.s.B := rfl
    generalize Gap15.near j.A y false = Y at *
    rw [Set.mem_Ico,add_mul] at hy outside
    refine q.near_none f cover last seen ⟨?_,?_⟩ ?_ u ⟨warm.trans hu.1,hu.2⟩
      ⟨h.1,fun g => high.ne' (h.2.symm.trans g)⟩
    · have body := (near_hosted_body h).1
      omega
    · change Y < e.y+(j.s.Q:ℤ)*j.s.B
      omega
    · intro g₀
      have : e.y+(r.L:ℤ)*j.s.B ≤ Y := g₀.1
      omega
  · intro y hy outside u hu h old
    have step : Gap15.near j.A y (!false) = y+j.s.B := rfl
    generalize Gap15.near j.A y (!false) = Y at *
    rw [Set.mem_Ico,add_mul] at hy outside
    have right : e.y+((r.L:ℤ)+21)*j.s.B ≤ Y := by rw [add_mul]; omega
    by_cases inside : Y < e.y+(j.s.Q:ℤ)*j.s.B
    · exact gap Y u hu inside right h
    obtain ⟨m,m₀,eq⟩ := spot Y u h (by omega)
      (by omega)
    subst eq
    have when₀ := start.trans hu.1
    have stop := hu.2.trans last
    by_cases mem' : member j.A (O+((n:ℤ)-(m:ℤ)*sign false)*j.s.B) u
    · exact q.near_lee_none f init big (c:=false) high.ne (by omega) near m₀
        (by simp only [Bool.false_eq_true,ite_false]; omega)
        ((q.near_named f (warm.trans hu.1) stop ⟨by omega,by
          rw [add_mul]
          omega⟩ mem').1 h)
        when₀ stop (safe m right)
    exact q.near_lee_old f init big (c:=false) high.ne (by omega) near (by omega) when₀ stop (safe m right) h mem'
      (old.more (by omega))
  intro y hy u h stuck
  have eq : y-index (atCell j.A ⟨y,u⟩).toHead*j.s.B = O := h.2
  have top : index (atCell j.A ⟨y,u⟩).toHead = (j.s.Q:ℤ)-1 := stuck
  rw [top,sub_mul,one_mul] at eq
  have := hy.2
  have mid : (center j.s-300)*j.s.B+100*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := by
    rw [←add_mul]; exact mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [add_mul] at this
  omega
end Urgent
theorem Urgent.near_end_clear_side (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (short : r.length ≤ 21) (some' : 1 ≤ r.length) (cover : e.nearClear r)
    (first : v+35632*j.s.high ≤ s) (last : t ≤ v+60000000*j.s.high) (seen : e.planted r a t)
    (rest : e.EndNear r s t) : j.EndClear e.y r s t := by
  intro u date n l h x near mem
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have size := q.core.size
  have len := r.le
  have ends := r.inside
  unfold Rims.length at some'
  have after : v+29000*j.s.high+6596*j.s.high ≤ u := by
    rw [add_assoc,←add_mul]
    exact (by norm_num : v+(29000+6596)*j.s.high = v+35596*j.s.high).le.trans (((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans first).trans date.1)
  have warm : v+22*j.s.high ≤ v+29000*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have seen' : e.planted r a u := fun k o z y => seen k o z ⟨y.1,y.2.trans date.2⟩
  have own : belonging j.A (Fifteen.baseAt j.A ⟨x,u⟩) x u := ⟨rfl,mem⟩
  obtain ⟨one,two⟩ := rest u date n l h x near mem
  change |x-(e.y+(n:ℤ)*j.s.B)| ≤ _ at near
  rw [abs_le] at near
  have low : (r.L:ℤ)*j.s.B ≤ (n:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have high : ((n:ℤ)+1)*j.s.B ≤ (r.R:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [add_mul] at high
  refine ⟨fun lt over edge at' => ?_,fun lt over edge at' => ?_⟩
  · by_cases lee : e.LeeLeft r (Fifteen.baseAt j.A ⟨x,u⟩)
    swap
    · exact one lt over edge lee at'
    have wide : (r.R:ℤ)*j.s.B ≤ 23*j.s.B := mul_le_mul_of_nonneg_right (by unfold Rims.length at short; omega) pos.le
    by_cases inside : x < e.y+(r.R:ℤ)*j.s.B
    · refine q.near_side_left f init big short cover edge (by omega) lt lee.1 over seen' (date.2.trans last) lee.2.2
        warm after ?_ inside own
      have zero : 0 ≤ (r.L:ℤ)*j.s.B := by positivity
      rw [sub_mul]
      omega
    have deep : 100*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
    have zero : 0 ≤ (r.R:ℤ)*j.s.B := by positivity
    have row : x ∈ Set.Ico e.y (e.y+(j.s.Q:ℤ)*j.M.B) := by
      change x ∈ Set.Ico e.y (e.y+(j.s.Q:ℤ)*j.s.B)
      exact ⟨by omega,by omega⟩
    have host := (q.near_named (x:=x) (t:=u) f (warm.trans (le_self_add.trans after)) (date.2.trans last)
      ⟨by omega,by rw [add_mul]; omega⟩ mem).2 own
    exact q.near_none f cover (date.2.trans last) seen' row (fun g₀ => inside g₀.2) u
      ⟨warm.trans (le_self_add.trans after),le_rfl⟩ ⟨host.1,fun g => lt.ne (host.2.symm.trans g)⟩
  by_cases lee : e.LeeRight r (Fifteen.baseAt j.A ⟨x,u⟩)
  swap
  · exact two lt over edge lee at'
  have wide : (j.s.Q:ℤ)*j.s.B ≤ ((r.L:ℤ)+23)*j.s.B :=
    mul_le_mul_of_nonneg_right (by unfold Rims.length at short; omega) pos.le
  rw [add_mul] at wide
  have top : (r.R:ℤ)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  by_cases inside : e.y+(r.L:ℤ)*j.s.B ≤ x
  · refine q.near_side_right f init big short cover edge (by omega) lt lee.1 over seen' (date.2.trans last) lee.2.2
      warm after inside ?_ own
    rw [add_mul]
    omega
  have deep : 100*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have row : x ∈ Set.Ico e.y (e.y+(j.s.Q:ℤ)*j.M.B) := by
    change x ∈ Set.Ico e.y (e.y+(j.s.Q:ℤ)*j.s.B)
    exact ⟨by omega,by omega⟩
  have host := (q.near_named (x:=x) (t:=u) f (warm.trans (le_self_add.trans after)) (date.2.trans last)
    ⟨by omega,by rw [add_mul]; omega⟩ mem).2 own
  exact q.near_none f cover (date.2.trans last) seen' row (fun g₀ => inside g₀.1) u
    ⟨warm.trans (le_self_add.trans after),le_rfl⟩ ⟨host.1,fun g => lt.ne' (host.2.symm.trans g)⟩
end RecoveryWindow
end
end Gacs.Paper.Frontier.Stage

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15 Stage Stage.RecoveryWindow
open scoped Classical ENNReal
noncomputable section

/-- The input for openings at an end of the row, with no condition left on the far-side colonies. -/
def NearEndSide : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      ¬offRim e → ∃ r' : Rims j.s, e.Verge r' ∧ ∃ n < 1000, e.Still r' a v n ∧
        e.EndNear r' (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high) ∧
        ¬j.RimLate e.y (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high) ∧
        (r'.L = 0 ∨ r'.R = j.s.Q →
          j.EndTurned e.y r' (j.observeAt (slot j v n) r') (j.warmEnd (slot j v n) r'))

theorem near_end_calm_of_side (h : NearEndSide) : NearEndCalm := by
  intro g j init e req i v a b r rem tip dark off
  have paid := Stage.paid (Assembly.receiver.room g) j
  have q := rem.toUrgent
  have large := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  obtain ⟨r',shape,n,idx,still,near,lost,turned⟩ := h g j init e req rem tip dark off
  have some' : 1 ≤ r'.length := by
    by_contra none
    have empty : r'.R ≤ r'.L := by unfold Rims.length at none; omega
    obtain ⟨m,on,hit⟩ := rem.hitSite
    exact shape.clear m on (by omega) hit
  have start : v+35632*j.s.high ≤ Stage.RecoveryWindow.slot j v n+3700*j.s.high := by
    unfold Stage.RecoveryWindow.slot
    rw [add_assoc,add_assoc]
    refine add_le_add_right (le_trans ?_ le_self_add) _
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have stop : Stage.RecoveryWindow.slot j v (n+1)+3700*j.s.high ≤ v+60000000*j.s.high := by
    refine (add_le_add_left (slot_mono j v (show n+1 ≤ 1000 by omega)) _).trans ?_
    unfold Stage.RecoveryWindow.slot
    rw [show v+45490*j.s.high+((1000:ℕ):Time)*(54475*j.s.high)+3700*j.s.high = v+54524190*j.s.high by push_cast; ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  exact ⟨r',shape,n,idx,still,q.near_end_clear_side paid init large shape.short some' shape.clear start stop
    still.outside near,lost,turned⟩

theorem actual_of_end_side (one : LateL) (two : LongClocks) (a : NearLate) (b : NearBandLate)
    (b' : NearEndSide) (c : NearGaps) (d : NearEndSeams) (four : WideStrike) : actualOn ‹_› :=
  actual_of_end_calm one two a b (near_end_calm_of_side b') c d four
end
end Gacs.Paper.Frontier.GTargets
