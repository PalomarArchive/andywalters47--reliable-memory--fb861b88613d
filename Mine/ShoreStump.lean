module

public import Mine.ShoreCore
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

/-! Strikes wholly in the last 21 pitches at an end. If every hit keeps 3.9 pitches from that end, our end pitch is
unstruck, and colonies with their centre away from the end are excluded from the opening and from the sites beyond it. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {a b s t u v w T : Time} {i k n m N : ℕ} {x O : ℤ}
  {r : Rims j.s}
namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- `stub_left_all` for any opening whose first n pitches are unstruck and whose others are at most 21. -/
theorem stump_left (f : funded j.s) (cover : e.nearClear r) (one : 1 ≤ n) (tip : r.L ≤ n) (some' : n < r.R)
    (deep : r.R ≤ n+21) (small : r.R ≤ 60) (sound : ∀ k < n, ¬e.scar k) (low : O < e.y) (last : T ≤ v+60000000*j.s.high)
    (seen : e.planted r a T)
    (rim : ∀ x, e.y-j.s.B ≤ x → x < e.y → ∀ u ∈ Set.Icc (v+22*j.s.high) T, ¬belonging j.A O x u)
    : (∀ x, e.y ≤ x → x < e.y+(n:ℤ)*j.s.B → ∀ t ∈ Set.Icc (v+22*j.s.high) T, ¬belonging j.A O x t) ∧
      ∀ x, e.y ≤ x → x < e.y+(r.R:ℤ)*j.s.B → ∀ t ∈ Set.Icc (v+22*j.s.high+6596*j.s.high) T, ¬belonging j.A O x t := by
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have diff : O ≠ e.y := low.ne
  have wideQ : ((r.R:ℤ)+1)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have some₀ : ((n:ℤ)+1)*(j.s.B:ℤ) ≤ (r.R:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have one₀ : 1*(j.s.B:ℤ) ≤ (n:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have tip₀ : (r.L:ℤ)*(j.s.B:ℤ) ≤ (n:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have deep₀ : (r.R:ℤ)*j.s.B ≤ ((n:ℤ)+21)*(j.s.B:ℤ) := mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [add_mul] at some₀ deep₀
  rw [add_mul] at wideQ
  obtain ⟨l,hl⟩ : ∃ l, l = e.y+(n:ℤ)*j.s.B := ⟨_,rfl⟩
  have wall (y : ℤ) (loc : y ∈ Set.Ico l (e.y+(r.R:ℤ)*j.s.B)) (out : Gap15.near j.A y true ∉ Set.Ico l (e.y+(r.R:ℤ)*j.s.B))
      (u : Time) (hu : u ∈ Set.Icc (v+22*j.s.high) T) : ¬hosted j.A O (Gap15.near j.A y true) u := by
    intro h
    have step : Gap15.near j.A y true = y+j.s.B := rfl
    generalize Gap15.near j.A y true = Y at *
    rw [Set.mem_Ico] at loc out
    refine q.near_none f cover last seen ⟨by omega,?_⟩ ?_ u hu ⟨h.1,fun g => diff (h.2.symm.trans g)⟩
    · change Y < e.y+(j.s.Q:ℤ)*j.s.B
      omega
    intro g₀
    have : Y < e.y+(r.R:ℤ)*j.s.B := g₀.2
    omega
  obtain ⟨one,two⟩ := q.range_bar f true (O:=O) (lo:=l) (hi:=e.y+(r.R:ℤ)*j.s.B) (W:=Set.Ico e.y l) (T:=T)
    (by omega) (by rw [add_mul]; omega) (by omega) last (fun y h => ⟨by have := h.1; omega,by
      have := h.2; rw [add_mul]; omega⟩) wall
    (by
      intro y hy u h stuck
      have eq : y-index (atCell j.A ⟨y,u⟩).toHead*j.s.B = O := h.2
      have zero : index (atCell j.A ⟨y,u⟩).toHead = 0 := stuck
      rw [zero,zero_mul,sub_zero] at eq
      have := hy.1
      omega)
    (by
      intro y hy out
      have step : Gap15.near j.A y (!true) = y-j.s.B := rfl
      rw [Set.mem_Ico] at hy out ⊢
      omega)
    (by
      intro y hy
      have step : Gap15.near j.A y true = y+j.s.B := rfl
      rw [Set.mem_Ico] at hy
      rw [Set.mem_Ico,Set.mem_Ico]
      omega)
    (by
      intro y hy u hu mem
      have step : Gap15.near j.A y (!true) = y-j.s.B := rfl
      rw [Set.mem_Ico] at hy ⊢
      by_contra out
      exact rim _ (by omega) (by omega) u hu mem)
    (by
      intro y hy u hu h
      rw [Set.mem_Ico] at hy
      have rem₀ := Int.emod_nonneg (y-e.y) pos.ne'
      have rem₁ := Int.emod_lt_of_pos (y-e.y) pos
      have split₀ := Int.mul_ediv_add_emod (y-e.y) j.s.B
      have n₀ : 0 ≤ (y-e.y)/j.s.B := Int.ediv_nonneg (by omega) pos.le
      have n₁ : (y-e.y)/j.s.B < (n:ℤ) := (Int.ediv_lt_iff_lt_mul pos).mpr (by omega)
      obtain ⟨k,kc⟩ : ∃ k : ℕ, (k:ℤ) = (y-e.y)/j.s.B := ⟨_,Int.toNat_of_nonneg n₀⟩
      rw [←kc] at n₁ split₀
      rw [mul_comm] at split₀
      refine q.own_site (k:=k) f (by omega) (sound k (by omega)) ?_ ?_ hu.1 hu.2
        ⟨h.1,fun g => diff (h.2.symm.trans g)⟩
      · change e.y+(k:ℤ)*j.s.B ≤ y; omega
      · change y < e.y+(k:ℤ)*j.s.B+j.s.B; omega)
  refine ⟨fun x lo hi t ht => one x ⟨lo,by omega⟩ t ht,fun x lo hi t ht => ?_⟩
  by_cases left : x < l
  · exact one x ⟨lo,left⟩ t ⟨le_self_add.trans ht.1,ht.2⟩
  exact two x ⟨by omega,hi⟩ t ht

/-- The mirror statement: the pitches from n on are unstruck. -/
theorem stump_right (f : funded j.s) (cover : e.nearClear r) (one : n < j.s.Q) (tip : n ≤ r.R) (some' : r.L < n)
    (deep : n ≤ r.L+21) (small : j.s.Q ≤ r.L+60) (sound : ∀ k < j.s.Q, n ≤ k → ¬e.scar k) (high : e.y < O) (last : T ≤ v+60000000*j.s.high)
    (seen : e.planted r a T)
    (rim : ∀ x, e.y+(j.s.Q:ℤ)*j.s.B ≤ x → x < e.y+(j.s.Q:ℤ)*j.s.B+j.s.B →
      ∀ u ∈ Set.Icc (v+22*j.s.high) T, ¬belonging j.A O x u)
    : (∀ x, e.y+(n:ℤ)*j.s.B ≤ x → x < e.y+(j.s.Q:ℤ)*j.s.B → ∀ t ∈ Set.Icc (v+22*j.s.high) T,
        ¬belonging j.A O x t) ∧
      ∀ x, e.y+(r.L:ℤ)*j.s.B ≤ x → x < e.y+(j.s.Q:ℤ)*j.s.B → ∀ t ∈ Set.Icc (v+22*j.s.high+6596*j.s.high) T,
        ¬belonging j.A O x t := by
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have diff : O ≠ e.y := high.ne'
  have some₀ : ((r.L:ℤ)+1)*(j.s.B:ℤ) ≤ (n:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have base₀ : 1*(j.s.B:ℤ) ≤ (r.L:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have wideQ : ((n:ℤ)+1)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have tip₀ : (n:ℤ)*(j.s.B:ℤ) ≤ (r.R:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have deep₀ : (n:ℤ)*j.s.B ≤ ((r.L:ℤ)+21)*(j.s.B:ℤ) := mul_le_mul_of_nonneg_right (by omega) pos.le
  have room₀ : (j.s.Q:ℤ)*j.s.B ≤ ((r.L:ℤ)+60)*(j.s.B:ℤ) := mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [add_mul] at some₀ deep₀ wideQ room₀
  obtain ⟨l,hl⟩ : ∃ l, l = e.y+(r.L:ℤ)*j.s.B := ⟨_,rfl⟩
  obtain ⟨h₁,hh⟩ : ∃ h, h = e.y+(n:ℤ)*j.s.B := ⟨_,rfl⟩
  rw [←hl]
  have wall (y : ℤ) (loc : y ∈ Set.Ico l h₁) (out : Gap15.near j.A y false ∉ Set.Ico l h₁)
      (u : Time) (hu : u ∈ Set.Icc (v+22*j.s.high) T) : ¬hosted j.A O (Gap15.near j.A y false) u := by
    intro h
    have step : Gap15.near j.A y false = y-j.s.B := rfl
    generalize Gap15.near j.A y false = Y at *
    rw [Set.mem_Ico] at loc out
    refine q.near_none f cover last seen ⟨by omega,?_⟩ ?_ u hu ⟨h.1,fun g => diff (h.2.symm.trans g)⟩
    · change Y < e.y+(j.s.Q:ℤ)*j.s.B
      omega
    intro g₀
    have : e.y+(r.L:ℤ)*j.s.B ≤ Y := g₀.1
    omega
  obtain ⟨one,two⟩ := q.range_bar f false (O:=O) (lo:=l) (hi:=h₁) (W:=Set.Ico h₁ (e.y+(j.s.Q:ℤ)*j.s.B)) (T:=T)
    (by omega) (by rw [add_mul]; omega) (by omega) last (fun y h => ⟨by have := h.1; omega,by
      have := h.2; rw [add_mul]; omega⟩) wall
    (by
      intro y hy u h stuck
      have eq : y-index (atCell j.A ⟨y,u⟩).toHead*j.s.B = O := h.2
      have top : index (atCell j.A ⟨y,u⟩).toHead = (j.s.Q:ℤ)-1 := stuck
      rw [top,sub_mul,one_mul] at eq
      have := hy.2
      omega)
    (by
      intro y hy out
      have step : Gap15.near j.A y (!false) = y+j.s.B := rfl
      rw [Set.mem_Ico] at hy out ⊢
      omega)
    (by
      intro y hy
      have step : Gap15.near j.A y false = y-j.s.B := rfl
      rw [Set.mem_Ico] at hy
      rw [Set.mem_Ico,Set.mem_Ico]
      omega)
    (by
      intro y hy u hu mem
      have step : Gap15.near j.A y (!false) = y+j.s.B := rfl
      rw [Set.mem_Ico] at hy ⊢
      by_contra out
      exact rim _ (by omega) (by omega) u hu mem)
    (by
      intro y hy u hu h
      rw [Set.mem_Ico] at hy
      have rem₀ := Int.emod_nonneg (y-e.y) pos.ne'
      have rem₁ := Int.emod_lt_of_pos (y-e.y) pos
      have split₀ := Int.mul_ediv_add_emod (y-e.y) j.s.B
      have n₀ : (n:ℤ) ≤ (y-e.y)/j.s.B := (Int.le_ediv_iff_mul_le pos).mpr (by omega)
      have n₁ : (y-e.y)/j.s.B < j.s.Q := (Int.ediv_lt_iff_lt_mul pos).mpr (by omega)
      obtain ⟨k,kc⟩ : ∃ k : ℕ, (k:ℤ) = (y-e.y)/j.s.B := ⟨_,Int.toNat_of_nonneg (by omega)⟩
      rw [←kc] at n₀ n₁ split₀
      rw [mul_comm] at split₀
      refine q.own_site (k:=k) f (by omega) (sound k (by omega) (by omega)) ?_ ?_ hu.1 hu.2
        ⟨h.1,fun g => diff (h.2.symm.trans g)⟩
      · change e.y+(k:ℤ)*j.s.B ≤ y; omega
      · change y < e.y+(k:ℤ)*j.s.B+j.s.B; omega)
  refine ⟨fun x lo hi t ht => one x ⟨by omega,hi⟩ t ht,fun x lo hi t ht => ?_⟩
  by_cases right : h₁ ≤ x
  · exact one x ⟨right,hi⟩ t ⟨le_self_add.trans ht.1,ht.2⟩
  exact two x ⟨lo,by omega⟩ t ht

/-- `core_left_none` for such an opening. -/
theorem brim_left_none (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) (cover : e.nearClear r)
    (first : 1 ≤ N) (tip : r.L ≤ N) (some' : N < r.R) (deep' : r.R ≤ N+21) (small : r.R ≤ 60)
    (sound : ∀ k < N, ¬e.scar k) (apart : e.Apart true)
    (low : O < e.y) (over : e.y < O+(j.s.Q:ℤ)*j.s.B)
    (side : O+(center j.s+157)*j.s.B ≤ e.y ∨ e.y ≤ O+(center j.s-22)*j.s.B)
    (last : T ≤ v+60000000*j.s.high) (seen : e.planted r a T) (lo : e.y-3*(j.s.B:ℤ) ≤ x)
    (hi : x < e.y+(r.R:ℤ)*j.s.B) (ht : t ∈ Set.Icc (v+22*j.s.high+6596*j.s.high) T) : ¬belonging j.A O x t := by
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have center₀ : center j.s = (j.s.Q:ℤ)/2 := rfl
  have room : 1*(j.s.B:ℤ) ≤ (r.R:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have some₀ : 1*(j.s.B:ℤ) ≤ (N:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have clear : ¬e.scar (if true then 0 else j.s.Q-1) :=
    fun h => sound 0 (by omega) (by simpa using h)
  have base : Nineteen.place j.s e.y (if true then 0 else j.s.Q-1) = e.y := by simp [Nineteen.place]
  have rim (u : Time) (l : b ≤ u) (uT : u ≤ T) (y : ℤ) (y₀ : e.y-3*(j.s.B:ℤ) ≤ y) (y₁ : y < e.y) :
      ¬belonging j.A O y u := by
    rcases side with far|deep
    · have rem₀ := Int.emod_nonneg (e.y-O) pos.ne'
      have rem₁ := Int.emod_lt_of_pos (e.y-O) pos
      have split₀ := Int.mul_ediv_add_emod (e.y-O) j.s.B
      have n₀ : center j.s+157 ≤ (e.y-O)/j.s.B := (Int.le_ediv_iff_mul_le pos).mpr (by omega)
      have n₁ : (e.y-O)/j.s.B < j.s.Q := (Int.ediv_lt_iff_lt_mul pos).mpr (by omega)
      obtain ⟨n,nc⟩ : ∃ n : ℕ, (n:ℤ) = (e.y-O)/j.s.B := ⟨_,Int.toNat_of_nonneg (by omega)⟩
      rw [←nc] at n₀ n₁ split₀
      rw [mul_comm] at split₀
      refine q.edge_lee f init big (c:=true) (n:=n) low.ne' (by omega) ?_ (by simp only [ite_true]; omega) clear apart
        (by simp only [Beyond,ite_true]; omega) ?_ (l.trans le_self_add) (uT.trans last)
      · rw [base,abs_lt]; unfold Nineteen.place; omega
      rw [base,abs_le]; omega
    obtain ⟨n,n₀,n₁⟩ : ∃ n : ℕ, e.y ≤ O+(n:ℤ)*j.s.B ∧ O+(n:ℤ)*j.s.B < e.y+j.s.B := by
      have rem₀ := Int.emod_nonneg (O-e.y) pos.ne'
      have rem₁ := Int.emod_lt_of_pos (O-e.y) pos
      have split₀ := Int.mul_ediv_add_emod (O-e.y) j.s.B
      have neg : (O-e.y)/j.s.B < 0 := Int.ediv_neg_of_neg_of_pos (by omega) pos
      refine ⟨(-((O-e.y)/j.s.B)).toNat,?_⟩
      rw [Int.toNat_of_nonneg (by omega),neg_mul,mul_comm]
      omega
    have edge : (n:ℤ)+22 ≤ center j.s := by
      have : (n:ℤ)*j.s.B < (center j.s-22+1)*j.s.B := by rw [add_mul]; omega
      have := lt_of_mul_lt_mul_right this pos.le
      omega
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
    intro own
    obtain ⟨m,one,three,_,eq⟩ := spot y₀ y₁ own
    rw [eq] at own
    refine q.edge_none f init big (c:=true) low.ne' (by omega) (by rw [base]; exact n₀) (by rw [base]; exact n₁)
      (by simpa using edge) clear apart last ?_ (l.trans le_self_add) uT one (by omega) own
    intro u hu calm
    refine (q.stump_left f cover first tip some' deep' small sound low (hu.2.trans last)
      (fun k o z y => seen k o z ⟨y.1,y.2.trans hu.2⟩) ?_).1 _ n₀ (by omega) u
      ⟨(add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans hu.1,le_rfl⟩
    intro y y₀ y₁ w hw own
    obtain ⟨m,_,_,is,eq⟩ := spot (by omega) y₁ own
    rw [eq,is y₀] at own
    exact calm w hw own
  have early (u : Time) (h : v+22*j.s.high ≤ u) : b ≤ u := (q.land.drySide.le.trans le_self_add).trans h
  by_cases out : x < e.y
  · exact rim t (early t (le_self_add.trans ht.1)) ht.2 x lo out
  exact (q.stump_left f cover first tip some' deep' small sound low last seen
    (fun y y₀ y₁ w hw => rim w (early w hw.1) hw.2 y (by omega) y₁)).2 x (by omega) hi t ht

/-- `core_right_none` for such an opening. -/
theorem brim_right_none (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) (cover : e.nearClear r)
    (first : N < j.s.Q) (tip : N ≤ r.R) (some' : r.L < N) (deep' : N ≤ r.L+21) (small : j.s.Q ≤ r.L+60)
    (sound : ∀ k < j.s.Q, N ≤ k → ¬e.scar k) (apart : e.Apart false)
    (high : e.y < O) (over : O < e.y+(j.s.Q:ℤ)*j.s.B)
    (side : e.y+(j.s.Q:ℤ)*j.s.B ≤ O+(center j.s-156)*j.s.B ∨ O+(center j.s+22)*j.s.B ≤ e.y+((j.s.Q:ℤ)-1)*j.s.B)
    (last : T ≤ v+60000000*j.s.high) (seen : e.planted r a T) (lo : e.y+(r.L:ℤ)*j.s.B ≤ x)
    (hi : x < e.y+((j.s.Q:ℤ)+3)*j.s.B) (ht : t ∈ Set.Icc (v+22*j.s.high+6596*j.s.high) T) :
    ¬belonging j.A O x t := by
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have center₀ : center j.s = (j.s.Q:ℤ)/2 := rfl
  have room : ((r.L:ℤ)+1)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [add_mul] at room hi
  obtain ⟨E,hE⟩ : ∃ E, E = e.y+(j.s.Q:ℤ)*j.s.B-j.s.B := ⟨_,rfl⟩
  have some₀ : ((N:ℤ)+1)*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [add_mul] at some₀
  have clear : ¬e.scar (if false then 0 else j.s.Q-1) :=
    fun h => sound (j.s.Q-1) (by omega) (by omega) (by simpa using h)
  have base : Nineteen.place j.s e.y (if false then 0 else j.s.Q-1) = E := by
    simp only [Bool.false_eq_true,ite_false,Nineteen.place]
    rw [Nat.cast_sub (by omega : 1 ≤ j.s.Q),Nat.cast_one,sub_mul,one_mul,hE]
    ring
  obtain ⟨n,n₀,n₁⟩ : ∃ n : ℕ, E ≤ O+(n:ℤ)*j.s.B ∧ O+(n:ℤ)*j.s.B < E+j.s.B := by
    have rem₀ := Int.emod_nonneg (O-E) pos.ne'
    have rem₁ := Int.emod_lt_of_pos (O-E) pos
    have split₀ := Int.mul_ediv_add_emod (O-E) j.s.B
    have neg : (O-E)/j.s.B < 1 := (Int.ediv_lt_iff_lt_mul pos).mpr (by omega)
    refine ⟨(-((O-E)/j.s.B)).toNat,?_⟩
    rw [Int.toNat_of_nonneg (by omega),neg_mul,mul_comm]
    omega
  have on : n < j.s.Q := by
    have : (n:ℤ) < j.s.Q := lt_of_mul_lt_mul_right (a:=(j.s.B:ℤ)) (by omega) pos.le
    omega
  have rim (u : Time) (l : b ≤ u) (uT : u ≤ T) (y : ℤ) (y₀ : E+j.s.B ≤ y) (y₁ : y < E+4*j.s.B) :
      ¬belonging j.A O y u := by
    rcases side with far|deep
    · have edge : (n:ℤ)+156 ≤ center j.s := by
        have : (n:ℤ)*j.s.B < (center j.s-156+1)*j.s.B := by rw [add_mul]; omega
        have := lt_of_mul_lt_mul_right this pos.le
        omega
      refine q.edge_lee f init big (c:=false) (n:=n) high.ne on ?_ (by simpa using edge) clear apart
        (by simp only [Beyond,Bool.false_eq_true,ite_false]; omega) ?_ (l.trans le_self_add) (uT.trans last)
      · rw [base,abs_lt]; unfold Nineteen.place; omega
      rw [base,abs_le]; omega
    have edge : center j.s+22 ≤ (n:ℤ) := by
      rw [sub_mul,one_mul] at deep
      exact le_of_mul_le_mul_right (a:=(j.s.B:ℤ)) (by omega) pos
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
    intro own
    obtain ⟨m,one,three,_,eq⟩ := spot y₀ y₁ own
    rw [eq] at own
    refine q.edge_none f init big (c:=false) high.ne on (by rw [base]; exact n₀) (by rw [base]; exact n₁)
      (by simpa using edge) clear apart last ?_ (l.trans le_self_add) uT one (by omega) own
    intro u hu calm
    refine (q.stump_right f cover first tip some' deep' small sound high (hu.2.trans last)
      (fun k o z y => seen k o z ⟨y.1,y.2.trans hu.2⟩) ?_).1 _ (by change _ ≤ O+(n:ℤ)*j.s.B; omega)
      (by change O+(n:ℤ)*j.s.B < _; omega) u
      ⟨(add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans hu.1,le_rfl⟩
    intro y y₀ y₁ w hw own
    obtain ⟨m,_,_,is,eq⟩ := spot (by omega) (by omega) own
    rw [eq,is (by omega)] at own
    exact calm w hw own
  have early (u : Time) (h : v+22*j.s.high ≤ u) : b ≤ u := (q.land.drySide.le.trans le_self_add).trans h
  by_cases out : e.y+(j.s.Q:ℤ)*j.s.B ≤ x
  · exact rim t (early t (le_self_add.trans ht.1)) ht.2 x (by omega) (by omega)
  exact (q.stump_right f cover first tip some' deep' small sound high last seen
    (fun y y₀ y₁ w hw => rim w (early w hw.1) hw.2 y (by omega) (by omega))).2 x lo (by omega) t ht
end Urgent
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
