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
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {a b s t u v w T : Time} {i k n m : ℕ} {x O : ℤ}
  {r : Rims j.s}

namespace Urgent
variable (q : e.Urgent i v a b)
include q

theorem h_near_none (f : funded j.s) (cover : e.nearClear r)
    (last : t ≤ v+60000000*j.s.high) (seen : e.heldFlanks r a t)
    (body : x ∈ Set.Ico e.y (e.y+(j.s.Q:ℤ)*j.M.B)) (outside : x ∉ e.opening r) :
    ∀ u ∈ Set.Icc (v+22*j.s.high) t, ¬stray j.A e.y x u := by
  intro z date wrong
  obtain ⟨k,on,away,lo,hi⟩ := align_floor body outside
  have early : a ≤ z := le_self_add.trans
    (q.land.near.le.trans (q.land.drySide.le.trans (le_self_add.trans date.1)))
  have held := q.flank_run cover ⟨on,away⟩ ⟨early,date.2.trans (last.trans q.room.le)⟩
    (fun i g w d => seen i g w ⟨d.1,d.2.trans date.2⟩)
  have live : (j.A.F (j.A.h (Nineteen.place j.s e.y k) z)).kind.live := by
    rw [show (j.A.F _).kind = .member from held.live z ⟨early,le_rfl⟩];trivial
  have room := j.ground.regular.legal z _ _ (j.ground.letters _ live).1
    (j.ground.letters _ wrong.1).1
  dsimp only at room
  change x < Nineteen.place j.s e.y k+j.A.M.B at hi
  have eq : x = Nineteen.place j.s e.y k := by omega
  subst x
  have name := q.still_at f on held
  apply wrong.2
  change e.y+(k:ℤ)*j.s.B -
    ((j.markAt (Nineteen.place j.s e.y k) z).addr.val % (j.s.Q:ℤ))*j.s.B = e.y
  rw [name,Int.emod_eq_of_lt (by omega) (by omega),add_sub_cancel_right]


theorem h_stub_left_all (f : funded j.s) (cover : e.nearClear r) (edge : r.L = 0) (deep : 22 ≤ r.R)
    (tight : ∀ k < j.s.Q, e.scar k → r.R ≤ k+21) (diff : O ≠ e.y) (last : T ≤ v+60000000*j.s.high)
    (seen : e.heldFlanks r a T)
    (rim : ∀ x, e.y-j.s.B ≤ x → x < e.y → ∀ u ∈ Set.Icc (v+22*j.s.high) T, ¬belonging j.A O x u)
    : (∀ x, e.y ≤ x → x < e.y+(r.R:ℤ)*j.s.B-21*j.s.B → ∀ t ∈ Set.Icc (v+22*j.s.high) T, ¬belonging j.A O x t) ∧
      ∀ x, e.y ≤ x → x < e.y+(r.R:ℤ)*j.s.B → ∀ t ∈ Set.Icc (v+22*j.s.high+6596*j.s.high) T, ¬belonging j.A O x t := by
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have ends := r.ends
  unfold delta at ends
  have wideQ : ((r.R:ℤ)+1)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have some' : 22*(j.s.B:ℤ) ≤ (r.R:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [add_mul] at wideQ
  obtain ⟨l,hl⟩ : ∃ l, l = e.y+(r.R:ℤ)*j.s.B-21*j.s.B := ⟨_,rfl⟩
  have wall (y : ℤ) (loc : y ∈ Set.Ico l (e.y+(r.R:ℤ)*j.s.B)) (out : Gap15.near j.A y true ∉ Set.Ico l (e.y+(r.R:ℤ)*j.s.B))
      (u : Time) (hu : u ∈ Set.Icc (v+22*j.s.high) T) : ¬hosted j.A O (Gap15.near j.A y true) u := by
    intro h
    have step : Gap15.near j.A y true = y+j.s.B := rfl
    generalize Gap15.near j.A y true = Y at *
    rw [Set.mem_Ico] at loc out
    refine q.h_near_none f cover last seen ⟨by omega,?_⟩ ?_ u hu ⟨h.1,fun g => diff (h.2.symm.trans g)⟩
    · change Y < e.y+(j.s.Q:ℤ)*j.s.B
      omega
    intro g₀
    have : Y < e.y+(r.R:ℤ)*j.s.B := g₀.2
    omega
  by_cases inner : l ≤ O
  · have outer (x : ℤ) (lo : e.y ≤ x) (left : x < l) (t : Time) (ht : t ∈ Set.Icc (v+22*j.s.high) T) :
        ¬belonging j.A O x t := by
      intro mem
      have body := near_hosted_body ((q.near_named (x:=x) (t:=t) (O:=O) f ht.1 (ht.2.trans last)
        ⟨by omega,by rw [add_mul]; omega⟩ mem.2).2 mem)
      omega
    refine ⟨fun x lo hi => outer x lo (by omega),fun x lo hi t ht => ?_⟩
    by_cases left : x < l
    · exact outer x lo left t ⟨le_self_add.trans ht.1,ht.2⟩
    refine q.near_range_cleared f (O:=O) (lo:=l) (hi:=e.y+(r.R:ℤ)*j.s.B) (s:=v+22*j.s.high) (t:=t)
      (by omega) (by rw [add_mul]; omega) (by omega) le_rfl (ht.2.trans last) ?_ ⟨by omega,hi⟩
      ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans ht.1)
    intro y loc c out u hu h
    cases c
    · have step : Gap15.near j.A y false = y-j.s.B := rfl
      have body := (near_hosted_body h).1
      rw [Set.mem_Ico] at loc out
      omega
    exact wall y loc out u ⟨hu.1,hu.2.trans ht.2⟩ h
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
      have n₁ : (y-e.y)/j.s.B < (r.R:ℤ)-21 := (Int.ediv_lt_iff_lt_mul pos).mpr (by rw [sub_mul]; omega)
      obtain ⟨k,kc⟩ : ∃ k : ℕ, (k:ℤ) = (y-e.y)/j.s.B := ⟨_,Int.toNat_of_nonneg n₀⟩
      rw [←kc] at n₁ split₀
      rw [mul_comm] at split₀
      refine q.own_site (k:=k) f (by omega) (fun hit => by have := tight k (by omega) hit; omega) ?_ ?_ hu.1 hu.2
        ⟨h.1,fun g => diff (h.2.symm.trans g)⟩
      · change e.y+(k:ℤ)*j.s.B ≤ y; omega
      · change y < e.y+(k:ℤ)*j.s.B+j.s.B; omega)
  refine ⟨fun x lo hi t ht => one x ⟨lo,by omega⟩ t ht,fun x lo hi t ht => ?_⟩
  by_cases left : x < l
  · exact one x ⟨lo,left⟩ t ⟨le_self_add.trans ht.1,ht.2⟩
  exact two x ⟨by omega,hi⟩ t ht


theorem h_stub_left (f : funded j.s) (cover : e.nearClear r) (edge : r.L = 0) (deep : 22 ≤ r.R)
    (tight : ∀ k < j.s.Q, e.scar k → r.R ≤ k+21) (diff : O ≠ e.y) (last : T ≤ v+60000000*j.s.high)
    (seen : e.heldFlanks r a T)
    (rim : ∀ x, e.y-j.s.B ≤ x → x < e.y → ∀ u ∈ Set.Icc (v+22*j.s.high) T, ¬belonging j.A O x u)
    (lo : e.y ≤ x) (hi : x < e.y+(r.R:ℤ)*j.s.B) (ht : t ∈ Set.Icc (v+22*j.s.high+6596*j.s.high) T) :
    ¬belonging j.A O x t :=
  (q.h_stub_left_all f cover edge deep tight diff last seen rim).2 x lo hi t ht


theorem h_stub_right_all (f : funded j.s) (cover : e.nearClear r) (edge : r.R = j.s.Q) (deep : r.L+22 ≤ j.s.Q)
    (tight : ∀ k < j.s.Q, e.scar k → k < r.L+21) (diff : O ≠ e.y) (last : T ≤ v+60000000*j.s.high)
    (seen : e.heldFlanks r a T)
    (rim : ∀ x, e.y+(j.s.Q:ℤ)*j.s.B ≤ x → x < e.y+(j.s.Q:ℤ)*j.s.B+j.s.B →
      ∀ u ∈ Set.Icc (v+22*j.s.high) T, ¬belonging j.A O x u)
    : (∀ x, e.y+(r.L:ℤ)*j.s.B+21*j.s.B ≤ x → x < e.y+(j.s.Q:ℤ)*j.s.B → ∀ t ∈ Set.Icc (v+22*j.s.high) T,
        ¬belonging j.A O x t) ∧
      ∀ x, e.y+(r.L:ℤ)*j.s.B ≤ x → x < e.y+(j.s.Q:ℤ)*j.s.B → ∀ t ∈ Set.Icc (v+22*j.s.high+6596*j.s.high) T,
        ¬belonging j.A O x t := by
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have ends := r.ends
  unfold delta at ends
  have some' : 1*(j.s.B:ℤ) ≤ (r.L:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have wideQ : ((r.L:ℤ)+22)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [add_mul] at wideQ
  obtain ⟨l,hl⟩ : ∃ l, l = e.y+(r.L:ℤ)*j.s.B := ⟨_,rfl⟩
  obtain ⟨h₁,hh⟩ : ∃ h, h = l+21*j.s.B := ⟨_,rfl⟩
  rw [←hl]
  have wall (y : ℤ) (loc : y ∈ Set.Ico l h₁) (out : Gap15.near j.A y false ∉ Set.Ico l h₁)
      (u : Time) (hu : u ∈ Set.Icc (v+22*j.s.high) T) : ¬hosted j.A O (Gap15.near j.A y false) u := by
    intro h
    have step : Gap15.near j.A y false = y-j.s.B := rfl
    generalize Gap15.near j.A y false = Y at *
    rw [Set.mem_Ico] at loc out
    refine q.h_near_none f cover last seen ⟨by omega,?_⟩ ?_ u hu ⟨h.1,fun g => diff (h.2.symm.trans g)⟩
    · change Y < e.y+(j.s.Q:ℤ)*j.s.B
      omega
    intro g₀
    have : e.y+(r.L:ℤ)*j.s.B ≤ Y := g₀.1
    omega
  by_cases inner : O+((j.s.Q:ℤ)-1)*j.s.B < h₁
  · have outer (x : ℤ) (right : h₁ ≤ x) (hi : x < e.y+(j.s.Q:ℤ)*j.s.B) (t : Time)
        (ht : t ∈ Set.Icc (v+22*j.s.high) T) : ¬belonging j.A O x t := by
      intro mem
      have body := hosted_top ((q.near_named (x:=x) (t:=t) (O:=O) f ht.1 (ht.2.trans last)
        ⟨by omega,by rw [add_mul]; omega⟩ mem.2).2 mem)
      omega
    refine ⟨fun x lo hi => outer x (by omega) hi,fun x lo hi t ht => ?_⟩
    by_cases right : h₁ ≤ x
    · exact outer x right hi t ⟨le_self_add.trans ht.1,ht.2⟩
    refine q.near_range_cleared f (O:=O) (lo:=l) (hi:=h₁) (s:=v+22*j.s.high) (t:=t)
      (by omega) (by rw [add_mul]; omega) (by omega) le_rfl (ht.2.trans last) ?_ ⟨lo,by omega⟩
      ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans ht.1)
    intro y loc c out u hu h
    cases c
    · exact wall y loc out u ⟨hu.1,hu.2.trans ht.2⟩ h
    have step : Gap15.near j.A y true = y+j.s.B := rfl
    have body := hosted_top h
    rw [Set.mem_Ico] at loc out
    omega
  obtain ⟨one,two⟩ := q.range_bar f false (O:=O) (lo:=l) (hi:=h₁) (W:=Set.Ico h₁ (e.y+(j.s.Q:ℤ)*j.s.B)) (T:=T)
    (by omega) (by rw [add_mul]; omega) (by omega) last (fun y h => ⟨by have := h.1; omega,by
      have := h.2; rw [add_mul]; omega⟩) wall
    (by
      intro y hy u h stuck
      have eq : y-index (atCell j.A ⟨y,u⟩).toHead*j.s.B = O := h.2
      have top : index (atCell j.A ⟨y,u⟩).toHead = (j.s.Q:ℤ)-1 := stuck
      rw [top] at eq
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
      have n₀ : (r.L:ℤ)+21 ≤ (y-e.y)/j.s.B := (Int.le_ediv_iff_mul_le pos).mpr (by rw [add_mul]; omega)
      have n₁ : (y-e.y)/j.s.B < j.s.Q := (Int.ediv_lt_iff_lt_mul pos).mpr (by omega)
      obtain ⟨k,kc⟩ : ∃ k : ℕ, (k:ℤ) = (y-e.y)/j.s.B := ⟨_,Int.toNat_of_nonneg (by omega)⟩
      rw [←kc] at n₀ n₁ split₀
      rw [mul_comm] at split₀
      refine q.own_site (k:=k) f (by omega) (fun hit => by have := tight k (by omega) hit; omega) ?_ ?_ hu.1 hu.2
        ⟨h.1,fun g => diff (h.2.symm.trans g)⟩
      · change e.y+(k:ℤ)*j.s.B ≤ y; omega
      · change y < e.y+(k:ℤ)*j.s.B+j.s.B; omega)
  refine ⟨fun x lo hi t ht => one x ⟨by omega,hi⟩ t ht,fun x lo hi t ht => ?_⟩
  by_cases right : h₁ ≤ x
  · exact one x ⟨right,hi⟩ t ⟨le_self_add.trans ht.1,ht.2⟩
  exact two x ⟨lo,by omega⟩ t ht


theorem h_stub_right (f : funded j.s) (cover : e.nearClear r) (edge : r.R = j.s.Q) (deep : r.L+22 ≤ j.s.Q)
    (tight : ∀ k < j.s.Q, e.scar k → k < r.L+21) (diff : O ≠ e.y) (last : T ≤ v+60000000*j.s.high)
    (seen : e.heldFlanks r a T)
    (rim : ∀ x, e.y+(j.s.Q:ℤ)*j.s.B ≤ x → x < e.y+(j.s.Q:ℤ)*j.s.B+j.s.B →
      ∀ u ∈ Set.Icc (v+22*j.s.high) T, ¬belonging j.A O x u)
    (lo : e.y+(r.L:ℤ)*j.s.B ≤ x) (hi : x < e.y+(j.s.Q:ℤ)*j.s.B)
    (ht : t ∈ Set.Icc (v+22*j.s.high+6596*j.s.high) T) : ¬belonging j.A O x t :=
  (q.h_stub_right_all f cover edge deep tight diff last seen rim).2 x lo hi t ht

theorem h_sole_of_over (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) (cover : e.nearClear r)
    (tip : r.L = 0 ∨ r.R = j.s.Q) (deep : 22 ≤ r.length) (snug : e.Snug r)
    (first : v+22*j.s.high+6596*j.s.high ≤ s) (last : T ≤ v+60000000*j.s.high) (seen : e.heldFlanks r a T)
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
    · refine q.h_stub_left f cover atL (by omega) (snug.1 atL) diff last seen ?_ y₀ cap day' own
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
  · refine q.h_stub_right f cover atR (by omega) (snug.2 atR) diff last seen ?_ cap y₁ day' own
    intro y y₂ y₃ u hu mem'
    rcases lt_or_gt_of_ne diff with lt|gt
    · have := (name y (by omega) (by omega) u hu mem').2
      omega
    exact q.far_right_none f init big gt left (far gt) y₂ (by omega) ⟨hu.1,hu.2.trans last⟩ mem'
  exact q.far_right_none f init big (by omega) left (far (by omega)) (by omega) (by omega) day own

theorem h_sole_swept (f : funded j.s) (cover : e.nearClear r) (first : v+5654*j.s.high ≤ s)
    (last : t ≤ v+60000000*j.s.high) (seen : e.heldFlanks r a t) (sole : e.Sole r s t) : j.Swept e.y r s t := by
  intro u date n l h x near mem
  by_cases side : x ∈ Set.Ico e.y (e.y+(j.s.Q:ℤ)*j.s.B) → x ∈ e.opening r
  · exact sole u date n l h x near side mem
  push Not at side
  obtain ⟨row,loc⟩ := side
  have on : n < j.s.Q := h.trans_le r.inside
  have warm : v+22*j.s.high ≤ u :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans (first.trans date.1)
  have day : u ∈ Set.Icc (v+20*j.s.high) (v+60000000*j.s.high) :=
    ⟨(add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans warm,date.2.trans last⟩
  have live : (atCell j.A ⟨x,u⟩).kind.live := by
    rw [show (atCell j.A ⟨x,u⟩).kind = .member from mem]; trivial
  change |x-(e.y+(n:ℤ)*j.s.B)| ≤ _ at near
  rw [abs_le] at near
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have low : 0 ≤ (n:ℤ)*j.s.B := by positivity
  have high : ((n:ℤ)+1)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [add_mul] at high
  have after : 2*j.A.M.P.upper ≤ v+20*j.s.high :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 20) zero_le) le_add_self
  have view : viewed j.A x u := (near_area (by have := q.core.size; omega) q.hit q.room).viewAt after (by
    change x ∈ Set.Icc (e.y-40*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+40)*j.s.B)
    rw [Set.mem_Icc,add_mul]
    omega) day
  have hosts : hosted j.A (Fifteen.baseAt j.A ⟨x,u⟩) x u := by
    obtain ⟨_,_,_,act⟩ := recent_input j.ground view live
      ((le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 20)).trans (le_add_self.trans day.1))
    exact ⟨live,(Twelve.placed x _ ((j.protocol f).table.place _ _ act live)).1 mem⟩
  left
  by_contra ne
  exact q.h_near_none f cover last seen row loc u ⟨warm,date.2⟩ ⟨hosts.1,fun h => ne (hosts.2.symm.trans h)⟩


theorem h_back_left (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) (cover : e.nearClear r)
    (tip : r.L = 0) (wide : 22 ≤ r.R) (tight : ∀ k < j.s.Q, e.scar k → r.R ≤ k+21) (apart : e.Apart true)
    (low : O < e.y) (over : e.y < O+(j.s.Q:ℤ)*j.s.B)
    (history : e.CenterBandPast b)
    (last : T ≤ v+60000000*j.s.high) (seen : e.heldFlanks r a T) (lo : e.y-3*(j.s.B:ℤ) ≤ x)
    (hi : x < e.y+(r.R:ℤ)*j.s.B) (ht : t ∈ Set.Icc (v+22*j.s.high+6596*j.s.high) T) : ¬belonging j.A O x t := by
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have center₀ : center j.s = (j.s.Q:ℤ)/2 := rfl
  have room : 22*(j.s.B:ℤ) ≤ (r.R:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have clear : ¬e.scar (if true then 0 else j.s.Q-1) :=
    fun h => by have := tight 0 (by omega) (by simpa using h); omega
  have base : Nineteen.place j.s e.y (if true then 0 else j.s.Q-1) = e.y := by simp [Nineteen.place]
  have rim (u : Time) (l : b ≤ u) (uT : u ≤ T) (y : ℤ) (y₀ : e.y-3*(j.s.B:ℤ) ≤ y) (y₁ : y < e.y) :
      ¬belonging j.A O y u := by
    by_cases far : O+(center j.s+78)*j.s.B ≤ e.y
    · have rem₀ := Int.emod_nonneg (e.y-O) pos.ne'
      have rem₁ := Int.emod_lt_of_pos (e.y-O) pos
      have split₀ := Int.mul_ediv_add_emod (e.y-O) j.s.B
      have n₀ : center j.s+78 ≤ (e.y-O)/j.s.B := (Int.le_ediv_iff_mul_le pos).mpr (by omega)
      have n₁ : (e.y-O)/j.s.B < j.s.Q := (Int.ediv_lt_iff_lt_mul pos).mpr (by omega)
      obtain ⟨n,nc⟩ : ∃ n : ℕ, (n:ℤ) = (e.y-O)/j.s.B := ⟨_,Int.toNat_of_nonneg (by omega)⟩
      rw [←nc] at n₀ n₁ split₀
      rw [mul_comm] at split₀
      refine q.slim_lee f init big (c:=true) (n:=n) low.ne' (by omega) ?_ (by simp only [ite_true]; omega) clear apart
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
    have edge : (n:ℤ) ≤ center j.s+78 := by
      have : (n:ℤ)*j.s.B < (center j.s+78+1)*j.s.B := by rw [add_mul]; omega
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
    refine q.wide_none f init big (c:=true) low.ne' (by omega) (by rw [base]; exact n₀) (by rw [base]; exact n₁)
      (by simpa using edge) history clear apart last ?_ (l.trans le_self_add) uT one (by omega) own
    intro u hu calm
    refine (q.h_stub_left_all f cover tip wide tight low.ne (hu.2.trans last)
      (fun k o z y => seen k o z ⟨y.1,y.2.trans hu.2⟩) ?_).1 _ n₀ (by omega) u
      ⟨(add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans hu.1,le_rfl⟩
    intro y y₀ y₁ w hw own
    obtain ⟨m,_,_,is,eq⟩ := spot (by omega) y₁ own
    rw [eq,is y₀] at own
    exact calm w hw own
  have early (u : Time) (h : v+22*j.s.high ≤ u) : b ≤ u := (q.land.drySide.le.trans le_self_add).trans h
  by_cases out : x < e.y
  · exact rim t (early t (le_self_add.trans ht.1)) ht.2 x lo out
  exact q.h_stub_left f cover tip wide tight low.ne last seen
    (fun y y₀ y₁ w hw => rim w (early w hw.1) hw.2 y (by omega) y₁) (by omega) hi ht

theorem h_back_right (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) (cover : e.nearClear r)
    (tip : r.R = j.s.Q) (wide : r.L+22 ≤ j.s.Q) (tight : ∀ k < j.s.Q, e.scar k → k < r.L+21) (apart : e.Apart false)
    (high : e.y < O) (over : O < e.y+(j.s.Q:ℤ)*j.s.B)
    (history : e.CenterBandPast b)
    (last : T ≤ v+60000000*j.s.high) (seen : e.heldFlanks r a T) (lo : e.y+(r.L:ℤ)*j.s.B ≤ x)
    (hi : x < e.y+((j.s.Q:ℤ)+3)*j.s.B) (ht : t ∈ Set.Icc (v+22*j.s.high+6596*j.s.high) T) :
    ¬belonging j.A O x t := by
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have center₀ : center j.s = (j.s.Q:ℤ)/2 := rfl
  have room : ((r.L:ℤ)+22)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [add_mul] at room hi
  obtain ⟨E,hE⟩ : ∃ E, E = e.y+(j.s.Q:ℤ)*j.s.B-j.s.B := ⟨_,rfl⟩
  have clear : ¬e.scar (if false then 0 else j.s.Q-1) :=
    fun h => by have := tight (j.s.Q-1) (by omega) (by simpa using h); omega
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
    by_cases far : e.y+(j.s.Q:ℤ)*j.s.B ≤ O+(center j.s-77)*j.s.B
    · have edge : (n:ℤ)+77 ≤ center j.s := by
        have : (n:ℤ)*j.s.B < (center j.s-77+1)*j.s.B := by rw [add_mul]; omega
        have := lt_of_mul_lt_mul_right this pos.le
        omega
      refine q.slim_lee f init big (c:=false) (n:=n) high.ne on ?_ (by simpa using edge) clear apart
        (by simp only [Beyond,Bool.false_eq_true,ite_false]; omega) ?_ (l.trans le_self_add) (uT.trans last)
      · rw [base,abs_lt]; unfold Nineteen.place; omega
      rw [base,abs_le]; omega
    have edge : center j.s ≤ (n:ℤ)+78 := by
      have : (center j.s-78)*j.s.B < (n:ℤ)*j.s.B := by rw [show center j.s-78=(center j.s-77)-1 by omega,sub_mul,one_mul]; rw [hE] at n₀; omega
      have := lt_of_mul_lt_mul_right this pos.le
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
    intro own
    obtain ⟨m,one,three,_,eq⟩ := spot y₀ y₁ own
    rw [eq] at own
    refine q.wide_none f init big (c:=false) high.ne on (by rw [base]; exact n₀) (by rw [base]; exact n₁)
      (by simpa using edge) history clear apart last ?_ (l.trans le_self_add) uT one (by omega) own
    intro u hu calm
    refine (q.h_stub_right_all f cover tip wide tight high.ne' (hu.2.trans last)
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
  exact q.h_stub_right f cover tip wide tight high.ne' last seen
    (fun y y₀ y₁ w hw => rim w (early w hw.1) hw.2 y (by omega) (by omega)) lo (by omega) ht


theorem h_over_from_past (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) (cover : e.nearClear r)
    (deep : 22 ≤ r.length) (snug : e.Snug r) (left : e.Apart true) (right : e.Apart false)
    (first : v+22*j.s.high+6596*j.s.high ≤ s) (last : T ≤ v+60000000*j.s.high) (seen : e.heldFlanks r a T)
    (history : e.CenterBandPast b) : e.EndOver r s T := by
  intro t ht x mem
  have day : t ∈ Set.Icc (v+22*j.s.high+6596*j.s.high) T := ⟨first.trans ht.1,ht.2⟩
  have inside := r.inside
  unfold Rims.length at deep
  constructor
  · intro tip low over _ place
    exact q.h_back_left f init big cover tip (by omega) (snug.1 tip) left low over history last seen
      place.1 place.2 day ⟨rfl,mem⟩
  intro tip high over _ place
  exact q.h_back_right f init big cover tip (by omega) (snug.2 tip) right high over history last seen
    place.1 place.2 day ⟨rfl,mem⟩

end Urgent
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
