module

public import Mine.ShoreBar
public import Mine.ShoreEnd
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

/-! `Sole` for an opening that runs from an end of the row to the far edge of the scar. The struck pitches are its inner
21. The others stand for 140 dwells after the strike, and after that no overlapping colony can spread into them. -/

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

theorem hosted_top (h : hosted j.A O x t) : x ≤ O+((j.s.Q:ℤ)-1)*j.s.B := by
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have wide : (0:ℤ) < j.s.Q := by exact_mod_cast (by have := (stages j.s).1; omega : 0 < j.s.Q)
  have eq : x-((atCell j.A ⟨x,t⟩).addr.val % (j.s.Q:ℤ))*j.s.B = O := h.2
  have hi := Int.emod_lt_of_pos (atCell j.A ⟨x,t⟩).addr.val wide
  generalize (atCell j.A ⟨x,t⟩).addr.val % (j.s.Q:ℤ) = G at eq hi
  have : G*j.s.B ≤ ((j.s.Q:ℤ)-1)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  omega

namespace RecoveryWindow
variable {e : j.RecoveryWindow}
namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- Over a pitch that was not struck every letter is ours for 140 dwells after the strike. -/
theorem own_site (f : funded j.s) (on : k < j.s.Q) (clear : ¬e.scar k) (lo : Nineteen.place j.s e.y k ≤ x)
    (hi : x < Nineteen.place j.s e.y k+j.s.B) (day : v+22*j.s.high ≤ t) (last : t ≤ v+140*j.s.high) :
    ¬stray j.A e.y x t := by
  intro wrong
  have at' : a ≤ t := le_self_add.trans
    (q.land.near.le.trans (q.land.drySide.le.trans (le_self_add.trans day)))
  have stop : t ≤ e.v := last.trans (le_trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) q.room.le)
  have held : MemberRun j.A (Nineteen.place j.s e.y k) a t :=
    ⟨j.ground,at',fun w h => (le_total w b).elim (fun g => (q.live on clear).live w ⟨h.1,g⟩)
      (fun g => q.no_loss on clear g (h.2.trans last)),
      fun w h => q.tested on clear h.1 (h.2.trans stop)⟩
  have live : (j.A.F (j.A.h (Nineteen.place j.s e.y k) t)).kind.live := by
    rw [show (j.A.F _).kind = .member from held.live t ⟨at',le_rfl⟩];trivial
  have room := j.ground.regular.legal t _ _ (j.ground.letters _ live).1
    (j.ground.letters _ wrong.1).1
  dsimp only at room
  change x < Nineteen.place j.s e.y k+j.A.M.B at hi
  have eq : x = Nineteen.place j.s e.y k := by omega
  subst x
  have name := q.still_at f on held
  apply wrong.2
  change e.y+(k:ℤ)*j.s.B -
    ((j.markAt (Nineteen.place j.s e.y k) t).addr.val % (j.s.Q:ℤ))*j.s.B = e.y
  rw [name,Int.emod_eq_of_lt (by omega) (by omega),add_sub_cancel_right]

/-- `unhosted` and the pen with one full wall, on two adjoining ranges of sites next to our row. -/
theorem range_bar (f : funded j.s) (c : Bool) {lo hi : ℤ} {W : Set ℤ} (low : e.y-20*(j.s.B:ℤ) ≤ lo)
    (high : hi ≤ e.y+((j.s.Q:ℤ)+20)*j.s.B) (small : hi ≤ lo+21*(j.s.B:ℤ)) (last : T ≤ v+60000000*j.s.high)
    (near' : W ⊆ Set.Icc (e.y-20*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+20)*j.s.B))
    (full : ∀ x ∈ Set.Ico lo hi, Gap15.near j.A x c ∉ Set.Ico lo hi → ∀ u ∈ Set.Icc (v+22*j.s.high) T,
      ¬hosted j.A O (Gap15.near j.A x c) u)
    (stuck : ∀ x ∈ Set.Ico lo hi, ∀ u, hosted j.A O x u → ¬endCell (!c) (atCell j.A ⟨x,u⟩).toHead)
    (edge : ∀ x ∈ Set.Ico lo hi, Gap15.near j.A x (!c) ∉ Set.Ico lo hi → Gap15.near j.A x (!c) ∈ W)
    (next : ∀ x ∈ W, Gap15.near j.A x c ∈ W ∨ Gap15.near j.A x c ∈ Set.Ico lo hi)
    (back : ∀ x ∈ W, ∀ u ∈ Set.Icc (v+22*j.s.high) T, belonging j.A O (Gap15.near j.A x (!c)) u →
      Gap15.near j.A x (!c) ∈ W)
    (start : ∀ x ∈ W, ∀ u ∈ Set.Icc (v+22*j.s.high) (v+140*j.s.high), ¬hosted j.A O x u) :
    (∀ x ∈ W, ∀ t ∈ Set.Icc (v+22*j.s.high) T, ¬belonging j.A O x t) ∧
      ∀ x ∈ Set.Ico lo hi, ∀ t ∈ Set.Icc (v+22*j.s.high+6596*j.s.high) T, ¬belonging j.A O x t := by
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
  have by₁ (y : ℤ) (h : y ∈ Set.Icc (e.y-20*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+20)*j.s.B)) (c : Bool) :
      Gap15.near j.A y c ∈ Set.Icc (e.y-22*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+22)*j.s.B) := by
    rw [Set.mem_Icc,add_mul] at h ⊢
    have step : Gap15.near j.A y c = if c then y+j.s.B else y-j.s.B := rfl
    rw [step]
    cases c <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  have mid (y : ℤ) (h : y ∈ Set.Icc (e.y-20*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+20)*j.s.B)) :
      y ∈ Set.Icc (e.y-22*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+22)*j.s.B) := by
    rw [Set.mem_Icc,add_mul] at h ⊢; omega
  have inI (y : ℤ) (h : y ∈ Set.Ico lo hi) : y ∈ Set.Icc (e.y-20*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+20)*j.s.B) :=
    ⟨low.trans h.1,h.2.le.trans high⟩
  have seen (y : ℤ) (h : y ∈ Set.Icc (e.y-22*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+22)*j.s.B)) (z : Time)
      (l : v+20*j.s.high < z+j.s.high) (r₀ : z ≤ T) :
      Fifteen.tested j.A ⟨y,z⟩ ∧ guard j.A.M j.A.h y z true :=
    area.testedAt ready (wide y h) l (r₀.trans last)
  have col (y : ℤ) (h : y ∈ Set.Icc (e.y-20*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+20)*j.s.B)) (b : Time) (bT : b ≤ T) :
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
  have view (y : ℤ) (h : y ∈ W) (u : Time) (hu : u ∈ Set.Icc (v+22*j.s.high) T) : viewed j.A y u :=
    area.viewAt ready (wide _ (mid _ (near' h)))
      ⟨(le_self_add.trans hot.le).trans hu.1,hu.2.trans last⟩
  have bar (t : Time) (ht : t ∈ Set.Icc (v+22*j.s.high) T) (x : ℤ) (loc : x ∈ W) (bad : hosted j.A O x t) :
      ¬Seventeen.durable (atCell j.A ⟨x,t⟩) 40000 :=
    unhosted (f:=j.fields) (r:=c) (g:=v+140*j.s.high) (j.protocol f) j.orders big hot reach pen edge next back
      (fun y h => col y (near' h) T le_rfl) view start (by
        change v+22*j.s.high+46*j.s.high ≤ _
        rw [add_assoc,←add_mul]
        exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) ht.1 ht.2 loc bad
  have name (y : ℤ) (h : y ∈ Set.Icc (e.y-20*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+20)*j.s.B)) (t : Time)
      (ht : t ∈ Set.Icc (v+22*j.s.high) T) (own : belonging j.A O y t) : hosted j.A O y t :=
    (q.near_named f ht.1 (ht.2.trans last) (wide y (mid y h)) own.2).2 own
  constructor
  · intro x loc t ht mem
    exact bar t ht x loc (name x (near' loc) t ht mem) (.inl mem.2)
  intro x loc t ht mem
  have ht' : t ∈ Set.Icc (v+22*j.s.high) T := ⟨le_self_add.trans ht.1,ht.2⟩
  exact (pen T le_rfl fun y h out u hu => bar u hu _ (edge y h out)).cleared (actualPurge j) loc ht.1 ht.2
    (name x (inI x loc) t ht' mem) (.inl mem.2)

/-- Left end: the opening runs from pitch 0 to R, and the strike touches only its inner 21 pitches. If no member of
another colony stands within one pitch outside our end, none ever stands in the other pitches, and none is left in the
whole opening after 6596 dwells. -/
theorem stub_left_all (f : funded j.s) (cover : e.nearClear r) (edge : r.L = 0) (deep : 22 ≤ r.R)
    (tight : ∀ k < j.s.Q, e.scar k → r.R ≤ k+21) (diff : O ≠ e.y) (last : T ≤ v+60000000*j.s.high)
    (seen : e.planted r a T)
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
    refine q.near_none f cover last seen ⟨by omega,?_⟩ ?_ u hu ⟨h.1,fun g => diff (h.2.symm.trans g)⟩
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

/-- The second half of `stub_left_all`. -/
theorem stub_left (f : funded j.s) (cover : e.nearClear r) (edge : r.L = 0) (deep : 22 ≤ r.R)
    (tight : ∀ k < j.s.Q, e.scar k → r.R ≤ k+21) (diff : O ≠ e.y) (last : T ≤ v+60000000*j.s.high)
    (seen : e.planted r a T)
    (rim : ∀ x, e.y-j.s.B ≤ x → x < e.y → ∀ u ∈ Set.Icc (v+22*j.s.high) T, ¬belonging j.A O x u)
    (lo : e.y ≤ x) (hi : x < e.y+(r.R:ℤ)*j.s.B) (ht : t ∈ Set.Icc (v+22*j.s.high+6596*j.s.high) T) :
    ¬belonging j.A O x t :=
  (q.stub_left_all f cover edge deep tight diff last seen rim).2 x lo hi t ht

/-- Right end, the mirror statement. -/
theorem stub_right_all (f : funded j.s) (cover : e.nearClear r) (edge : r.R = j.s.Q) (deep : r.L+22 ≤ j.s.Q)
    (tight : ∀ k < j.s.Q, e.scar k → k < r.L+21) (diff : O ≠ e.y) (last : T ≤ v+60000000*j.s.high)
    (seen : e.planted r a T)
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
    refine q.near_none f cover last seen ⟨by omega,?_⟩ ?_ u hu ⟨h.1,fun g => diff (h.2.symm.trans g)⟩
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

/-- The second half of `stub_right_all`. -/
theorem stub_right (f : funded j.s) (cover : e.nearClear r) (edge : r.R = j.s.Q) (deep : r.L+22 ≤ j.s.Q)
    (tight : ∀ k < j.s.Q, e.scar k → k < r.L+21) (diff : O ≠ e.y) (last : T ≤ v+60000000*j.s.high)
    (seen : e.planted r a T)
    (rim : ∀ x, e.y+(j.s.Q:ℤ)*j.s.B ≤ x → x < e.y+(j.s.Q:ℤ)*j.s.B+j.s.B →
      ∀ u ∈ Set.Icc (v+22*j.s.high) T, ¬belonging j.A O x u)
    (lo : e.y+(r.L:ℤ)*j.s.B ≤ x) (hi : x < e.y+(j.s.Q:ℤ)*j.s.B)
    (ht : t ∈ Set.Icc (v+22*j.s.high+6596*j.s.high) T) : ¬belonging j.A O x t :=
  (q.stub_right_all f cover edge deep tight diff last seen rim).2 x lo hi t ht
end Urgent
end RecoveryWindow
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.stub_left
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.stub_right
