module

public import Mine.NearInner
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

/-! The refill at an opening that touches or nearly touches an end of the row. The pen of `Mine/NearPen` needs a
protected pitch on both sides, and beyond an end there is none. What is really used is only this: near the opening
every member belongs to our colony or to one whose body does not meet ours. A disjoint neighbour cannot offer us a
pitch, since the cell it would do it from is its own end cell. No marker rule and no settled wait is used. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x z o : ℤ} {i m n k : ℕ} {a b c g t u v w : Time} {r : Rims j.s}

/-- Every member within three pitches of the opening is ours or belongs to a colony with a body disjoint from ours. -/
def Swept (j : Stage p d) (o : ℤ) (r : Rims j.s) (a b : Time) : Prop :=
  ∀ t ∈ Set.Icc a b, ∀ n, r.L ≤ n → n < r.R → ∀ x, |x-Seventeen.baseAt j.A o n| ≤ 3*(j.s.B:ℤ) →
    member j.A x t → Fifteen.baseAt j.A ⟨x,t⟩ = o ∨ Fifteen.baseAt j.A ⟨x,t⟩+(j.s.Q:ℤ)*j.s.B ≤ o ∨
      o+(j.s.Q:ℤ)*j.s.B ≤ Fifteen.baseAt j.A ⟨x,t⟩

/-- The second cell of a disjoint right neighbour offered its missing first pitch and then withdrew the offer. -/
def RimLost (j : Stage p d) (o : ℤ) (a b : Time) : Prop :=
  ∃ z v t, o+((j.s.Q:ℤ)+1)*j.s.B ≤ z ∧ z < o+((j.s.Q:ℤ)+2)*j.s.B ∧ a ≤ v ∧ v < t ∧ t < v+2*j.s.high ∧ t ≤ b ∧
    canGive (j.portal.repair (j.h z v)) true ∧ (j.portal.repair (j.h z t)).wish false = .member ∧
    ¬canGive (j.portal.repair (j.h z t)) true

theorem Swept.shorter (h : j.Swept o r a b) (l : a ≤ c) (e : g ≤ b) : j.Swept o r c g :=
  fun t ht => h t ⟨l.trans ht.1,ht.2.trans e⟩

theorem near_outside_rear (way : r.rightward = false ∨ 2 ≤ r.L) (past : k ≤ n) :
    rearIndex r k n+1 < r.L ∨ r.R ≤ rearIndex r k n := by
  cases dir : r.rightward <;>
    simp only [rearIndex,Rims.behind,Rims.addr,dir,Bool.false_eq_true,ite_true,ite_false,Bool.true_eq_false,
      false_or,true_or] at way ⊢ <;> omega

/-- `far_backing` without room on the left when the donor comes from the right. -/
theorem near_far_backing (way : r.rightward = false ∨ 2 ≤ r.L) (len : r.length ≤ delta)
    (room : rounds j.A a r.length ≤ b)
    (outside : ∀ k, k+1 < j.s.Q → k+1 < r.L ∨ r.R ≤ k →
      ∀ t ∈ Set.Icc a b, j.heldPair x t k) :
    ∀ k, k < r.length → ∀ t, rounds j.A a k ≤ t → t ≤ rounds j.A a (k+1) →
      (r.behind k delta:ℤ) ≠ endAddr j.s (!r.rightward) → rearRow j.A x r k delta t := by
  intro k turn t start last inner
  have end' := last.trans ((earlier _ _ turn).trans room)
  have first : a ≤ t := le_self_add.trans start
  exact heldPair.rear_far turn inner (outside _ (rear_index_far (j:=j) turn inner)
    (near_outside_rear way (turn.le.trans len)) _ ⟨first,end'⟩)

/-- `paid_backing` without room on the left when the donor comes from the right. -/
theorem near_paid_backing (f : funded j.s) (safe : j.watchedRow x a b)
    (stay : Retained j.A x a b)
    (age : ∀ n, r.L ≤ n → n < r.R → Seventeen.young j.A (Seventeen.baseAt j.A x n) a b)
    (way : r.rightward = false ∨ 2 ≤ r.L)
    (room : rounds j.A a r.length ≤ b)
    (outside : ∀ k, k+1 < j.s.Q → k+1 < r.L ∨ r.R ≤ k →
      ∀ t ∈ Set.Icc a b, j.heldPair x t k)
    (owners : j.inherited x r a b) : j.backingAt x a r := by
  intro k turn seen gone t start last n short
  have end' := last.trans ((earlier _ _ turn).trans room)
  have first : a ≤ t := le_self_add.trans start
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have index := rear_index (j:=j) turn short
    refine heldPair.rear turn short ?_
    rcases le_or_gt k n with old|new
    · exact outside _ index (near_outside_rear way old) _ ⟨first,end'⟩
    have prior (m) (low : m < n) := ih m low (low.trans short)
    by_cases ready : j.priorPair x a t b (rearIndex r k n)
    · exact ready.paid f safe stay index end'
    refine owners k turn seen gone t start last n new short prior ?_ ready
    by_contra! none
    have full (m) (h : m ≤ n) :
        member j.A (Seventeen.baseAt j.A x (r.behind k m)) t := by
      cases m with
      | zero =>
        rw [show r.behind k 0 = r.addr k by simp [Rims.behind]]
        obtain ⟨u,au,ut,active⟩ := seen
        exact stay.stays _ (r.on_grid turn) u au ((ut.trans start).trans end')
          active t (ut.trans start) end'
      | succ m => exact (prior m h).2.1
    exact ready (.inl (rear_receipt f safe stay age turn gone start last end' new none full))

namespace RecoveryWindow
variable {e : j.RecoveryWindow}
namespace Urgent
variable (q : e.Urgent i v a b)
include q

theorem near_viewed (lo : e.y-2*(j.s.B:ℤ) ≤ x) (hi : x ≤ e.y+((j.s.Q:ℤ)+2)*j.s.B)
    (date : t ∈ Set.Icc (v+20*j.s.high) (v+60000000*j.s.high)) : viewed j.A x t := by
  have after : 2*j.A.M.P.upper ≤ v+20*j.s.high :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 20) zero_le) le_add_self
  exact (e.healing_area q.hit q.room).viewAt after ⟨lo,hi⟩ date

/-- A member near the row has a real address. -/
theorem near_address (f : funded j.s) (lo : e.y-2*(j.s.B:ℤ) ≤ x) (hi : x ≤ e.y+((j.s.Q:ℤ)+2)*j.s.B)
    (date : t ∈ Set.Icc (v+20*j.s.high) (v+60000000*j.s.high)) (mem : member j.A x t) :
    0 ≤ (j.A.F (j.h x t)).addr.val ∧ (j.A.F (j.h x t)).addr.val < (j.s.Q:ℤ) := by
  have live : (atCell j.A ⟨x,t⟩).kind.live := by
    rw [show (atCell j.A ⟨x,t⟩).kind = .member from mem]; trivial
  have warm : j.A.M.P.upper ≤ t := by
    refine le_trans ?_ date.1
    exact (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 20)).trans le_add_self
  obtain ⟨_,_,_,act⟩ := recent_input j.ground (q.near_viewed lo hi date) live warm
  have ok := (j.protocol f).table.place _ _ act live
  exact (inner_iff 0 _).mp ((Twelve.placed 0 _ ok).1 mem)

variable {q}
omit q in
theorem near_reach (on : n < j.s.Q) (near : |x-Seventeen.baseAt j.A e.y n| < 3*(j.s.B:ℤ)) :
    e.y-3*(j.s.B:ℤ) < x ∧ x < e.y+((j.s.Q:ℤ)+2)*j.s.B := by
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have low : 0 ≤ (n:ℤ)*j.s.B := by positivity
  have high : (n:ℤ)*j.s.B ≤ ((j.s.Q:ℤ)-1)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [abs_lt] at near
  change _ < x-(e.y+(n:ℤ)*j.s.B) ∧ x-(e.y+(n:ℤ)*j.s.B) < _ at near
  rw [sub_mul] at high
  rw [add_mul]
  omega

variable (q)
/-- A member on one of our pitches in the opening is aligned. -/
theorem swept_aligned (f : funded j.s) (clean : j.Swept e.y r g c) (l : r.L ≤ n) (h : n < r.R)
    (warm : v+20*j.s.high ≤ g) (last : c ≤ v+60000000*j.s.high) (date : t ∈ Set.Icc g c)
    (mem : member j.A (Seventeen.baseAt j.A e.y n) t) :
    (j.A.F (j.A.h (Seventeen.baseAt j.A e.y n) t)).addr.val = (n:ℤ) := by
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have on : n < j.s.Q := h.trans_le r.inside
  obtain ⟨lo,hi⟩ := near_reach (e:=e) (x:=Seventeen.baseAt j.A e.y n) on (by rw [sub_self,abs_zero]; omega)
  have low : 0 ≤ (n:ℤ)*j.s.B := by positivity
  have real := q.near_address f (by change _ ≤ e.y+(n:ℤ)*j.s.B; omega) hi.le ⟨warm.trans date.1,date.2.trans last⟩ mem
  have near := clean t date n l h _ (by rw [sub_self,abs_zero]; omega) mem
  change e.y+(n:ℤ)*j.s.B-(j.A.F (j.h _ t)).addr.val*j.s.B = e.y ∨
    e.y+(n:ℤ)*j.s.B-(j.A.F (j.h _ t)).addr.val*j.s.B+(j.s.Q:ℤ)*j.s.B ≤ e.y ∨
    e.y+(j.s.Q:ℤ)*j.s.B ≤ e.y+(n:ℤ)*j.s.B-(j.A.F (j.h _ t)).addr.val*j.s.B at near
  change (j.A.F (j.h _ t)).addr.val = _
  generalize (j.A.F (j.h (Seventeen.baseAt j.A e.y n) t)).addr.val = G at real near ⊢
  rcases near with ours|left|right
  · exact (mul_right_cancel₀ pos.ne' (by omega : (n:ℤ)*j.s.B = G*j.s.B)).symm
  · have : (G+1)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
    rw [add_mul] at this
    omega
  have one : 0 ≤ G*j.s.B := mul_nonneg real.1 pos.le
  have : ((n:ℤ)+1)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [add_mul] at this
  omega

/-- No member stands strictly between two of our pitches. -/
theorem swept_weak (f : funded j.s) (clean : j.Swept e.y r g c) (l : r.L ≤ n) (h : n < r.R) {side : Bool}
    (at₀ : Seventeen.strip (Seventeen.baseAt j.A e.y n) j.A.M.B side x)
    (warm : v+20*j.s.high ≤ g) (last : c ≤ v+60000000*j.s.high) (date : t ∈ Set.Icc g c) : ¬member j.A x t := by
  intro mem
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have on : n < j.s.Q := h.trans_le r.inside
  have rad : |x-Seventeen.baseAt j.A e.y n| < (j.s.B:ℤ) := Seventeen.strip_radius at₀
  have low : 0 ≤ (n:ℤ)*j.s.B := by positivity
  have top : ((n:ℤ)+1)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  obtain ⟨lo,hi⟩ := near_reach (e:=e) (x:=x) on (rad.trans (by omega))
  have spot : (side = true ∧ e.y+(n:ℤ)*j.s.B < x ∧ x < e.y+(n:ℤ)*j.s.B+j.s.B) ∨
      (side = false ∧ e.y+(n:ℤ)*j.s.B-j.s.B < x ∧ x < e.y+(n:ℤ)*j.s.B) := by
    cases side <;> simp only [Seventeen.strip,Bool.false_eq_true,ite_true,ite_false] at at₀
    · exact .inr ⟨rfl,at₀⟩
    exact .inl ⟨rfl,at₀⟩
  have real := q.near_address f (by omega) hi.le ⟨warm.trans date.1,date.2.trans last⟩ mem
  have near := clean t date n l h x (rad.le.trans (by omega)) mem
  change x-(j.A.F (j.h x t)).addr.val*j.s.B = e.y ∨ x-(j.A.F (j.h x t)).addr.val*j.s.B+(j.s.Q:ℤ)*j.s.B ≤ e.y ∨
    e.y+(j.s.Q:ℤ)*j.s.B ≤ x-(j.A.F (j.h x t)).addr.val*j.s.B at near
  generalize (j.A.F (j.h x t)).addr.val = G at real near
  have one : 0 ≤ G*j.s.B := mul_nonneg real.1 pos.le
  have cap : (G+1)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [add_mul] at top cap
  rcases near with ours|left|right
  · rcases spot with ⟨_,s₀,s₁⟩|⟨_,s₀,s₁⟩
    · have u₀ : (n:ℤ) < G := lt_of_mul_lt_mul_right (by omega : (n:ℤ)*j.s.B < G*j.s.B) pos.le
      have u₁ : G < (n:ℤ)+1 := lt_of_mul_lt_mul_right (by rw [add_mul]; omega : G*j.s.B < ((n:ℤ)+1)*j.s.B) pos.le
      omega
    have u₀ : G < (n:ℤ) := lt_of_mul_lt_mul_right (by omega : G*j.s.B < (n:ℤ)*j.s.B) pos.le
    have u₁ : (n:ℤ)-1 < G := lt_of_mul_lt_mul_right (by rw [sub_mul]; omega : ((n:ℤ)-1)*j.s.B < G*j.s.B) pos.le
    omega
  · omega
  omega

/-- A member that can offer one of our pitches from beside it stands on the next pitch. -/
theorem swept_next (f : funded j.s) (clean : j.Swept e.y r g c) (l : r.L ≤ n) (h : n < r.R) {side : Bool}
    (at₀ : Ten.nearSide j.A.M.B (Seventeen.baseAt j.A e.y n) side x)
    (warm : v+20*j.s.high ≤ g) (last : c ≤ v+60000000*j.s.high) (date : t ∈ Set.Icc g c)
    (mem : member j.A x t) (can : canGive (j.portal.repair (j.h x t)) side) :
    x = Ten.shift (Seventeen.baseAt j.A e.y n) side j.A.M.B := by
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have on : n < j.s.Q := h.trans_le r.inside
  have low : 0 ≤ (n:ℤ)*j.s.B := by positivity
  have top : ((n:ℤ)+1)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  have spot : (side = true ∧ e.y+(n:ℤ)*j.s.B < x ∧ x < e.y+(n:ℤ)*j.s.B+2*j.s.B) ∨
      (side = false ∧ e.y+(n:ℤ)*j.s.B-2*j.s.B < x ∧ x < e.y+(n:ℤ)*j.s.B) := by
    cases side <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_true,ite_false] at at₀
    · exact .inr ⟨rfl,at₀⟩
    exact .inl ⟨rfl,at₀⟩
  have rad : |x-Seventeen.baseAt j.A e.y n| < 2*(j.s.B:ℤ) := by
    change |x-(e.y+(n:ℤ)*j.s.B)| < _
    rw [abs_lt]
    omega
  obtain ⟨lo,hi⟩ := near_reach (e:=e) (x:=x) on (rad.trans (by omega))
  have real := q.near_address f (by omega) hi.le ⟨warm.trans date.1,date.2.trans last⟩ mem
  have near := clean t date n l h x (rad.le.trans (by omega)) mem
  have no : ¬endCell (!side) (j.A.F (j.h x t)).toHead := fun tip => can.2.1 (.inl ⟨mem,tip⟩)
  unfold endCell index at no
  change x-(j.A.F (j.h x t)).addr.val*j.s.B = e.y ∨ x-(j.A.F (j.h x t)).addr.val*j.s.B+(j.s.Q:ℤ)*j.s.B ≤ e.y ∨
    e.y+(j.s.Q:ℤ)*j.s.B ≤ x-(j.A.F (j.h x t)).addr.val*j.s.B at near
  generalize (j.A.F (j.h x t)).addr.val = G at real near no
  rw [Int.emod_eq_of_lt real.1 real.2] at no
  have one : 0 ≤ G*j.s.B := mul_nonneg real.1 pos.le
  rw [add_mul] at top
  change x = Ten.shift (e.y+(n:ℤ)*j.s.B) side j.s.B
  rcases spot with ⟨rfl,s₀,s₁⟩|⟨rfl,s₀,s₁⟩
  · simp only [Ten.shift,ite_true]
    simp only [endAddr,Bool.not_true,Bool.false_eq_true,ite_false] at no
    rcases near with ours|left|right
    · have u₀ : (n:ℤ) < G := lt_of_mul_lt_mul_right (by omega : (n:ℤ)*j.s.B < G*j.s.B) pos.le
      have u₁ : G < (n:ℤ)+2 := lt_of_mul_lt_mul_right (by rw [add_mul]; omega : G*j.s.B < ((n:ℤ)+2)*j.s.B) pos.le
      rw [show G = (n:ℤ)+1 by omega,add_mul] at ours
      omega
    · have cap : (G+1)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
      rw [add_mul] at cap
      omega
    have u₁ : G < 1 := lt_of_mul_lt_mul_right (by omega : G*j.s.B < 1*j.s.B) pos.le
    omega
  simp only [Ten.shift,Bool.false_eq_true,ite_false]
  simp only [endAddr,Bool.not_false,ite_true] at no
  have no' : ¬G = (j.s.Q:ℤ)-1 := no
  have cap' : G < (j.s.Q:ℤ) := real.2
  rcases near with ours|left|right
  · have u₀ : G < (n:ℤ) := lt_of_mul_lt_mul_right (by omega : G*j.s.B < (n:ℤ)*j.s.B) pos.le
    have u₁ : (n:ℤ)-2 < G := lt_of_mul_lt_mul_right (by rw [sub_mul]; omega : ((n:ℤ)-2)*j.s.B < G*j.s.B) pos.le
    rw [show G = (n:ℤ)-1 by omega,sub_mul] at ours
    omega
  · have u₁ : (j.s.Q:ℤ)-2 < G := lt_of_mul_lt_mul_right (by rw [sub_mul]; omega : ((j.s.Q:ℤ)-2)*j.s.B < G*j.s.B) pos.le
    omega
  omega
end Urgent
end RecoveryWindow
end
end Gacs.Paper.Frontier.Stage
