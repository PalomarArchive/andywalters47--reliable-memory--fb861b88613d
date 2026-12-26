module

public import Mine.NearHostPen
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

/-! `Swept` near an end, reduced to colonies that cover our struck end pitch. Every other foreign colony that meets our
row has a wall on both sides of the opening: a standing pitch of ours, or its own first or last cell. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x z o O : ℤ} {i m n k : ℕ} {a b c g s t u v w : Time} {r : Rims j.s}

/-- A live letter on the lattice of O lies in the body of O. -/
theorem near_hosted_body (h : hosted j.A O x t) : O ≤ x ∧ x < O+(j.s.Q:ℤ)*j.s.B := by
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have wide : (0:ℤ) < j.s.Q := by exact_mod_cast (by have := (stages j.s).1; omega : 0 < j.s.Q)
  have eq : x-((atCell j.A ⟨x,t⟩).addr.val % (j.s.Q:ℤ))*j.s.B = O := h.2
  have lo := Int.emod_nonneg (atCell j.A ⟨x,t⟩).addr.val wide.ne'
  have hi := Int.emod_lt_of_pos (atCell j.A ⟨x,t⟩).addr.val wide
  generalize (atCell j.A ⟨x,t⟩).addr.val % (j.s.Q:ℤ) = G at eq lo hi
  have a₀ := mul_nonneg lo pos.le
  have b₀ : (G+1)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [add_mul] at b₀
  omega

/-- No member near the opening belongs to a colony that covers our end pitch, at an end the opening is close to.
Where the end pitch itself is not struck, only sites beyond the end count. -/
def EndClear (j : Stage p d) (o : ℤ) (r : Rims j.s) (a b : Time) : Prop :=
  ∀ t ∈ Set.Icc a b, ∀ n, r.L ≤ n → n < r.R → ∀ x, |x-Seventeen.baseAt j.A o n| ≤ 3*(j.s.B:ℤ) →
    member j.A x t →
    (Fifteen.baseAt j.A ⟨x,t⟩ < o → o < Fifteen.baseAt j.A ⟨x,t⟩+(j.s.Q:ℤ)*j.s.B → r.L ≤ 2 →
      ¬(r.L = 0 ∨ x < o)) ∧
    (o < Fifteen.baseAt j.A ⟨x,t⟩ → Fifteen.baseAt j.A ⟨x,t⟩ < o+(j.s.Q:ℤ)*j.s.B → j.s.Q ≤ r.R+2 →
      ¬(r.R = j.s.Q ∨ o+(j.s.Q:ℤ)*j.s.B ≤ x))

namespace RecoveryWindow
variable {e : j.RecoveryWindow}
/-- `healing_area` with 40 sites beyond each end in place of 2. -/
theorem near_area (size : 4000 ≤ j.s.Q) (hit : e.impact v) (length : v+60000000*j.s.high < e.v) :
    clearArea j.A (e.y-40*j.M.B) (e.y+((j.s.Q:ℤ)+40)*j.M.B)
      (v+20*j.s.high) (v+60000000*j.s.high) := by
  intro y t lo hi late finish bad
  have width : 4000*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)
  have site : y ∈ Ten.I j.s.next.B e.y false := by
    change 10*(e.y-40*j.s.B)-31*j.s.B ≤ 10*y at lo
    change 10*y < 10*(e.y+((j.s.Q:ℤ)+40)*j.s.B)+41*j.s.B at hi
    rw [Ten.in_I,(limits j.s).1,Nat.cast_mul]
    simp only [Bool.false_eq_true,ite_false]
    rw [add_mul] at hi
    omega
  change v+20*j.s.high < t+5*j.s.high at late
  have far : v+15*j.s.high < t := by
    suffices v+15*j.s.high+5*j.s.high < t+5*j.s.high from lt_of_add_lt_add_right this
    rwa [add_assoc,←add_mul,show (15:Time)+5=20 by norm_num]
  have within : Ten.active j.s.next.high e.a t := by
    have left := hit.1.trans (le_self_add.trans_lt far)
    exact ⟨e.early t (left.trans_le le_self_add),
      finish.trans ((add_le_add_left length.le _).trans e.stop)⟩
  exact far.not_ge (e.close_by hit ⟨y,site,within,bad⟩).2.le

namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- The pen for one foreign colony that does not cover a struck end pitch. -/
def host_pen (f : funded j.s) (short : r.length ≤ 21) (cover : e.nearClear r)
    (last : t ≤ v+60000000*j.s.high) (seen : e.planted r a t) (diff : O ≠ e.y)
    (left : O < e.y → 0 < r.L) (right : e.y < O → r.R < j.s.Q) :
    HostPen j.fields (e.opening r) O (v+20*j.s.high) (v+22*j.s.high) t := by
  let lo := Nineteen.place j.s e.y r.L
  let hi := Nineteen.place j.s e.y r.R
  have pos : 0 < (j.M.B:ℤ) := by exact_mod_cast j.M.width
  have top : hi ≤ e.y+(j.s.Q:ℤ)*j.M.B :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast r.inside) (by positivity)) _
  have small : hi ≤ lo+(delta:ℤ)*j.M.B := by
    unfold Rims.length at short
    have le := r.le
    unfold hi lo Nineteen.place delta
    rw [show j.s.B=j.M.B from rfl,add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by omega) (by positivity)) _
  have S := q.scanner f (l:=lo) (r:=hi) (le_add_of_nonneg_right (by positivity)) top small
  have body (x : ℤ) (loc : x ∈ e.opening r) : x ∈ Set.Ico e.y (e.y+(j.s.Q:ℤ)*j.M.B) :=
    ⟨(le_add_of_nonneg_right (by positivity : (0:ℤ) ≤ (r.L:ℤ)*j.s.B)).trans loc.1,loc.2.trans_le top⟩
  have beside (x : ℤ) (loc : x ∈ e.opening r) (c : Bool) :
      Gap15.near j.A x c ∈ Set.Ico (e.y-j.M.B) (e.y+(j.s.Q:ℤ)*j.M.B+j.M.B) := by
    have h := body x loc
    unfold Gap15.near Ten.shift
    rw [show j.A.M.B = j.M.B from rfl]
    rw [Set.mem_Ico] at h ⊢
    cases c <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  have inspect (x : ℤ) (loc : x ∈ Set.Ico (e.y-j.M.B) (e.y+(j.s.Q:ℤ)*j.M.B+j.M.B)) :=
    q.search_area (l:=e.y) (h:=e.y+(j.s.Q:ℤ)*j.M.B) le_rfl le_rfl (x:=x) loc
  refine ⟨⟨⟨⟨S.ground,S.short,fun y m w s z => S.survey y m w s (z.trans last)⟩,
      fun y m => (S.margin y m).narrow le_rfl last⟩,S.work,S.strict,S.germ,S.width,S.ratio,S.room⟩,
    ?_,?_,fun x loc => (inspect x ?_).1.short last,
    fun x loc c w z => (inspect _ (beside x loc c)).2 w ⟨z.1,z.2.trans last⟩,?_⟩
  · change v+20*j.s.high+j.s.high < v+22*j.s.high
    rw [add_assoc,←add_one_mul]
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num)
      (j.M.P.pos.trans_le j.M.P.ordered)) _
  · refine last.trans (add_le_add le_self_add ?_)
    unfold Locus.reachSpan
    have bound := q.core.size
    exact mul_le_mul_of_nonneg_right (by
      have s₀ : (6:Time) ≤ j.s.Q := by exact_mod_cast (show 6 ≤ j.s.Q by omega)
      exact le_trans (by norm_num : (60000000:Time) ≤ 10000000*6)
        (mul_le_mul_of_nonneg_left s₀ (by norm_num))) zero_le
  · have h := body x loc
    rw [Set.mem_Ico] at h ⊢
    omega
  intro x loc c out u date bad
  have reach := near_hosted_body bad
  change O ≤ Gap15.near j.A x c ∧ Gap15.near j.A x c < O+(j.s.Q:ℤ)*j.M.B at reach
  by_cases row : Gap15.near j.A x c ∈ Set.Ico e.y (e.y+(j.s.Q:ℤ)*j.M.B)
  · exact q.near_none f cover last seen row out u date ⟨bad.1,fun h => diff (bad.2.symm.trans h)⟩
  have lo₀ : e.y+(r.L:ℤ)*j.M.B ≤ x := loc.1
  have hi₀ : x < e.y+(r.R:ℤ)*j.M.B := loc.2
  have step : Gap15.near j.A x c = if c then x+j.M.B else x-j.M.B := rfl
  rw [step] at reach row
  rw [Set.mem_Ico] at row
  rcases lt_or_gt_of_ne diff with low|high
  · have one : 1*(j.M.B:ℤ) ≤ (r.L:ℤ)*j.M.B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast left low) pos.le
    cases c <;> simp only [Bool.false_eq_true,ite_false,ite_true] at reach row <;> omega
  have one : ((r.R:ℤ)+1)*j.M.B ≤ (j.s.Q:ℤ)*j.M.B :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast right high) pos.le
  rw [add_mul] at one
  cases c <;> simp only [Bool.false_eq_true,ite_false,ite_true] at reach row <;> omega

/-- From 5654 dwells after the last hit, only colonies covering a struck end pitch can still spoil the opening. -/
theorem near_swept (f : funded j.s) (short : r.length ≤ 21) (cover : e.nearClear r)
    (first : v+5654*j.s.high ≤ s) (last : t ≤ v+60000000*j.s.high) (seen : e.planted r a t)
    (clear : j.EndClear e.y r s t) : j.Swept e.y r s t := by
  intro u date n l h x near mem
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have on : n < j.s.Q := h.trans_le r.inside
  have warm : v+22*j.s.high+5632*j.s.high ≤ u := by
    rw [add_assoc,←add_mul]
    exact (by norm_num : v+(22+5632)*j.s.high = v+5654*j.s.high).le.trans (first.trans date.1)
  have day : u ∈ Set.Icc (v+20*j.s.high) (v+60000000*j.s.high) :=
    ⟨(add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans (first.trans date.1),
      date.2.trans last⟩
  obtain ⟨c₁,c₂⟩ := clear u date n l h x near mem
  have live : (atCell j.A ⟨x,u⟩).kind.live := by
    rw [show (atCell j.A ⟨x,u⟩).kind = .member from mem]; trivial
  change |x-(e.y+(n:ℤ)*j.s.B)| ≤ _ at near
  rw [abs_le] at near
  have low : 0 ≤ (n:ℤ)*j.s.B := by positivity
  have high : ((n:ℤ)+1)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [add_mul] at high
  by_contra bad
  push Not at bad
  obtain ⟨ne,over,under⟩ := bad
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
  have body := near_hosted_body hosts
  generalize Fifteen.baseAt j.A ⟨x,u⟩ = O at *
  have lb (c : ℕ) (h : c ≤ r.L) : (c:ℤ)*j.s.B ≤ (n:ℤ)*j.s.B :=
    mul_le_mul_of_nonneg_right (by omega) pos.le
  have rb : ((n:ℤ)+1)*j.s.B ≤ (r.R:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  rcases lt_or_ge x e.y with before|inside
  · have two : r.L ≤ 2 := by
      by_contra! far
      have := lb 3 (by omega)
      push_cast at this
      omega
    exact c₁ (by omega) over two (.inr before)
  rcases lt_or_ge x (e.y+(j.s.Q:ℤ)*j.s.B) with row|beyond
  swap
  · have two : j.s.Q ≤ r.R+2 := by
      by_contra! far
      have : ((n:ℤ)+4)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
      rw [add_mul] at this
      omega
    exact c₂ (by omega) under two (.inr beyond)
  by_cases loc : x ∈ e.opening r
  swap
  · exact q.near_none f cover last seen ⟨inside,row⟩ loc u
      ⟨(le_self_add).trans warm,date.2⟩ ⟨hosts.1,fun h => ne (hosts.2.symm.trans h)⟩
  have left : O < e.y → 0 < r.L := fun low => by
    by_contra! z
    exact c₁ low over (by omega) (.inl (by omega))
  have right : e.y < O → r.R < j.s.Q := fun high => by
    by_contra! z
    have := r.inside
    exact c₂ high under (by omega) (.inl (by omega))
  exact (q.host_pen f short cover last seen ne left right).cleared (actualPurge j) loc warm date.2 live
    (.inl mem) hosts.2
end Urgent
end RecoveryWindow
end
end Gacs.Paper.Frontier.Stage
