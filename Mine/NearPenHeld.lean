module

public import Mine.NearPen
public import Mine.NearFull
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

/-! `ridge_held` for an opening that keeps one pitch clear of each end. The corridor is one protected pitch on
each side, so the end cell of the row may itself be the corridor. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {i k n : ℕ}
  {v a b t u w : Time} {r : Rims j.s} {x : ℤ}

/-- One step from the opening stays in the row. -/
theorem step_inside (l : 0 < r.L) (h : r.R < j.s.Q) (loc : x ∈ e.opening r) (c : Bool) :
    Gap15.near j.A x c ∈ Set.Ico e.y (e.y+(j.s.Q:ℤ)*j.M.B) := by
  obtain ⟨lo,hi⟩ := loc
  have lo' : 1*(j.M.B:ℤ) ≤ (r.L:ℤ)*j.M.B :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast l) (by positivity)
  have hi' : ((r.R:ℤ)+1)*j.M.B ≤ (j.s.Q:ℤ)*j.M.B :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
  rw [add_mul] at hi'
  change e.y+(r.L:ℤ)*j.M.B ≤ x at lo
  change x < e.y+(r.R:ℤ)*j.M.B at hi
  have pos : 0 < (j.M.B:ℤ) := by exact_mod_cast j.M.width
  unfold Gap15.near Ten.shift
  rw [show j.A.M.B = j.M.B from rfl,Set.mem_Ico]
  cases c <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega

namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- No base in the row outside the opening holds a wrong live letter while the exterior stands. -/
theorem near_none (f : funded j.s) (cover : e.nearClear r)
    (last : t ≤ v+60000000*j.s.high) (seen : e.planted r a t)
    (body : x ∈ Set.Ico e.y (e.y+(j.s.Q:ℤ)*j.M.B)) (outside : x ∉ e.opening r) :
    ∀ u ∈ Set.Icc (v+22*j.s.high) t, ¬stray j.A e.y x u := by
  intro z date wrong
  obtain ⟨k,on,away,lo,hi⟩ := align_floor body outside
  have early : a ≤ z := le_self_add.trans
    (q.land.near.le.trans (q.land.drySide.le.trans (le_self_add.trans date.1)))
  have held := q.near_standing cover ⟨on,away⟩ ⟨early,date.2.trans (last.trans q.room.le)⟩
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

/-- One measured strike supplies the one-pitch corridor. -/
def pen (f : funded j.s) (l : 0 < r.L) (h : r.R < j.s.Q) (cover : e.nearClear r)
    (last : t ≤ v+60000000*j.s.high) (seen : e.planted r a t) :
    Pen j.fields (e.opening r) e.y (v+20*j.s.high) (v+22*j.s.high) t := by
  let lo := Nineteen.place j.s e.y r.L
  let hi := Nineteen.place j.s e.y r.R
  have top : hi ≤ e.y+(j.s.Q:ℤ)*j.M.B :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast r.inside) (by positivity)) _
  have small : hi ≤ lo+(delta:ℤ)*j.M.B := by
    have narrow := r.middle l h
    unfold hi lo Nineteen.place
    rw [show j.s.B=j.M.B from rfl,add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by omega) (by positivity)) _
  have inspect (x : ℤ) (loc : x ∈ Set.Ico e.y (e.y+(j.s.Q:ℤ)*j.M.B)) :=
    q.search_area (l:=e.y) (h:=e.y+(j.s.Q:ℤ)*j.M.B) le_rfl le_rfl (x:=x) (by
      rw [Set.mem_Ico] at loc ⊢
      omega)
  have S := q.scanner f (l:=lo) (r:=hi) (le_add_of_nonneg_right (by positivity)) top small
  have body (x : ℤ) (loc : x ∈ e.opening r) : x ∈ Set.Ico e.y (e.y+(j.s.Q:ℤ)*j.M.B) :=
    ⟨(le_add_of_nonneg_right (by positivity : (0:ℤ) ≤ (r.L:ℤ)*j.s.B)).trans loc.1,loc.2.trans_le top⟩
  refine ⟨⟨⟨⟨S.ground,S.short,fun y m w s z => S.survey y m w s (z.trans last)⟩,
      fun y m => (S.margin y m).narrow le_rfl last⟩,S.work,S.strict,S.germ,S.width,S.ratio,S.room⟩,
    ?_,?_,fun x loc => (inspect x (body x loc)).1.short last,
    fun x loc c w z => (inspect _ (step_inside l h loc c)).2 w ⟨z.1,z.2.trans last⟩,
    fun x loc c out => q.near_none f cover last seen (step_inside l h loc c) out⟩
  · change v+20*j.s.high+j.s.high < v+22*j.s.high
    rw [add_assoc,←add_one_mul]
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num)
      (j.M.P.pos.trans_le j.M.P.ordered)) _
  refine last.trans (add_le_add le_self_add ?_)
  unfold Locus.reachSpan
  have bound := q.core.size
  exact mul_le_mul_of_nonneg_right (by
    have s₀ : (6:Time) ≤ j.s.Q := by exact_mod_cast (show 6 ≤ j.s.Q by omega)
    exact le_trans (by norm_num : (60000000:Time) ≤ 10000000*6)
      (mul_le_mul_of_nonneg_left s₀ (by norm_num))) zero_le

/-- `ridge_held` with one pitch in place of 45 on each side. -/
theorem pen_held (f : funded j.s) (l : 0 < r.L) (h : r.R < j.s.Q) (cover : e.nearClear r)
    (later : v ≤ u) (last : t ≤ v+60000000*j.s.high) (seen : e.planted r a t)
    (inside : ∀ n, r.L ≤ n → n < r.R →
      ∀ c, purged j.A u ≤ c → c ≤ t → member j.A (Seventeen.baseAt j.A e.y n) c →
      ∀ h, c ≤ h → h ≤ t → member j.A (Seventeen.baseAt j.A e.y n) h) :
    Retained j.A e.y (purged j.A u) t := by
  have lo : a ≤ purged j.A u := le_self_add.trans
    (q.land.near.le.trans (q.land.drySide.le.trans (later.trans le_self_add)))
  have early : v+22*j.s.high+5632*j.A.M.P.upper ≤ purged j.A u := by
    change v+22*j.s.high+5632*j.s.high ≤ u+5700*j.s.high
    rw [add_assoc,←add_mul]
    exact add_le_add later (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  constructor
  · intro n on c start stop live h ch ht
    by_cases out : n < r.L ∨ r.R ≤ n
    · exact (seen _ ⟨on,out⟩ h ⟨lo.trans (start.trans ch),ht⟩).1
    exact inside n (by omega) (by omega) c start stop live h ch ht
  intro n on z start ht live
  by_cases out : n < r.L ∨ r.R ≤ n
  · exact q.still_at f on (q.near_standing cover ⟨on,out⟩
      ⟨lo.trans start,ht.trans (last.trans q.room.le)⟩
      (fun k g c d => seen k g c ⟨d.1,d.2.trans ht⟩))
  exact (q.pen f l h cover last seen).indexed (actualPurge j)
    (in_opening (by omega) (by omega)) (early.trans start) ht live

/-- A calm slot around any opening clear of both end cells is a held slot, once its row is full. -/
theorem near_held_of_calm (f : funded j.s) (l : 0 < r.L) (h : r.R < j.s.Q) (cover : e.nearClear r)
    (index : n < 1000) (c : e.Calm r a (slot j v n))
    (full : e.occupied (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r)) :
    e.NearHeld r a (slot j v n) := by
  obtain ⟨start,last⟩ := near_dates (j:=j) (r:=r) v index
  have stay : Chain.stays j e.y r (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r) := by
    by_contra no
    obtain ⟨w,date,k,low,high,sw,gone,old,_⟩ := Chain.losing no
    exact c.held k low high ⟨w,date,sw,gone,old⟩
  exact ⟨c.outside,q.pen_held f l h cover (le_self_add.trans start) last c.outside stay,full⟩
end Urgent
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.pen_held
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.near_held_of_calm
