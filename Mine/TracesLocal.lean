module

public import Mine.TracesRefill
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

/-! From facts about single refills to the count: every loss of a refill leads, one pitch at a time and
always on the same side, back to a root. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g o t u v w z : Time}
  {e : j.RecoveryWindow} {r : Rims j.s}

/-- The refill was linked on the side s less than 268 dwells before its fatal read. -/
def Refill.lately (_ : e.Refill v k a t w) (s : Bool) : Prop :=
  ∃ o ∈ Set.Icc a t, t ≤ o+267*j.s.high ∧ j.contact (Seventeen.baseAt j.A e.y k) s o

/-- The date u comes at most c dwells after a root. -/
def nearRoot (e : j.RecoveryWindow) (r : Rims j.s) (v : Time) (T : Finset Time) (c : ℕ) (u : Time) : Prop :=
  ∃ o, o ≤ u ∧ u ≤ o+(c:Time)*j.s.high ∧ (o ∈ T ∨ ∃ k', r.L ≤ k' ∧ k' < r.R ∧ e.original v k' o)

/-- The pitches of the band from k on in the direction s. -/
def front (r : Rims j.s) (s : Bool) (k : ℕ) : ℕ := bif s then r.R-k else k+1-r.L

/-- The delay after a root allowed to a refill of pitch k that is lost thin: 268 dwells for each pitch between it and
the nearer end of the band. -/
def grace (r : Rims j.s) (k : ℕ) : ℕ := max 900 (368+268*min (front r true k) (front r false k))

theorem grace_le (r : Rims j.s) (s : Bool) : grace r k ≤ 900+268*front r s k := by
  have h : min (front r true k) (front r false k) ≤ front r s k := by
    cases s
    · exact min_le_right _ _
    exact min_le_left _ _
  unfold grace
  omega

/-- What is asked of the single refills of the band up to dusk. -/
structure LocalFacts (e : j.RecoveryWindow) (r : Rims j.s) (v : Time) (T : Finset Time) : Prop where
  calm : ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ dusk j v → ∀ h : e.Refill v k a t w, h.unforged
  pair : ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ dusk j v → ∀ h : e.Refill v k a t w, h.peers
  /-- one that is lost at most 21 pitches behind an open side is lost shortly after a root -/
  thick : ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ dusk j v → e.Refill v k a t w → ∀ side,
    ¬supportsAt (Control.cells (j.readControl (Seventeen.baseAt j.A e.y k) t)) side →
      ((j.readControl (Seventeen.baseAt j.A e.y k) t).center.2.depth (!side)).val ≤ delta →
        e.nearRoot r v T (grace r k) w
  /-- a refill whose last link was to a neighbour that had already read its loss on the facing side: that
  loss comes shortly after a root -/
  turn : ∀ {k a t w s a' t' w' o}, r.L ≤ k → k < r.R → w ≤ dusk j v →
    ∀ (h : e.Refill v k a t w) (h' : e.Refill v (Support.walk s k 1) a' t' w'),
      h.openOn s → (∀ z ∈ Set.Icc a t,
        (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) z)).healing.val ≠ healSpan) →
      h'.openOn (!s) → h'.lately (!s) → o ∈ Set.Icc a t →
      j.contact (Seventeen.baseAt j.A e.y k) s o → t' < o → o < w' → w' ≤ t →
      (∀ z ∈ Set.Icc w' t, ¬j.contact (Seventeen.baseAt j.A e.y k) s z) →
        e.nearRoot r v T (1172+268*front r s (Support.walk s k 1)) w'
  /-- the refills lost open and marked after a full load are lost shortly after a root -/
  tips : ∀ {k a t w s}, r.L ≤ k → k < r.R → w ≤ dusk j v → ∀ (h : e.Refill v k a t w), h.openOn s →
    (∃ o ∈ Set.Icc a t,
      (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) o)).healing.val = healSpan) → e.nearRoot r v T 1172 w

/-- The last loss of a linked neighbour on the open side: from then on the refill is not linked there. -/
theorem Refill.last (h : e.Refill v k a t w) (q : e.Urgent i v c b) (f : funded j.s)
    (init : j.startBirth) (big : 400000000 ≤ p.plan.R) (lane : e.Bay r)
    (last : t ≤ v+60000000*j.s.high) (out : e.planted r c t) (pair : h.peers)
    (lk : r.L ≤ k) (kr : k < r.R) {s : Bool} (side : h.openOn s) (link : h.lately s) :
    ∃ o ∈ Set.Icc a t, j.contact (Seventeen.baseAt j.A e.y k) s o ∧
      ∃ u, o < u ∧ u ≤ t ∧ t ≤ u+267*j.s.high ∧ e.falls (Support.walk s k 1) (dawn j v) u ∧
        (∀ z ∈ Set.Ico o u, member j.A (Seventeen.baseAt j.A e.y (Support.walk s k 1)) z) ∧
        ∀ z ∈ Set.Icc u t, ¬j.contact (Seventeen.baseAt j.A e.y k) s z := by
  let P (u : Time) := ∃ o ∈ Set.Icc a t, j.contact (Seventeen.baseAt j.A e.y k) s o ∧ o < u ∧ u ≤ t ∧
    e.falls (Support.walk s k 1) (dawn j v) u ∧
      ∀ z ∈ Set.Ico o u, member j.A (Seventeen.baseAt j.A e.y (Support.walk s k 1)) z
  have step {o : Time} (date : o ∈ Set.Icc a t) (meet : j.contact (Seventeen.baseAt j.A e.y k) s o) :
      ∃ u, o < u ∧ P u := by
    obtain ⟨_,_,_,u,ou,ut,lost,held⟩ := h.before q f init big lane last out pair lk kr side date meet
    exact ⟨u,ou,o,date,meet,ou,ut,lost,held⟩
  have fin : {u | P u}.Finite := by
    refine (j.ground.regular.finite (Seventeen.baseAt j.A e.y (Support.walk s k 1)) t).subset ?_
    rintro u ⟨_,_,_,_,ut,lost,_⟩
    exact ⟨ut,lost.1⟩
  obtain ⟨o₀,date₀,near₀,meet₀⟩ := link
  obtain ⟨u₀,ou₀,p₀⟩ := step date₀ meet₀
  obtain ⟨u,⟨o,date,meet,ou,ut,lost,held⟩,top⟩ := Set.exists_max_image _ id fin ⟨u₀,p₀⟩
  refine ⟨o,date,meet,u,ou,ut,?_,lost,held,fun z hz bad => ?_⟩
  · exact near₀.trans (add_le_add_left (ou₀.le.trans (top u₀ p₀)) _)
  obtain ⟨u₁,zu,p₁⟩ := step ⟨date.1.trans (ou.le.trans hz.1),hz.2⟩ bad
  exact (hz.1.trans_lt zu).not_ge (top u₁ p₁)

theorem Refill.root (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Bay r) (out : e.planted r c (dusk j v)) {T : Finset Time}
    (facts : e.LocalFacts r v T) : ∀ n, ∀ {k a t w s}, r.L ≤ k → k < r.R → w ≤ dusk j v →
      ∀ (h : e.Refill v k a t w), h.openOn s → h.lately s → front r s k ≤ n →
        ∃ o, o ≤ w ∧ w ≤ o+((n*268+1172:ℕ):Time)*j.s.high ∧
          (o ∈ T ∨ ∃ k', r.L ≤ k' ∧ k' < r.R ∧ e.original v k' o) := by
  have budget : dusk j v ≤ v+60000000*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  intro n
  induction n with
  | zero =>
    intro k a t w s kl kr _ _ _ _ few
    cases s <;> simp only [front,Bool.cond_true,Bool.cond_false] at few <;> omega
  | succ n ih =>
    intro k a t w s kl kr hw h side link few
    have tw : t ≤ w := h.act.before.le
    have wt : w ≤ t+j.s.high := h.act.short.le
    have td : t ≤ dusk j v := tw.trans hw
    obtain ⟨o,date,meet,u,ou,ut,near₀,lost,held,gap⟩ := h.last q f init big lane (td.trans budget)
      (fun n o z y => out n o z ⟨y.1,y.2.trans td⟩) (facts.pair kl kr hw h) kl kr side link
    obtain ⟨kl',kr',-,-⟩ := h.before q f init big lane (td.trans budget)
      (fun n o z y => out n o z ⟨y.1,y.2.trans td⟩) (facts.pair kl kr hw h) kl kr side date meet
    have few' : front r s (Support.walk s k 1) ≤ n := by
      have low := lane.l
      cases s <;> simp only [front,Bool.cond_true,Bool.cond_false,Support.walk,Bool.false_eq_true,ite_false,ite_true] at few kl' kr' ⊢ <;> omega
    have wu : w ≤ u+268*j.s.high := by
      calc w ≤ t+j.s.high := wt
        _ ≤ u+267*j.s.high+j.s.high := add_le_add_left near₀ _
        _ = _ := by ring
    have uw : u ≤ w := ut.trans tw
    have ud : u ≤ dusk j v := uw.trans hw
    have more {o' : Time} (x : u ≤ o'+((n*268+1172:ℕ):Time)*j.s.high) :
        w ≤ o'+(((n+1)*268+1172:ℕ):Time)*j.s.high := by
      calc w ≤ u+268*j.s.high := wu
        _ ≤ o'+((n*268+1172:ℕ):Time)*j.s.high+268*j.s.high := add_le_add_left x _
        _ = _ := by push_cast; ring
    by_cases old : e.original v (Support.walk s k 1) u
    · exact ⟨u,uw,more le_self_add,.inr ⟨_,kl',kr',old⟩⟩
    obtain ⟨a',t',h'⟩ := q.refill_of_fall f init big kr' (ud.trans budget) lost old
    have td' : t' ≤ dusk j v := h'.act.before.le.trans ud
    have short : t' ≤ a'+((1549000:ℕ):Time)*j.s.high := by
      refine td'.trans ((?_ : dusk j v ≤ dawn j v+((1549000:ℕ):Time)*j.s.high).trans
        (add_le_add_left h'.after.le _))
      unfold dusk dawn
      rw [add_assoc,←add_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
    rcases h'.cause f short (facts.calm kl' kr' ud h') with ⟨x,no,thin⟩|⟨s',side',link'|tip⟩
    · obtain ⟨o',ou',wo',root⟩ := facts.thick kl' kr' ud h' x no thin
      have cap := grace_le (k:=Support.walk s k 1) r s
      exact ⟨o',ou'.trans uw,more (wo'.trans (add_le_add_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le) _)),root⟩
    · by_cases turned : s' ≠ s ∧ t' < o
      · obtain ⟨ne,early⟩ := turned
        have eq : s' = !s := by cases s' <;> cases s <;> simp_all
        subst eq
        by_cases full : ∃ z ∈ Set.Icc a t,
            (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) z)).healing.val = healSpan
        · obtain ⟨o',ow',wo',root⟩ := facts.tips kl kr hw h side full
          exact ⟨o',ow',wo'.trans (add_le_add_right
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le) _),root⟩
        push Not at full
        obtain ⟨o',ou',wo',root⟩ := facts.turn kl kr hw h h' side full side' link' date meet early ou ut gap
        exact ⟨o',ou'.trans uw,more (wo'.trans (add_le_add_right
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le) _)),root⟩
      have same : s' = s := by
        by_contra ne
        have late : o ≤ t' := by
          by_contra! early
          exact turned ⟨ne,early⟩
        have eq : s' = !s := by cases s' <;> cases s <;> simp_all
        subst eq
        have room : 0 < k := by have := lane.l; omega
        have pitch := step_beside (j:=j) (x:=e.y) (dir:=s) room
        have t't : t' ≤ t := h'.act.before.le.trans ut
        have on : Support.walk s k 1 < j.s.Q := kr'.trans_le r.inside
        have test := q.row_tests on (td'.trans budget)
        have age : Seventeen.young j.A (Seventeen.baseAt j.A e.y (Support.walk s k 1))
            (v+51190*j.s.high) t' := fun z z₀ z₁ other live => (Nat.le_add_right _ _).trans_lt
          (q.after_clearance f init big on ⟨z₀,z₁.trans (td'.trans budget)⟩ other live)
        rw [←pitch] at test age
        have early : v+51190*j.s.high+2*j.s.high ≤ a := by
          refine le_trans ?_ h.after.le
          unfold dawn
          rw [add_assoc,←add_mul]
          exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
        have stay := link_holds f (h.run.during le_rfl (date.1.trans late) t't) h.fresh early test age
          ⟨date.1,late⟩ meet (fun y hy => by
            rw [pitch]
            exact held y ⟨hy.1,hy.2.trans_lt h'.act.before⟩)
        refine side'.2.2 ?_
        rw [←pitch]
        exact opposite_contact.mpr stay
      subst same
      obtain ⟨o',ou',wo',root⟩ := ih kl' kr' ud h' side' link' (by
        have low := lane.l
        cases s' <;> simp only [front,Bool.cond_true,Bool.cond_false,Support.walk,Bool.false_eq_true,ite_false,ite_true] at few kl' kr' ⊢ <;> omega)
      exact ⟨o',ou'.trans uw,more wo',root⟩
    obtain ⟨o',ou',wo',root⟩ := facts.tips kl' kr' ud h' side' tip
    exact ⟨o',ou'.trans uw,more (wo'.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le) _)),root⟩

/-- The local facts give the count its roots. -/
theorem Urgent.rooted (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Bay r) (out : e.planted r c (dusk j v)) {T : Finset Time}
    (facts : e.LocalFacts r v T) : e.Rooted r v T := by
  intro k w kl kr hw lost
  have budget : dusk j v ≤ v+60000000*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  by_cases old : e.original v k w
  · exact ⟨w,le_rfl,le_self_add,.inr ⟨k,kl,kr,old⟩⟩
  obtain ⟨a,t,h⟩ := q.refill_of_fall f init big kr (hw.trans budget) lost old
  have short : t ≤ a+((1549000:ℕ):Time)*j.s.high := by
    refine (h.act.before.le.trans hw).trans ((?_ : dusk j v ≤ dawn j v+((1549000:ℕ):Time)*j.s.high).trans
      (add_le_add_left h.after.le _))
    unfold dusk dawn
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  rcases h.cause f short (facts.calm kl kr hw h) with ⟨x,no,thin⟩|⟨s,side,link|tip⟩
  · obtain ⟨o,ow,wo,root⟩ := facts.thick kl kr hw h x no thin
    have cap := grace_le (k:=k) r true
    have width : front r true k ≤ 21 := by
      have := r.middle (by have := lane.l; omega) (by have := lane.h; omega)
      unfold delta at this
      simp only [front,Bool.cond_true]
      omega
    have : ((grace r k:ℕ):Time) ≤ 6800 := by exact_mod_cast (show grace r k ≤ 6800 by omega)
    exact ⟨o,ow,wo.trans (add_le_add_right (mul_le_mul_of_nonneg_right this zero_le) _),root⟩
  · have width : r.R ≤ r.L+21 := by
      have := r.middle (by have := lane.l; omega) (by have := lane.h; omega)
      unfold delta at this
      omega
    obtain ⟨o,ow,wo,root⟩ := Refill.root q f init big lane out facts 21 kl kr hw h side link (by
      cases s <;> simp only [front,Bool.cond_true,Bool.cond_false] <;> omega)
    exact ⟨o,ow,wo.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _),root⟩
  obtain ⟨o,ow,wo,root⟩ := facts.tips kl kr hw h side tip
  exact ⟨o,ow,wo.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _),root⟩
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow

#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.rooted
