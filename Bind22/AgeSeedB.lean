module

public import Bind22.AgeSeedA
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

/-! The ages of a band at dawn, from the ages of the pitches that are not sore: a member tied through to a pitch
that is not sore, or to a flank, is within 43 steps of its age. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen Support
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g o s t u v w x z E T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s} {dir side : Bool}

/-- Two tied members have ages one step apart. -/
theorem tie_round (on : k+1 < j.s.Q) (h : e.tied k z) :
    round j.s.U 1 (spot j (Seventeen.baseAt j.A e.y k) z).age.on
      (spot j (Seventeen.baseAt j.A e.y (k+1)) z).age.on := by
  have meet := joint_contact.mp h.2.2
  unfold contact at meet
  have off : onward j.s k true := by simpa [onward] using on
  rw [beside_walk_w off] at meet
  have sib : siblings (spot j (Seventeen.baseAt j.A e.y k) z) (spot j (Seventeen.baseAt j.A e.y (k+1)) z) true := meet
  have near₀ := Stage.near_on (sibling_offset sib)
  unfold round; omega

/-- A run of n ties: ages at most n steps apart. -/
theorem ties_round : ∀ n k, k+n < j.s.Q → (∀ l, k ≤ l → l < k+n → e.tied l z) →
    round j.s.U n (spot j (Seventeen.baseAt j.A e.y k) z).age.on
      (spot j (Seventeen.baseAt j.A e.y (k+n)) z).age.on := by
  intro n
  induction n with
  | zero => intro k _ _; rw [Nat.add_zero]; exact .inl ⟨by omega,by omega⟩
  | succ n ih =>
    intro k on all
    have first := ih k (by omega) (fun l h₀ h₁ => all l h₀ (by omega))
    have last := tie_round (k:=k+n) (by omega) (all (k+n) (by omega) (by omega))
    exact first.trans (on_lt (spot j _ z).age) (on_lt (spot j _ z).age) (on_lt (spot j _ z).age) last

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (clear : e.nearClear r) (seen : e.planted r c (dusk55 j v)) {lo hi : ℕ}
include q f init big clear seen

/-- Target B, for a range of pitches whose ends are ends of the row or flank pitches. -/
theorem Urgent.seed_of_ties (hiQ : hi < j.s.Q) (endL : lo = 0 ∨ flank (j:=j) r lo)
    (endR : hi+1 = j.s.Q ∨ flank (j:=j) r hi) (home : Home_w e v) (reach : Reach_w e r v lo hi) (span : hi ≤ lo+43)
    (kl : lo ≤ k) (kh : k ≤ hi) (mem : member j.A (Seventeen.baseAt j.A e.y k) (dawn j v))
    (tie : ∃ m, lo ≤ m ∧ m ≤ hi ∧ (¬e.sore m ∨ flank (j:=j) r m) ∧
      ∀ l, (m ≤ l ∧ l < k) ∨ (k ≤ l ∧ l < m) → e.tied l (dawn j v)) :
    Safe_w j.s 152000043 (spot j (Seventeen.baseAt j.A e.y k) (dawn j v)).age.on := by
  obtain ⟨m,ml,mh,good,ties⟩ := tie
  have late : v+140*j.s.high ≤ dawn j v := stride (by norm_num) v
  have bd : b ≤ dawn j v := q.land.drySide.le.trans (le_self_add.trans late)
  have mm : member j.A (Seventeen.baseAt j.A e.y m) (dawn j v) := by
    rcases lt_trichotomy m k with lt|eq|gt
    · exact (ties m (.inl ⟨le_rfl,lt⟩)).1
    · rw [eq]; exact mem
    have := (ties (m-1) (.inr ⟨by omega,by omega⟩)).2.1
    rwa [show m-1+1 = m by omega] at this
  have safe : Safe_w j.s 152000000 (spot j (Seventeen.baseAt j.A e.y m) (dawn j v)).age.on := by
    rcases good with ns|fl
    · exact q.early_safe_w f init big clear seen hiQ endL endR home reach span ml mh ns late le_rfl mm
    exact (q.flank_safe_w clear seen fl bd le_rfl).2.mono (by omega)
  have near₀ : round j.s.U 43 (spot j (Seventeen.baseAt j.A e.y m) (dawn j v)).age.on
      (spot j (Seventeen.baseAt j.A e.y k) (dawn j v)).age.on := by
    rcases le_total m k with le|ge
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le le
      exact (ties_round n m (by omega) (fun l h₀ h₁ => ties l (.inl ⟨h₀,h₁⟩))).mono (by omega)
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ge
    exact ((ties_round n k (by omega) (fun l h₀ h₁ => ties l (.inr ⟨h₀,h₁⟩))).mono (by omega)).symm
  exact safe.step (on_lt (spot j _ _).age) (on_lt (spot j _ _).age) near₀

/-- `seed` for a band that reaches the right end of the row. -/
theorem Urgent.seed_right (hR : r.R = j.s.Q) (LR : r.L < r.R) (size : r.R ≤ r.L+42) (roomL : 1 ≤ r.L)
    (home : Home_w e v) (reach : Reach_w e r v (r.L-1) (j.s.Q-1))
    (tie : ∀ k, r.L ≤ k → k < r.R → member j.A (Seventeen.baseAt j.A e.y k) (dawn j v) →
      ∃ m, r.L-1 ≤ m ∧ m ≤ j.s.Q-1 ∧ (¬e.sore m ∨ flank (j:=j) r m) ∧
        ∀ l, (m ≤ l ∧ l < k) ∨ (k ≤ l ∧ l < m) → e.tied l (dawn j v)) :
    ∀ k, r.L ≤ k → k < r.R → member j.A (Seventeen.baseAt j.A e.y k) (dawn j v) →
      Safe_w j.s 152000043 (spot j (Seventeen.baseAt j.A e.y k) (dawn j v)).age.on := by
  intro k kl kr mem
  have fl : flank (j:=j) r (r.L-1) := ⟨by omega,.inl (by omega)⟩
  exact q.seed_of_ties f init big clear seen (lo:=r.L-1) (hi:=j.s.Q-1) (by omega) (.inr fl) (.inl (by omega))
    home reach (by omega) (by omega) (by omega) mem (tie k kl kr mem)

/-- `seed` for a band that reaches the left end of the row. -/
theorem Urgent.seed_left (hL : r.L = 0) (size : r.R ≤ r.L+42) (roomR : r.R < j.s.Q)
    (home : Home_w e v) (reach : Reach_w e r v 0 r.R)
    (tie : ∀ k, r.L ≤ k → k < r.R → member j.A (Seventeen.baseAt j.A e.y k) (dawn j v) →
      ∃ m, 0 ≤ m ∧ m ≤ r.R ∧ (¬e.sore m ∨ flank (j:=j) r m) ∧
        ∀ l, (m ≤ l ∧ l < k) ∨ (k ≤ l ∧ l < m) → e.tied l (dawn j v)) :
    ∀ k, r.L ≤ k → k < r.R → member j.A (Seventeen.baseAt j.A e.y k) (dawn j v) →
      Safe_w j.s 152000043 (spot j (Seventeen.baseAt j.A e.y k) (dawn j v)).age.on := by
  intro k kl kr mem
  have fl : flank (j:=j) r r.R := ⟨roomR,.inr le_rfl⟩
  exact q.seed_of_ties f init big clear seen (lo:=0) (hi:=r.R) roomR (.inl rfl) (.inr fl)
    home reach (by omega) (by omega) kr.le mem (tie k kl kr mem)
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
