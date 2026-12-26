module

public import Mine.SeamsEnd
public import Mine.SeamsLate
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

/-! UNCOMPILED (22 Dec 2026, no build machine).

`NearEndSeams` from one remaining statement with three ways out, `NearEndRest`. For a seam that stays open to the
reading in a slot held around an opening within one pitch of an end, it asks for one of:
* the clock facts of `Mine/SeamsEnd` (then the duel closes the seam);
* a history of the two seats after which they are joined (`Sewn`, from the stopped helper's files);
* a narrower opening two pitches clear of both ends whose exterior survived (then `NearClocks` applies).
`end_shape`, `Sewn`, `Sewn.joined` and `clear_seam` are the stopped helper's, read through by hand.
`NearEndRest` follows from that helper's `NearEndStands` and from `NearEndClocks`, so it is the weakest of the three. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section

/-- What an opening within one pitch of an end looks like when it holds an open pair with 22 pitches on both
sides: it has 21 pitches one off the end, or it touches the end and has at least 22. -/
theorem end_shape {p : Design} {d : ℝ} {j : Stage p d} (r : Rims j.s) {k : ℕ} (big : 100 ≤ j.s.Q)
    (edge : r.L ≤ 1 ∨ j.s.Q ≤ r.R+1) (lo : 21 ≤ k) (hi : k+23 ≤ j.s.Q) (kl : r.L ≤ k+1) (kr : k < r.R) :
    (r.L = 0 ∧ 22 ≤ r.R ∧ r.R ≤ 42) ∨ (r.L = 1 ∧ r.R = 22 ∧ k = 21) ∨
    (r.R = j.s.Q ∧ r.L+22 ≤ j.s.Q ∧ j.s.Q ≤ r.L+42) ∨
    (r.R+1 = j.s.Q ∧ r.L+22 = j.s.Q ∧ k+23 = j.s.Q) := by
  have ends := r.ends
  have mid := r.middle
  have inside := r.inside
  have le := r.le
  unfold delta at ends mid
  omega

/-- A history of the seats k and k+1 up to T after which the pair is joined. The outer pitch is k at the left end
and k+1 at the right end. First: the outer pitch was refilled at z, and the inner one has stood since two dwells
before z. Second: the outer pitch was absent at a date c past v+51192H, and the inner one has stood since c.
Third: neither was struck and neither was lost. -/
inductive Sewn {p : Design} {d : ℝ} {j : Stage p d} (e : j.RecoveryWindow) (r : Rims j.s) (a v : Time) (k : ℕ)
    (T : Time) : Prop
  | refilledL (w z s : Time) (dir : Bool) (tip : r.L ≤ 1) (from₀ : v+23*j.s.high ≤ w) (old : w+2*j.s.high ≤ z)
      (born : Restored j.A (Seventeen.baseAt j.A e.y k) dir s z T)
      (mate : ∀ y ∈ Set.Icc w T, member j.A (Seventeen.baseAt j.A e.y (k+1)) y)
  | refilledR (w z s : Time) (dir : Bool) (tip : j.s.Q ≤ r.R+1) (from₀ : v+23*j.s.high ≤ w)
      (old : w+2*j.s.high ≤ z) (born : Restored j.A (Seventeen.baseAt j.A e.y (k+1)) dir s z T)
      (mate : ∀ y ∈ Set.Icc w T, member j.A (Seventeen.baseAt j.A e.y k) y)
  | absentL (c : Time) (tip : r.L ≤ 1) (from₀ : v+51192*j.s.high ≤ c) (cT : c ≤ T)
      (gone : ¬member j.A (Seventeen.baseAt j.A e.y k) c)
      (mate : ∀ y ∈ Set.Icc c T, member j.A (Seventeen.baseAt j.A e.y (k+1)) y)
  | absentR (c : Time) (tip : j.s.Q ≤ r.R+1) (from₀ : v+51192*j.s.high ≤ c) (cT : c ≤ T)
      (gone : ¬member j.A (Seventeen.baseAt j.A e.y (k+1)) c)
      (mate : ∀ y ∈ Set.Icc c T, member j.A (Seventeen.baseAt j.A e.y k) y)
  | never (ok : ¬e.scar k) (ok' : ¬e.scar (k+1))
      (left : ∀ y ∈ Set.Icc a T, member j.A (Nineteen.place j.s e.y k) y)
      (right : ∀ y ∈ Set.Icc a T, member j.A (Nineteen.place j.s e.y (k+1)) y)

/-- Each of these histories leaves the pair joined in a held slot. -/
theorem Sewn.joined {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {i k : ℕ} {v a b u T : Time} {r : Rims j.s} (h : Sewn e r a v k T) (init : j.startBirth)
    (q : e.Urgent i v a b) (held : e.NearHeld r a u) (_lo : 21 ≤ k) (hi : k+23 ≤ j.s.Q) (kl : r.L ≤ k+1)
    (kr : k < r.R) (aT : a ≤ T) (date : T ∈ Set.Icc (purged j.A u) (j.warmEnd u r))
    (last : T ≤ v+60000000*j.s.high) : joint j.A e.y T k := by
  have paid := Stage.paid (Assembly.receiver.room g) j
  have large := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  have big := q.core.size
  have ends := r.ends
  unfold delta at ends
  have cen : center j.s = (j.s.Q:ℤ)/2 := rfl
  have sk := held.placed date (show k < j.s.Q by omega)
  have sn := held.placed date (show k+1 < j.s.Q by omega)
  cases h with
  | refilledL w z s dir tip from₀ old born mate =>
    exact q.born_from_right paid (by omega) (by unfold delta; omega) from₀ old last born sk.2 mate
  | refilledR w z s dir tip from₀ old born mate =>
    exact q.born_from_left paid (by omega) (by unfold delta; omega) from₀ old last born sn.2 mate
  | absentL c tip from₀ cT gone mate =>
    exact q.late_right paid init large (by omega) (by unfold delta; omega) from₀ cT last gone sk.1 sk.2 mate
  | absentR c tip from₀ cT gone mate =>
    exact q.late_left paid init large (by omega) (by unfold delta; omega) from₀ cT last gone sn.1 sn.2 mate
  | never ok ok' left right => exact q.old_pair paid (by omega) aT last ok ok' left right

/-- An opening two pitches clear of both ends has no lasting seam. This is the first case of `near_seams_of`. -/
theorem clear_seam (one : NearClocks) (g : Goal) (j : Stage (Assembly.receiver.design g) g.val)
    (init : j.startBirth) (e : j.RecoveryWindow) (req : need e) {i v a b r} (rem : e.Remaining i v a b r)
    (tip : nearTipL e) (dark : ¬e.lit v) (r' : Rims j.s) (cover : e.nearClear r') (l : 2 ≤ r'.L)
    (h : r'.R+2 ≤ j.s.Q) (n : ℕ) (idx : n < 1000) (held : e.NearHeld r' a (slot j v n)) (k : ℕ) (lo : 21 ≤ k)
    (hi : k+23 ≤ j.s.Q) (kl : r'.L ≤ k+1) (kr : k < r'.R)
    (row : ∀ t ∈ Set.Icc (purged j.A (slot j v n)+349*j.s.high) (j.warmEnd (slot j v n) r'),
      ∀ m, m+1 < j.s.Q → m ≠ k → joint j.A e.y t m) :
    ∃ t ∈ Set.Icc (purged j.A (slot j v n)+41*j.s.high) (j.observeAt (slot j v n) r'), joint j.A e.y t k := by
  by_contra! cut
  obtain ⟨s,first,stop,start₀,quiet,gap⟩ := one g j init e req rem tip dark r' cover l h n idx held k lo hi kl kr row
  have q := rem.toUrgent
  have len : 1 ≤ r'.length := by
    by_contra none
    have empty : r'.R ≤ r'.L := by unfold Rims.length at none; omega
    obtain ⟨m,on,hit⟩ := rem.hitSite
    exact cover m on (by omega) hit
  obtain ⟨start,last⟩ := near_dates (j:=j) (r:=r') v idx
  have alone := held.alone q cover (by omega) (by omega) len start last lo hi cut row
  have clip : j.observeAt (slot j v n) r' ≤ j.warmEnd (slot j v n) r' := by
    rw [←observe_end]; exact le_self_add
  have as : a ≤ s := le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
    (le_self_add.trans (start.trans (le_self_add.trans (le_self_add.trans first))))))
  have done := stop.trans (clip.trans last)
  have seen : e.planted r' a (s+3590*j.s.high) :=
    fun n o t y => held.outside n o t ⟨y.1,y.2.trans (stop.trans clip)⟩
  have solo := alone.shorter first stop le_self_add
  refine q.no_near_clock cover l h kl kr solo as done seen ⟨?_,quiet,gap⟩
  rcases start₀ with ⟨left,right⟩|young
  · exact q.near_young_of_lips cover l h kl kr solo as done seen left right
  exact young

/-- What is left of input 3c. A seam that stays open to the reading, in a slot held around an opening within one
pitch of an end, has the clock facts of `EndClock` at some start, or its two seats have one of the histories of
`Sewn`, or a narrower opening around it, two pitches clear of both ends, has a surviving exterior too. -/
def NearEndRest : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      ∀ r' : Rims j.s, e.nearClear r' → (r'.L ≤ 1 ∨ j.s.Q ≤ r'.R+1) →
      ∀ n < 1000, e.NearHeld r' a (slot j v n) →
      ∀ k, 21 ≤ k → k+23 ≤ j.s.Q → r'.L ≤ k+1 → k < r'.R →
      (∀ t ∈ Set.Icc (purged j.A (slot j v n)+349*j.s.high) (j.warmEnd (slot j v n) r'),
        ∀ m, m+1 < j.s.Q → m ≠ k → joint j.A e.y t m) →
      (∀ t ∈ Set.Icc (purged j.A (slot j v n)+41*j.s.high) (j.observeAt (slot j v n) r'),
        ¬joint j.A e.y t k) →
      (∃ s, purged j.A (slot j v n)+349*j.s.high ≤ s ∧
        s+3590*j.s.high ≤ j.observeAt (slot j v n) r' ∧ EndClock j e.y r' k s) ∨
      Sewn e r' a v k (purged j.A (slot j v n)+41*j.s.high) ∨
      ∃ r₀ : Rims j.s, e.nearClear r₀ ∧ 2 ≤ r₀.L ∧ r₀.R+2 ≤ j.s.Q ∧ r₀.L ≤ k+1 ∧ k < r₀.R ∧
        e.planted r₀ a (j.warmEnd (slot j v n) r₀)

/-- The clock form alone is enough for it. -/
theorem near_end_rest_of_clocks (h : NearEndClocks) : NearEndRest := by
  intro g j init e req i v a b r rem tip dark r' cover edge n idx held k lo hi kl kr row cut
  exact .inl (h g j init e req rem tip dark r' cover edge n idx held k lo hi kl kr row cut)

/-- The seam at an end from the seam clear of the ends and the remaining statement. -/
theorem near_end_seams_of_rest (one : NearClocks) (two : NearEndRest) : NearEndSeams := by
  intro g j init e req i v a b r rem tip dark r' cover edge n idx held k lo hi kl kr row
  by_contra! cut
  have q := rem.toUrgent
  have big := q.core.size
  have paid := Stage.paid (Assembly.receiver.room g) j
  have shape := end_shape r' (by omega) edge lo hi kl kr
  have len : 1 ≤ r'.length := by unfold Rims.length; omega
  obtain ⟨start,last⟩ := near_dates (j:=j) (r:=r') v idx
  have clip : j.observeAt (slot j v n) r' ≤ j.warmEnd (slot j v n) r' := by
    rw [←observe_end]; exact le_self_add
  rcases two g j init e req rem tip dark r' cover edge n idx held k lo hi kl kr row cut with
    ⟨s,first,stop,clock⟩|sewn|⟨r₀,cover₀,l,h,kl₀,kr₀,out⟩
  · exact held.no_end_clock q paid cover idx lo hi row cut first stop clock
  · have early : purged j.A (slot j v n)+41*j.s.high ≤ purged j.A (slot j v n)+349*j.s.high :=
      add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
    have within : purged j.A (slot j v n)+41*j.s.high ≤ j.observeAt (slot j v n) r' :=
      early.trans (le_self_add.trans (near_split (j:=j) (u:=slot j v n) len))
    have date : purged j.A (slot j v n)+41*j.s.high ∈
        Set.Icc (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r') := ⟨le_self_add,within.trans clip⟩
    have fin := (within.trans clip).trans last
    exact cut _ ⟨le_rfl,within⟩ (sewn.joined init q held lo hi kl kr
      (le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
        ((le_self_add.trans start).trans (le_self_add.trans le_self_add))))) date fin)
  have mid := r₀.middle (by omega) (by omega)
  unfold delta at mid
  have short : r₀.length ≤ r'.length := by unfold Rims.length; omega
  obtain ⟨early,stop⟩ := slot_shrinks (j:=j) (u:=slot j v n) short
  obtain ⟨t,ht,meet⟩ := clear_seam one g j init e req rem tip dark r₀ cover₀ l h n idx (held.narrow short out) k
    lo hi kl₀ kr₀ (fun t ht m on ne => row t ⟨ht.1,ht.2.trans stop⟩ m on ne)
  exact cut t ⟨ht.1,ht.2.trans early⟩ meet

/-- The same from the gap statement. -/
theorem near_end_seams_of_rest_gaps (one : NearGaps) (two : NearEndRest) : NearEndSeams :=
  near_end_seams_of_rest (near_clocks_of_gaps one) two
end
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.GTargets.near_end_seams_of_rest_gaps
