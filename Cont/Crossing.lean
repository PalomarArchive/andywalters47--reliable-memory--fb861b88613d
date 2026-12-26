module

public import Cont.Tallrow
public import Cont.Laststep

/-! **The new period runs outward.** In a high row whose pitches have all come to the last age, the centre crosses first, then the pitches
one by one outward, each within 137 upper dwells of the one before it, whatever the retire bits are. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m m₀ T : ℕ}

/-- **What a member of a row reads on a side which holds a member sibling.** It is the next pitch of the row. -/
theorem read_side {b : Time} {i : ℕ} (s : ∀ y, j.A.h y b = j.A.h y (date a i)) (w : whole j z a i) (k0 : 0 ≤ k) (kQ : k < j.s.Q)
    {D : Bool} (adj : (j.inputAt (pt j z k) b).adjacent D = true)
    (my : ((cells (j.inputAt (pt j z k) b)).side D).kind = .member)
    (link : siblings (cells (j.inputAt (pt j z k) b)).center ((cells (j.inputAt (pt j z k) b)).side D) D) :
    (cells (j.inputAt (pt j z k) b)).center.addr.val = k ∧ ((cells (j.inputAt (pt j z k) b)).side D).addr.val = k+sign D ∧
      0 ≤ k+sign D ∧ k+sign D < j.s.Q ∧ ((cells (j.inputAt (pt j z k) b)).side D).age.val = rowAge j z a (k+sign D) i := by
  have nb := (Stage.nearby (j := j) (x := pt j z k) (t := b) (i := D) adj).2
  have c0 := w.claims k0 kQ
  have ck : (cells (j.inputAt (pt j z k) b)).center.addr.val = k := by
    change (j.A.F (j.A.h (pt j z k) b)).addr.val = k
    rw [s]; exact c0.2
  have mc : (cells (j.inputAt (pt j z k) b)).center.kind = .member := by
    change (j.A.F (j.A.h (pt j z k) b)).kind = _
    rw [s]; exact c0.1
  have e : (cells (j.inputAt (pt j z k) b)).side D = (j.data (Gap15.near j.A (pt j z k) D) b).repair.toCell := by
    change ((j.inputAt (pt j z k) b).side D).2.repair.toCell = _
    rw [nb]
    rfl
  have ly : Twelve.legal ((cells (j.inputAt (pt j z k) b)).side D).toHead := Control.legal_actor ((j.inputAt (pt j z k) b).side D)
  have lc : Twelve.legal (cells (j.inputAt (pt j z k) b)).center.toHead := Control.legal_actor (j.inputAt (pt j z k) b).center
  have iy : innerAddr j.s ((cells (j.inputAt (pt j z k) b)).side D).addr.val := by simpa only [Twelve.legal,my] using ly
  have ic : innerAddr j.s (cells (j.inputAt (pt j z k) b)).center.addr.val := by simpa only [Twelve.legal,mc] using lc
  have next : ((cells (j.inputAt (pt j z k) b)).side D).addr.val = (cells (j.inputAt (pt j z k) b)).center.addr.val+sign D := by
    rcases link.2.2.1 with work|cross
    · exact work.2.1
    have eq := cross.address
    have i₁ : index (cells (j.inputAt (pt j z k) b)).center.toHead = (cells (j.inputAt (pt j z k) b)).center.addr.val :=
      Int.emod_eq_of_lt ic.1 ic.2
    have i₂ : index ((cells (j.inputAt (pt j z k) b)).side D).toHead = ((cells (j.inputAt (pt j z k) b)).side D).addr.val :=
      Int.emod_eq_of_lt iy.1 iy.2
    rwa [i₁,i₂] at eq
  rw [ck] at next
  rw [next] at iy
  refine ⟨ck,next,iy.1,iy.2,?_⟩
  have pe : Gap15.near j.A (pt j z k) D = pt j z (k+sign D) := by
    cases D
    · exact near_left j z k
    · exact near_right j z k
  rw [e,pe]
  change (j.A.F (j.A.h (pt j z (k+sign D)) b)).age.val = _
  rw [s]
  rfl

/-- As `Window.served`, with the bounds of the time of the read. -/
theorem Window.served_at (W : Window j z a N) {K : ℕ} (k0 : 0 ≤ k) (kQ : k < j.s.Q) (work : Control.D j.s → ℕ) (size : ∀ y, work y ≤ K)
    (mn : m+(K+1)*highN j.s ≤ n) (nN : n ≤ N) (all : ∀ i, m ≤ i → i ≤ n → member j.A (pt j z k) (date a i))
    (act : ∀ i, m ≤ i → i ≤ n → ∀ b : Time, date a m ≤ b → b ≤ date a n → (∀ y, j.A.h y b = j.A.h y (date a i)) → ∀ y : Control.D j.s,
      Control.Follows (j.inputAt (pt j z k) b) y → work y = 0 ∨ work y < work (j.data (pt j z k) (date a i))) :
    work (j.data (pt j z k) (date a n)) = 0 := by
  have g := j.ground
  have run : Fourteen.IntervalChecks j.A.M j.A.h (pt j z k) (date a m) (date a n) := by
    refine ⟨g.tests,g.regular.right,g.regular.finite,fun b l h => ?_,fun b l h => ?_⟩
    · obtain ⟨i,q,e,_,s⟩ := grid_of (j := j) l h
      rw [s]
      exact (g.letters _ (by rw [show (j.A.F (j.A.h (pt j z k) (date a i))).kind = .member from all i q e]; trivial)).1
    · exact W.guards (by omega) (by omega) ((date_le.mpr (Nat.zero_le _)).trans l) (h.trans (date_le.mpr nN))
  refine Fourteen.ready run (work := fun y => work (j.cell y).2) (fun _ => size _) ?_ ?_
  · intro b y l r action
    obtain ⟨i,mi,iN,_,s⟩ := grid_of (j := j) l r
    have key := act i mi iN b l r s _ (j.physical _ _ _ action)
    change work (j.cell y).2 = 0 ∨ work (j.cell y).2 < work (j.cell (j.A.h (pt j z k) b)).2
    rw [s (pt j z k)]
    exact key
  · change date a m+((K:Time)+1)*((highN j.s:ℕ):Time) ≤ date a n
    unfold date
    exact_mod_cast (by omega : a+m+(K+1)*highN j.s ≤ a+n)

/-- All pitches are low or at the last age. -/
def topped (j : Stage p d) (z : ℤ) (a i : ℕ) : Prop := ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k i ≤ j.s.Q ∨ rowAge j z a k i+1 = j.s.U

/-- **One pitch crosses.** If the inner neighbour has begun its new period, the pitch does so within 137 upper dwells. -/
theorem Tall.crosses (H : Tall j z a m₀ N) (W : Window j z a N) (top : ∀ i, m₀ ≤ i → i ≤ N → topped j z a i)
    (k0 : 0 ≤ k) (kQ : k < j.s.Q) (mm : m₀ ≤ m)
    (inner : ∀ i, m ≤ i → i ≤ N → (k < center j.s → rowAge j z a (k+1) i ≤ j.s.Q) ∧ (center j.s < k → rowAge j z a (k-1) i ≤ j.s.Q))
    (mn : m+136*highN j.s ≤ n) (nN : n ≤ N) : rowAge j z a k n ≤ j.s.Q := by
  have two := two_le j
  have B := big_age W.fund
  have ec : center j.s = ((j.s.Q/2:ℕ):ℤ) := by unfold center; omega
  have z0 := W.served_at k0 kQ lastWork lastWork_le (by omega : m+(135+1)*highN j.s ≤ n) nN
    (fun i mi iN => (whole.claims (H.row i (by omega) (by omega)) k0 kQ).1) (by
    intro i mi iN b lb bn s y f
    have w := H.row i (by omega) (by omega)
    have c0 := w.claims k0 kQ
    have mem : (j.inputAt (pt j z k) b).center.2.kind = .member := by
      change (j.A.F (j.A.h (pt j z k) b)).kind = _
      rw [s]; exact c0.1
    have cold : (cells (j.inputAt (pt j z k) b)).center.frozen.val = 0 := by
      change (j.A.F (j.A.h (pt j z k) b)).frozen.val = 0
      rw [s]; exact H.cold i (by omega) (by omega) k k0 kQ
    have age : (cells (j.inputAt (pt j z k) b)).center.age.val = rowAge j z a k i := by
      change (j.A.F (j.A.h (pt j z k) b)).age.val = _
      rw [s]; rfl
    have e : j.data (pt j z k) (date a i) = (j.inputAt (pt j z k) b).center.2 := (congrArg (fun q => (j.cell q).2) (s _)).symm
    have ti := top i (by omega) (by omega)
    have eU : (p.lev j.n).U = j.s.U := rfl
    have eU' : (atLevel p.base j.n).U = j.s.U := rfl
    rcases ti k k0 kQ with low|high
    · left
      refine ite_eq_right (fun h => ?_)
      have below : (cells (j.inputAt (pt j z k) b)).center.age.val < j.s.U-1 := by omega
      have st := (calm_owed f mem h.1 cold (.inr below)).1
      have a1 : y.core.val.age.val = (cells (j.inputAt (pt j z k) b)).center.age.val ∨
        y.core.val.age.val = (cells (j.inputAt (pt j z k) b)).center.age.val+1 := st
      have := h.2
      omega
    rw [e]
    -- every member sibling accepts the cut
    have acc : ∀ D, (j.inputAt (pt j z k) b).adjacent D → ((cells (j.inputAt (pt j z k) b)).side D).kind = .member →
        siblings (cells (j.inputAt (pt j z k) b)).center ((cells (j.inputAt (pt j z k) b)).side D) D →
        acceptsCut (cells (j.inputAt (pt j z k) b)).center ((cells (j.inputAt (pt j z k) b)).side D) := by
      intro D adj my link
      obtain ⟨ck,cy,y0,yQ,ya⟩ := read_side s w k0 kQ adj my link
      have ty := ti (k+sign D) y0 yQ
      have inn := inner i mi (by omega)
      unfold acceptsCut Thirteen.ahead centerDist
      rw [ck,cy,ya,show center (p.lev j.n) = center j.s from rfl]
      have h1 := abs_cases (k-center j.s)
      have h2 := abs_cases (k+sign D-center j.s)
      cases D
      · simp only [sign,Bool.false_eq_true,ite_false] at *
        have pr := pair_ages (w (k-1) (by omega) (by omega))
        rw [sub_add_cancel] at pr
        rw [← sub_eq_add_neg] at *
        unfold stepIn at pr
        have eV : (p.lev j.n).U = j.s.U := rfl
        rcases lt_or_ge (center j.s) k with h|h
        · have := inn.2 h
          have := pr.2 (by omega)
          left
          constructor <;> omega
        · have := pr.1 (by omega)
          right
          constructor <;> omega
      · simp only [sign,ite_true] at *
        have pr := pair_ages (w k (by omega) (by omega))
        unfold stepIn at pr
        have eV : (p.lev j.n).U = j.s.U := rfl
        rcases lt_or_ge k (center j.s) with h|h
        · have := inn.1 h
          have := pr.1 h
          left
          constructor <;> omega
        · have := pr.2 h
          right
          constructor <;> omega
    have high' : (cells (j.inputAt (pt j z k) b)).center.age.val = j.s.U-1 := by omega
    refine last_work f mem high' cold (fun _ => ?_) (fun _ _ => acc)
    by_cases mid : (cells (j.inputAt (pt j z k) b)).center.addr.val = center j.s
    · exact .inr mid
    left
    by_contra held
    have rs : resident j.r j.h z ⟨pt j z k,b⟩ := by
      have h0 : headAt j.r j.h ⟨pt j z k,b⟩ = headAt j.r j.h ⟨pt j z k,date a i⟩ := by
        unfold headAt
        exact congrArg j.r.state (s _)
      have h1 : (headAt j.r j.h ⟨pt j z k,date a i⟩).kind = .member := c0.1
      have h2 : ((headAt j.r j.h ⟨pt j z k,date a i⟩).addr.val:ℤ) = k := c0.2
      unfold resident
      rw [h0]
      exact ⟨by rw [h1]; trivial,by rw [h1]; decide,by rw [h2]; rfl⟩
    obtain ⟨D,adj,my,link,no⟩ := j.cut_peer rs mem high' mid
      (W.guards (by omega) (by omega) ((date_le.mpr (Nat.zero_le _)).trans lb) (bn.trans (date_le.mpr nN))) (cohort_congr s w.cohort) held
    exact no (acc D adj my link))
  rcases top n (by omega) nN k k0 kQ with h|h
  · exact h
  · exfalso
    unfold lastWork at z0
    rw [ite_eq_left (by exact ⟨(whole.claims (H.row n (by omega) nN) k0 kQ).1,h⟩)] at z0
    have := (march_range (j.data (pt j z k) (date a n)).marchWait).1
    split_ifs at z0
    omega

/-- **The wave.** The pitches at a gap up to g from the centre have begun the new period (g+1)·136 upper dwells after the row was topped. -/
theorem Tall.wave (H : Tall j z a m₀ N) (W : Window j z a N) (top : ∀ i, m₀ ≤ i → i ≤ N → topped j z a i) (g : ℕ) :
    ∀ k : ℤ, 0 ≤ k → k < j.s.Q → |k-center j.s| ≤ g → ∀ n, m₀+(g+1)*(136*highN j.s) ≤ n → n ≤ N → rowAge j z a k n ≤ j.s.Q := by
  have two := two_le j
  have ec : center j.s = ((j.s.Q/2:ℕ):ℤ) := by unfold center; omega
  induction g with
  | zero =>
    intro k k0 kQ kg n ln nN
    have := abs_cases (k-center j.s)
    refine H.crosses W top k0 kQ le_rfl (fun i _ _ => ⟨fun h => ?_,fun h => ?_⟩) (by omega) nN <;> omega
  | succ g ih =>
    intro k k0 kQ kg n ln nN
    have e : (g+1+1)*(136*highN j.s) = (g+1)*(136*highN j.s)+136*highN j.s := by ring
    have := abs_cases (k-center j.s)
    refine H.crosses W top k0 kQ (m := m₀+(g+1)*(136*highN j.s)) (by omega) (fun i mi iN => ⟨fun h => ?_,fun h => ?_⟩) (by omega) nN
    · have := abs_cases (k+1-center j.s)
      exact ih (k+1) (by omega) (by omega) (by omega) i mi iN
    · have := abs_cases (k-1-center j.s)
      exact ih (k-1) (by omega) (by omega) (by omega) i mi iN

/-- The dates in which a high row begins its new period. -/
def passN (j : Stage p d) : ℕ := topN j+(j.s.Q+1)*(136*highN j.s)

/-- **A high row begins its new period.** -/
theorem Tall.passes (H : Tall j z a m₀ N) (W : Window j z a N) (early : highN j.s ≤ m₀) (late : j.s.Q*(266*highN j.s) ≤ m₀) (mN : m₀ ≤ N)
    (sites : armSites j z a N) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (ln : m₀+passN j ≤ n) (nN : n ≤ N) : rowAge j z a k n ≤ j.s.Q := by
  unfold passN at ln
  have H' : Tall j z a (m₀+topN j) N := ⟨fun i h => H.row i (by omega),fun i h => H.cold i (by omega),fun i h => H.split i (by omega)⟩
  have two := two_le j
  have ec : center j.s = ((j.s.Q/2:ℕ):ℤ) := by unfold center; omega
  have := abs_cases (k-center j.s)
  exact H'.wave W (fun i mi iN k k0 kQ => H.top W early late mN sites k0 kQ mi iN) j.s.Q k k0 kQ (by omega) n (by omega) nN

end
end Gacs.Paper.SteadyBirth
