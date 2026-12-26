module

public import Gacs.Paper.S17.OldSite

/-! G → 16.1. A real member chain may cross a period boundary. A younger neighbor across that boundary is another member. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

variable {j : Bool} {r w : Cell s}

/-- An address strictly closer to the center than an inner
address is itself inner, for even and odd widths. -/
theorem inner_of_ahead (base : innerAddr s r.addr.val) (near : ahead w r) :
    innerAddr s w.addr.val := by
  unfold ahead centerDist center at near
  unfold innerAddr at base ⊢
  rw [abs_lt] at near
  rcases le_total ((s.Q:ℤ)/2) r.addr.val with e|e
  · rw [abs_of_nonneg (sub_nonneg.mpr e)] at near
    omega
  rw [abs_of_nonpos (sub_nonpos.mpr e)] at near
  omega

/-- A younger straddling peer of a member is another member,
by legal placement and the actual younger-germ exclusion.
An older nonmember can only sit on the last age. -/
theorem crossing_peer (mem : r.kind = .member)
    (legal : Twelve.legal r.toHead) (legal' : Twelve.legal w.toHead)
    (edge : ¬endCell j r.toHead) (kin : siblings r w j) :
    w.kind = .member ∨ Mature w (15000000*s.Q) := by
  by_cases m : w.kind = .member
  · exact Or.inl m
  rcases kin.2.2.1 with same|turn
  · exact Or.inl (inside_peer legal legal' mem edge same kin.2.1)
  rcases turn.crossing with ⟨_,last⟩|⟨near,cut⟩
  · exact Or.inr ⟨kin.2.1,m,last.2.ge.trans le_self_add⟩
  have base := (inner_iff 0 _).mp ((placed 0 _ legal).1 mem)
  exact Or.inl (forcedMember legal' kin.2.1 (inner_of_ahead base near)
    (fun g => turn.second ⟨g,mem,cut⟩))

/-- An actual sibling walk between real current members.
Both sides of every bond are preserved, including any straddle. -/
inductive JoinedRun (A : Scene s S D) (o y z : ℤ) (t : Time) (j : Bool) (n : ℕ) :
    ℤ → ℕ → Prop
  | last : JoinedRun A o y z t j n z n
  | move {x : ℤ} {i : ℕ} (row : Approach A o x y t j (i+1))
      (now : belonging A o x t)
      (kin : siblings (atCell A ⟨x,t⟩) (atCell A ⟨Gap15.near A x j,t⟩) j)
      (rest : JoinedRun A o y z t j n (Gap15.near A x j) i) :
      JoinedRun A o y z t j n x (i+1)

/-- Any prepaid age surplus at the anchor survives the inspected
walk. Without it, the walk itself is still a current support. -/
theorem JoinedRun.age {n : ℕ} (k : JoinedRun A o y z t j n x i)
    (budget : away (atCell A ⟨x,t⟩) (m+i)) : away (atCell A ⟨z,t⟩) (m+n) := by
  induction k with
  | last => exact budget
  | @move x i _ _ kin _ ih =>
    apply ih
    unfold away at budget ⊢
    have h := (link_facts _ _ _ kin).1
    unfold consistentTime common straddle layer cutPair at h
    omega

end
end Gacs.Paper.Seventeen.Locus
