module

public import Cont.RootLate
public import Cont.Land
public import Gacs.Paper.S17.Pledge

/-! **The address which the root hands on.** `fits` of `Mine/Land.lean` for the root in stage terms: a cell which is present
at the next pitch, with its direct guard, reads the root cell on the side of the root; the address beyond the end address is
a legal growth address; and a member with its growth flag to k is compatible with a growth child toward k. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Control Gap15
open Gacs.Paper.Frontier Gacs.Paper.Frontier.WorkBand
open Stage Stage.Ballot Stage.Pending
open Ten (Input)
open scoped Classical ENNReal
noncomputable section

/-- **One input.** The neighbour on the side !k is a member at the end address toward k with its growth flag to k. -/
theorem fits_member {s : Level} {i : Input (Control.S s)} {k : Bool} (mem : (i.side (!k)).2.core.val.kind = .member)
    (addr : (i.side (!k)).2.core.val.addr.val = endAddr s k) (grow : (i.side (!k)).2.core.val.growing k = true) :
    SteadyBirth.fits i k := by
  have q := (stages s).1
  have ea : ((front i).side (!k)).addr.val = endAddr s k := addr
  have ek : ((cells i).side (!k)).kind = .member := mem
  have sl : Control.slot i (!k) = endAddr s k + sign k := by
    unfold Control.slot; rw [ea,Thirteen.reverse_sign]; ring
  have us : usual s (endAddr s k + sign k) ∧ arm s k (endAddr s k + sign k) := by
    cases k <;> simp only [usual,arm,endAddr,sign,Bool.false_eq_true,ite_false,ite_true] <;> constructor <;> omega
  have rng : Control.slot i (!k) ∈ Set.Ico (-(2*(s.Q:ℤ))) (3*(s.Q:ℤ)) := by
    rw [sl,Set.mem_Ico]
    have := us.1
    unfold usual at this
    omega
  refine ⟨rng,?_,⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩,?_,
    ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion (ek.symm.trans h)⟩,fun h => Kind.noConfusion h,fun _ _ => ?_,
    fun _ al => by rw [ek] at al; exact (Thirteen.member_off_arm al).elim⟩
  · change usual s (Control.slot i (!k)) ∧ arm s (!!k) (Control.slot i (!k))
    rw [sl,Bool.not_not]; exact us
  · rw [ek]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
  · change (i.side (!k)).2.core.val.growing (!!k) = true
    rw [Bool.not_not]; exact grow

variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ} {lo hi : Time} {pivot : ℕ}

/-- **The port.** A present cell with its direct guard reads the live cell one pitch behind it on that side. -/
theorem root_port (y : ℤ) (k : Bool) {q : Time} (g : Fourteen.guard j.M j.h y q true) (on : j.M.L.present (j.h y q))
    (live : (j.cell (j.h (giver j.M y k) q)).2.kind.live) :
    (j.take (ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.h q) y))).side (!k) = j.cell (j.h (giver j.M y k) q) := by
  have see : seenLetter j.M.L (j.h (giver j.M y k) q) := j.ground.letters _ live
  exact congrArg j.cell (bid_port j.ground.regular (.inl rfl) g on see).1

/-- **The root fits.** On a stretch, at a date at which the end member toward k has its growth flag, each present guarded
cell at the next pitch gets a legal address from it. -/
theorem stretch_fits (b : Stretch j o lo hi pivot) (k : Bool) {q : Time} (lq : lo ≤ q) (qh : q ≤ hi)
    (flag : (j.cell (j.h (Nineteen.place j.s o (endIx j.s k)) q)).2.core.val.growing k = true)
    {y : ℤ} (next : giver j.M y k = Nineteen.place j.s o (endIx j.s k))
    (g : Fourteen.guard j.M j.h y q true) (on : j.M.L.present (j.h y q)) :
    SteadyBirth.fits (j.take (ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.h q) y))) k := by
  obtain ⟨on',_,en⟩ := end_on j.s k
  have row := b.strip.rows q ⟨lq,qh⟩
  have m : (j.cell (j.h (Nineteen.place j.s o (endIx j.s k)) q)).2.kind = .member := (row.2.2 _ on').2
  have idx : index (Control.actor (j.cell (j.h (Nineteen.place j.s o (endIx j.s k)) q))).toHead = (endIx j.s k:ℤ) :=
    row.1.2 _ on'
  have legal : Twelve.legal (Control.actor (j.cell (j.h (Nineteen.place j.s o (endIx j.s k)) q))).toHead :=
    Control.legal_actor _
  have addr : (Control.actor (j.cell (j.h (Nineteen.place j.s o (endIx j.s k)) q))).addr.val = endAddr j.s k := by
    have inn : innerAddr j.s (Control.actor (j.cell (j.h (Nineteen.place j.s o (endIx j.s k)) q))).addr := by
      have m' : (Control.actor (j.cell (j.h (Nineteen.place j.s o (endIx j.s k)) q))).kind = .member := m
      simpa only [Twelve.legal,m'] using legal
    rw [←en,←idx]
    unfold index
    exact (Int.emod_eq_of_lt inn.1 inn.2).symm
  have port := root_port y k g on (by rw [next,m]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩)
  rw [next] at port
  refine fits_member ?_ ?_ ?_
  · rw [port]; exact m
  · rw [port]; exact addr
  · rw [port]; exact flag

/-- The same from `Ready` at that date. -/
theorem ready_fits (b : Stretch j o lo hi pivot) (k : Bool) {q : Time} (lq : lo ≤ q) (qh : q ≤ hi)
    (r : Ready (j.cell (j.h (Nineteen.place j.s o (endIx j.s k)) q)) k)
    {y : ℤ} (next : giver j.M y k = Nineteen.place j.s o (endIx j.s k))
    (g : Fourteen.guard j.M j.h y q true) (on : j.M.L.present (j.h y q)) :
    SteadyBirth.fits (j.take (ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.h q) y))) k :=
  stretch_fits b k lq qh r.grows next g on

end
end Gacs.Paper.SteadyBirth
