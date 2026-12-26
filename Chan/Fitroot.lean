module

public import Chan.Run
public import Chan.Land
public import Cont.RootFits

/-! **The end cell of a standing row hands a legal channel address on.** -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Chan
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
open Ten (Input)
noncomputable section

theorem fits_member {s : Level} {i : Input (Control.S s)} {k : Bool} (mem : (i.side (!k)).2.core.val.kind = .member)
    (addr : (i.side (!k)).2.core.val.addr.val = endAddr s k) : Chan.fits i k := by
  have q := (stages s).1
  have ea : ((front i).side (!k)).addr.val = endAddr s k := addr
  have ek : ((cells i).side (!k)).kind = .member := mem
  have sl : Control.slot i (!k) = endAddr s k + sign k := by
    unfold Control.slot; rw [ea,Thirteen.reverse_sign]; ring
  have us : usual s (endAddr s k + sign k) ∧ Twelve.arm s k (endAddr s k + sign k) ∧
      -(s.Q:ℤ)+1 ≤ endAddr s k + sign k ∧ endAddr s k + sign k ≤ 2*s.Q-2 := by
    cases k <;> simp only [usual,Twelve.arm,endAddr,sign,Bool.false_eq_true,ite_false,ite_true] <;> refine ⟨?_,?_,?_,?_⟩ <;> omega
  have rng : Control.slot i (!k) ∈ Set.Ico (-(2*(s.Q:ℤ))) (3*(s.Q:ℤ)) := by
    rw [sl,Set.mem_Ico]
    have := us.1
    unfold usual at this
    omega
  refine ⟨rng,?_,⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩,?_,
    ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion (ek.symm.trans h)⟩,fun h => Kind.noConfusion h,fun _ h => Kind.noConfusion h,
    fun _ al => by rw [ek] at al; exact (Thirteen.member_off_arm al).elim⟩
  · change usual s (Control.slot i (!k)) ∧ Twelve.arm s (!!k) (Control.slot i (!k)) ∧ -(s.Q:ℤ)+1 ≤ Control.slot i (!k) ∧ Control.slot i (!k) ≤ 2*s.Q-2
    rw [sl,Bool.not_not]; exact us
  · rw [ek]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩

variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ} {lo hi : Time}

theorem Run.fits (R : Run j o lo hi) (k : Bool) {q : Time} (lq : lo ≤ q) (qh : q ≤ hi)
    {y : ℤ} (next : giver j.M y k = Nineteen.place j.s o (endIx j.s k)) (g : Fourteen.guard j.M j.h y q true) (on : j.M.L.present (j.h y q)) :
    Chan.fits (j.take (ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.h q) y))) k := by
  obtain ⟨on',_,en⟩ := end_on j.s k
  have m := R.mem lq qh on'
  have port := root_port y k g on (by rw [next,m]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩)
  rw [next] at port
  refine fits_member ?_ ?_
  · rw [port]; exact m
  · rw [port,← en]; exact R.addr lq qh on'

end
end Gacs.Paper.SteadyBirth.Chan
