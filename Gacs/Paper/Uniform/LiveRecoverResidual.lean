module

public import Gacs.Paper.Uniform.LiveRecoverMoments

/-! §19.1. All eight residual measurements are repeated on a trial word before the candidate can win priority. Every pitch sees the same test even with unconstrained old check registers. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Tree
open Gacs.Strong (Word)
open Twelve RS Parity
variable {d n t k m i j : ℕ}
set_option synthInstance.maxSize 1024

namespace Tape
variable {x : Trace} {a b : Register} {y : Fin n → Wire.Row d}

def challenge : ℕ → Tape
  | 0 => .localOp passed Expr.one
  | j+1 => .join (challenge j) (.join (observeAt proposed j pending) (.localOp passed inspect))

theorem challengeOff (s : Saved a) (diff : a ≠ passed) : off a (challenge k) := by
  induction k with
  | zero => exact diff
  | succ _ ih => exact ⟨ih,observeOff s s.2,diff⟩

def residual (y : Fin n → Wire.Row d) (k : ℕ) :=
  (List.range k).all (fun j => Wire.empty (Wire.scan y j))

theorem challengeFlag (p : Executes d n x t (challenge k)) (h : k ≤ 8)
    (input : slot d n x t proposed = y) (i : Fin n) :
    Flag (localBank d x (atEnd d n t (challenge k)) i.val) (residual y k) := by
  induction k with
  | zero =>
    have f := p.applied (by decide) i
    change Wire.value (slot d n x (atEnd d n t (challenge 0)) passed i) = _
    rw [challenge,f]
    exact Wire.one _
  | succ k ih =>
    rw [challenge,afterJoin,afterJoin]
    obtain ⟨old,suffix⟩ := p.both
    obtain ⟨test,update⟩ := suffix.both
    have good := ih old (by omega)
    have view := old.frozen memProposed (challengeOff memProposed (by decide))
    have bit := test.frozen memPassed (observeOff memPassed memPassed.2)
    let a := atEnd d n t (challenge k)
    let b := atEnd d n a (observeAt proposed k pending)
    have prior : Flag (localBank d x b i.val) (residual y k) :=
      (congrArg Wire.value (congrFun bit i)).trans good
    have diff : localBank d x b i.val pending = Wire.scan y k :=
      (observes test (by omega) (by unfold External;decide) i).trans
        (congrArg (fun row => Wire.scan row k) (view.trans input))
    change Wire.value (slot d n x (atEnd d n b (.localOp passed inspect)) passed i) = _
    have effect := update.applied (by have := inspectBill.2;omega) i
    rw [effect,inspect_eq prior]
    rw [diff]
    simp only [residual,List.range_succ,List.all_append,List.all_cons,List.all_nil,Bool.and_true]
    rfl

theorem tested (p : Executes d n x t (challenge 8)) (input : slot d n x t proposed = y)
    (i : Fin n) :
    Flag (localBank d x (atEnd d n t (challenge 8)) i.val) (Wire.clear 4 y) :=
  challengeFlag p le_rfl input i

end Tape

end Gacs.Paper.Uniform.Live.Recover.Tree

