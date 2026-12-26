module

public import Gacs.Paper.Frontier.RelayInstall
public import Gacs.Paper.Frontier.RelayHold
public import Gacs.Paper.Frontier.WorkBandSource

/-! §19.5. From each terminal's final read to the loader, no other job may write the same argument. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

namespace Loading
open Systematic
variable {c : Live.Visit} {d k h : ℕ}


theorem endEq (s : Level) (i : ℕ) (r : Fin 3) (d : Bool) :
    copyEnd (localVisit s i) r (portSlot d) = Adj.slotStart s r d + 347*s.Q := by
  unfold copyEnd Adj.slotStart
  dsimp only
  cases d <;> rw [Nat.succ_mul] <;> exact (Nat.add_assoc _ _ _).symm

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
open Caller.Field
variable (b : Passage j o lo hi pivot r) (on : i < j.s.Q)
include b on

theorem lastHeld (side : Bool) (lu : lo < u) (th : t ≤ hi)
    (op : PhysicalRead j.A (point j o i) u t)
    (hit : heightAt j o i u+1 = copyEnd (localVisit j.s i) r (portSlot side)) :
    Caller.Field.pin a j (dst (portSlot side)) (atPitch a j o t i) =
      Caller.Field.pin a j (dst (portSlot side)) (atPitch a j o u i) := by
  rw [endEq] at hit
  have size := (stages j.s).1
  have endQuiet : RelayVote.gate j.s.Q i (347*j.s.Q-1) (Adj.rowRail side) (Live.Ribbon.arg side) = RelayVote.hold (Live.Ribbon.arg side) := by
    unfold RelayVote.gate RelayVote.hold
    split_ifs <;> first | rfl | omega
  have rule := Adj.install a j side b on lu th op (347*j.s.Q-1) (by omega) (by omega)
  rw [endQuiet] at rule
  simp only [RelayVote.hold,actBit,RelayVote.read] at rule
  cases side <;> exact rule

theorem copy (fee : launchRoom j o lo r) (side : Bool) (range : w ∈ Set.Icc lo hi)
    (load : sendAge j.s r ≤ heightAt j o i w) (stop : heightAt j o i w < resetAge j.s r) :
    let z := portSlot side
    ∃ u t, lo < u ∧ t ≤ w ∧ PhysicalRead j.A (point j o i) u t ∧
      heightAt j o i u+1 = copyEnd (localVisit j.s i) r z ∧
      heightAt j o i t = copyEnd (localVisit j.s i) r z ∧
      Caller.Field.pin a j (dst z) (atPitch a j o w i) =
        Caller.Field.pin a j (dst z) (atPitch a j o u i) := by
  intro z
  have protectedPin : 128 ≤ dst z := by unfold z;cases side <;> decide
  let V := localVisit j.s i
  let h := copyEnd V r z
  have pay : calendarFee V.setup ≤ V.s.plan.R := paid i b.room
  have last := interval j.s r b.room
  have p : Warp.ready V + 1 ≤ h := (room pay r z).1
  have arrive : h ≤ sendAge j.s r := (room pay r z).2.2.1
  have ahead : threshold j.s r < h := by
    unfold h copyEnd threshold
    have size := (stages j.s).1
    have pos : 0 < V.code := by change 0 < (305+42)*j.s.Q;omega
    have extra := Nat.mul_pos (Nat.succ_pos z.val) pos
    change Wave.origin j.s r + Eval.unit j.s <
      Wave.origin j.s r + Eval.unit j.s + Systematic.pre V r.val + (z.val+1)*V.code
    exact lt_of_le_of_lt le_self_add (Nat.lt_add_of_pos_right extra)
  obtain ⟨u,t,lu,tw,op,age,step,value,_⟩ := trace b on fee range (h-1)
    (by omega) (by omega) (Caller.Field.pin a j (dst z))
    (fun u => Caller.Field.pin a j (dst z) (atPitch a j o u i)) (by
      intro d e ld eh read late early
      have cycle : heightAt j o i d < Wave.origin V.s r + Eval.span V.s :=
        lt_of_le_of_lt early (show heightAt j o i w < Wave.origin j.s r + Eval.span j.s by omega)
      split
      next atEnd =>
        exact lastHeld a j b on side ld eh read (by change _ = h; omega)
      next later =>
        have start : h ≤ heightAt j o i d := by omega
        have law := call a j b on ld eh read (show Warp.ready V ≤ heightAt j o i d by omega)
          (by omega) (watched z) protectedPin (afterPort start (early.trans_lt stop))
        have law₂ := law.trans (stable pay r z (start.trans (Nat.le_succ _)) cycle _)
        have old := (inStrip a j
          on b.strip b.time ld eh read).old
        rw [ite_eq_right (by change heightAt j o i d + 1 ≠ h; omega),lines,old] at law₂
        unfold z at law₂ ⊢
        cases side <;> exact law₂)
  exact ⟨u,t,lu,tw,op,by change _ = h;omega,by change _ = h;omega,value⟩
end Loading
end
end Gacs.Paper.Frontier.WorkBand
