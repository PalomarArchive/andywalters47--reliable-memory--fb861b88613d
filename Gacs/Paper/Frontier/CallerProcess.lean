module

public import Gacs.Paper.Frontier.CallerReady
public import Gacs.Paper.Uniform.LiveCallerTally

/-! §§19.7,19.11. The order register is read from the old broadcast on each terminal Compute call and otherwise retained exactly, even at floor zero. The same coupled step supplies the local Process tally at its scheduled age. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}


/-- Outside the third gathering round the order word is chosen from the three banks at the closing age and otherwise retained. During the third round it is the third bank and gathers digits. -/
structure Applied (s : Level) (d : Control.D s) (old new : Memory) : Prop where
  order : (Live.clock s d.core.val.age.val).capture 2 = false →
    new.votes.order = if d.core.val.age.val + 1 = s.process then
      Live.RoundCast.choose old.votes else old.votes.order
  /-- The closing call writes the choice of the three banks, whatever the round. -/
  close : d.core.val.age.val + 1 = s.process →
    new.votes.order = Live.RoundCast.choose old.votes
  tally : Live.Caller.Tally s d old new.narrow

def completed (P : Tower) (n : ℕ) (x y : (P.floor n).S) :=
  Applied (P.lev n) (P.cell n x).2 (bank P n x) (bank P n y)

theorem known {b : ℕ} (cfg : Live.Config) (run : Live.Need → Live.Rows)
    (q : Ten.Input (Live.Cell s b)) {z : Memory}
    (mode : cfg.mode = .guarded) (setup : cfg.setup = 305)
    (order : z.votes.order = (Live.switchWith run cfg q).effect.mail.votes.order)
    (bits : ∀ k < Live.Ribbon.count,
      z.narrow k = (Live.switchWith run cfg q).effect.mail.narrow k) :
    Applied s q.center.raw.2 q.center.scalar z := by
  refine ⟨fun cap => order.trans ?_,fun last => order.trans ?_,
    Live.Caller.emitted cfg run q mode setup bits⟩
  rotate_left
  · change (if decide (q.center.raw.2.core.val.age.val + 1 = s.process) then
      Live.RoundCast.choose q.center.scalar.votes else _) = _
    exact ite_eq_left (decide_eq_true last)
  change (if decide (q.center.raw.2.core.val.age.val + 1 = s.process) then
    Live.RoundCast.choose q.center.scalar.votes else
      (if (Live.clock s q.center.raw.2.core.val.age.val).capture 2 then _
        else q.center.scalar.votes.order)) = _
  rw [cap]
  simp only [decide_eq_true_eq,Bool.false_eq_true,ite_false]

/-- From the Process age on no gathering round is active. -/
theorem settled {n : ℕ} (late : s.process ≤ n) : (Live.clock s n).capture 2 = false := by
  have c : (Live.clock s n).computing = false := decide_eq_false (by omega)
  unfold Live.Clock.capture
  rw [c]
  rfl

theorem bankFits {N : ℕ} {v : Live.Votes}
    (h : v.joined < N ∧ v.broadcast < N ∧ v.order < N) (r : Fin 3) :
    Live.RoundCast.bank r v < N := by
  unfold Live.RoundCast.bank
  split
  · exact h.1
  split
  · exact h.2.1
  exact h.2.2

theorem writeFits (s : Level) (aux : ℕ) (i : Ten.Input Live.Terminal)
    (ctr : i.center.old.joined < 2^Store.wide s ∧ i.center.old.broadcast < 2^Store.wide s ∧
      i.center.old.order < 2^Store.wide s)
    (side : ∀ j, (i.side j).old.joined < 2^Store.wide s ∧
      (i.side j).old.broadcast < 2^Store.wide s ∧ (i.side j).old.order < 2^Store.wide s) :
    Live.RoundCast.write s aux i < 2^Store.wide s := by
  unfold Live.RoundCast.write
  split
  · unfold Live.RoundCast.choose Live.RoundCast.vote
    split_ifs <;> first | exact ctr.1 | exact ctr.2.1
  unfold Live.RoundCast.cast
  dsimp only
  split
  · split
    · split
      · have m : 1 ≤ Store.wide s := by unfold Store.wide Bus.orderBits; omega
        have h : 2^Store.wide s = 2 * 2^(Store.wide s-1) := by
          rw [← pow_succ',Nat.sub_add_cancel m]
        rw [h]
        exact Bus.digit_fits (by cases i.center.digit <;> decide)
          (Nat.mod_lt _ (Nat.two_pow_pos _))
      exact bankFits ctr _
    split
    · split
      · exact bankFits ctr _
      exact bankFits (side _) _
    exact bankFits ctr _
  exact bankFits ctr _

theorem physicalOrder (p : Plan) (q : Physical.Input s) :
    let z := (Physical.switch p q).effect.mail
    z.votes.order < 2^Store.wide s := by
  intro z
  refine writeFits s _ _ (Store.bounded s _ q.center.2.2.1.val) ?_
  intro j
  dsimp only [Live.ports,Live.looks,Live.examine,Physical.switch,Physical.old,Physical.cell]
  split
  · exact Store.bounded s _ _
  exact ⟨Nat.two_pow_pos _,Nat.two_pow_pos _,Nat.two_pow_pos _⟩

theorem bottomProcess (mode : P.jobs.mode = .guarded) (setup : P.jobs.setup = 305)
    {i : Source P} {z : (P.floor 0).S}
    (step : Ten.produced (P.floor 0).L (P.floor 0).Tr i z) : completed P 0 i.center z := by
  let q := neighborhood P.low (triple P i)
  let b := (Physical.switch P.jobs q).effect.mail
  let c := b.votes.localBits
  have eq := Store.read_fields P.low c b
  have order : (bank P 0 z).votes.order = b.votes.order := by
    rw [baseMemory step]
    have f := congrArg Votes.order eq.1
    exact f.trans (Nat.mod_eq_of_lt (physicalOrder P.jobs q))
  have bits : ∀ k < Live.Ribbon.count, (bank P 0 z).narrow k = b.narrow k := by
    rw [baseMemory step]
    exact eq.2.2.2
  rw [completed,Tower.cell,bank,oldTag step]
  exact known (Physical.config P.low P.jobs) P.jobs.codec (Physical.old q) mode setup order bits

theorem upperProcess (mode : p.mode = .guarded) (setup : p.setup = 305)
    (same : P.program.rules = (machine v).rules Template.calls)
    {i : Ten.Input (P.floor (n+1)).S} {z : (P.floor (n+1)).S}
    (step : Ten.produced (P.floor (n+1)).L (P.floor (n+1)).Tr i z)
    (occupied : (P.cell (n+1) z).2.kind.live) (shape : Shape m (upper P n i)) :
    completed P (n+1) i.center z := by
  have b := registered same step occupied shape
  exact known (p.cfg (P.lev (n+1))) p.codec (input (upper P n i).blur) mode setup b.order b.narrow


end
end Gacs.Paper.Frontier.Caller

