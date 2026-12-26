module

public import Gacs.Paper.Uniform.LiveRoundGoal
public import Gacs.Paper.Uniform.LiveCmdDigits
public import Gacs.Paper.Uniform.LiveAttach
public import Gacs.Paper.Uniform.LiveCount

/-! §§19.5–7. A local coupled write, including a clipped
suffix from an arbitrary side, outside any clock assumption.
The same raw register carries the narrow codec tracks. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk
open Nine Twelve Template Frontier Access
open scoped Classical Template.Eval
noncomputable section

theorem windowSize (s : Level) : 1 ≤ Store.wide s := by
  unfold Store.wide Bus.orderBits
  omega

private theorem register (k : Direction) (x : Sample) :
    let a := (memory k x).votes
    a.joined < 2^Store.wide x.s ∧ a.broadcast < 2^Store.wide x.s ∧
      a.order < 2^Store.wide x.s :=
  Store.bounded _ _ _

private theorem banks (r : Fin 3) (k : Direction) (x : Sample) :
    RoundCast.bank r (memory k x).votes < 2^Store.wide x.s := by
  obtain ⟨a,b,c⟩ := register k x
  unfold RoundCast.bank
  split
  · exact a
  split
  · exact b
  exact c

private theorem castFits (r : Fin 3) (x : Sample) :
    RoundCast.cast x.s (utility x.s.next) (RoundCast.screen x) r < 2^Store.wide x.s := by
  have a := banks r .center x
  unfold RoundCast.cast
  dsimp only
  split
  · split
    · split
      · have m := windowSize x.s
        have h : 2^Store.wide x.s = 2 * 2^(Store.wide x.s-1) := by
          rw [← pow_succ',Nat.sub_add_cancel m]
        rw [h]
        exact Bus.digit_fits (by cases (RoundCast.screen x).center.digit <;> decide)
          (Nat.mod_lt _ (Nat.two_pow_pos _))
      exact a
    split
    · split
      · exact a
      change RoundCast.bank r (side _ x).old.votes < _
      rw [Access.screened]
      split
      · exact banks _ _ _
      unfold RoundCast.bank
      split
      · exact Nat.two_pow_pos _
      split <;> exact Nat.two_pow_pos _
    exact a
  exact a

private theorem localFits (p : Plan) (x : Sample) :
    let a := (p.call x).effect.mail.votes
    a.joined < 2^Store.wide x.s ∧ a.broadcast < 2^Store.wide x.s ∧
      a.order < 2^Store.wide x.s := by
  refine ⟨castFits 0 x,castFits 1 x,?_⟩
  change RoundCast.write x.s (utility x.s.next) (RoundCast.screen x) < _
  unfold RoundCast.write
  split
  · obtain ⟨a,b,_⟩ := register .center x
    unfold RoundCast.choose RoundCast.vote
    split_ifs <;> first | exact a | exact b
  exact castFits 2 x

/-- The one actual serialized output available to every subsequent task. -/
structure Returned (actual intended : Memory) : Prop where
  command : actual.votes.command = intended.votes.command
  joined : actual.votes.joined = intended.votes.joined
  broadcast : actual.votes.broadcast = intended.votes.broadcast
  order : actual.votes.order = intended.votes.order
  retained : actual.retained = intended.retained
  drawn : actual.drawn = intended.drawn
  narrow : ∀ k < Ribbon.count, actual.narrow k = intended.narrow k

variable {p : Plan} {m : ℕ} (v : Literal p m)

theorem registers (x : Sample) (g : Boot.Ports x)
    (shape : Shape m x) (clean : Table.clean x)
    (active : (Template.next x).kind ≠ .vac) (old : x.data.center.2.1.kind ≠ .vac) (space : utility x.s ≤ x.slots.utility) :
    Returned (current (Boot.observe (machine v) x g)).old (p.call x.blur).effect.mail := by
  let y := Boot.observe (machine v) x g
  let r := panel .center y
  let w := (p.call x.blur).effect.mail
  have e := v.scalar_written (extra m) (suffix m) x g shape clean active old space
  have f : (current y).old = Store.load x.s r (Store.store x.s w) := by
    change Store.replace r ((Store.format x.s).get (Access.inner .center y % 2^Store.size x.s)) = _
    rw [show Access.inner .center y % 2^Store.size x.s = Store.store x.s w from e,
      Store.load,Nat.mod_eq_of_lt (Store.fits _ _)]
  change Returned (current y).old w
  rw [f]
  obtain ⟨k,l,n,a⟩ := Store.read_fields x.s r w
  obtain ⟨j,b,o⟩ := localFits p x.blur
  change w.votes.joined < 2^Store.wide x.s at j
  change w.votes.broadcast < 2^Store.wide x.s at b
  change w.votes.order < 2^Store.wide x.s at o
  refine ⟨?_,?_,?_,?_,l,n,a⟩
  · rw [k]; rfl
  · rw [k]; exact Nat.mod_eq_of_lt j
  · rw [k]; exact Nat.mod_eq_of_lt b
  rw [k]; exact Nat.mod_eq_of_lt o

end
end Gacs.Paper.Uniform.Live.Desk

