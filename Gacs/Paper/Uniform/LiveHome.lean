module

public import Gacs.Paper.Uniform.LiveInk
public import Gacs.Paper.Uniform.LiveBankInit

/-! §19.5. Write a clean upper line as systematic information
in the corresponding tiled lower row. The old upper symbols
may differ independently across consecutive colonies. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

open Seventeen Desk Desk.Wave
open scoped Template.Eval

open Frontier
open Strong (Word)
abbrev UpperRow (s : Level) := ℤ → Upper.Raw s.next (slots Access.fixed s.next)
abbrev Extra (s : Level) := ℤ → Twenty.Packets s (slots Access.fixed s).packet

variable {s : Level} {p : Plan} {m : ℕ} (v : Literal p m)
    (u : UpperRow s) (paint : Bool) (coins : ℕ → ℤ → Bool) (wide : Extra s)
    {x i : ℤ}

def triple (x : ℤ) : Wave.Triple s :=
  ⟨u x,fun j => u (peer s.next x j),fun _ => true⟩

def informationAt (k : ℤ) :=
  let j := Turn.seat s.next k
  Upper.readBit (Desk.narrow (u (k-j))) j.toNat

def seed : Seed s := load s paint coins (informationAt u) wide

/-- Every true address reads its own column of the encoded upper
word. Independent of the arbitrary residual packet and coin data. -/
theorem located (root : Turn.seat s.next x = 0) (a : Wave.inside s.next i) :
    ((seed u paint coins wide).memo v x 0 i).narrow 2 =
      Upper.readBit (Desk.narrow (u x)) i.toNat := by
  rw [seed,readsOld,informationAt,Seed.position root a,add_sub_cancel_right]

/-- Every upper letter is live and has the color of the tiling. -/
def honest := ∀ k, Turn.seat s.next k = 0 → (u k).2.1.kind.live ∧ (u k).2.1.core.val.color = paint

theorem honest.ink {u : UpperRow s} {paint : Bool} (r : honest u paint) (root : Turn.seat s.next x = 0) :
    Inked (task (triple u x)) paint :=
  inked (r x root).2 (fun j => (r _ (peer_root root j)).2) (fun _ => rfl)

theorem valid {paint : Bool} (r : honest u paint) (root : Turn.seat s.next x = 0) :
    Table.clean (task (triple u x)) ∧ Boot.live (task (triple u x)) := by
  have h (k : ℤ) (e : Turn.seat s.next k = 0) : (u k).2.1.kind ≠ .vac := by
    have t := (r k e).1
    intro y
    rw [y] at t
    contradiction
  exact ⟨⟨fun bad => h _ root bad.1,fun j bad => h _ (peer_root root j) bad.1⟩,(r x root).1⟩

/-- These assumptions concern only literal hardware budgets. The
mailbox and latch clauses follow from the assembled initial words. -/
theorem cleared (mode : p.mode = .guarded) (cost : Funded v (task (triple u 0))) :
    EmptyMail v (seed u paint coins wide) :=
  empty v s paint coins _ wide cost mode

end
end Gacs.Paper.Uniform.Live.Systematic
