module

public import Gacs.Paper.Uniform.LiveReturnPost

/-! §19.11. A read uses the new first post on the same label
and the old center drawer everywhere else. The intervening pull of
other commands may update the result bank, never these sources. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.ReadBack
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair Recover
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}


variable {g : TableAt} {ok : ℕ → Prop} {q : Task} {L : Place} {f : ℕ → Act}
    {r r₀ r₁ n₀ n₁ n₂ : ℕ} {y : Wave.Triple s}

def onWire (v : Literal p m) (y : Wave.Triple s) (d : Seed s) (x : ℤ) (n : ℕ) (j : Box s.next) :=
  match (targetOrder v y).offer j with
  | some q => Repair.field v d x n q
  | none => tray v d x n Slot.util (baseAt j)

def reaching (v : Literal p m) (y : Wave.Triple s) (d : Seed s) (x : ℤ) (n : ℕ) (j : Box s.next) :=
  let l := inputForPacket (targetOrder v y) j
  tray v d x n l.1 l.2

theorem offer {u : Level} {w ℓ : ℕ} {c : Command u w ℓ} {j : Box u} {q : Piece u}
    (yes : c.offer j = some q) : c.toMail = some (q,j) := by
  unfold Command.offer at yes
  split at yes
  · split at yes
    · cases yes;rename_i e f; rw [e,f]
    contradiction
  contradiction

theorem awayDrawer (e : retained k) : drawerSafe k := by
  unfold retained Slot.util at e
  unfold drawerSafe
  omega

theorem home : retained Slot.util := Or.inl rfl
theorem candidate (e : r < 3) : retained (Slot.check r) :=
  .inr (by unfold Slot.check; omega)

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

variable (run : PaidPass v y n r)
include run

theorem postFacts :
    HeldOn v d x n (n+beforeRead (bench p s)) retained ∧
    ∀ j, reaching v y d x (n+beforeRead (bench p s)) j = onWire v y d x n j := by
  let u := bench p s
  have init := keepInputs h reads md cd room (firstJobs run)
  have post := stageResult h reads md cd room (stageJobs run)
  rw [Nat.add_assoc n] at post
  have bank := keepSweep run h reads md cd room
  refine ⟨(init.next (post.1.limit (fun _ _ e => .inl e))).next
    (bank.limit (fun _ _ e => awayDrawer e)),?_⟩
  intro j
  unfold reaching inputForPacket onWire
  cases e : (targetOrder v y).offer j with
  | none =>
    have atArg := centerAt h reads md cd room (firstJobs run) (Recover.space j)
    exact (bank.lanes (Slot.arg 1) (by decide) (.inl (by decide)) _ (Recover.space j)).trans
      ((post.1.lanes (Slot.arg 1) (by decide) (.inr rfl) _ (Recover.space j)).trans atArg)
  | some q =>
    exact (bank.lanes postSlot (by decide) (.inr (by decide)) _ (Repair.fitsAt _).1).trans
      ((post.2 _ _ (offer e)).trans (init.pieces q))


end
end Gacs.Paper.Uniform.Live.Systematic.ReadBack
