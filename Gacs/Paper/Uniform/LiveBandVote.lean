module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveBandSteady

/-! §19.11. The last repeat of a vote sees the original three high-band candidates. Counting is pointwise and needs agreement only on the particular bit read by the packet. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Bands
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z r : ℕ} {y : Wave.Triple s}


def question (a : ℕ) := Act.vote (none,high a) (none,high (a+1)) (none,high (a+2))

structure Ballot (s : Level) (q : Task) (k a : ℕ) : Prop where
  simple : q.leg = none
  empty : q.pending = none
  stable : ∀ e, a ≤ e → e ≤ a+2 → untouched s q e
  follows : ∀ o, o.put = none → Mail.code o k true = Mail.idle →
    (q.assign o).put = none ∧ Mail.code (q.assign o) k true = (none,question a)

theorem tallyAt (s : Level) (e : k < a ∨ a+2 < k) :
    Ballot s (tally k a) k a := by
  refine ⟨rfl,rfl,?_,?_⟩
  · intro l lo hi
    apply gate
    intro o zero b d
    have n : l ≠ k := by omega
    exact ⟨zero,by simpa only [Mail.code,Orders.majority,Orders.act,Mail.equality,n,false_and,ite_false]
      using d⟩
  intro o l w
  refine ⟨l,Prod.ext (Prod.mk.inj w).1 ?_⟩
  change (o.majority k a (a+1) (a+2)).action (high k) = question a
  simp only [question,Orders.majority,Orders.act,high,ite_true]

theorem commitBallots (u : Visit) {w ℓ : ℕ} (C : Command u.s w ℓ) (s : Level) :
    Ballot s (u.commit C) Slot.hold 5 ∧
    (C.fromMail.isSome = true → Ballot s (u.commit C) Slot.updated 19) := by
  cases b : C.fromMail.isSome
  · have g : u.commit C = tally Slot.hold 5 := by simp [Visit.commit,b];rfl
    exact ⟨g ▸ tallyAt s (by decide),by simp⟩
  have g : u.commit C = assign (fun o =>
      (o.majority Slot.hold 5 6 7).majority Slot.updated 19 20 21) := by
    simp [Visit.commit,b];rfl
  rw [g]
  have free {l : ℕ} (z : l ≠ Slot.hold) (e : l ≠ Slot.updated) :
      untouched s (assign (fun o =>
        (o.majority Slot.hold 5 6 7).majority Slot.updated 19 20 21)) l := by
    apply gate
    intro o l₀ h w
    exact ⟨l₀,by simpa only [Mail.code,Orders.majority,Orders.act,Mail.equality,z,e,
        false_and,ite_false] using w⟩
  refine ⟨⟨rfl,rfl,?_,?_⟩,fun _ => ⟨rfl,rfl,?_,?_⟩⟩
  · intro l a b;exact free (by unfold Slot.hold;omega) (by unfold Slot.updated;omega)
  · intro o e t;exact ⟨e,Prod.ext (Prod.mk.inj t).1 rfl⟩
  · intro l a b;exact free (by unfold Slot.hold;omega) (by unfold Slot.updated;omega)
  intro o e t;exact ⟨e,Prod.ext (Prod.mk.inj t).1 rfl⟩

def highBox (room : Slot.boxes ≤ mailCount s) (g : k < 30) : Box s :=
  ⟨high k,smallBox room (allocated s g true)⟩

variable {q : Task}
theorem instruction (U : Ballot s q k a) (e : issuedAt v y i n = q)
    (d : Seed s) (x : ℤ) (t : ℕ) (b : k < 30) :
    let z := LocalCopy.outgoing v d x i t y n
    z.put = none ∧ Mail.code z k true = (none,question a) := by
  let o := Gacs.Paper.Uniform.Live.Deck23.lanesOf s.next (d.port v x t i) {}
  have f := U.follows o (Gacs.Paper.Uniform.Live.Deck23.mailOnly _ _).1 (Gacs.Paper.Uniform.Live.Deck23.spared _ _ k true (by omega))
  simp only [LocalCopy.outgoing,e,U.empty,U.simple,carrying_none]
  exact f


end
end Gacs.Paper.Uniform.Live.Parity.Bands

