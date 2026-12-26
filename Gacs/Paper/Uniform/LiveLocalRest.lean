module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveLocalTracks

/-! §§18.5,19.8. All ordinary source and destination slots
are stable between the initial reading of an age and the
advancing call. The active payload and parity indices fit. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


variable {L : Place} {k : ℕ}

def quietPort (o : Orders) : Place → Prop
  | .stack _ => o.get = none
  | .bank z => (∀ a, o.put = some a → z ≠ a.2) ∧ Quiet.line o z = Mail.idle

def oldWord (v : Literal p m) (d : Seed s) (x i : ℤ) (t : ℕ) (L : Place) (k : ℕ) :=
  part (d.array v (x+i) t) L k

def word (v : Literal p m) (d : Seed s) (x i : ℤ) (n : ℕ) (L : Place) (k : ℕ) :=
  oldWord v d x i (date s.next i n) L k

theorem smallBox (room : Slot.boxes ≤ mailCount s) (q : k < 60) : k < mailCount s :=
  q.trans_le ((by decide : 60 ≤ Slot.boxes).trans room)

theorem spared (s : Level) (i : Ten.Input Card) (q : k < 60) :
    Quiet.line (Gacs.Paper.Uniform.Live.Deck23.lanesOf s i {}) k = Mail.idle := by
  have p : ∃ j b, j < 32 ∧ Slot.box j b = k := by
    by_cases u : k%2 = 0
    · exact ⟨k/2,false,by omega,by change 2*(k/2)+0 = k;omega⟩
    exact ⟨k/2,true,by omega,by change 2*(k/2)+1 = k;omega⟩
  obtain ⟨j,b,e,rfl⟩ := p
  exact Gacs.Paper.Uniform.Live.Deck23.spared _ _ j b e

theorem pureSend (s : Level) (i : Ten.Input Card) (g : Allocated s L) :
    quietPort (Gacs.Paper.Uniform.Live.Deck23.lanesOf s.next i {}) L := by
  cases L with
  | stack _ => exact (Gacs.Paper.Uniform.Live.Deck23.mailOnly _ _).2
  | bank k => exact ⟨by simp [(Gacs.Paper.Uniform.Live.Deck23.mailOnly _ _).1],spared _ _ g⟩

variable {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y) (a : inside s.next i)
    (q : active s.next n) (u : during s.next i n t)
variable (md : p.mode = .guarded) (dry : ∀ z, Bare (p.codec z).wide)

variable (room : Slot.boxes ≤ mailCount s)

include h reads a q u md dry room

theorem quietStep (g : Allocated s L) (z : k < L.w)
    (e : quietPort (outgoing v d x i t y n) L) :
    oldWord v d x i (t+1) L k = oldWord v d x i t L k := by
  unfold oldWord
  cases L with
  | stack f =>
    have eq : f = s.next.P := g
    subst f
    rw [part_piece _ (⟨k,z⟩ : Piece s),part_piece _ (⟨k,z⟩ : Piece s)]
    exact keepRow h reads a q u md dry e _
  | bank f =>
    let b : Box s := ⟨f,smallBox room g⟩
    rw [part_box _ b,part_box _ b]
    exact oldBox h reads a q u md dry b e.1 e.2

theorem steady (g : Allocated s L) (z : k < L.w)
    {leg : Option Leg} (job : issuedAt v y i n = Live.copy leg) :
    oldWord v d x i t L k = word v d x i n L k := by
  unfold word
  obtain ⟨lo,hi⟩ := u
  induction t,lo using Nat.le_induction with
  | base => rfl
  | succ t lo ih =>
    have w : during s.next i n t := ⟨lo,by omega⟩
    have same : outgoing v d x i t y n = Gacs.Paper.Uniform.Live.Deck23.lanesOf s.next (d.port v x t i) {} := by
      have e : t ≠ atEnd s.next i n := by unfold atEnd;omega
      unfold outgoing
      rw [job,decide_eq_false e]
      cases leg <;> rfl
    rw [quietStep h reads a q w md dry room g z (by rw [same];exact pureSend _ _ g),
      ih (by omega)]

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy

