module

public import Gacs.Paper.Uniform.LiveBandGuard

/-! §19.11. Under a slot exclusion, each bit on the real old wide bus survives every physical call, whether that call pays a lane gate or merely retains a pending move. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Bands
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z r : ℕ} {y : Wave.Triple s}


def mark (v : Literal p m) (d : Seed s) (x i : ℤ) (n k : ℕ) (j : Bool) :=
  LocalCopy.word v d x i n (.bank (Slot.box k j)) 0

theorem exactBit (j : Bool) (bit : Fin (Seed.width s)) (i : ℕ) :
    mark v d x i n k j bit = Pulse.atAge s.next (Pulse.BusRun.board v d x)
      bit n i (Slot.box k j) := by
  simp only [mark,LocalCopy.word,oldWord,LocalCopy.part,Pulse.atAge,Pulse.BusRun.board]
  split <;> rfl

theorem actual (room : Slot.boxes ≤ mailCount s) (l : k < 30) (j : Bool) :
    mark v d x i n k j =
      d.array v (x+i) (date s.next i n) (mailAt ⟨Slot.box k j,smallBox room
        (by cases j <;> simp [Slot.box] <;> omega)⟩) :=
  by
    have a : Slot.box k j < mailCount s := smallBox room (by cases j <;> simp [Slot.box] <;> omega)
    exact part_box (d.array v (x+i) (date s.next i n)) ⟨Slot.box k j,a⟩ 0

def Stays (v : Literal p m) (d : Seed s) (x : ℤ) (n t k : ℕ) :=
  ∀ (i : ℤ), Wave.inside s.next i → ∀ j, mark v d x i t k j = mark v d x i n k j

theorem same (v : Literal p m) (d : Seed s) (x : ℤ) (n k : ℕ) : Stays v d x n n k :=
  fun _ _ _ => rfl

theorem Stays.next (a : Stays v d x n t k) (b : Stays v d x t N k) :
    Stays v d x n N k := fun i b₀ j => (b i b₀ j).trans (a i b₀ j)

theorem allocated (s : Level) (l : k < 30) (j : Bool) : Allocated s (.bank (Slot.box k j)) := by
  change Slot.box k j < 60
  cases j <;> simp [Slot.box] <;> omega

theorem freeBand (l : k < 29) (j : Bool) : Place.bank (Slot.box k j) ≠ buffer := by
  unfold buffer low Slot.buffer
  simp only [ne_eq,Place.bank.injEq,Mail.equality]
  omega

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s) (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

theorem keeps (l : k < 30) (e : LocalCopy.active s.next n)
    (f : ∀ i, Wave.inside s.next i → untouched s (issuedAt v y i n) k)
    (b : Wave.inside s.next i) (j : Bool)
    (lo : date s.next i n ≤ t) (hi : t ≤ date s.next i (n+1)) :
    oldWord v d x i t (.bank (Slot.box k j)) 0 = mark v d x i n k j := by
  induction t,lo using Nat.le_induction with
  | base => rfl
  | succ t a ih =>
    have active : LocalCopy.during s.next i n t := by unfold LocalCopy.during date at *;omega
    exact (quietStep h reads b e active md cd.inner room (allocated _ l j)
      (k:=0) (by change 0 < 1;decide) (Bands.visible (f i b) cd j l rfl d x t)).trans (ih (by omega))

theorem holds (l : k < 30) {g : TableAt}
    (run : SpanAt v y n N g) (f : ∀ i t, t < N → untouched s (g i t) k) :
    Stays v d x n (n+N) k := by
  intro i b j
  suffices ∀ t ≤ N, mark v d x i (n+t) k j = mark v d x i n k j from this _ le_rfl
  intro t e
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← Nat.add_assoc]
    have send (i : ℤ) (b : Wave.inside s.next i) :
        untouched s (issuedAt v y i (n+t)) k := by rw [run.row t e i b];exact f _ _ e
    exact (keeps h reads md cd room l (run.paid (by omega)) send b j (by unfold date;omega)
      le_rfl).trans (ih (by omega))


end
end Gacs.Paper.Uniform.Live.Parity.Bands

