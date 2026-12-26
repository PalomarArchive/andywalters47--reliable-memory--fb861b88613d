module

public import Gacs.Paper.Uniform.LiveRecoverEstimate
public import Gacs.Paper.Uniform.LiveRecoverAlbum

/-! §19.1. Field expression instructions are emitted as old-source orders on the actual narrow registers. One logical instruction admits exactly the already charged reciprocal table’s time, even for a constant. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Tree
open Gacs.Strong (Word)
open Twelve RS Parity
variable {d n t k m i j : ℕ}
set_option synthInstance.maxSize 1024

variable {w z r g : ℕ} {x : Trace}

def bank (d : ℕ) (x : Trace) (t : ℕ) : Bank d := fun r => sheet d x t r.val

def Seed.read (g i : ℕ) : Seed → Act
  | .box f => .copy (none,f.val)
  | .zero => .fill false
  | .unit => .fill (decide (i=0))
  | .atPoint => .fill ((g+1).testBit i)

def productWith (k : ℕ) : Inputs := ⟨fromSlot (k+1),fromSlot k,k⟩

def flipInto (k : ℕ) : Job :=
  thenJob 1 (fun _ _ => write denominator (.xor (none,k+1) (none,k))) (Parity.place denominator k)

def reciprocalTime (w : ℕ) := 2*w*cost w
def reciprocalInto (w k : ℕ) : Job :=
  thenJob 1 (Parity.place k denominator)
    (thenJob (reciprocalTime w) (jobs w reciprocalOps) (Parity.place inverse k))

namespace Op

def time (w : ℕ) : Op → ℕ
  | .load .. => 1
  | .join _ false => 2
  | .join _ true => cost w
  | .inv _ => 1 + (reciprocalTime w + 1)

def body (w g : ℕ) : Op → Job
  | .load k a => fun _ i => write k (a.read g i)
  | .join k false => flipInto k
  | .join k true => invoke w (productWith k)
  | .inv k => reciprocalInto w k

def run (w g : ℕ) (o : Op) := thenJob (time w o) (body w g o) (fun _ _ => {})

def dst : Op → ℕ
  | .load k _ | .join k _ | .inv k => k

theorem paid (o : Op) (w : ℕ) : time w o ≤ Parity.charge w := by
  have h : 3 ≤ cost w := by unfold cost;omega
  rw [Parity.charge,Parity.work]
  simp only [Nat.add_mul]
  cases o with
  | join k flag => cases flag <;> simp only [time] <;> omega
  | inv k => simp only [time,reciprocalTime];omega
  | load k a => simp only [time];omega

variable {o : Op}
theorem unroll (p : Plays (RS.width d) x t (Parity.charge (RS.width d)) (run (RS.width d) g o)) :
    Plays (RS.width d) x t (time (RS.width d) o) (body (RS.width d) g o) ∧
    ∀ j < Slot.boxes, sheet d x (t+Parity.charge (RS.width d)) j = sheet d x (t+time (RS.width d) o) j := by
  have split := paid o (RS.width d)
  rw [← Nat.add_sub_of_le split] at p
  obtain ⟨active,rest⟩ := split_run p
  refine ⟨active,fun j a => ?_⟩
  funext i
  have hold := rest.unchanged a i.isLt (fun _ _ => rfl)
  rwa [Nat.add_assoc,Nat.add_sub_of_le split] at hold

def passive (k : ℕ) : Prop := Keeps k ∧ k ≠ denominator ∧ k ≠ inverse
theorem still (h : passive j) (e : j ≠ o.dst) (w g z i : ℕ) :
    (run w g o z i).action j = .keep := by
  rw [run,thenJob]
  split
  · cases o with
    | load k a => exact other _ e
    | join k f =>
      cases f
      · rw [body,flipInto,thenJob];split
        · exact other _ h.2.1
        exact other _ e
      exact cold (g:=productWith k) h.1 e.symm _ _ _
    | inv k =>
      rw [body,reciprocalInto,thenJob]
      split
      · exact other _ h.2.1
      rw [thenJob]
      split
      · rw [jobs];exact cold h.1 (by rw [rec_dest];exact h.2.2.symm) _ _ _
      exact other _ e
  rfl

end Op

end Gacs.Paper.Uniform.Live.Recover.Tree

