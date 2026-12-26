module

public import Gacs.Paper.Uniform.LiveParityLiteral

/-! §§13.3,19.1. Physical source discipline for executing one
logical gate during arbitrarily many switches of its age. Data
paths avoid the link buffers and never depend on a neighbor
beyond the colony boundary or a simultaneously written bit. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}

namespace Pulse
variable {N z src dst home : ℕ} {f : ℕ → Orders}

def own (k : ℕ) := k < 60 ∨ 80 ≤ k ∧ k < 128

theorem bound (h : own k) : k < Slot.boxes := by
  unfold Slot.boxes; unfold own at h; omega

def cell (i : ℕ) (r : Ref) :=
  match r.1 with
  | none => i
  | some true => i+1
  | some false => i-1

def inputs (P : Ref → Prop) : Act → Prop
  | .keep | .fill _ => True
  | .copy a => P a
  | .and a b | .xor a b => P a ∧ P b
  | .vote a b c => P a ∧ P b ∧ P c

theorem lift {P Q : Ref → Prop} {a : Act} (u : inputs P a) (h : ∀ r, P r → Q r) :
    inputs Q a := by
  cases a <;> simp only [inputs] at * <;> grind

def plain (o : Orders) := o.put = none ∧ o.get = none ∧ ∀ k, o.move k = none

def stable (N i : ℕ) (f : ℕ → Orders) (r : Ref) :=
  own r.2 ∧ (r.1 = some false → 0 < i) ∧ cell i r < N ∧
    (f (cell i r)).action r.2 = .keep

def valid (N i : ℕ) (f : ℕ → Orders) :=
  plain (f i) ∧ ∀ k, (f i).action k ≠ .keep →
    own k ∧ inputs (stable N i f) ((f i).action k)

def safe (N : ℕ) (f : ℕ → Orders) := ∀ i < N, valid N i f

theorem quiet (e : f i = {}) : valid N i f := by
  unfold valid; rw [e]
  exact ⟨⟨rfl,rfl,fun _ => rfl⟩,fun _ h => (h rfl).elim⟩

theorem set {a : Act} (e : f i = write dst a) (h : own dst)
    (u : inputs (stable N i f) a) : valid N i f := by
  unfold valid; rw [e]
  refine ⟨⟨rfl,rfl,fun _ => rfl⟩,?_⟩
  intro k b
  by_cases eq : k = dst
  · rw [eq,written]; exact ⟨h,u⟩
  exact (b (other _ eq)).elim

def fresh (dst : ℕ) (r : Ref) := r.1 = none ∧ own r.2 ∧ r.2 ≠ dst

theorem solo {a : Act} (b : i < N) (e : f i = write dst a) (h : own dst)
    (u : inputs (fresh dst) a) : valid N i f := by
  apply set e h
  apply lift u
  rintro ⟨j,k⟩ ⟨r,o,y⟩
  change j = none at r
  subst j
  exact ⟨o, by simp,b, by change (f i).action k = _; rw [e]; exact other _ y⟩

theorem copy (b : i < N) (e : f i = write dst (.copy (none,src))) (h : own dst)
    (s : own src) (diff : src ≠ dst) : valid N i f :=
  solo b e h ⟨rfl,s,diff⟩

theorem idle : safe N (fun _ => {}) := fun _ _ => quiet rfl


end Pulse

end
end Gacs.Paper.Uniform.Live.Parity

