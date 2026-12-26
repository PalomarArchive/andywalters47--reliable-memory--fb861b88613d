module

public import Gacs.Paper.Frontier.Upper

/-! I → Upper.emit. The final four serialized bits reproduce the
decision on every record, including a noncanonical vacancy.
Nothing else is extracted from the control expression. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Twelve Frontier
open Strong (Word)
noncomputable section

def tailFour {n : ℕ} (a : Word n) (d : Control.Decision) :=
  4 ≤ n ∧ ∀ i, 0 < i → i ≤ 4 →
    Upper.readBit a (n-i) = Upper.readBit (Binary.result.put d) (4-i)

private theorem retain {m n : ℕ} (a : Word m) (b : Word n)
    (d : Control.Decision) (e : tailFour b d) :
    tailFour (Fin.append a b) d := by
  obtain ⟨t,s⟩ := e
  refine ⟨by omega,?_⟩
  intro i hi li
  rw [← s i hi li]
  have c : n-i < n := by omega
  have f : m+n-i < m+n := by omega
  simp only [Upper.readBit,dite_eq_left f,dite_eq_left c]
  have u : (⟨m+n-i,f⟩ : Fin (m+n)) = Fin.natAdd m (⟨n-i,c⟩ : Fin n) := by
    apply Fin.ext; simp; omega
  rw [u,Fin.append_right]

private theorem record_tail {s : Level} (d : Control.D s) :
    tailFour (Binary.code d) d.result := by
  simp only [Binary.code,Binary.record,Binary.via,Binary.pair,Binary.localData]
  iterate 9 apply retain
  exact ⟨le_rfl,fun _ _ _ => rfl⟩

theorem read_latch {s : Level} (d : Control.D s) :
    Upper.latch s (Binary.code d) = d.result := by
  have h := (record_tail d).2
  have a : Upper.readBit (Binary.code d) (Binary.width s-4) = d.result.doomed :=
    h 4 (by decide) le_rfl
  have b : (fun j : Bool =>
      Upper.readBit (Binary.code d) (Binary.width s-(if j then 2 else 3))) = d.result.growing := by
    funext j
    cases j
    · exact h 3 (by decide) (by decide)
    · exact h 2 (by decide) (by decide)
  have c : Upper.readBit (Binary.code d) (Binary.width s-1) = d.result.color :=
    h 1 (by decide) (by decide)
  rw [Upper.latch]
  rw [a,b,c]

end
end Gacs.Paper.Uniform.Template

