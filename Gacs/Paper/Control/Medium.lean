module

public import Gacs.Paper.Control.Occupied

/-! The single rule as a robust-medium transition for the G and E antecedents. Parameters enter only the period, medium size and declared costs. Ten.Rules imposes local tests, not the probability or realization of the histories. -/

@[expose] public section

namespace Gacs.Paper.Control

open MeasureTheory Eleven Twelve Thirteen Fourteen
open Fifteen Seventeen
open Ten (Input)
open scoped ENNReal
section

variable {s : Level} (i : Input (S s))

/-- Birth can emit exactly the prescribed latent or vacant kind. -/
theorem from_empty (p : i.center.2.kind = .vac) :
    (update i).kind = birthKind (requests i) := by
  rw [update,commit_kind,change,ite_eq_left p,← birthStep_eq]
  unfold birthEdit birthStep
  split
  · rfl
  exact p.symm

/-- When a vacancy becomes occupied its kind is latent. -/
theorem born_kind (p : i.center.2.kind = .vac) (a : (step s i).kind ≠ .vac) :
    (step s i).kind = .latent := by
  have t : (masked i).center.2.kind = .vac := p
  rw [step,from_empty _ t] at a ⊢
  exact ((newborn (requests (masked i)) p).2).resolve_right a

/-- The physical time mark flips whenever the output is occupied. -/
theorem toggle (a : (step s i).kind ≠ .vac) : (step s i).tick = !i.center.2.tick := by
  rw [step,update,commit_kind] at a
  rw [step,update,commit,ite_eq_right a]
  rfl

/-- The deterministic field changes on any occupied center, including on erasure. -/
theorem marked (p : i.center.2.kind ≠ .vac) : step s i ≠ i.center.2 := by
  intro t
  have v := toggle i (by rwa [t])
  rw [t] at v
  cases k : i.center.2.tick <;> simp [k] at v

/-- The full table, including rows with missing arguments, satisfies all §10 local constraints. -/
theorem rules (s : Level) : Ten.Rules (alphabet s) (step s) where
  adjacency u v _ _ x y h := by
    rw [step_eq,step_eq]
    exact Fourteen.adjacency _ update _ _ x y h
  marked u _ p := marked u p
  latentBirth u z w a b := by
    have h : u.center.2.kind = .vac := by_contradiction a
    have y : z.2 = step s u := w.2
    change z.2.kind ≠ .vac at b
    change z.2.kind = .latent
    rw [y] at b ⊢
    exact born_kind u h b
  latentNeighbor u v j _ _ x a b k p := by
    rw [step_eq,step_eq]
    exact ignore_latent _ update _ _ _ x a b k p
  cling u z q a b := by
    have p : u.center.2.kind ≠ .vac := a
    have e : (step s u).kind = .vac := by
      have h : z.2 = step s u := q.2
      rw [← h,b]
      rfl
    obtain ⟨j,g,t⟩ := erased u p e
    exact ⟨j,fun x => g.1 (by rw [x]; rfl),t⟩

def medium (r : Rates s) : Ten.Rob (S s) (D s) where
  L := alphabet s
  Tr := step s
  B := s.B
  width := (limits s).2.1
  P := ⟨s.low,s.high,(limits s).2.2.1,(limits s).2.2.2.1⟩
  ε := Eleven.error s.plan.R r.η s.n
  ε' := Eleven.bias s.plan.R r.η s.n
  noise := r.noise
  bias := r.bias
  rules := rules s

def scene (r : Rates s) (h : History ℤ (S s)) : Scene s (S s) (D s) :=
  ⟨medium r,h,actor,nongerm⟩

def fields (r : Rates s) (h : History ℤ (S s)) : Gap15.Fields (scene r h) :=
  ⟨fun v => v.2.repair, fun v => v.2.markWait, fun v => v.2.slow, fun _ => rfl⟩

def portal (r : Rates s) : Portal s (medium r) :=
  ⟨fun v => v.2.station,fun v => v.2.repair,fun _ => rfl,fun _ => Iff.rfl⟩

/-- An actual §10 output agrees with the deterministic projection for either random bit. -/
theorem produced {z : S s} (q : Ten.produced (alphabet s) (step s) i z) :
    z.2 = update (ports (alphabet s) i) := Eq.trans q.2 (step_eq i)

/-- The original port mask is a pure input for the active-decision theorems. -/
theorem ports_pure : Pure (ports (alphabet s) i) := by
  rw [← masked_eq]
  exact masked_pure i

end
end Gacs.Paper.Control
