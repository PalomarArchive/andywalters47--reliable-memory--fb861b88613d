module

public import Gacs.Paper.S17.Colony

/-! 17.2 → 19.5. At the final inspection the two existing kinds of writer history and the one meeting suffice. No separate occupation or address after the settling time. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {Y : Set ℤ} {j : Bool}
    {a b u v d t : Time} {f : Gap15.Fields A} {q n : ℕ}
variable {o : ℤ} {rim : Rims s} {i : ℕ}

variable {pulse : S → Bool}

/-- A registered writer history includes the actual member
observations of its two endpoints at the requested date. -/
theorem edgeLog.ends (e : edgeLog A pulse o a t i) :
    Matched (row A o t i) (row A o t (i+1)) true := by
  obtain ⟨L,m,d,u,v,_,r,_,q,_⟩ := e
  rw [←r]
  exact q.left.neighbors _ le_rfl

/-- The two facing beams also put adjacent, internal addresses
on the final row, regardless of which shoulder was dominant. -/
theorem conflict.ends (c : conflict A o b t i) :
    Matched (row A o t i) (row A o t (i+1)) true := by
  obtain ⟨l,H,L,f₀,e,v,y,g,_,h,d⟩ := c
  have time : (↑(l+160*H:ℕ):Time) = t := by
    rw [e,g.period,←f₀]
    push_cast
    rfl
  rw [←time]
  dsimp only at d
  rcases d _ le_rfl with ⟨p,r,z⟩|⟨p,r,z⟩
  · rw [r,z,←p]
    exact h.left.neighbors _ le_rfl
  rw [r,z,show true = !v.toward by rw [p]; rfl]
  exact h.right.neighbors _ le_rfl

/-- Every neighboring pair is tested on the common end date.
Only the possible seam calls the beam argument. -/
theorem Filled.final_pair (k : Filled A o rim a b) (P : Protocol f)
    (initial : ∀ i, i+1 < s.Q → i+1 < rim.L ∨ rim.R ≤ i → joint A o a i)
    (r : Rivets A pulse o rim a b t) (c : shoulders A pulse o rim a b t)
    (p : i+1 < s.Q) :
    joint A o t i ∧ Matched (row A o t i) (row A o t (i+1)) true := by
  by_cases old : i+1 < rim.L ∨ rim.R ≤ i
  · have w := r.old i p old
    exact ⟨w.kept (initial i p old),w.ends⟩
  by_cases ent : entryEdge A o a b i
  · obtain ⟨u,ub,v,m⟩ := ent
    have w := r.issued i p u ub v
    exact ⟨w.kept m,w.ends⟩
  have seam : seamAt A o rim a b i := ⟨p,by omega,by omega,ent⟩
  obtain ⟨l,h,len⟩ := k.bounds P seam
  rcases c i seam (fun _ => k.unique P seam) l h len with ⟨_,_,_,e,w⟩|m
  · exact ⟨w.kept e,w.ends⟩
  exact ⟨m.closes,m.ends⟩

/-- Q consecutive internal member addresses must begin at zero.
This turns the end pairs into the full addressed row at once. -/
theorem Filled.final_row (k : Filled A o rim a b) (P : Protocol f)
    (initial : ∀ i, i+1 < s.Q → i+1 < rim.L ∨ rim.R ≤ i → joint A o a i)
    (r : Rivets A pulse o rim a b t) (c : shoulders A pulse o rim a b t) :
    addressed A o t := by
  have wide : 210 ≤ s.Q := (stages s).1
  have pair (j : ℕ) (h : j+1 < s.Q) := k.final_pair P initial r c h
  have position (j : ℕ) (h : j < s.Q) :
      regularMember (row A o t j) ∧
      (row A o t j).addr.val = (row A o t 0).addr.val+(j:ℤ) := by
    induction j with
    | zero => exact ⟨(pair 0 (by omega)).2.this,by simp⟩
    | succ j ih =>
      have step := (pair j h).2
      refine ⟨step.that,?_⟩
      rw [step.next,(ih (by omega)).2]
      simp [sign,add_assoc]
  have h₀ := (position 0 (by omega)).1.2.1
  obtain ⟨⟨_,_,u⟩,v⟩ := position (s.Q-1) (by omega)
  have loc (j : ℕ) (h : j < s.Q) : (row A o t j).addr.val = j := by
    rw [(position j h).2]
    omega
  refine ⟨⟨⟨?_,fun j h => (pair j h).1⟩,?_⟩,fun j h =>
    ⟨(position j h).1.1,loc j h⟩⟩
  · intro j h
    simp [(position j h).1.1,Kind.live]
  intro j h
  rw [index,loc j h,Int.emod_eq_of_lt (by omega) (by omega)]

end
end Gacs.Paper.Seventeen
