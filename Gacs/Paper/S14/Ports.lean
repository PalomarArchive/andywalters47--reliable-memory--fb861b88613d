module

public import Gacs.Paper.S14.Latent

/-! The neighbor convention required by C10.10,
recorded on #4079. The center remains as is. A visible
neighbor still provides its state even when nonadjacent.
Adjacency never matters on a vacant argument. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Alphabet Input)

variable {S A : Type} (L : Alphabet S A)

def seenLetter (v : S) := L.present v ∧ v ∉ L.latent

def ports (u : Input S) : Input S where
  center := u.center
  side := fun j => if seenLetter L (u.side j) then u.side j else L.vacancy.vac
  adjacent := fun j =>
    if L.present u.center ∧ seenLetter L (u.side j) then u.adjacent j else false

/-- A live visible port is unchanged on an occupied
center. Nonadjacency does not itself hide a live state. -/
theorem unchanged (u : Input S) (j : Bool)
    (p : L.present u.center) (q : seenLetter L (u.side j)) :
    (ports L u).side j = u.side j ∧ (ports L u).adjacent j = u.adjacent j := by
  simp [ports,p,q]

/-- Missing or latent ports have one common vacant
view and no adjacency bit. -/
theorem hidden (u : Input S) (j : Bool)
    (k : ¬L.present (u.side j) ∨ u.side j ∈ L.latent) :
    (ports L u).side j = L.vacancy.vac ∧ (ports L u).adjacent j = false := by
  have a : ¬seenLetter L (u.side j) :=
    fun h => k.elim (fun e => e h.1) (fun e => h.2 e)
  simp [ports,a]

/-- Any rule evaluated on these ports satisfies the
adjacency insensitivity of D10.7. -/
theorem adjacency (f : Input S → A) (u v : Input S)
    (x : u.center = v.center) (y : u.side = v.side)
    (e : ∀ j, L.present u.center → L.present (u.side j) → u.adjacent j = v.adjacent j) :
    f (ports L u) = f (ports L v) := by
  apply congrArg f
  simp only [ports,← x,← y,Input.mk.injEq,true_and]
  funext j
  split
  · rename_i h; exact e _ h.1 h.2.1
  · rfl

/-- In particular latent-to-vacant substitution
leaves the result of every such rule unchanged, as
required on the entire table by C10.10. -/
theorem ignore_latent (f : Input S → A) (u v : Input S) (j : Bool)
    (x : u.center = v.center) (a : u.side (!j) = v.side (!j))
    (b : u.adjacent (!j) = v.adjacent (!j)) (k : u.side j ∈ L.latent)
    (p : ¬ L.present (v.side j)) :
    f (ports L u) = f (ports L v) := by
  have h := hidden L u j (Or.inr k)
  have g := hidden L v j (Or.inl p)
  have pair : ∀ i, (ports L u).side i = (ports L v).side i ∧
      (ports L u).adjacent i = (ports L v).adjacent i := by
    intro i
    by_cases e : i = j
    · subst i; exact ⟨h.1.trans g.1.symm,h.2.trans g.2.symm⟩
    have t : i = !j := by cases i <;> cases j <;> simp_all
    rw [t]; simp [ports,x,a,b]
  apply congrArg f
  exact congrArg₂ (fun y z => Input.mk u.center y z)
    (funext fun i => (pair i).1) (funext fun i => (pair i).2) |>.trans
      (by simp [ports,x])

/-- The raw conflict from the preceding file vanishes
after applying 10.10 to the two inputs. Both carry the
old raised request through this particular subrule. -/
theorem both_raised {u v : Input S} {j : Bool} (w : Counter p₀)
    (u' : u.side j ∈ L.latent) (v' : ¬ L.present (v.side j)) :
    (createFlag ((ports L u).adjacent j) true w).1 = true ∧
    (createFlag ((ports L v).adjacent j) true w).1 = true := by
  rw [(hidden L u j (Or.inr u')).2,(hidden L v j (Or.inl v')).2]
  exact ⟨(immediate w true).2,(immediate w true).2⟩

end
end Gacs.Paper.Fourteen
