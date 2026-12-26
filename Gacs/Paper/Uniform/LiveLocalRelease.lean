module

public import Gacs.Paper.Uniform.LiveLocalPost

/-! §18.5. A first arrival releases the preceding packet
using its old downstream acknowledgment or its local target.
Repeated destinations can clear the previous stamp earlier. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


variable {Q d₀ d₁ d₂ : ℕ} {c : Copy} {w : Location} {a b : ℤ}

def fitsHere (c : Copy) (i : ℤ) (o : Letter) :=
  Live.before .guarded ⟨loc c i,0,true,true,false,false,false⟩ c.travel true o c.travel

theorem fitsAt (j : here Q c i) (g : i ≤ dst c d₀) :
    fitsHere c i (some (mark c d₀)) = true :=
  (fits_at j _).trans (decide_eq_true g)

theorem forward (c : Copy) (i : ℤ) (o f : Letter)
    (post : c.post (loc c i) o f = none)
    (old : fitsHere c i o = true)
    (ord : Live.ordered c.travel o f = true) (vac : Copy.vacant o (loc c i) f = true)
    (ok : fitsHere c i (some (mark c d₀)) = true)
    (order : Live.ordered (!c.travel) o (some (mark c d₀)) = true) :
    nextStamp c i o (some (mark c d₀)) f = some (mark c d₀) := by
  unfold fitsHere at old ok
  simp [nextStamp,push,post,Copy.move,old,ord,vac,ok,order,Mutation.replace]

theorem firstMove (h : Direct Q c) (j : here Q c i) (p : src c 0 < i) (q : i ≤ dst c 0) :
    nextStamp c i none (some (mark c 0)) none = some (mark c 0) := by
  have no : c.start (loc c i) = false := by
    apply Bool.eq_false_iff.mpr
    exact fun g => (lead h j g).1.not_gt p
  exact forward c i _ _ (by simp [Copy.post,no]) rfl rfl rfl (fitsAt j q) rfl

theorem noPost (h : Direct Q c) (j : here Q c i) (g : d₀+1 < c.length)
    (p : src c (d₀+1) < i) :
    c.post (loc c i) (some (mark c d₀)) (some (mark c d₀)) = none := by
  by_cases start : c.start (loc c i) = true
  · by_cases e : (mark c d₀).origin = loc c i
    · have y := (indexed c _).mp e
      rw [plain j] at y
      have v := ((changes h g).resolve_left (by omega)).2.1
      have z := noLast h g j start p
      simp [Copy.post,start,e,v,z]
    simp [Copy.post,start,e]
  simp [Copy.post,start]

theorem nextMove (h : Direct Q c) (j : here Q c i) (g : d₀+1 < c.length)
    (p : src c (d₀+1) < i) (q : i ≤ dst c (d₀+1)) :
    nextStamp c i (some (mark c d₀)) (some (mark c (d₀+1))) (some (mark c d₀)) =
      some (mark c (d₀+1)) := by
  apply forward _ _ _ _ (noPost h j g p) (fitsAt j (q.trans (adjacent h g).2.1))
    _ _ (fitsAt j q) (stamps h g).2
  · cases e : c.travel <;> simp [Live.ordered,Live.near]
  simp [Copy.vacant]

theorem terminal (h : Direct Q c) (j : here Q c i) (g : d₀+1 < c.length)
    (q : i ≤ dst c (d₀+1)) (old : i = dst c d₀) (o f : Letter)
    (good : o = none ∨ (o = some (mark c d₀) ∧ Live.ordered c.travel o f = true)) :
    nextStamp c i o (some (mark c (d₀+1))) f = some (mark c (d₀+1)) := by
  have same : dst c (d₀+1) = dst c d₀ :=
    le_antisymm (adjacent h g).2.1 (old ▸ q)
  have start := beyond h g (repeated h g same) j (same.trans old.symm).le
  rcases good with rfl|⟨rfl,a⟩
  · exact forward _ _ _ _ (by simp [Copy.post,start]) rfl rfl rfl (fitsAt j q) rfl
  apply forward _ _ _ _ (by simp [Copy.post,start]) (fitsAt j old.le) a _ (fitsAt j q)
    (stamps h g).2
  simp [Copy.vacant,targeted j,show axis c.travel (mark c d₀).target = i from old.symm]

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy

