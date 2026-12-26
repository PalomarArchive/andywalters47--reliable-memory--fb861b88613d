module

public import Gacs.Paper.S14.Singleton

/-! Synchronous first growth attempt starting on
the fully latent line of p.217. These are projections
of 13.3, 14.2, 14.3, 14.7–10, 14.14–16, and p.134.
No symmetry of random fields is required. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
set_option synthInstance.maxSize 2048

structure WithWait (s : Level) extends Sprout s where
  deathWait : Counter p₁
  marchWait : Counter p₁
  deriving Fintype

variable {s : Level}

def mortality (x : WithWait s) : Timer p₁ :=
  ⟨x.dying.self,x.deathWait⟩

def atSeed (line : ℤ → WithWait s) (p : ℤ) : Input (Sprout s) :=
  ⟨(line p).toSprout,fun j => (line (p+sign j)).toSprout,fun _ => true⟩

def inGerm (n : ℕ) (x : WithWait s) :=
  x.kind = .germ ∧ x.addr.val = center s ∧ x.age.val ≤ n/p₁ ∧
  x.marchWait = continuous p₁ n ∧ left (mortality x) = 2*p₁-n ∧
  ∀ j, x.wish j ≠ .germ

def quiet (u : Input (Sprout s)) (r : Time) :=
  u.center.kind = .germ ∧ u.center.age.val < s.U-1 ∧
  purge (basis (onActors u)) u.center.depth ∧
  (∀ j, gOffer u.center r j ≠ some .germ ∧ germResponse u r j = .none ∧
    ∀ g, ¬active (onActors u) j g ∧ ¬passive (onActors u) j g)

/-- From any fresh germ created as on p.134,
loaded timers and neutral wishes suffice to begin
the count. -/
theorem at_start (x : WithWait s) (z : Head s)
    (h : x.toHead = germ z) (dead : mortality x = fresh p₁)
    (m : x.marchWait = loaded p₁) (d : ∀ j, x.wish j ≠ .germ) : inGerm 0 x := by
  unfold inGerm
  rw [h,dead,m]
  exact ⟨rfl,rfl,Nat.zero_le _,rfl,by decide,d⟩

/-- During the first two periods of March in such
a synchronized row, the projected germ cells face
Purge, and all of the extension, growth, germ offer
and germ acceptance calls are inactive or give no
Germ proposal. Delay, random bits, sizes, direction
and stored depths are arbitrary except as listed. -/
theorem has_purge (r : Time) (n : ℕ) (l : n < 2*p₁)
    (line : ℤ → WithWait s) (h : ∀ p, inGerm n (line p)) (p : ℤ) :
    quiet (atSeed line p) r := by
  obtain ⟨k,a,b,_,_,_⟩ := h p
  obtain ⟨_,_,_,_,m,_⟩ := stages s
  have e := stages s
  have lim : (line p).age.val ≤ 1 := by norm_num [p₁,p₀] at l b; omega
  have y : ¬growth s (line p).age.val := fun f => by have := f.1; omega
  refine ⟨k,show (line p).age.val < s.U-1 by omega,
    ⟨false,center_purge _ _ k a (h _).2.1⟩,fun j => ⟨?_,?_,?_⟩⟩
  · intro o
    have f : 21 ≤ (line p).age.val := waiting _ _ _ o
    omega
  · have z := (h (p+sign j)).2.2.2.2.2 (!j)
    simp [germResponse,challenged,atSeed,z]
  · intro g
    cases g <;> simp [active,taking,passive,accepting,onActors,atSeed,k,y]

/-- A loaded invocation stream cannot increase Age
faster than one per full period. Freezing can only
lower the bound. -/
theorem march_limit (n : ℕ) (u : Input (Cell s))
    (b : u.center.age.val ≤ n/p₁) :
    (march u (continuous p₁ n)).1.age.val ≤ (n+1)/p₁ := by
  by_cases m : (march u (continuous p₁ n)).1 = u.center
  · rw [m]
    exact b.trans (Nat.div_le_div_right (by omega))
  · obtain ⟨a,f⟩ := (moves _ _).mp m
    have t := (fires _).mpr a
    have d := (schedule (by decide : 0 < p₁) n).mp t
    simp only [march,t,f,and_self,ite_true,(plus_age f.2.1).1]
    norm_num [p₁,p₀] at b d ⊢
    omega

end
end Gacs.Paper.Fourteen
