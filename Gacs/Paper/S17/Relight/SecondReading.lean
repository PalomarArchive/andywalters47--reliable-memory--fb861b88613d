module

public import Gacs.Paper.S17.Relight.TwoBonds

/-! §17.2 → §20.2. At the first fully occupied row after a real
grant, use the actual two clocks, a 3119-dwell correction window,
and two paid observation dwells. No scheduled empty opening or
assumed successful future join. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open Eleven Twelve Thirteen Fourteen Fifteen Nineteen Seventeen Gap15
open scoped Classical ENNReal
noncomputable section
attribute [local instance] Gacs.Paper.Frontier.Shift.stored

variable {p : Design} {η : ℝ} {j : Stage p η} {x : ℤ} {k i m : ℕ}
  {a b u t v : Time}

namespace Chain

/-- Physical conditions at and after a grant. Subsequent survival
and cut avoidance are explicit; the two-dwell bond observations
are local and the tested pair is excluded from them. -/
structure Band (j : Stage p η) (x : ℤ) (k : ℕ) (a t : Time) : Prop where
  left : 45 ≤ k
  right : k+46 < j.s.Q
  limit : t ≤ a+100000*j.s.high
  owns : ∀ n < j.s.Q, MemberRun j.A (Nineteen.place j.s x n) a t
  addr : ∀ n < j.s.Q, (plate j x a n).addr.val = n
  hue : (plate j x a k).color = (plate j x a (k+1)).color
  cut : ∀ w ∈ Set.Icc a t, ∀ n < j.s.Q, (plate j x w n).age.val < j.s.U-1
  warm : ∀ w ∈ Set.Icc a t, w < a+2*j.s.high →
    ∀ n, n+1 < j.s.Q → n ≠ k → joint j.A x w n
  offered : contactOrder j x k a t
  close : let c := plate j x a
    (c k).age.val ≤ (c (k+1)).age.val + 96 ∧
      (c (k+1)).age.val ≤ (c k).age.val + 96

namespace Band
variable (z : Band j x k a t)
include z

theorem pos (f : funded j.s) (d : u ∈ Set.Icc a t) (h : m < j.s.Q) :
    (plate j x u m).addr.val = m := by
  exact (congrArg Subtype.val (j.stored f (z.owns m h) d.1 d.2)).trans (z.addr m h)

theorem color (d : u ∈ Set.Icc a t) (h : m < j.s.Q) :
    (plate j x u m).color = (plate j x a m).color := by
  let y := Nineteen.place j.s x m
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite y y d.1
  have w := j.earlier_bit g ((z.owns m h).until d.1 d.2) j.retained (n:=g.n) le_rfl
  rw [g.last] at w
  exact w

theorem ready (f : funded j.s) (d : u ∈ Set.Icc a t) :
    Matched (plate j x u k) (plate j x u (k+1)) true := by
  have c := z.right
  have l : k < j.s.Q := by omega
  have r : k+1 < j.s.Q := by omega
  refine ⟨j.registered ((z.owns _ l).live _ d),j.registered ((z.owns _ r).live _ d),?_,?_⟩
  · rw [z.pos f d l,z.pos f d r]
    simp [sign]
  rw [z.color d l,z.color d r,z.hue]

theorem others (f : funded j.s) (d : u ∈ Set.Icc a t)
    (on : m+1 < j.s.Q) (other : m ≠ k) : joint j.A x u m :=
  keeps_open_pair f (z.owns m (Nat.lt_of_succ_lt on)) (z.owns _ on)
    (fun w date h => z.warm w date h m on other) d

theorem same (f : funded j.s) (l : a ≤ u) (r : u ≤ b) (h : b ≤ t)
    (paired : joint j.A x u k) : members j.r j.h x b := by
  have d : b ∈ Set.Icc a t := ⟨l.trans r,h⟩
  have live (m) (on : m < j.s.Q) : (stateRow j.r j.h x b m).kind.live := by
    have m₀ : (stateRow j.r j.h x b m).kind = .member := (z.owns m on).live b d
    rw [m₀]
    trivial
  have bond (m) (on : m+1 < j.s.Q) : siblings (stateRow j.r j.h x b m)
      (stateRow j.r j.h x b (m+1)) true := by
    by_cases eq : m = k
    · subst m
      exact z.offered.lock f l r h paired
    exact z.others f d on eq
  refine ⟨⟨⟨live,bond⟩,?_⟩,⟨⟨live,bond⟩,?_⟩,
    fun m on => ⟨(j.ground.letters _ (live m on)).1,(z.owns _ on).live b d⟩⟩
  · intro n on
    rw [index,show (stateRow j.r j.h x b n).addr.val = n from z.pos f d on]
    exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast on)
  intro n on
  rcases (bond n on).2.2.1 with same|split
  · exact same.1
  rcases split.crossing with left|right
  · exact False.elim ((z.cut b d _ on).ne left.2.2)
  exact False.elim ((z.cut b d n (Nat.lt_of_succ_lt on)).ne right.2.2)

/-- Account for the two possible independent motion histories, with
no common observation grid or restriction to simultaneous writes. -/
theorem near (d : u ∈ Set.Icc a t) :
    let c := plate j x u
    (c k).age.val ≤ (c (k+1)).age.val + 300100 ∧
      (c (k+1)).age.val ≤ (c k).age.val + 300100 := by
  have move (n) (h : n < j.s.Q) :
      (plate j x a n).age.val ≤ (plate j x u n).age.val + 150002 ∧
      (plate j x u n).age.val ≤ (plate j x a n).age.val + 150002 :=
    drift (j:=j) ((z.owns n h).until d.1 d.2)
      (fun w g => z.cut w ⟨g.1,g.2.trans d.2⟩ n h) (d.2.trans z.limit)
  have on := z.right
  have l := move k (by omega)
  have r := move (k+1) (by omega)
  have early := z.close
  dsimp only at early ⊢
  omega

end Band
end Chain
end
end Gacs.Paper.Frontier.Stage
