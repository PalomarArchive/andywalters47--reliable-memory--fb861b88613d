module

public import Gacs.Paper.Frontier.Dye

/-! G → E, §21.3. Derive the two contact races from actual visible
requests. The three-period occupancy clock is paid in each race.
No assumption about the identity or success of a competing creator. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

namespace Stage
variable {p : Design} {d : ℝ} {j : Stage p d}

/-- An actual raw side request, as opposed to the effective bid
used by Adapt on a recipient which is present. -/
def calling (j : Stage p d) (y : ℤ) (i : Bool) (t : Time) :=
  seenLetter j.M.L (j.h y t) ∧ (j.issuer.fields (j.h y t)).creating i = true

/-- At any prospective base, when the base and both overlapping
strips remain unoccupied for five upper periods and the tests two bodies around
pass, a visible request cannot be present throughout. The same side pays all of it. -/
theorem no_empty {z : ℤ} {a : Time} (late : 2*j.M.P.upper ≤ a)
    (region : ∀ y, |y-z| ≤ 2*(j.M.B:ℤ) → ∀ b, a ≤ b → b ≤ a+3*j.M.P.upper → Fourteen.guard j.M j.h y b true)
    (v : ∀ r, a ≤ r → r ≤ a+5*j.M.P.upper → ¬j.present z r)
    (away : ∀ r, a ≤ r → r ≤ a+5*j.M.P.upper → ∀ y, 0 < |y-z| → |y-z| < j.M.B →
       ¬j.present y r)
    (bid : ∃ i, ∀ r, a ≤ r → r ≤ a+5*j.M.P.upper →
      j.calling (Ten.shift z (!i) j.M.B) i r) : False := by
  have test : Ten.clear j.M.L j.M.B j.M.P.upper j.h z a true :=
    region z (by simp) a le_rfl le_self_add a le_rfl le_self_add
  have pos := j.M.P.pos.trans_le j.M.P.ordered
  have clean := test.good (Ten.center_in j.M.width z true)
    (show Ten.active j.M.P.upper a a from ⟨lt_add_of_pos_right _ (by positivity),le_self_add⟩)
  have vac := j.fills.vacancy _ (v a le_rfl le_self_add) clean
  apply j.ok.2 z a .noBirth (by simp) test
  obtain ⟨i,bid⟩ := bid
  refine ⟨late,v,⟨!i,?_⟩,away,fun y hy b ab ba => region y hy b ab ba b le_rfl le_self_add⟩
  intro r l h
  obtain ⟨e,k⟩ := bid r l h
  exact Fourteen.potential j.issuer.fields i vac j.issuer.occupied j.fills.rule e k

namespace Raid
variable {f : Drop j} (c : Raid f)

def front := Ten.shift c.r.source c.r.aim j.M.B
def nextBase := Ten.shift c.front c.r.aim j.M.B

theorem front_pos :
    SelfOrg.offset c.r.aim f.x c.front = c.r.head + (j.M.B:ℤ) := by
  unfold front Removal.head
  cases c.r.aim <;> simp [Ten.shift,SelfOrg.offset] <;> omega

theorem next_pos :
    SelfOrg.offset c.r.aim f.x c.nextBase = c.r.head + 2*(j.M.B:ℤ) := by
  unfold nextBase front Removal.head
  cases c.r.aim <;> simp [Ten.shift,SelfOrg.offset] <;> omega

/-- Before the loss the victim overlaps the aligned target and
every potential displaced obstacle in its forward strip. -/
theorem crowded {z : ℤ} (s : z = c.front ∨ strip c.front j.M.B c.r.aim z) :
    |z-c.loss.y| < (j.M.B:ℤ) := by
  rw [abs_lt]
  have raw := c.r.fromSide
  have legal : separated j.M.L.vacancy j.M.B (atTime j.h c.r.when) := j.ground.regular.legal _
  have q := raw.2.2.1
  have miss := c.r.missed
  have lo := legal _ _ raw.1 raw.2.1
  have hi := legal _ _ raw.2.1 raw.1
  unfold front Removal.aim at s
  cases k : c.r.dir <;>
    simp [k,Ten.nearSide,Ten.shift,Seventeen.strip] at q miss s <;> omega

/-- Any arrival in that strip, even exactly at the time of
loss, has a birth witness at or after the loss. -/
theorem entry {z : ℤ} {r : Time} (s : z = c.front ∨ strip c.front j.M.B c.r.aim z)
    (l : f.v ≤ r) (o : j.present z r) :
    ∃ u, f.v ≤ u ∧ u ≤ r ∧ Ten.birth j.M.L j.h z u := by
  have reg : Regular j.M.L.vacancy j.M.B j.h := j.ground.regular
  by_cases e : z = c.loss.y
  · obtain ⟨u,h,t,q,_⟩ := first_birth (M := j.M) j.ground.regular l
      (show ¬j.present z f.v by rw [e]; exact c.loss.gone) o
    exact ⟨u,h.le,t,q⟩
  have absent (t : Time) (a : c.loss.prior ≤ t) (b : t < f.v) : ¬j.present z t := by
    intro m
    have present : j.present c.loss.y t := by
      unfold Stage.present
      rw [throughout reg.right c.loss.event a b]
      exact c.loss.old
    have n := abs_lt.mp (c.crowded s)
    have h := reg.legal t _ _ m present
    have k := reg.legal t _ _ present m
    omega
  have d := c.loss.event.1
  obtain ⟨u,a,b,q,_⟩ := first_birth (M := j.M) j.ground.regular (d.le.trans l)
    (absent _ le_rfl d) o
  exact ⟨u,le_of_not_gt (fun g => absent u a.le g q.1),b,q⟩

/-- The first strip is protected by the same damage test as the loss.
At a displaced base before one full upper period the printed date0 test
does not apply. Keep the corresponding early input separate. -/
def early :=
  ∀ z, Seventeen.strip c.front j.M.B c.r.aim z → ∀ u, f.v ≤ u → u ≤ j.M.P.upper →
    u ≤ f.t → Ten.birth j.M.L j.h z u → sourced j.issuer j.h z u

/-- The old victim right up to v, or the surviving attacker after v,
excludes isolated emergence. The direction is forced by nonoverlap. -/
theorem attacker {z : ℤ} {u : Time}
    (g : c.early) (keep : c.r.survives f.t)
    (s : Seventeen.strip c.front j.M.B c.r.aim z)
    (l : f.v ≤ u) (k : u ≤ f.t) (h : u ≤ f.v+look p.base.plan j.n)
    (b : Ten.birth j.M.L j.h z u) :
    Ten.creatorAt j.M.L j.M.Tr j.M.B j.h z j.M.P.lower u c.r.aim := by
  have reg : Regular j.M.L.vacancy j.M.B j.h := j.ground.regular
  have crowd := abs_lt.mp (c.crowded (.inr s))
  have near := abs_lt.mp c.loss.near
  have o : sourced j.issuer j.h z u := by
    rcases le_or_gt u j.M.P.upper with w|w
    · exact g z s u l w k b
    exact j.sourced_at w (safe_guard f.recent l k f.intact (by rw [abs_le]; omega)) b
  have m : Ten.shift c.front (!c.r.aim) j.M.B = c.r.source := by
    unfold front; cases c.r.aim <;> simp [Ten.shift]
  rcases l.eq_or_lt with q|q
  case inr =>
    have i : ∀ w, f.v ≤ w → w ≤ u → j.present (Ten.shift c.front (!c.r.aim) j.M.B) w :=
      fun w a d => m.symm ▸ keep w a (d.trans k) (d.trans h)
    exact (must_issue (z := j.issuer) reg s q i o).1
  subst u
  have no : ¬Ten.isolatedBefore j.M.L j.M.B j.h z f.v := by
    rintro ⟨r,v,emerges⟩
    obtain ⟨a,d,w⟩ := exists_between (max_lt v c.loss.event.1)
    have w₀ := (le_max_left _ _).trans_lt d
    have live : j.present c.loss.y a := by
      unfold Stage.present
      rw [throughout reg.right c.loss.event ((le_max_right _ _).trans d.le) w]
      exact c.loss.old
    have dis := Set.disjoint_left.mp (emerges _ w₀ w _ live)
    apply dis (a := c.loss.y)
    · constructor <;> omega
    exact ⟨le_rfl,by have := j.M.width; omega⟩
  obtain ⟨i,r₀⟩ := o.resolve_right no
  have r := r₀.1
  by_cases e : i = c.r.aim
  · exact e ▸ r.1
  have donor := keep _ le_rfl k h
  have f₀ := reg.legal _ _ _ donor (coexists r)
  have g₀ := reg.legal _ _ _ (coexists r) donor
  unfold front at s
  have ll : i = !c.r.aim := by cases i <;> cases d : c.r.aim <;> simp_all
  rw [ll] at f₀ g₀
  cases d : c.r.aim <;> simp [d,Seventeen.strip,Ten.shift] at s f₀ g₀ <;> omega

/-- The physical period budget gives at least five upper dwells. -/
theorem funded : f.v + 5*j.M.P.upper ≤ f.v+look p.base.plan j.n := by
  have w : look p.base.plan j.n = 28*j.M.P.upper := by
    unfold look
    change (↑(26:ℕ)+2:Time)*j.M.P.upper = _
    norm_num
  rw [w]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

/-- A raw bid spans the inspected two upper periods at the named site.
A single sender supplies all the inspected dates. -/
def liveBids (j : Stage p d) (z : ℤ) (a : Time) :=
  ∃ i, ∀ r, a ≤ r → r ≤ a+5*j.M.P.upper →
    j.calling (Ten.shift z (!i) j.M.B) i r

/-- This is the first still-open service input. Only the request
in the absence of an aligned arrival needs to be maintained. -/
def launch :=
  (∀ r, f.v ≤ r → r ≤ f.v+5*j.M.P.upper → ¬j.present c.front r) →
    liveBids j c.front f.v

/-- The next operative obligation is timed in real dwells. It only
concerns a first birth that is too far away. It does not assert
successful birth, or that its issuer lives for the whole window. -/
def repeatBid :=
  c.r.head + (j.M.B:ℤ) ≤ -(j.M.B:ℤ) →
  ∀ b, f.v ≤ b → b ≤ f.v+5*j.M.P.upper → Ten.birth j.M.L j.h c.front b →
    ∃ a, b ≤ a ∧ a+5*j.M.P.upper ≤ f.v+look p.base.plan j.n ∧ liveBids j c.nextBase a

def interferes :=
  ∃ u z, f.v ≤ u ∧ u ≤ f.v+look p.base.plan j.n ∧ j.present z u ∧
    Seventeen.strip c.front j.M.B c.r.aim z ∧
    Ten.creatorAt j.M.L j.M.Tr j.M.B j.h z j.M.P.lower u c.r.aim

/-- The rightmost input of the first race can be verified at
the instant of birth, not just at a later encounter. -/
theorem interfering {z : ℤ} {w : Time}
    (g : c.early) (k : c.r.survives f.t) (t : f.v+look p.base.plan j.n ≤ f.t)
    (h : f.v ≤ w) (m : w ≤ f.v+look p.base.plan j.n)
    (x : Seventeen.strip c.front j.M.B c.r.aim z) (y : j.present z w) :
    c.interferes := by
  obtain ⟨u,a,b,e⟩ := c.entry (.inr x) h y
  exact ⟨u,z,a,b.trans m,e.1,x,c.attacker g k x a (b.trans (m.trans t)) (b.trans m) e⟩

theorem interfere_front (e : c.interferes) : c.foremost := by
  obtain ⟨u,z,a,b,o,hit,r⟩ := e
  refine ⟨u,z,a,b,o,Or.inr ⟨?_,?_,r⟩⟩
  all_goals
    unfold front at hit
    unfold Removal.head
    cases k : c.r.aim <;> simp [k,SelfOrg.offset,Seventeen.strip,Ten.shift] at hit ⊢ <;> omega

/-- A displaced arrival in the strip already contradicts the
long trailing gap via itself or its creator. -/
theorem collide (t : f.v+look p.base.plan j.n ≤ f.t) (k : c.r.survives f.t)
    (e : c.interferes) : False := by
  obtain ⟨u,z,a,b,o,hit,r⟩ := e
  have bound := c.r.outside f.gap k
  have near := c.r.reach
  have points : |z-f.x| < (j.M.B:ℤ) ∨ |Ten.shift z c.r.aim j.M.B-f.x| < (j.M.B:ℤ) := by
    unfold front at hit
    unfold Removal.head at bound near
    cases q : c.r.aim <;> simp [q,SelfOrg.offset,Ten.shift,Seventeen.strip] at hit bound near ⊢ <;>
      rw [abs_lt,abs_lt] <;> omega
  apply f.gap.2.2 u a (b.trans t)
  rcases points with g|g
  · exact ⟨z,_,g,j.display.mpr ⟨o,rfl⟩⟩
  have on := r.2
  exact ⟨_,_,g,j.display.mpr ⟨on,rfl⟩⟩

/-- Two real upper periods of sustained raw bids force the
first aligned birth in three, or a genuine displaced arrival. -/
theorem forward (late : 2*j.M.P.upper ≤ f.v) (g : c.early) (k : c.r.survives f.t)
    (t : f.v+look p.base.plan j.n ≤ f.t) (a : c.launch) :
    (∃ u, f.v ≤ u ∧ u ≤ f.v+5*j.M.P.upper ∧ Ten.birth j.M.L j.h c.front u) ∨
      c.interferes := by
  by_cases q : ∃ r, f.v ≤ r ∧ r ≤ f.v+5*j.M.P.upper ∧ j.present c.front r
  · obtain ⟨r,u,n,p⟩ := q
    obtain ⟨w,m,h,e⟩ := c.entry (.inl rfl) u p
    exact .inl ⟨w,m,h.trans n,e⟩
  push Not at q
  apply Or.inr
  by_contra h
  have loc : |c.front-f.x| ≤ 2*(j.M.B:ℤ) := by
    have i := abs_lt.mp (c.crowded (.inl rfl))
    have e := abs_lt.mp c.loss.near
    rw [abs_le]; omega
  have region : ∀ y, |y-c.front| ≤ 2*(j.M.B:ℤ) → ∀ b, f.v ≤ b → b ≤ f.v+3*j.M.P.upper →
      Fourteen.guard j.M j.h y b true := fun y hy b vb bv =>
    safe_guard f.recent vb (((bv.trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (show (3:Time) ≤ 5 by norm_num) zero_le) _)).trans (funded (f := f))).trans t) f.intact
      (by have := abs_sub_le y c.front f.x; omega)
  apply no_empty late region q _ (a q)
  intro r l u z m d o
  have w := u.trans (funded (f := f))
  have v : j.present (Ten.shift c.front (!c.r.aim) j.M.B) r := by
    have e : Ten.shift c.front (!c.r.aim) j.M.B = c.r.source := by
      unfold front; cases c.r.aim <;> simp [Ten.shift]
    rw [e]; exact k r l (w.trans t) w
  exact h (c.interfering g k t l w (opposite (M := j.M) j.ground.regular v o m d) o)

/-- This derives the old first outcome from its two raw service
periods plus the exceptional pre-anchor birth condition. -/
theorem first_of_launch (late : 2*j.M.P.upper ≤ f.v) (h : c.early) (k : c.r.survives f.t)
    (t : f.v+look p.base.plan j.n ≤ f.t) (a : c.launch) : c.foremost := by
  rcases c.forward late h k t a with ⟨u,l,b,o⟩|e
  · exact ⟨u,c.front,l,b.trans (funded (f := f)),o.1,Or.inl c.front_pos⟩
  exact c.interfere_front e

/-- If the second target is reached by an off-grid competitor
from behind, it also lies in the first displaced strip. The
competitor's creator then supplies contact independently of
whether the first newborn remains at its base. -/
theorem second_of_launch (late : 2*j.M.P.upper ≤ f.v) (h : c.early) (k : c.r.survives f.t)
    (t : f.v+look p.base.plan j.n ≤ f.t) (a : c.launch) (b : c.repeatBid) :
    c.sequel := by
  intro _ _ _ _ _ _ far
  exfalso
  rcases c.forward late h k t a with ⟨u,l,m,o⟩|e
  case inr => exact c.collide t k e
  obtain ⟨r,d,w,bid⟩ := b far u l m o
  have z : |c.nextBase-f.x| < (j.M.B:ℤ) := by
    rw [←offset_abs c.r.aim,c.next_pos,abs_lt]
    have := c.r.reach
    omega
  have vr := l.trans d
  have clear : ∀ y, |y-c.nextBase| ≤ 2*(j.M.B:ℤ) → ∀ b, r ≤ b → b ≤ r+3*j.M.P.upper →
      Fourteen.guard j.M j.h y b true := fun y hy b rb br =>
    safe_guard f.recent (vr.trans rb) ((br.trans ((add_le_add_right (mul_le_mul_of_nonneg_right
      (show (3:Time) ≤ 5 by norm_num) zero_le) _).trans w)).trans t) f.intact
      (by have := abs_sub_le y c.nextBase f.x; omega)
  have void : ∀ x v, r ≤ v → v ≤ r+5*j.M.P.upper → |x-f.x| < (j.M.B:ℤ) →
      ¬j.present x v := by
    intro x v i e loc here
    exact f.gap.2.2 v (vr.trans i) (e.trans (w.trans t)) ⟨x,_,loc,j.display.mpr ⟨here,rfl⟩⟩
  refine no_empty (late.trans vr) clear (fun _ lo hi => void _ _ lo hi z) ?_ bid
  intro v i e x _ close act
  by_cases small : |x-f.x| < (j.M.B:ℤ)
  · exact void x v i e small act
  have cross : Seventeen.strip c.front j.M.B c.r.aim x := by
    have A := abs_lt.mp close
    have B := abs_lt.mp z
    rw [abs_lt] at small
    unfold nextBase at A B
    unfold Removal.head at far
    unfold front at A B ⊢
    cases f₀ : c.r.aim <;>
      simp [f₀,Seventeen.strip,SelfOrg.offset,Ten.shift] at far A B ⊢ <;> omega
  exact c.collide t k (c.interfering h k t (vr.trans i) (e.trans w) cross act)

/-- The actual second bid budget, using an upper-dwell delay.
This gives the exact useful range allowed by the two five-period
adversarial creation bounds at the current lookback. -/
theorem latest_bid (n : ℕ) :
    ((5:Time)+n+5)*j.M.P.upper ≤ look p.base.plan j.n ↔ n ≤ 18 := by
  have q : look p.base.plan j.n = 28*j.M.P.upper := by
    unfold look
    change (↑(26:ℕ)+2:Time)*j.M.P.upper = _
    norm_num
  rw [q,mul_le_mul_iff_left₀ (j.M.P.pos.trans_le j.M.P.ordered)]
  norm_cast
  omega

end Raid
end Stage
end
end Gacs.Paper.Frontier
