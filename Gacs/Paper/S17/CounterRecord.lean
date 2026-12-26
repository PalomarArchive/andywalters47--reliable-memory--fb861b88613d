module

public import Gacs.Paper.S17.ClockLog
public import Gacs.Paper.S17Control

/-! 17.2 → physical clocks. A disabled March cannot leave a near-expired timer. Thus two prior observation rows of a successful March have no frozen pin. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable {s : Level} {x y z : Marked s} {r : Bool}
    {X Y : ℕ → Marked s} {n L i j k : ℕ} {u : ℤ}
open Control

/-- The actor projection required by the signed writer proof. -/
def markedData (x : Control.D s) : Marked s :=
  ⟨x.repair.toCell,x.raise⟩

/-- Propagation backward through one observation or held date at
the same site. Only the last two counts have to be protected. -/
def smallDebt (x y : Marked s) (c d : Counter p₁) :=
  d.val ≤ 2 → y.frozen.val = 0 → c.val ≤ d.val+1 ∧ x.frozen.val = 0

/-- A payload rewrite leaves the March countdown unchanged. -/
theorem put_march (z : Control.D s) (v : Decision) :
    (Control.put z v).marchWait = z.marchWait := by
  unfold Control.put
  split <;> rfl

variable {p : Input (Control.S s)} {d : Control.D s}

/-- The last two observations of an active countdown must
have had the pin cleared, both at an ordinary increment and
at a continued member's last-age step. -/
theorem small_after (h : Follows p d) (m : d.kind = .member) :
    smallDebt (markedData p.center.2) (markedData d) p.center.2.marchWait d.marchWait := by
  have calm (off : ¬ending p) : ¬armTurn p := by
    rintro ⟨⟨D,k⟩,_⟩
    have old : p.center.2.kind.live := by rw [k]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
    have live : d.kind.live := by rw [m]; trivial
    obtain ⟨_,eq⟩ := (h.survivor old live).2.resolve_right (fun k => off k.1)
    have label : d.kind = p.center.2.kind := by rw [h.kind,eq]; rfl
    exact Kind.noConfusion ((m.symm.trans label).trans k)
  have regular (off : ¬ending p) : ¬preparatory p := by
    intro prep
    have old : p.center.2.kind.live := by rw [prep.1]; trivial
    have live : d.kind.live := by rw [m]; trivial
    obtain ⟨_,eq⟩ := (h.survivor old live).2.resolve_right (fun k => off k.1)
    have label : d.kind = p.center.2.kind := by rw [h.kind,eq]; rfl
    exact Kind.noConfusion ((m.symm.trans label).trans prep.1)
  obtain ⟨v,rfl⟩ := h.on (by simp [m])
  intro short _
  rw [put_march] at short ⊢
  let w := p.center.2.marchWait
  let y := if Control.continuing p (change p) then
    if ending p then loaded p₁ else marchClock p else startMarch (change p).kind
  change y.val ≤ 2 at short
  change w.val ≤ y.val+1 ∧ (cells p).center.frozen.val = 0
  have high : ¬(loaded p₁).val ≤ 2 := by decide
  have raised : ¬(startMarch (change p).kind).val ≤ 2 := by
    unfold startMarch
    split <;> decide
  unfold y at short ⊢
  split_ifs at short ⊢ <;> try first | exact (high short).elim | exact (raised short).elim
  rw [march_regular p (regular ‹_›) (calm ‹_›)] at short ⊢
  split_ifs at short ⊢
  · rename_i k
    refine ⟨?_,k.2.2.2.1⟩
    unfold w
    simp only [waitStep,Bool.not_true,Bool.false_or,decide_eq_true_eq] at short ⊢
    split_ifs at short ⊢ <;> simp only [loaded] at short ⊢ <;> omega
  rw [movement,marchStep_eq] at short ⊢
  refine ⟨next_pause _ _,?_⟩
  by_contra blocked
  have slow := (bypass (cells p) p.center.2.marchWait (fun m => blocked m.1)).2
  exact (show ¬pause ≤ 2 by decide) (slow.trans short)

/-- A physical change of age must be exactly one of the three
authorized calls. No separate interpreter or surrogate transition
is used for this classification. -/
theorem physical_clock (h : Follows p d) (l : p.center.2.kind = .member)
    (m : d.kind = .member) (a : p.adjacent r)
    (b : d.repair.age ≠ p.center.2.repair.age) :
    ClockAction (markedData p.center.2) (markedData (p.side r).2)
      (markedData d) r p.center.2.marchWait := by
  have live : d.kind.live := by rw [m]; trivial
  have age := congrArg Head.age (h.head live.1)
  rcases (h.survivor (by rw [l]; trivial) live).2 with ⟨_,e⟩|⟨f,k,e⟩
  · rw [e] at age
    change d.repair.age = ageOut p at age
    rw [ageOut] at age
    split at age
    · rw [rephase] at age
      split at age
      · rename_i yes
        split at age
        · exact .sync p.center.2.depth (pulseRead p) rfl rfl yes age
        exact (b age).elim
      exact (b age).elim
    have eq : d.repair.age = (Thirteen.march (cells p) p.center.2.marchWait).1.age := by
      rw [movement,marchStep_eq] at age
      exact age
    have change₀ : (Thirteen.march (cells p) p.center.2.marchWait).1 ≠ (cells p).center := by
      intro no
      rw [no] at eq
      exact b eq
    refine .march (cells p) rfl rfl a change₀ ?_
    change d.repair.age.val = (cells p).center.age.val+1
    rw [eq,Thirteen.march]
    split
    · rename_i yes
      exact (plus_age yes.2.2.1).1
    rename_i blocked
    exact (blocked ⟨(fires _).mpr ((Thirteen.moves _ _).mp change₀).1,
      ((Thirteen.moves _ _).mp change₀).2⟩).elim
  rw [e] at age
  have alive : (cells p).center.doomed = false :=
    Bool.eq_false_iff.mpr (fun h => k (.inl h))
  exact .finish f.1 (congrArg Fin.val age) (f.still alive) (f.2.2.2.2.2.1 l alive)
    (f.2.2.2.2.1 l alive r a)

/-- A March whose true timer is due is preceded by two
unmarked observations, even if either came from a held row. -/
theorem two_free {C : ℕ → Counter p₁}
    (back : ∀ k < n, smallDebt (X k) (X (k+1)) (C k) (C (k+1)))
    (at₀ : i ≤ n) (due : (C i).val = 1) (free : (X i).frozen.val = 0) :
    recentlyFree (hadMark X) i 2 := by
  intro w l e
  unfold hadMark
  by_cases same : w = i
  · exact not_not.mpr (same ▸ free)
  obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1,by omega⟩
  have first₀ := back j at₀ (by omega) free
  by_cases prev : w = j
  · exact not_not.mpr (prev ▸ first₀.2)
  have before : w+1 = j := by omega
  subst j
  exact not_not.mpr (back w (by omega) (by omega) first₀.2).2

end
end Gacs.Paper.Seventeen
