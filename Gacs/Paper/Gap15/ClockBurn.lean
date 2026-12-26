module

public import Gacs.Paper.Gap15.ClockPins

/-! G · §16.4 → §20.2. An old channel or growth cell at the terminal age cannot stall indefinitely. Each cold nonmember either takes Finish or spends the actual two-phase Die countdown. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}


open Control (Follows cells)
open scoped Control

variable {d : Control.D s} {w : Ten.Input (Control.S s)}

/-- A continuing nonmember read cannot have started in a
member or crossed Finish. Read the true pre-cut age. -/
theorem arm_motion (call : Follows w d) (old : w.center.2.kind.live)
    (live : d.kind.live) (out : d.kind ≠ .member) :
    ¬Control.ending w ∧ w.center.2.kind = d.kind ∧
      (cells w).center.addr = d.repair.addr ∧
      (Control.movement w).1.age = d.repair.age := by
  rcases (call.survivor old live).2 with ⟨no,eq⟩|⟨_,alive,eq⟩
  · have head := call.head live.1
    rw [eq] at head
    have kind : w.center.2.kind = d.kind := (congrArg Head.kind head).symm
    refine ⟨no,kind,(congrArg Head.addr head).symm,?_⟩
    have change : d.repair.age = Control.ageOut w := congrArg Head.age head
    rw [change,Control.ageOut,ite_eq_right (fun q => out (kind.symm.trans q.1))]
  apply False.elim
  apply out
  rw [call.kind,eq]
  rfl

def armDeath (z : Control.D s) : ℕ :=
  if z.kind.live ∧ z.kind ≠ .member then
    if z.repair.frozen.val = 0 then Fourteen.left z.death else 266
  else 0

theorem armDeath_bound (z : Control.D s) : armDeath z ≤ 266 := by
  have h : Fourteen.left z.death ≤ 265 := (Fourteen.range z.death (by decide)).2
  unfold armDeath
  split_ifs <;> omega

theorem burn_step (call : Follows w d) (prior : w.center.2.kind.live)
    (spent : w.center.2.kind = .member ∨ (cells w).center.age.val = s.U-1) :
    (d.kind.live → d.kind = .member ∨ d.repair.age.val = s.U-1) ∧
    (armDeath d = 0 ∨ armDeath d < armDeath w.center.2) := by
  by_cases goes : d.kind.live ∧ d.kind ≠ .member
  case neg =>
    exact ⟨fun h => .inl (by_contradiction (fun g => goes ⟨h,g⟩)),.inl (by simp [armDeath,goes])⟩
  obtain ⟨alive,out⟩ := goes
  obtain ⟨no,kind,_,age⟩ := arm_motion call prior alive out
  have outside : w.center.2.kind ≠ .member := fun e => out (kind.symm.trans e)
  have atEnd : (cells w).center.age.val = s.U-1 := spent.resolve_left outside
  constructor
  · intro _
    right
    rw [← age,Control.movement,Control.marchStep]
    simp only [ite_eq_right (show ¬((waitStep true w.center.2.marchWait).1 = true ∧
      mayMarch (cells w)) from fun h => h.2.2.1.ne atEnd)]
    exact atEnd
  right
  rw [armDeath,armDeath,ite_eq_left ⟨alive,out⟩,ite_eq_left (extension_cold call prior alive out),
    ite_eq_left ⟨prior,outside⟩]
  split
  · rename_i cold
    have pay : Control.charged w := by
      by_contra e
      have back : ¬Control.pressure w := fun l => e (.inl l)
      have port : ¬Control.channel w.center.2.kind :=
        fun l => e (.inr (.inr (.inr (.inr (.inr (.inl ⟨l,.inl atEnd⟩))))))
      exact no ⟨atEnd,back,port,.inl cold,fun m => (outside m).elim,
        fun m => (outside m).elim,fun m => (outside m).elim⟩
    have paydown := Fourteen.drops _ (by decide) (call.countdown prior alive pay)
    rw [paydown]
    omega
  exact Nat.lt_succ_of_le ((Fourteen.range _ (by decide)).2)

end
end Gacs.Paper.Frontier
