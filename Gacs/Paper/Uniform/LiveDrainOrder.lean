module

public import Gacs.Paper.Uniform.LiveDrainPorts

/-! §18.1–3. The two monotonicity tests, delivery cutoff and acknowledgments on a coherent lane are the literal checks on its local triple. A signal at the forward edge requires a clear rear and an empty or completed receiving slot. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Mail.Drain
open Twelve
open scoped Classical
noncomputable section


theorem Pair.range {a b : Token} (p : Pair a b) :
    a.home ≤ b.home ∧ b.home ≤ a.home+1 := by
  rcases p with rfl|e <;> omega

variable {s : Level} {k l : Bool} {u : Ten.Input Card} {f : Field}
    {j i : ℤ} {e : ℤ → Prop} {x : Lane} {w : ℤ → ℕ × Bool} {a b : Token}

namespace ViewAt
variable (v : ViewAt s k l u f j i e x w)
include v


theorem regular (m : x i = some a) :
    ordered k (some (packet s k l a)) (forward s u k l f) = true ∧
    ordered (!k) (some (packet s k l a)) (incoming s u k l f).letter = true := by
  rw [v.out,v.inbound]
  constructor
  · cases t : x (i+1) with
    | none => rfl
    | some b =>
      exact (Mail.compare _ _ _ (fun _ => (a.time,a.bit)) (fun _ => (b.time,b.bit))
        (v.valid.label m) (v.valid.label t) (v.valid.order m t).range).1
  cases t : x (i-1) with
  | none => rfl
  | some b =>
    exact (Mail.compare _ _ _ (fun _ => (b.time,b.bit)) (fun _ => (a.time,a.bit))
      (v.valid.label t) (v.valid.label m) (v.valid.behind m t).range).2

theorem beforeTest {z : ℤ} (m : x z = some a) (b : Bool) :
    before .guarded u.center.here k l (some (packet s k l a)) b =
      decide (i ≤ (s.Q:ℤ)+a.home) := by
  have y := v.valid.label m
  have ⟨p,t⟩ := v.bounds
  rw [v.slot,offset]
  cases l
  · rw [ite_eq_right (by decide : ¬ false = true),decide_eq_true (by have := y.1;omega)]
    simp [before,show (Reading.guarded == Reading.literal) = false by rfl]
  rw [ite_eq_left rfl]
  simp only [add_le_add_iff_left]
  exact Mail.goes _ (fun _ => (a.time,a.bit)) v.position y b

theorem timely (m : x i = some a) (b : Bool) :
    before .guarded u.center.here k l (some (packet s k l a)) b = true := by
  rw [v.beforeTest m,decide_eq_true (v.valid.span m).coming]

theorem arriving :
    before .guarded u.center.here k l (incoming s u k l f).letter k =
      decide (ready s.Q i x) := by
  rw [v.inbound]
  cases m : x (i-1) with
  | none =>
    have r : ready s.Q i x := fun _ z => by rw [m] at z;contradiction
    rw [decide_eq_true r];rfl
  | some a =>
    simp only [showAt,Option.map_some]
    rw [v.beforeTest m]
    simp [ready,m]

theorem destination (m : x i = some a) :
    ((Reading.guarded == .literal || l) && decide (u.center.here.addr = (packet s k l a).target)) =
      decide (i = (s.Q:ℤ)+a.home) := by
  have y := v.valid.label m
  have ⟨p,t⟩ := v.bounds
  rw [v.position,packet,target _ _ _ y,v.slot,offset]
  cases l
  · have := y.1
    rw [ite_eq_right (by decide : ¬ false = true),decide_eq_false (show j ≠ (s.Q:ℤ)+a.home by omega)]
    rfl
  simp [Mail.unique]

private theorem launching (sender : l = false) (front : i+1 = (s.Q:ℤ)) :
    turnFree s .guarded u k f = true ↔
      x (i-1) = none ∧ (x (i+1) = none ∨ ∃ p, x (i+1) = some p ∧ p.home = 0) := by
  subst l
  have idx : i = j := v.slot
  have peer := v.seam.trans (ite_eq_left (by omega))
  have face := leadingPeer (u:=u) peer
  change (false || ((incoming s u k false f).letter.isNone &&
    ((forward s u k false f).isNone || nextReceipt s .guarded u k false f))) = true ↔ _
  rw [Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,v.inbound,v.out]
  apply and_congr
  · cases x (i-1) <;> simp [showAt]
  cases h : x (i+1) with
  | none => simp [showAt]
  | some p =>
    have right : outLane s i = true := decide_eq_true front.ge
    have out : forward s u k false f = some (packet s k true p) := by
      rw [v.out,right,h];rfl
    simp only [showAt,Option.map_some,Option.isNone_some,Bool.false_eq_true,false_or,
      Option.some_ne_none,Option.some.injEq,exists_eq_left']
    rw [nextReceipt,peer,out]
    change decide ((u.side k).here.addr = ((packet s k true p).target:ℤ)) = true ↔ _
    rw [decide_eq_true_iff,face,packet,target _ _ _ (v.valid.label h),Mail.unique]
    exact eq_comm

theorem trigger (sender : l = false) :
    release s u k f = decide (signal s.Q i x) := by
  have d : i = j := by rw [v.slot,sender];rfl
  subst l
  rw [release,v.position,v.out]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Mail.leading]
  unfold signal
  apply or_congr
  · rw [←d,show i = (s.Q:ℤ)-1 ↔ i+1 = (s.Q:ℤ) by omega]
    exact and_congr_right (fun h => launching v rfl h)
  cases t : x (i+1) with
  | none => simp [showAt]
  | some b =>
    change (((packet s k _ b).target:ℤ) == place s k j + dir k) = true ↔ _
    rw [beq_iff_eq,←Mail.sweep,packet,target _ _ _ (v.valid.label t),Mail.unique]
    simp [d]
end ViewAt


end
end Gacs.Paper.Uniform.Live.Mail.Drain


