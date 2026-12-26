module

public import Gacs.Paper.Uniform.LiveArrive23

/-! The arrival facts in colony coordinates, for the first period and for every
later one. The mark then stays through Compute and Process. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.Line23
open Twelve Seventeen Template Access Mail
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s} {n t : ℕ} {x i : ℤ}

theorem uncut {z : Sample} (young : (current z).head.age < z.s.U-1) : Access.cut z = false := by
  rw [Access.cut,decide_eq_false_iff_not]
  exact fun h => young.ne h.1.1

/-- After Compute begins, a member that is not crossing keeps its latch. -/
theorem mark_late (ck : Clocked v d t) {job : Wave.Triple s} (fee : Funded v (task job))
    (big : 2^19 ≤ s.next.plan.K) (y : ℤ)
    (late : s.next.compute ≤ tick v d t y) (cut : tick v d t y < s.next.U-1) (j : Bool) :
    ((d.memo v 0 (t+1) y).latch.port j).adj = ((d.memo v 0 t y).latch.port j).adj := by
  have mem : (current (d.site v 0 t y).blur).head.member = true := here_member ck y
  obtain ⟨z,w⟩ := written ck fee 0 y
  have no : Access.cut (d.site v 0 t y).blur = false := uncut cut
  have cold : Fit23.hot p (d.site v 0 t y).blur = false := cold_late late
  obtain ⟨wide,fits⟩ := roomy s.next big fee.fund
  have st := (stages s.next).1
  have lat : (p.call (d.site v 0 t y).blur).effect.mail.latch = (d.memo v 0 t y).latch := by
    rw [Fit23.after_call,Fit23.after_mail,ite_eq_right (by rw [cold]; decide)]
    have q : decide ((current (d.site v 0 t y).blur).head.age ≤ 4*(d.site v 0 t y).blur.s.Q) = false := by
      refine decide_eq_false ?_
      change ¬ tick v d t y ≤ 4*s.next.Q
      omega
    have l : decide ((d.site v 0 t y).blur.s.compute ≤ (current (d.site v 0 t y).blur).head.age) = true :=
      decide_eq_true late
    unfold Fit23.rawly rawIssue
    dsimp only
    change (if Access.cut (d.site v 0 t y).blur = true then ({} : Latch) else
      if (current (d.site v 0 t y).blur).head.member = true then
        armedHear (d.site v 0 t y).blur.s p.mode (current (d.site v 0 t y).blur).head.age
          (current (d.site v 0 t y).blur).old.latch _ else _) = _
    rw [no,mem,ite_eq_right (by decide),ite_eq_left rfl]
    unfold armedHear hear
    rw [q,l]
    simp only [Bool.false_and,Bool.and_false,Bool.or_true,Bool.false_eq_true,↓reduceIte]
    rfl
  have ad := (Store.bits_back s.next z (p.call (d.site v 0 t y).blur).effect.mail).2 j
  rw [← w,lat] at ad
  exact ad

/-- Every cell runs from the opening row of a period to the end of its Process. -/
def Running (v : Literal p m) (d : Seed s) (n : ℕ) : Prop :=
  ∀ t, opens s.next n ≤ t → t < day s.next n+132*s.next.process → Clocked v d t

theorem memo_move (x i : ℤ) (t : ℕ) : d.memo v 0 t (x+i) = d.memo v x t i := by
  unfold Seed.memo Seed.site
  rw [zero_add]

/-- An empty wide row; it lets the scalar facts stand without any room premise. -/
theorem null_plane : Plane v d (fun _ _ => false) true := by
  refine ⟨fun t _ _ => ⟨⟨fun _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ _ _ _ => rfl⟩,
    fun y j b _ _ _ _ => ?_,fun _ _ _ _ => rfl⟩,fun _ _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩
  unfold landing
  split
  · rfl
  split <;> rfl

section period
variable (run : Running v d n) {job : Wave.Triple s} (fee : Funded v (task job))
    (md : p.mode = .guarded) (big : 2^19 ≤ s.next.plan.K)
include run

theorem Running.clock (t : ℕ) (lo : opens s.next n ≤ t)
    (hi : t ≤ day s.next n+132*s.next.compute+65*s.next.Q) : Clocked v d t := by
  refine run t lo ?_
  have : s.next.Q ≤ s.next.compute := Fabric.available _
  have : s.next.process = s.next.compute+s.next.compute := rfl
  have := (stages s.next).1
  omega

variable (root : Turn.seat s.next x = 0) (a : inside s.next i)
include root a

omit run in
theorem home_seat : (x+i)%s.next.Q = i := by
  have r : x%s.next.Q = 0 := root
  rw [Int.add_emod,r,zero_add,Int.emod_emod_of_dvd _ (dvd_refl _)]
  exact Int.emod_eq_of_lt a.1 a.2

theorem held {w : Spot → Thread} {pay : Bool} (pw : Plane v d w pay) (k b : Bool)
    (lo : opens s.next n ≤ t) (hi : t ≤ day s.next n+date s.next i s.next.compute) :
    w (t,x+i) (Slot.box (originSlot k pay) b) = w (opens s.next n,x+i) (Slot.box (originSlot k pay) b) :=
  kept run.clock pw (x+i) k b t lo (by rwa [home_seat root a])

include fee md big

theorem lands {low aux : Spot → Thread} (pl : Plane v d low false) (pa : Plane v d aux true) (j : Bool) :
    Settled v d low aux (opens s.next n) (day s.next n+date s.next i s.next.compute) (x+i) j := by
  obtain ⟨c,rfl⟩ := Int.eq_ofNat_of_zero_le a.1
  refine arrive run.clock fee md pl pa big root (Int.ofNat_lt.mp a.2) j _ ?_ ?_
  · unfold date; omega
  exact (congrArg (fun z => day s.next n+date s.next z s.next.compute) (home_seat root a)).ge

omit big in
theorem own_util (b : Bool) (lo : opens s.next n ≤ t)
    (hi : t ≤ day s.next n+date s.next i s.next.compute) :
    (d.memo v x t i).narrow (Slot.box Slot.util b) =
      (d.memo v x (opens s.next n) i).narrow (Slot.box Slot.util b) := by
  have h := held run root a (thin_plane fee md) false b lo hi
  change (d.memo v 0 t (x+i)).narrow _ = (d.memo v 0 (opens s.next n) (x+i)).narrow _ at h
  rwa [memo_move,memo_move] at h

theorem side_util (j b : Bool) :
    (d.memo v x (day s.next n+date s.next i s.next.compute) i).narrow (Slot.box (Slot.retrieved j) b) =
      (d.memo v (peer s.next x j) (opens s.next n) i).narrow (Slot.box Slot.util b) := by
  have h := (lands run fee md big root a (thin_plane fee md) null_plane j).low b
  change (d.memo v 0 _ (x+i)).narrow _ = (d.memo v 0 _ (x+i+(s.next.Q:ℤ)*dir j)).narrow _ at h
  rw [show x+i+(s.next.Q:ℤ)*dir j = peer s.next x j+i by unfold peer; ring,memo_move,memo_move] at h
  exact h

theorem marked_ (j : Bool)
    (lo : day s.next n+date s.next i s.next.compute ≤ t) (hi : t ≤ day s.next n+132*s.next.process) :
    ((d.memo v x t i).latch.port j).adj = true := by
  have l := sides s.next i a
  have st := stages s.next
  have pp : s.next.process = s.next.compute+s.next.compute := rfl
  have q : s.next.Q ≤ s.next.compute := Fabric.available _
  have oo : opens s.next n ≤ day s.next n+65*s.next.Q := by unfold opens; split <;> omega
  induction t,lo using Nat.le_induction with
  | base =>
    have h := (lands run fee md big root a (thin_plane fee md) null_plane j).mark
    rwa [memo_move] at h
  | succ t lo ih =>
    have ck := run t (by unfold date at lo; omega) (by omega)
    have tk : tick v d t (x+i) = aged s.next n t (x+i) :=
      tick_day ck _ (.inr (by unfold date at lo; omega)) (by omega)
    have g := mark_late ck fee big (x+i)
      (by rw [tk]; unfold aged; rw [home_seat root a]; unfold date at lo; omega)
      (by rw [tk]; unfold aged; rw [home_seat root a]; omega) j
    rw [memo_move,memo_move] at g
    exact g.trans (ih (by omega))

open Twenty in
theorem side_wide (room : Slot.boxes ≤ mailCount s) (j pay b : Bool) :
    d.array v (x+i) (day s.next n+date s.next i s.next.compute)
        (mailAt ⟨Slot.box (into j pay) b,((occupiedSlot.receipt j pay).fits b).trans_le room⟩) =
      d.array v (peer s.next x j+i) (opens s.next n)
        (mailAt ⟨Slot.box (originSlot (!j) pay) b,((occupiedSlot.origin (!j) pay).fits b).trans_le room⟩) := by
  funext c
  have h := lands run fee md big root a (broad_plane fee md room false c) (broad_plane fee md room true c) j
  have g : broad v d c (day s.next n+date s.next i s.next.compute,x+i) (Slot.box (bay j pay) b) =
      broad v d c (opens s.next n,x+i+(s.next.Q:ℤ)*dir j) (Slot.box (originSlot (!j) pay) b) := by
    cases pay
    · exact h.low b
    exact h.aux b
  rw [show x+i+(s.next.Q:ℤ)*dir j = peer s.next x j+i by unfold peer; ring] at g
  unfold broad at g
  dsimp only at g
  rw [dite_eq_left (show Slot.box (bay j pay) b < mailCount s from
      ((occupiedSlot.receipt j pay).fits b).trans_le room),
    dite_eq_left (((occupiedSlot.origin (!j) pay).fits b).trans_le room),zero_add,zero_add] at g
  exact g

omit big in
open Twenty in
theorem own_wide (room : Slot.boxes ≤ mailCount s) (k pay b : Bool) (lo : opens s.next n ≤ t)
    (hi : t ≤ day s.next n+date s.next i s.next.compute) :
    d.array v (x+i) t (mailAt ⟨Slot.box (originSlot k pay) b,
        ((occupiedSlot.origin k pay).fits b).trans_le room⟩) =
      d.array v (x+i) (opens s.next n) (mailAt ⟨Slot.box (originSlot k pay) b,
        ((occupiedSlot.origin k pay).fits b).trans_le room⟩) := by
  funext c
  have g := held run root a (broad_plane fee md room pay c) k b lo hi
  unfold broad at g
  dsimp only at g
  rw [dite_eq_left (((occupiedSlot.origin k pay).fits b).trans_le room),
    dite_eq_left (((occupiedSlot.origin k pay).fits b).trans_le room),zero_add] at g
  exact g
end period

theorem day_zero (s : Level) : day s 0 = 0 := by simp [day]
theorem opens_zero (s : Level) : opens s 0 = 0 := by simp [opens,day]

/-- The first period starts at row zero. -/
theorem coldRun (cold : d.base = 0) : Running v d 0 := by
  intro t _ hi
  unfold day at hi
  exact d.earlyCold v cold (by omega)

end
end Gacs.Paper.Uniform.Live.Desk.Wave.Line23
