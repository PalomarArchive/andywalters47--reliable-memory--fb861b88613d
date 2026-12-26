module

public import Gacs.Paper.Uniform.LiveCalendar23

/-! At its first Compute row every cell holds the word its neighbor colonies
offered when the period began. Nothing is assumed about the lanes. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.Line23
open Twelve Seventeen Template Access Mail
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s} {n : ℕ}

def Quiet (v : Literal p m) (d : Seed s) (t : ℕ) (y : ℤ) : Prop :=
  (d.memo v 0 t y).latch.receiving = false ∨
    Seal23.resetting s.next (tick v d t y) = false ∧ Seal23.listening s.next (tick v d t y) = false

/-- One plane of bits, with everything the arrival proof asks of it. -/
structure Plane (v : Literal p m) (d : Seed s) (w : Spot → Thread) (pay : Bool) : Prop where
  carrier : ∀ t, Clocked v d t → (∀ y, tick v d t y < s.next.compute) → Carrier v d w pay t
  calm : ∀ t y, Clocked v d t → tick v d t y < s.next.compute → Quiet v d t y →
    ∀ j b, w (t+1,y) (Slot.box (bay j pay) b) = w (t,y) (Slot.box (bay j pay) b)
  keep : ∀ t y, Clocked v d t → tick v d t y < s.next.compute →
    ∀ k b, w (t+1,y) (Slot.box (originSlot k pay) b) = w (t,y) (Slot.box (originSlot k pay) b)

section planes
variable {job : Wave.Triple s} (fee : Funded v (task job)) (md : p.mode = .guarded)
include fee md

theorem thin_plane : Plane v d (thin v d) false := by
  refine ⟨fun t ck young => thin_carrier ck fee md young,?_,?_⟩
  · intro t y ck young still j b
    have e : Seal23.localPair (d.memo v 0 (t+1) y) j = Seal23.localPair (d.memo v 0 t y) j := by
      rw [pair_step ck fee md young j]
      unfold Seal23.receive
      rcases still with q|⟨a,c⟩
      · simp [q]
      simp [a,c]
    cases b
    · exact congrArg Seal23.Pair.lo e
    exact congrArg Seal23.Pair.hi e
  intro t y ck young k b
  have o : occupiedSlot false (originSlot k false) := occupiedSlot.origin k false
  have c := stage_origin (v:=v) (d:=d) (n:=t) y k false b
  have g := congrArg Prod.fst c
  have z := congrArg Prod.snd c
  simp only [Mail.code,idle] at g z
  refine (thin_step ck fee md young _ ((o.fits b).trans (by decide)) (spare_origin k b)).trans ?_
  simp only [weave,Live.mirror,o.stored b,o.shared b,↓reduceIte,
    Bool.not_true,Bool.false_eq_true,Option.any_none,g,z]
  rfl

open Twenty in
theorem broad_plane (room : Slot.boxes ≤ mailCount s) (pay : Bool) (c : Fin (Seed.width s)) :
    Plane v d (broad v d c) pay := by
  have one (t : ℕ) (y : ℤ) (ck : Clocked v d t) (young : tick v d t y < s.next.compute)
      (x : ℕ) (b : Bool) (k : occupiedSlot pay x) (e : code (staged v d t y) x b = idle) :
      broad v d c (t+1,y) (Slot.box x b) = broad v d c (t,y) (Slot.box x b) := by
    have h : Slot.box x b < mailCount s := (k.fits b).trans_le room
    have val (z : Spot) : broad v d c z (Slot.box x b) = d.array v (0+z.2) z.1 (mailAt ⟨_,h⟩) c :=
      congrFun (f:=fun _ : Unit => _) (g:=fun _ : Unit => _) (funext fun _ => dite_eq_left h) ()
    have nil : (staged v d t y).put = none := (Deck23.stage_only _ _).1
    have g := congrArg Prod.fst e
    have z := congrArg Prod.snd e
    simp only [Mail.code,idle] at g z
    rw [val,val,wide_step ck fee md young (y:=y) ⟨_,h⟩]
    simp only [Command.sent,Command.offer,Seed.activeOrder,expected,nil,g,z]
    rfl
  exact ⟨fun t ck young => broad_carrier ck fee md young room pay c,
    fun t y ck young still j b => one t y ck young _ b (occupiedSlot.receipt j pay)
      (stage_rest y j pay b still),
    fun t y ck young k b => one t y ck young _ b (occupiedSlot.origin k pay)
      (stage_origin y k pay b)⟩
end planes

/-- The first row on which every cell runs in the period. -/
def opens (s : Level) (n : ℕ) := day s n+if n = 0 then 0 else 65*s.Q

section period
variable (clock : ∀ t, opens s.next n ≤ t → t ≤ day s.next n+132*s.next.compute+65*s.next.Q →
    Clocked v d t) {job : Wave.Triple s} (fee : Funded v (task job)) (md : p.mode = .guarded)
    {low aux : Spot → Thread} (pl : Plane v d low false) (pa : Plane v d aux true)
include clock

theorem tick_in {t : ℕ} (lo : opens s.next n ≤ t)
    (hi : t ≤ day s.next n+132*s.next.compute+65*s.next.Q) (y : ℤ) :
    tick v d t y = aged s.next n t y := by
  have st := stages s.next
  refine tick_day (clock t lo hi) y ?_ ?_
  · unfold opens at lo
    by_cases z : n = 0
    · exact .inl z
    rw [ite_eq_right z] at lo
    exact .inr lo
  have : s.next.growing+s.next.Q < s.next.U := by unfold Level.U Level.stop; omega
  omega

/-- The offered word stands from the opening row to the cell's own Compute row. -/
theorem kept {w : Spot → Thread} {pay : Bool} (pw : Plane v d w pay) (y : ℤ) (k b : Bool) :
    ∀ t, opens s.next n ≤ t → t ≤ day s.next n+date s.next (y%s.next.Q) s.next.compute →
      w (t,y) (Slot.box (originSlot k pay) b) =
        w (opens s.next n,y) (Slot.box (originSlot k pay) b) := by
  have l := lag_le s.next y
  have c0 := (stages s.next).2.1
  intro t lo
  induction t,lo using Nat.le_induction with
  | base => intro _; rfl
  | succ t lo ih =>
    intro hi
    unfold date at hi ih
    refine (pw.keep t y (clock t lo (by omega)) ?_ k b).trans (ih (by omega))
    rw [tick_in clock lo (by omega)]
    unfold aged; omega

include fee md pl pa

theorem arrive (big : 2^19 ≤ s.next.plan.K) {x : ℤ} (root : Turn.seat s.next x = 0)
    {a : ℕ} (ha : a < s.next.Q) (j : Bool) :
    ∀ t, day s.next n+132*s.next.compute ≤ t →
      t ≤ day s.next n+date s.next ((x+a)%s.next.Q) s.next.compute →
      Settled v d low aux (opens s.next n) t (x+a) j := by
  obtain ⟨wide,fits⟩ := roomy s.next big fee.fund
  have q := (stages s.next).1
  have l := lag_le s.next (x+a)
  have oo : opens s.next n ≤ day s.next n+65*s.next.Q := by unfold opens; split <;> omega
  obtain ⟨A,hA⟩ : ∃ A, A = day s.next n+132*(s.next.plan.K*s.next.Q+2)+65*s.next.Q := ⟨_,rfl⟩
  obtain ⟨B,hB⟩ : ∃ B, B = day s.next n+132*s.next.compute := ⟨_,rfl⟩
  have young (t : ℕ) (lo : opens s.next n ≤ t) (hi : t < B) (y : ℤ) :
      tick v d t y < s.next.compute := by
    rw [tick_in clock lo (by omega)]; unfold aged; omega
  have ages (t : ℕ) (lo : B ≤ t) : 513*Seal23.spacing s.next ≤ aged s.next n t (x+a) := by
    unfold aged; omega
  have spos : 0 < Seal23.spacing s.next := by omega
  have late (t : ℕ) (lo : B ≤ t) : 513 ≤ aged s.next n t (x+a)/Seal23.spacing s.next :=
    (Nat.le_div_iff_mul_le spos).mpr (ages t lo)
  have base : Settled v d low aux A B (x+a) j :=
    (chained root (fun t l h => clock t (by omega) (by omega)) fee md big hA hB
      (fun t l h => pl.carrier t (clock t (by omega) (by omega)) (young t (by omega) h))
      (fun t l h => pa.carrier t (clock t (by omega) (by omega)) (young t (by omega) h))
      ha B (by omega) le_rfl (by have := ages B le_rfl; omega)).2
      (by have := late B le_rfl; unfold unsettled; omega)
  have peer_ := lag_le s.next (x+a+(s.next.Q:ℤ)*dir j)
  have base : Settled v d low aux (opens s.next n) B (x+a) j :=
    ⟨base.mark,fun b => (base.low b).trans (kept clock pl _ (!j) b A (by omega) (by unfold date; omega)),
      fun b => (base.aux b).trans (kept clock pa _ (!j) b A (by omega) (by unfold date; omega))⟩
  intro t lo
  rw [← hB] at lo
  induction t,lo using Nat.le_induction with
  | base => intro _; exact base
  | succ t lo ih =>
    intro hi
    unfold date at hi ih
    have ck := clock t (by omega) (by omega)
    have tk := tick_in clock (t:=t) (by omega) (by omega) (x+a)
    have y : tick v d t (x+a) < s.next.compute := by rw [tk]; unfold aged; omega
    have still : Quiet v d t (x+a) := by
      right
      have := late t lo
      rw [tk]
      unfold Seal23.resetting Seal23.listening
      rw [decide_eq_false (by omega)]
      exact ⟨Bool.false_and _,Bool.false_and _⟩
    have old := ih (by omega)
    refine ⟨?_,fun b => (pl.calm t _ ck y still j b).trans (old.low b),
      fun b => (pa.calm t _ ck y still j b).trans (old.aux b)⟩
    have e : Seal23.localPair (d.memo v 0 (t+1) (x+a)) j = Seal23.localPair (d.memo v 0 t (x+a)) j := by
      rw [pair_step ck fee md y j]
      unfold Seal23.receive
      rcases still with q|⟨a,c⟩
      · simp [q]
      simp [a,c]
    exact (congrArg Seal23.Pair.adj e).trans old.mark
end period

end
end Gacs.Paper.Uniform.Live.Desk.Wave.Line23
