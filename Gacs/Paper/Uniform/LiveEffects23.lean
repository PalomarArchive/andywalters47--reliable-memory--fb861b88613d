module

public import Gacs.Paper.Uniform.LiveRule23
public import Gacs.Paper.Uniform.LiveRelay23

/-! Two planes that obey the staged orders make the line a physical relay road:
every row stores exactly the lane step of the row before it. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.Line23
open Twelve Seventeen Template Access Mail
open scoped Classical Template.Eval
noncomputable section

/-- A travelling half is read at the lane place behind it, never elsewhere. -/
theorem edit_src {g : Pace23.Layout} {i : Ten.Input Card} {k l pay : Bool} {a : Stamp} {q : ℕ}
    (h : (Pace23.step g i k l).edit (if pay then .pay else .util) = .move a q) :
    ∃ e, Pace23.port g i k l true = some e ∧ q = Slot.link k e pay := by
  have key : ∀ w, Pace23.advance g i k l = w →
      (if pay then w.pay else w.data) = .move a q →
      ∃ e, Pace23.port g i k l true = some e ∧ q = Slot.link k e pay := by
    intro w h z
    unfold Pace23.advance at h
    dsimp only at h
    cases hp : Pace23.port g i k l true with
    | none =>
      simp only [hp] at h
      split at h <;> subst h <;> cases pay <;> cases z
    | some lp =>
      simp only [hp,Option.bind_some] at h
      cases hz : (i.side (!k)).mail k lp .newborn with
      | none =>
        simp only [hz] at h
        split at h <;> subst h <;> cases pay <;> cases z
      | some y =>
        simp only [hz] at h
        split at h
        · subst h; cases pay <;> cases z
        split at h
        · split at h
          · subst h
            cases pay <;> cases z <;> exact ⟨lp,rfl,rfl⟩
          subst h; cases pay <;> cases z
        subst h; cases pay <;> cases z
  unfold Pace23.step at h
  dsimp only at h
  split at h
  · refine key _ rfl ?_
    cases pay <;> exact h
  cases pay <;> cases h

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x : ℤ} {k : Bool} {low aux : Spot → Thread} {n : ℕ}

theorem spot_back (x : ℤ) (k : Bool) {i : ℕ} (h : 0 < i) :
    fromAddr (spot s x k i) (some (!k)) = spot s x k (i-1) := by
  unfold fromAddr spot
  cases k <;> simp [sign] <;> omega

/-- The value a link slot takes by law is the value of the relay command. -/
theorem law_link {w : Spot → Thread} {pay : Bool} {S : ℕ → Prop} (law : Law v d w pay S n)
    (spare : ∀ l, S (Slot.link k l pay)) (root : Turn.seat s.next x = 0) (ck : Clocked v d n)
    {i : ℕ} (h : i < 2*s.next.Q) (b : Bool) :
    let y := spot s.next x k i
    let l := decide (s.next.Q ≤ i)
    w (n+1,y) (Slot.box (Slot.link k l pay) b) =
      Relay23.value k (w (n,y)) (w (n,spot s.next x k (i-1))) (w (n,spot s.next x k (i+1)))
        ((Pace23.step (Pace23.atLevel s.next) (wipeView (d.port v 0 n y)) k l).write k l {})
        (Slot.box (Slot.link k l pay) b) := by
  intro y l
  have code_ : Mail.code (staged v d n y) (Slot.link k l pay) b =
      codeOf ((Pace23.step (Pace23.atLevel s.next) (d.port v 0 n y) k l).edit
        (if pay then .pay else .util)) k pay b :=
    (stage_link s.next _ k l pay b).trans (lane_code s.next _ k l pay b)
  have code' : Mail.code ((Pace23.step (Pace23.atLevel s.next) (d.port v 0 n y) k l).write k l {})
      (Slot.link k l pay) b =
      codeOf ((Pace23.step (Pace23.atLevel s.next) (d.port v 0 n y) k l).edit
        (if pay then .pay else .util)) k pay b := lane_code s.next _ k l pay b
  have occ := occupiedSlot.link k l pay
  rw [step_wipe]
  generalize he : (Pace23.step (Pace23.atLevel s.next) (d.port v 0 n y) k l).edit
    (if pay then .pay else .util) = e at code_ code'
  have g := congrArg Prod.fst code'
  have z := congrArg Prod.snd code'
  unfold Relay23.value
  cases e with
  | keep =>
    simp only [Mail.code,codeOf,idle] at g z
    simp only [g,z]
    exact law.hold y _ b occ (spare l) code_
  | clear =>
    simp only [Mail.code,codeOf] at g z
    simp only [g,z]
    exact law.zero y _ b occ (spare l) code_
  | post a =>
    simp only [Mail.code,codeOf,Mail.read] at g z
    simp only [g,z]
    exact law.next y _ b none _ occ (spare l) (occupiedSlot.origin k pay) (by
      rw [code_]; cases pay <;> rfl)
  | move a q =>
    simp only [Mail.code,codeOf,Mail.read] at g z
    obtain ⟨e,pe,rfl⟩ := edit_src he
    have pos : 0 < i := by
      rcases Nat.eq_zero_or_pos i with r|r
      · subst r
        have c := path_back (k:=k) root h ck
        rw [ite_eq_left rfl] at c
        have c' : Pace23.port (Pace23.atLevel s.next) (d.port v 0 n y) k l true = none := c
        rw [pe] at c'; cases c'
      exact r
    simp only [g]
    have ne : ((!k) == k) = false := by cases k <;> rfl
    rw [ite_eq_right (by simp [ne])]
    rw [law.next y _ b (some (!k)) _ occ (spare l) (occupiedSlot.link k e pay) code_,
      spot_back x k pos]

section effects
variable (root : Turn.seat s.next x = 0) {A B : ℕ}
    (clock : ∀ n, A ≤ n → n ≤ B → Clocked v d n)
    {job : Wave.Triple s} (fee : Funded v (task job)) (md : p.mode = .guarded)
    {S₀ S : ℕ → Prop} (spare₀ : ∀ k l, S₀ (Slot.link k l false))
    (lows : ∀ n, A ≤ n → n < B → Law v d low false S₀ n)
    (spare : ∀ k l, S (Slot.link k l true))
    (highs : ∀ n, A ≤ n → n < B → Law v d aux true S n)
include root clock fee md spare₀ lows spare highs

theorem effects : Relay23.effects (road v d x k low aux) (A:Time) (B:Time) := by
  intro i hi t lt th sw u
  obtain ⟨q,rfl⟩ := (sw_iff _ t).mp sw
  have q0 : A < q := by exact_mod_cast lt
  have qB : q ≤ B := by exact_mod_cast th
  obtain ⟨n,rfl⟩ : ∃ n, q = n+1 := ⟨q-1,by omega⟩
  have hu : u = (n:Time)+1/2 := by
    change ((n+1:ℕ):Time)-1/2 = _
    rw [Nat.cast_add,Nat.cast_one]
    refine tsub_eq_of_eq_add ?_
    rw [add_assoc]; congr 1; norm_num
  have half : (1/2:Time) < 1 := by norm_num
  have fl : ∀ w : Time, u ≤ w → w < ((n+1:ℕ):Time) → ⌊w⌋₊ = n := by
    intro w a b
    rw [Nat.floor_eq_iff zero_le]
    exact ⟨le_self_add.trans (hu.symm.le.trans a),by exact_mod_cast b⟩
  have uh : u < ((n+1:ℕ):Time) := by
    rw [hu]; push_cast; gcongr
  have fu := fl u le_rfl uh
  have ck := clock n (by omega) (by omega)
  refine ⟨⟨uh,?_,?_,?_⟩,fun _ => ⟨?_,?_⟩⟩
  · change _ < u+1
    rw [hu]; push_cast
    have : (0:Time) < 1/2 := by norm_num
    calc (n:Time)+1 < (n:Time)+1+1/2 := lt_add_of_pos_right _ this
      _ = (n:Time)+1/2+1 := by ring
  · intro w a b
    change (⌊w⌋₊,_) = (⌊u⌋₊,_)
    rw [fl w a b,fu]
  · intro w a b r
    obtain ⟨j,rfl⟩ := (sw_iff _ w).mp r
    have e := fl _ a.le b
    rw [Nat.floor_natCast] at e
    subst e
    exact absurd (a.trans_le' hu.symm.le) (not_lt.mpr le_self_add)
  · intro f
    have e : ⌊((n+1:ℕ):Time)⌋₊ = n+1 := Nat.floor_natCast _
    change wipe (d.memo v 0 ⌊((n+1:ℕ):Time)⌋₊ _).rack k _ f = Pace23.writeback _
      (wipeView (d.port v 0 ⌊u⌋₊ _)) k _ (Pace23.step _ (wipeView (d.port v 0 ⌊u⌋₊ _)) k _) f
    rw [e,fu]
    exact racked ck fee md k _ f
  intro pay b
  have e : ⌊((n+1:ℕ):Time)⌋₊ = n+1 := Nat.floor_natCast _
  cases pay
  · change low (⌊((n+1:ℕ):Time)⌋₊,_) _ = Relay23.value k (low (⌊u⌋₊,_)) (low (⌊u⌋₊,_)) (low (⌊u⌋₊,_))
      ((Pace23.step _ (wipeView (d.port v 0 ⌊u⌋₊ _)) k _).write k _ {}) _
    rw [e,fu]
    exact law_link (lows n (by omega) (by omega)) (spare₀ k) root ck hi b
  change aux (⌊((n+1:ℕ):Time)⌋₊,_) _ = Relay23.value k (aux (⌊u⌋₊,_)) (aux (⌊u⌋₊,_)) (aux (⌊u⌋₊,_))
    ((Pace23.step _ (wipeView (d.port v 0 ⌊u⌋₊ _)) k _).write k _ {}) _
  rw [e,fu]
  exact law_link (highs n (by omega) (by omega)) (spare k) root ck hi b
end effects

end
end Gacs.Paper.Uniform.Live.Desk.Wave.Line23
