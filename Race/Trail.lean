module

public import Race.Phases

/-! §§13.3, 21.9. Where a standing cell comes from: a line of cells down to the center, each seen a little before the
next one, and the birth of that center. And how a home which is no longer whole was first attacked. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g} {c : ℤ} {i k m : Address e.j.s} {r : Bool} {b t u w : Time}

/-- A line of cells from the center (index 0) to a cell seen at t. -/
structure Line₀ (e : Round g) (c : ℤ) (r : Bool) (n : ℕ) (w : ℕ → Time) (z : ℕ → Address e.j.s) : Prop where
  on : ∀ m ≤ n, here e c (z m) (w m)
  far : ∀ m ≤ n, dist e.j (z m) = m
  arm : ∀ m ≤ n, onArm r (z m)
  order : ∀ m < n, w m ≤ w (m+1)
  close : ∀ m < n, w (m+1) ≤ w m + slack e.j.s
  age : ∀ m < n, ageAt e c (z (m+1)) (w (m+1)) ≤ ageAt e c (z m) (w m) + 5

theorem trail (seed : Seeded) (home : housed e c) (arm : onArm r i) (cap : t ≤ e.stop) (on : here e c i t) :
    ∃ w z, Line₀ e c r (dist e.j i) w z ∧ w (dist e.j i) = t ∧ z (dist e.j i) = i := by
  suffices ∀ n, ∀ (i : Address e.j.s) (t : Time), dist e.j i = n → onArm r i → t ≤ e.stop → here e c i t →
      ∃ w z, Line₀ e c r n w z ∧ w n = t ∧ z n = i from this _ i t rfl arm cap on
  intro n
  induction n with
  | zero =>
    intro i t zero arm _ on
    exact ⟨fun _ => t,fun _ => i,⟨fun _ _ => on,fun m h => by rw [zero]; omega,fun _ _ => arm,fun m h => by omega,
      fun m h => by omega,fun m h => by omega⟩,rfl,rfl⟩
  | succ n ih =>
    intro i t far arm cap on
    obtain ⟨k,q,inw⟩ := inwardOf (i:=i) (by omega)
    obtain ⟨u,ut,late,there,old⟩ := elder seed home cap on inw
    obtain ⟨w,z,L,wn,zn⟩ := ih k u (by have := inw.2; omega) (inw.arm arm).2 (ut.trans cap) there
    let w' : ℕ → Time := fun m => if m ≤ n then w m else t
    let z' : ℕ → Address e.j.s := fun m => if m ≤ n then z m else i
    have wl {m : ℕ} (h : m ≤ n) : w' m = w m := ite_eq_left h
    have zl {m : ℕ} (h : m ≤ n) : z' m = z m := ite_eq_left h
    have wt : w' (n+1) = t := ite_eq_right (by omega)
    have zt : z' (n+1) = i := ite_eq_right (by omega)
    refine ⟨w',z',⟨fun m h => ?_,fun m h => ?_,fun m h => ?_,fun m h => ?_,fun m h => ?_,fun m h => ?_⟩,wt,zt⟩
    · rcases Nat.le_succ_iff.mp h with h|rfl
      · rw [wl h,zl h]; exact L.on m h
      · rw [wt,zt]; exact on
    · rcases Nat.le_succ_iff.mp h with h|rfl
      · rw [zl h]; exact L.far m h
      · rw [zt]; exact far
    · rcases Nat.le_succ_iff.mp h with h|rfl
      · rw [zl h]; exact L.arm m h
      · rw [zt]; exact arm
    all_goals
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h|rfl
    · rw [wl h.le,wl h]; exact L.order m h
    · rw [wl le_rfl,wt,wn]; exact ut
    · rw [wl h.le,wl h]; exact L.close m h
    · rw [wl le_rfl,wt,wn]; exact late
    · rw [wl h.le,wl h,zl h.le,zl h]; exact L.age m h
    · rw [wl le_rfl,wt,zl le_rfl,zt,wn,zn]; exact old

theorem Line₀.span {n : ℕ} {w : ℕ → Time} {z : ℕ → Address e.j.s} (L : Line₀ e c r n w z) {a d : ℕ} (ad : a ≤ d) (dn : d ≤ n) :
    w a ≤ w d ∧ w d ≤ w a + ((d-a:ℕ):Time)*slack e.j.s ∧ ageAt e c (z d) (w d) ≤ ageAt e c (z a) (w a) + 5*(d-a) := by
  induction d,ad using Nat.le_induction with
  | base => simp
  | succ d ad ih =>
    obtain ⟨x,y,o⟩ := ih (by omega)
    refine ⟨x.trans (L.order d dn),?_,?_⟩
    · refine (L.close d dn).trans ((add_le_add_left y _).trans_eq ?_)
      rw [Nat.succ_sub ad]; push_cast; ring
    · have := L.age d dn; omega

/-- A center which is seen with some age was born, and has stood since. -/
theorem bornAt (seed : Seeded) (home : housed e c) (mid : m.val = center e.j.s) (cap : w ≤ e.stop) (on : here e c m w)
    (old : 200 ≤ ageAt e c m w) (wide : w + 12288*(e.j.s.Q:Time)*e.j.s.high ≤ e.stop) :
    ∃ b : ℕ, Newborn e c m b ∧ (b:Time)+9000*e.j.s.high ≤ w ∧ ∀ t : Time, (↑(b+1):Time) ≤ t → t ≤ w → here e c m t := by
  let P (n : ℕ) := ∀ t : Time, (n:Time) ≤ t → t ≤ w → here e c m t
  have found : ∃ n, P n := by
    refine ⟨⌊w⌋₊,fun t lo hi => hereGrid on ?_⟩
    exact le_antisymm (Nat.floor_mono hi) (Nat.le_floor lo)
  have pos : Nat.find found ≠ 0 := by
    intro zero
    have all := Nat.find_spec found
    rw [zero] at all
    exact never0 (seed g e.j) (home m).inside (all 0 (by simp) zero_le)
  obtain ⟨b,eq⟩ := Nat.exists_eq_succ_of_ne_zero pos
  have all : ∀ t : Time, (↑(b+1):Time) ≤ t → t ≤ w → here e c m t := by
    have := Nat.find_spec found
    rw [eq] at this; exact this
  have bw : (b:Time) ≤ w := by
    have : Nat.find found ≤ ⌊w⌋₊ := Nat.find_min' found fun t lo hi => hereGrid on (le_antisymm (Nat.floor_mono hi) (Nat.le_floor lo))
    rw [eq] at this
    exact (Nat.cast_le.mpr ((Nat.le_succ b).trans this)).trans (Nat.floor_le zero_le)
  have gone : ¬here e c m b := by
    intro h
    refine Nat.find_min found (m:=b) (by rw [eq]; exact Nat.lt_succ_self b) fun t lo hi => ?_
    rcases lt_or_ge t (↑(b+1):Time) with early|late
    · refine hereGrid h ?_
      rw [Nat.floor_natCast]
      exact (Nat.floor_eq_iff zero_le).mpr ⟨lo,by rwa [Nat.cast_succ] at early⟩
    · exact all t late hi
  have zero : dist e.j m = 0 := by unfold dist; rw [mid]; simp
  have long : (b:Time)+9000*e.j.s.high ≤ w := by
    by_contra! short
    have := center_young seed home zero gone (N:=9000) bw (by exact_mod_cast short.le) cap on
    omega
  refine ⟨b,⟨mid,gone,fun t lo hi => all t lo (hi.trans long),long.trans cap,?_⟩,long,all⟩
  exact (add_le_add_left bw _).trans wide

/-- The first loss of a home which has room, and the attack which made it. -/
theorem firstFall (seed : Seeded) (home : housed e c) (cap : b ≤ e.stop) (no : ¬steady e c b) :
    ∃ i q, ∃ n : ℕ, (↑(n+1):Time) ≤ b ∧ StartLoss e c i q n ∧ ∃ u ≤ q, q < u+4*e.j.s.high ∧ ∃ r, Attack e c i u r := by
  unfold steady at no
  push Not at no
  obtain ⟨i,u,_,_,out⟩ := no
  obtain ⟨k,q,sk,lt,rest⟩ := out (home i)
  have some : leftBy e c k := ⟨i,k,q,sk,lt,le_rfl,rest.2⟩
  have inside : ¬trailOut e c (↑(k+1):Time) := fun ⟨l,_,_,_,no⟩ => no (home l)
  obtain ⟨z,q,m,paid,start⟩ := firstExit inside some
  have early : (↑(m+1):Time) ≤ b := (Nat.cast_le.mpr (Nat.succ_le_succ paid)).trans rest.1
  exact ⟨z,q,m,early,start,surface seed g e c q (start.before.le.trans (early.trans cap)) start.base z start.old start.exit⟩

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.trail
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.bornAt
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.firstFall
