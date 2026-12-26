module

public import Race.Late

/-! §10. The calls of one cell, at whole dates. Between two of its calls a cell keeps its record. A call reads the row at a
date after the previous call and less than one upper period ago. -/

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

section
variable {p : Design} {δ : ℝ} {j : Stage p δ} {x y : ℤ} {m n w : ℕ}

/-- The upper period as a number. -/
abbrev hi (j : Stage p δ) : ℕ := upper p.plan.R j.n
theorem hi_eq : j.s.high = ((hi j:ℕ):Time) := rfl

/-- 2 upper periods are at most 3 lower ones. In a formula with whole numbers: k lower periods in n give 2k upper periods in 3n. -/
theorem calls_le {k n : ℕ} (h : (k:Time)*j.s.low ≤ (n:Time)) : 2*(k*hi j) ≤ 3*n := by
  have a := (limits j.s).2.2.2.2
  rw [hi_eq] at a
  have : ((2*(k*hi j):ℕ):Time) ≤ ((3*n:ℕ):Time) := by
    push_cast
    calc (2:Time)*(k*hi j) = k*(2*hi j) := by ring
      _ ≤ k*(3*j.s.low) := mul_le_mul_of_nonneg_left a zero_le
      _ = 3*(k*j.s.low) := by ring
      _ ≤ 3*n := mul_le_mul_of_nonneg_left h zero_le
  exact_mod_cast this

theorem hi_pos : 0 < hi j := by
  have a : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  rw [hi_eq] at a
  exact_mod_cast a

theorem sight_floor (q : Time) : sight j y q = sight j y (⌊q⌋₊:ℕ) := by
  have : atTime j.h q = atTime j.h (⌊q⌋₊:ℕ) := funext fun z => Nineteen.grid p.qread j.w j.n z q
  exact congrArg (fun w => j.take (Fourteen.ports j.M.L (Ten.neighborhood j.M.L j.M.B w y))) this

/-- The call which writes the record of the date n+1. -/
theorem call (loc : LocalInput j.trial p.orbit j.n x j.w) (safe : inner p.plan j.n x y)
    (cap : ((n+1:ℕ):Time) ≤ byFinish p.plan j.n) (on : (j.data y n).kind ≠ .vac)
    (diff : j.h y (↑(n+1:ℕ)) ≠ j.h y n) :
    ∃ m ≤ n, n+1 ≤ m+hi j ∧ (∀ w : ℕ, m ≤ w → w ≤ n → j.h y w = j.h y n) ∧
      Follows (sight j y m) (j.data y (↑(n+1:ℕ))) := by
  obtain ⟨q,lt,near',calm,back,step⟩ := beforeSwitch' loc safe (cap.trans le_self_add) (switchAt (j:=j) diff) ((p.present _ _).mpr on)
  have fl : (⌊q⌋₊:Time) ≤ q := Nat.floor_le zero_le
  have m_le : ⌊q⌋₊ ≤ n := Nat.le_of_lt_succ ((Nat.floor_lt zero_le).mpr lt)
  refine ⟨⌊q⌋₊,m_le,?_,?_,?_⟩
  · rw [hi_eq] at near'
    have : q < (⌊q⌋₊:Time)+1 := Nat.lt_floor_add_one q
    have : ((n+1:ℕ):Time) < ((⌊q⌋₊+1+hi j:ℕ):Time) := by
      push_cast
      push_cast at near'
      exact near'.trans (add_lt_add_left this _)
    have := Nat.cast_lt.mp this
    omega
  · intro w mw wn
    rcases mw.eq_or_lt with rfl|more
    · rw [←back]; exact (Nineteen.grid p.qread j.w j.n y q).symm
    exact calm w ((Nat.floor_lt zero_le).mp more).le (Nat.cast_le.mpr wn)
  · rw [←sight_floor]; exact step

/-- Two calls of a cell which stands between them are at least a lower period apart. -/
theorem dwell (loc : LocalInput j.trial p.orbit j.n x j.w) (safe : inner p.plan j.n x y)
    (cap : ((n+1:ℕ):Time) ≤ byFinish p.plan j.n) (mn : m < n)
    (on : (j.data y (↑(m+1:ℕ))).kind ≠ .vac)
    (old : j.h y (↑(m+1:ℕ)) ≠ j.h y m) (diff : j.h y (↑(n+1:ℕ)) ≠ j.h y n) :
    (m:Time) + j.s.low ≤ n := by
  obtain ⟨v,mv,first⟩ : ∃ v, m+1 ≤ v ∧ v ≤ n ∧ j.h y (↑(v+1:ℕ)) ≠ j.h y v ∧ ∀ w, m+1 ≤ w → w < v → j.h y (↑(w+1:ℕ)) = j.h y w := by
    have ex : ∃ v, m+1 ≤ v ∧ j.h y (↑(v+1:ℕ)) ≠ j.h y v := ⟨n,mn,diff⟩
    refine ⟨Nat.find ex,(Nat.find_spec ex).1,Nat.find_min' ex ⟨mn,diff⟩,(Nat.find_spec ex).2,fun w a b => ?_⟩
    by_contra h
    exact Nat.find_min ex b ⟨a,h⟩
  obtain ⟨vn,dv,calm⟩ := first
  have next : Seven.nextSwitch j.h y (↑(m+1:ℕ)) (↑(v+1:ℕ)) := by
    refine ⟨Nat.cast_lt.mpr (by omega),switchAt (j:=j) dv,?_⟩
    intro t low sw
    obtain ⟨k,rfl⟩ := switches_integer (Nineteen.grid p.qread j.w j.n) sw
    by_contra! small
    have k1 := Nat.cast_lt.mp low
    have k2 := Nat.cast_lt.mp small
    obtain ⟨l,rfl⟩ : ∃ l, k = l+1 := ⟨k-1,by omega⟩
    rcases sw with z|⟨s,⟨a,ab,near'⟩,ne⟩
    · exact absurd z (by positivity)
    apply ne
    have big : ∃ b : Time, a < b ∧ (l:Time) ≤ b ∧ b < (↑(l+1:ℕ):Time) := by
      obtain ⟨b,h1,h2⟩ := exists_between (max_lt ab (by push_cast; exact lt_add_one _ : (l:Time) < (↑(l+1:ℕ):Time)))
      exact ⟨b,(le_max_left _ _).trans_lt h1,(le_max_right _ _).trans h1.le,h2⟩
    obtain ⟨b,ab',lb,bl⟩ := big
    have s1 := near' b ab' bl
    have fb : ⌊b⌋₊ = l := (Nat.floor_eq_iff zero_le).mpr ⟨lb,by push_cast at bl; exact bl⟩
    have s2 : j.h y b = j.h y (⌊b⌋₊:ℕ) := Nineteen.grid p.qread j.w j.n y b
    rw [fb] at s2
    exact (calm l (by omega) (by omega)).trans (s2.symm.trans s1)
  have := Fourteen.lower j.ok.2 (switchAt (j:=j) old) next ((p.present _ _).mpr on)
    (own_guard _ (dayGuard loc safe ((Nat.cast_le.mpr (by omega : v+1 ≤ n+1)).trans (cap.trans le_self_add))))
  have : (m:Time)+1+j.s.low ≤ (v:Time)+1 := by push_cast at this; exact this
  have : (m:Time)+j.s.low ≤ v := by
    rw [add_right_comm] at this
    exact le_of_add_le_add_right this
  exact this.trans (Nat.cast_le.mpr vn)

/-- A cell which stands acts in each upper period. -/
theorem busy (loc : LocalInput j.trial p.orbit j.n x j.w) (safe : inner p.plan j.n x y)
    (cap : ((n+hi j:ℕ):Time) ≤ byFinish p.plan j.n) (on : ∀ w, n ≤ w → w ≤ n+hi j → (j.data y w).kind ≠ .vac) :
    ∃ m, n ≤ m ∧ m < n+hi j ∧ j.h y (↑(m+1:ℕ)) ≠ j.h y m := by
  by_contra! calm
  have same : ∀ w, n ≤ w → w ≤ n+hi j → j.h y w = j.h y n := by
    intro w a
    induction w,a using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ w a ih => exact fun b => (calm w a (by omega)).trans (ih (by omega))
  have upNow : Fourteen.up j.M j.h y (↑(n+hi j:ℕ)) := by
    intro t before paid
    have lo' : (n:Time) ≤ t := by
      have : ((n+hi j:ℕ):Time) ≤ t+j.M.P.upper := paid
      rw [Nat.cast_add] at this
      exact le_of_add_le_add_right this
    have eq : j.h y t = j.h y (⌊t⌋₊:ℕ) := Nineteen.grid p.qread j.w j.n y t
    change j.M.L.present (j.h y t)
    rw [eq]
    exact (p.present _ _).mpr (on _ (Nat.le_floor lo') (Nat.floor_le_of_le before))
  have valid : Fourteen.observed j.M j.h y (↑(n+hi j:ℕ)) :=
    fun _ before _ => dayGuard loc safe (before.trans (cap.trans le_self_add))
  obtain ⟨w,h,hi',s⟩ := Fourteen.last_switch j.ok.2 upNow valid (by rw [Nat.cast_add]; exact le_add_self)
  obtain ⟨k,rfl⟩ := switches_integer (Nineteen.grid p.qread j.w j.n) s
  have k1 : k ≤ n+hi j := Nat.cast_le.mp h
  have k2 : n < k := by
    have : ((n+hi j:ℕ):Time) < ((k+hi j:ℕ):Time) := by rw [Nat.cast_add k]; exact hi'
    have := Nat.cast_lt.mp this
    omega
  obtain ⟨l,rfl⟩ : ∃ l, k = l+1 := ⟨k-1,by omega⟩
  rcases s with z|⟨s,⟨a,ab,near'⟩,ne⟩
  · exact absurd z (by positivity)
  apply ne
  obtain ⟨b,h1,h2⟩ := exists_between (max_lt ab (by push_cast; exact lt_add_one _ : (l:Time) < (↑(l+1:ℕ):Time)))
  have s1 := near' b ((le_max_left _ _).trans_lt h1) h2
  have fb : ⌊b⌋₊ = l := (Nat.floor_eq_iff zero_le).mpr ⟨(le_max_right _ _).trans h1.le,by push_cast at h2; exact h2⟩
  have s2 : j.h y b = j.h y (⌊b⌋₊:ℕ) := Nineteen.grid p.qread j.w j.n y b
  rw [fb] at s2
  exact (calm l (by omega) (by omega)).trans (s2.symm.trans s1)
#print axioms busy
#print axioms dwell
#print axioms call

end
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
