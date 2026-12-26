module

public import Chan.Run
public import Channel.Quiet

/-! **A standing row at every time, and the turn of its end cell.** The dates are the lower dwells; between two dates nothing changes. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a N n m i t w₀ : ℕ} {lo : Time} {q : Time} {b : Bool}

namespace Upstand
variable (S : Upstand j z lo a w₀ N)
include S

theorem run (h : w₀ ≤ m) (nN : n ≤ N) : Chan.Run j z (date a m) (date a n) := by
  refine ⟨fun k kQ q hq => ?_,fun q hq k k0 kQ => ?_,fun q hq k k0 kQ => ?_⟩
  · exact (S.C.tests k (by omega) (by omega) q ((date_le.mpr (Nat.zero_le m)).trans (hq.1.trans le_self_add))
      (hq.2.trans (date_le.mpr nN))).2
  · obtain ⟨i,i0,i1,_,eq⟩ := at_date hq.1 hq.2
    have c := (S.row i (by omega) (by omega)).claims k0 kQ
    unfold claim member Stage.markAt at c ⊢
    rw [show j.A.h (pt j z k) q = j.A.h (pt j z k) (date a i) from eq _]
    exact c
  · obtain ⟨i,i0,i1,_,eq⟩ := at_date hq.1 hq.2
    have c := (S.row i (by omega) (by omega) k k0 (by omega)).2.2
    have e (y : ℤ) : j.occupant y q = j.occupant y (date a i) := congrArg (fun v => (j.A.F v).toCell) (eq y)
    unfold Stage.contact at c ⊢
    rw [e,e]
    exact c

omit S in
theorem endAge_date (l : date a m ≤ q) (h : q ≤ date a n) : ∃ i, m ≤ i ∧ i ≤ n ∧ date a i ≤ q ∧
    (∀ y, j.h y q = j.h y (date a i)) ∧ Chan.endAge j z b q = rowAge j z a (endIx j.s b:ℤ) i := by
  obtain ⟨i,i0,i1,i2,eq⟩ := at_date l h
  refine ⟨i,i0,i1,i2,eq,?_⟩
  unfold Chan.endAge
  rw [eq]
  rfl

/-- **The turn of the end cell**, before a young date i. -/
theorem turn (h : w₀+2818*highN j.s ≤ m) (mi : m ≤ i) (iN : i ≤ N) (y : young j z a i) (QU : j.s.Q ≤ j.s.compute) {k : ℤ} (k0 : 0 ≤ k) (kQ : k < j.s.Q)
    (high : j.s.compute < rowAge j z a k m) :
    ∃ t, m < t ∧ t ≤ i ∧ (∀ q, m ≤ q → q < t → j.s.compute < rowAge j z a k q) ∧ rowAge j z a k t = 0 := by
  have L := S.late
  have ex : ∃ q, m ≤ q ∧ rowAge j z a k q ≤ j.s.compute := ⟨i,mi,(y.1 k k0 kQ).trans QU⟩
  have sp := Nat.find_spec ex
  have mn : ∀ q, q < Nat.find ex → ¬(m ≤ q ∧ rowAge j z a k q ≤ j.s.compute) := fun q => Nat.find_min ex
  have le : Nat.find ex ≤ i := Nat.find_min' ex ⟨mi,(y.1 k k0 kQ).trans QU⟩
  generalize Nat.find ex = t at *
  have mt : m < t := by
    rcases Nat.lt_or_ge m t with h|h
    · exact h
    obtain rfl : t = m := by omega
    omega
  have old : ∀ q, m ≤ q → q < t → j.s.compute < rowAge j z a k q := fun q x y => by
    have := mn q y
    push Not at this
    exact this x
  refine ⟨t,mt,le,old,?_⟩
  obtain ⟨t,rfl⟩ : ∃ t', t = t'+1 := ⟨t-1,by omega⟩
  have o := old t (by omega) (by omega)
  rcases S.W.age_walk (by omega) (by omega) k0 kQ ((S.row t (by omega) (by omega)).claims k0 kQ) ((S.row (t+1) (by omega) (by omega)).claims k0 kQ)
    (S.cold (by omega) (by omega) k k0 kQ) with e|e|e <;> omega

/-- **The first channel wish of the end cell b** after its turn t, and its wishes up to the date n. -/
theorem first_channel (h : w₀+2818*highN j.s ≤ m) (mt : m+4*highN j.s ≤ t) (ti : t ≤ i) (y : young j z a i)
    (old : ∀ q, m ≤ q → q < t → j.s.compute < rowAge j z a (endIx j.s b:ℤ) q) (zero : rowAge j z a (endIx j.s b:ℤ) t = 0)
    {r : ℕ} (rU : r ≤ j.s.compute) (soon : n ≤ t+r*lowN j.s) (cU : 2*j.s.Q+j.s.compute+4 < j.s.U)
    (room : i+(1550*j.s.Q+1302)*highN j.s ≤ n) (nN : n ≤ N) :
    ∃ v, date a t ≤ v ∧ v ≤ date a (i+(1550*j.s.Q+1302)*highN j.s) ∧
      (∀ q, date a m+3*j.s.high ≤ q → q < v → (Control.actor (j.cell (j.h (Nineteen.place j.s z (endIx j.s b)) q))).wish b ≠ .channel b) ∧
      (∀ q, v ≤ q → q ≤ date a n → Chan.Ready (j.cell (j.h (Nineteen.place j.s z (endIx j.s b)) q)) b) ∧
      ∀ q, v ≤ q → q ≤ date a n → ∀ d, Control.Follows (seenAt j z (endIx j.s b) q) d → d.wish b = .channel b := by
  have two := two_le j
  have H := highN_pos j
  have L := S.late
  have on : endIx j.s b < j.s.Q := (end_on j.s b).1
  have k0 : (0:ℤ) ≤ (endIx j.s b:ℤ) := by omega
  have kQ : (endIx j.s b:ℤ) < j.s.Q := by exact_mod_cast on
  have up : j.M.P.upper = j.s.high := rfl
  have e1 : (1550*j.s.Q+1302)*highN j.s = (132*0+1550*j.s.Q+1300)*highN j.s+highN j.s+highN j.s := by ring
  have gap : j.s.compute ≤ growAt j.s := by have := Ext.room S.C.fund; omega
  -- the ages after the turn
  have low : ∀ q, t ≤ q → q ≤ n → rowAge j z a (endIx j.s b:ℤ) q ≤ j.s.compute := fun q x x' => by
    have := S.slow (m := t) (n := q) (r := r) (by omega) x (by omega) k0 kQ (by omega)
    omega
  have grow : ∀ q q', t ≤ q → q ≤ q' → q' ≤ n → rowAge j z a (endIx j.s b:ℤ) q ≤ rowAge j z a (endIx j.s b:ℤ) q' := fun q q' x x' x'' =>
    S.mono (by omega) x' (by omega) k0 kQ fun i y y' => by have := low i (by omega) (by omega); omega
  -- one age after the whole row has turned
  have all : ∀ q, i ≤ q → q ≤ n → ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k q ≤ j.s.Q+r := fun q x x' k k0 kQ => by
    have := S.slow (m := i) (n := q) (r := r) (by omega) x (by omega) k0 kQ (by omega)
    have := y.1 k k0 kQ
    omega
  obtain ⟨c,ec⟩ : ∃ c, c = i+((132*0+1550*j.s.Q+1300)*highN j.s+highN j.s) := ⟨_,rfl⟩
  have Ln : Lined j z a i n := ⟨fun q x x' k k0 kQ => ⟨(S.row q (by omega) (by omega)).claims k0 kQ,S.cold (by omega) (by omega) k k0 kQ,.inr (by
      have := all q x x' k k0 kQ
      unfold rowAge at this
      omega)⟩,fun q x x' => .inr fun k k0 kQ => by have := all q x x' k k0 kQ; omega⟩
  have one := (S.W.trunc nN).row_climbs Ln (by omega) (fun b k kQ => site_trunc (S.A b k kQ) nN) (A := 0) (k := endIx j.s b) (n := c)
      (by omega) on (by omega) (by omega)
  have R := S.run (m := m) (n := n) (by omega) nN
  have dc : date a (i+(1550*j.s.Q+1302)*highN j.s) = date a c+j.M.P.upper := by
    rw [up,← high_cast,← date_add]; congr 1; omega
  have T0 : date a m+3*j.M.P.upper < date a t := by
    have : date a (m+3*highN j.s) < date a t := date_lt.mpr (by omega)
    rw [date_add] at this
    rwa [up,← high_cast,show (3:Time)*((highN j.s:ℕ):Time) = ((3*highN j.s:ℕ):Time) by push_cast; ring]
  obtain ⟨v,v1,v2,v3,v4,v5⟩ := R.first_wish (k := b) gap (T := date a t) (T₁ := date a c) T0 (date_le.mpr (by omega))
    (by rw [← dc]; exact date_le.mpr room)
    (fun q l u => by
      obtain ⟨i',x,_,x2,_,e⟩ := endAge_date (j := j) (z := z) (b := b) l (u.le.trans (date_le.mpr (show t ≤ n by omega)))
      rw [e]; exact old i' x (date_lt.mp (x2.trans_lt u)))
    (fun q l u => by
      obtain ⟨i',x,x1,_,_,e⟩ := endAge_date (j := j) (z := z) (b := b) l u
      rw [e]; exact low i' x x1)
    (fun q q' l lq u => by
      obtain ⟨i₂,x,x1,x2,_,e⟩ := endAge_date (j := j) (z := z) (b := b) l (lq.trans u)
      obtain ⟨i₃,x',x1',_,_,e'⟩ := endAge_date (j := j) (z := z) (b := b) (x2.trans lq |> fun h => h) u
      rw [e,e']; exact grow i₂ i₃ x x' x1')
    (by
      have : Chan.endAge j z b (date a c) = rowAge j z a (endIx j.s b:ℤ) c := rfl
      rw [this]; omega)
  exact ⟨v,v1,by rw [dc]; exact v2,v3,v4,v5⟩

#print axioms first_channel
end Upstand
end
end Gacs.Paper.SteadyBirth
