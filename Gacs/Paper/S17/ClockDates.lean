module

public import Gacs.Paper.S17.ClockLog

/-! 17.2 → edgeLog. Merge just the two columns' actual switch dates. This records simultaneous events on one row without a global time mesh. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {S : Type} {h : History ℤ S} {x y : ℤ} {a b t u v : Time}
    {i j k : ℕ}

/-- The endpoints and every update of either observed site. -/
def eventAt (h : History ℤ S) (x y : ℤ) (a b u : Time) :=
  a ≤ u ∧ u ≤ b ∧ (u = a ∨ u = b ∨ switch h x u ∨ switch h y u)

/-- A common enumeration exists even if one of the columns
is held at both endpoints. Values after the stop are immaterial. -/
structure PairGrid (h : History ℤ S) (x y : ℤ) (a b : Time) where
  n : ℕ
  date : ℕ → Time
  increasing : Monotone date
  strict : ∀ i j, i < j → j ≤ n → date i < date j
  exactDates : ∀ u, eventAt h x y a b u ↔ ∃ i ≤ n, date i = u
  first : date 0 = a
  last : date n = b

namespace PairGrid

/-- Finite physical variability, including the case of equal
start and stop dates, yields the required ordered observations. -/
theorem build (f : finiteSwitches h) (x y : ℤ) (l : a ≤ b) :
    Nonempty (PairGrid h x y a b) := by
  let R : Finset Time :=
    insert a (insert b (((f x b).toFinset ∪ (f y b).toFinset).filter (fun u => a ≤ u)))
  have mem (u) : u ∈ R ↔ eventAt h x y a b u := by
    simp only [R,Finset.mem_insert,Finset.mem_filter,Finset.mem_union,Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq,eventAt]
    constructor
    · rintro (rfl|rfl|⟨s,z⟩)
      · exact ⟨le_rfl,l,.inl rfl⟩
      · exact ⟨l,le_rfl,.inr (.inl rfl)⟩
      rcases s with ⟨m,v⟩|⟨m,v⟩
      · exact ⟨z,m,.inr (.inr (.inl v))⟩
      exact ⟨z,m,.inr (.inr (.inr v))⟩
    rintro ⟨p,q,m|m|m|m⟩
    · exact .inl m
    · exact .inr (.inl m)
    · exact .inr (.inr ⟨.inl ⟨q,m⟩,p⟩)
    exact .inr (.inr ⟨.inr ⟨q,m⟩,p⟩)
  have min₀ := (mem a).mpr ⟨le_rfl,l,.inl rfl⟩
  have max₀ := (mem b).mpr ⟨l,le_rfl,.inr (.inl rfl)⟩
  have size := Finset.card_pos.mpr (show R.Nonempty from ⟨a,min₀⟩)
  let n := R.card-1
  let g := R.orderEmbOfFin (show R.card = n+1 by omega)
  let idx : ℕ → Fin (n+1) := fun i => ⟨min i n,by omega⟩
  let d := fun i => g (idx i)
  have le : Monotone d :=
    fun _ _ h => g.monotone (show min _ n ≤ min _ n from min_le_min_right n h)
  have exact₀ (u) : eventAt h x y a b u ↔ ∃ i ≤ n, d i = u := by
    rw [←mem,←Finset.mem_coe,←Finset.range_orderEmbOfFin R (show R.card = n+1 by omega)]
    constructor
    · rintro ⟨i,rfl⟩
      refine ⟨i.val,by omega,?_⟩
      have z : idx i.val = i := Fin.ext (min_eq_left (by omega))
      rw [show d i.val = g (idx i.val) by rfl,z]
    rintro ⟨i,_,rfl⟩
    exact ⟨idx i,rfl⟩
  refine ⟨n,d,le,?_,exact₀,?_,?_⟩
  · intro i j h m
    exact g.strictMono (show min i n < min j n by omega)
  · obtain ⟨i,_,e⟩ := (exact₀ a).mp ((mem a).mp min₀)
    exact (le (Nat.zero_le i)).trans_eq e |>.antisymm
      ((exact₀ _).mpr ⟨0,Nat.zero_le _,rfl⟩).1
  obtain ⟨i,m,e⟩ := (exact₀ b).mp ((mem b).mp max₀)
  exact le_antisymm ((exact₀ _).mpr ⟨_,le_rfl,rfl⟩).2.1 (e.ge.trans (le m))

variable (p : PairGrid h x y a b)

/-- Exchanging the observed columns does not change the dates. -/
def swap : PairGrid h y x a b where
  n := p.n
  date := p.date
  increasing := p.increasing
  strict := p.strict
  exactDates u := by simpa only [eventAt,show (switch h x u ∨ switch h y u) ↔ (switch h y u ∨ switch h x u) from or_comm] using p.exactDates u
  first := p.first
  last := p.last

/-- Every recorded date lies in the physical observation interval. -/
theorem point (l : i ≤ p.n) : eventAt h x y a b (p.date i) :=
  (p.exactDates _).mpr ⟨i,l,rfl⟩

/-- Find the last recorded observation at or before a physical
read in the interval preceding the next update. -/
theorem floor (l : a ≤ u) (r : u < p.date (k+1)) :
    ∃ j ≤ k, p.date j ≤ u ∧ u < p.date (j+1) := by
  have y : ∃ m, u < p.date m := ⟨k+1,r⟩
  let m := Nat.find y
  have h : u < p.date m := Nat.find_spec y
  have n : m ≤ k+1 := Nat.find_min' y r
  have j : m ≠ 0 := fun w => by rw [w,p.first] at h; exact h.not_ge l
  refine ⟨m-1,by omega,?_,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)]⟩
  exact le_of_not_gt (Nat.find_min y (by show m-1 < m; omega))

/-- A real observation and its recorded row have the very same
letter. Any intervening change would have been included. -/
theorem seen (regular : rightConstant h) (finite : finiteSwitches h)
    (k : i < p.n) (l : p.date i ≤ u) (r : u < p.date (i+1)) :
    h x u = h x (p.date i) := by
  by_contra ne
  obtain ⟨d,e,v,c,_,_⟩ := firstExit (x:=x) (P:=fun z => z = h x (p.date i))
    regular finite l rfl ne
  have low := (p.point k.le).1.trans e.le
  have high := (v.trans r.le).trans (p.point k).2.1
  obtain ⟨j,_,eq⟩ := (p.exactDates d).mp ⟨low,high,.inr (.inr (.inl c))⟩
  by_cases pos : j ≤ i
  · exact e.not_ge (eq.ge.trans (p.increasing pos))
  exact r.not_ge ((p.increasing (show i+1 ≤ j by omega)).trans (eq.le.trans v))

end PairGrid

end
end Gacs.Paper.Seventeen
