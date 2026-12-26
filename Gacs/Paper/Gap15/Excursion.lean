module

public import Gacs.Paper.Gap15.Collapse

/-! G → 15.12. Collapse a real stack of earlier visits without assuming every point between switches stayed exposed. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D}
    {x : ℤ} {c e d : Time} {p : Fields A}

/-- A switching list with no omissions contains every switch
between its first and last dates. -/
theorem Span.contains {h : History ℤ S} (w : Span h x c d)
    (v : switch h x e) (l : c ≤ e) (u : e ≤ d) :
    ∃ m ≤ w.n, w.t m = e := by
  have k : ∃ i, i ≤ w.n ∧ e ≤ w.t i := ⟨w.n,le_rfl,u.trans_eq w.last.symm⟩
  obtain ⟨g,y⟩ := Nat.find_spec k
  refine ⟨Nat.find k,g,le_antisymm ?_ y⟩
  cases z : Nat.find k with
  | zero => exact w.first.le.trans l
  | succ i =>
    have a : i < Nat.find k := by omega
    have j : w.t i < e := lt_of_not_ge fun v' =>
      Nat.find_min k a ⟨by omega,v'⟩
    exact (w.consecutive i (by omega)).2.2 _ j v

namespace Sequence
variable (z : Sequence p x c d)

/-- No earlier read of a supported parent can have used the
fast branch if that parent was observed unmarked at the return.
Every such read spends the slow timer. -/
theorem prefix_open (m : ℕ) (h : m ≤ z.n)
    (a : (z.read m).u.center.decaying = false) :
    ∀ i < m, z.idle i := by
  induction m with
  | zero => exact fun _ l => False.elim (Nat.not_lt_zero _ l)
  | succ m ih =>
    have g := (carried (z.next m h) (z.live m h)).2
    have f : ¬((z.read m).u.center.decaying = true ∨ ¬slowMark (z.read m).u (z.read m).delay) :=
      fun t => Bool.false_ne_true (a.symm.trans (g t))
    obtain ⟨i,j⟩ := not_or.mp f
    intro k v
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ v) with r|r
    · exact ih (by omega) (Bool.eq_false_iff.mpr i) k r
    · rw [r]; exact .inr ⟨not_not.mp j,a⟩

/-- Join all earlier excursions to the final interval on the
visible edge. No bound on their count or duration is assumed.
The incoming mark can be arbitrary if there is no excursion. -/
theorem join (l : c ≤ e) (u : e ≤ d) (v : switch A.h x e)
    (unmarked : c = e ∨ (p.repair (A.h x e)).decaying = false)
    (edge : ∀ t ∈ Set.Ioo e d, anyExposed (p.input (Fields.nearby (A := A) x t))) :
    ∀ i < z.n, z.idle i := by
  intro i q
  by_cases b : e ≤ z.t i
  · obtain ⟨t,r,w⟩ := z.atTimeRead i q
    left
    rw [w]
    exact edge _ ⟨b.trans_lt r.1,r.2.trans_le (z.member (i+1) q).2⟩
  obtain ⟨m,h,f⟩ := z.contains v l u
  have i₀ := (z.member i q.le).1
  have a : (p.repair (A.h x e)).decaying = false :=
    unmarked.resolve_left (fun g => b (g.ge.trans i₀))
  have y : i < m := by
    by_contra! t
    have w : ∀ j ≤ i, m ≤ j → z.t m ≤ z.t j := by
      intro j
      induction j with
      | zero => exact fun _ k => by rw [Nat.eq_zero_of_le_zero k]
      | succ j ih =>
        intro r h'
        rcases lt_or_eq_of_le h' with v'|v'
        · exact (ih (by omega) (by omega)).trans (z.consecutive j (by omega)).1.le
        · rw [v']
    exact b (f.ge.trans (w i le_rfl t))
  exact z.prefix_open m h (by rw [(z.state m).1,f,a]) i y

end Sequence

end
end Gacs.Paper.Gap15
