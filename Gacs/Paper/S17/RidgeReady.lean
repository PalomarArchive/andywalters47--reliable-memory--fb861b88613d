module

public import Gacs.Paper.S17.RidgeBefore

/-! §17.2. A pre-contact age write spends a nonzero mark on the real columns. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
variable {r : Bool} {y : ℤ} {u : Time} {n : ℕ}

/-- No unmarked age write can use an observation from before the first
meeting. Its countdown would have been at most three on that observation. -/
theorem warm_open (g : PairGrid j.A.h x y a b)
    (pos : near j.A x r = y) (left : MemberRun j.A x a b) (right : MemberRun j.A y a b)
    (frame : ∀ n ≤ g.n, Matched (j.markAt x (g.date n)).toCell (j.markAt y (g.date n)).toCell r)
    (start : OpeningClock j x r a b) (prior : j.outstanding x r a b) :
    Seam.warms (fun i => j.markAt x (g.date i)) (fun i => j.markAt y (g.date i)) r g.n := by
  intro k kn change i ik ki held gap cold
  have active := still_open g pos left right frame start (ik.trans kn.le) gap
  have paid := active.resolve_left (fun h => h cold)
  have ne : j.A.h x (g.date (k+1)) ≠ j.A.h x (g.date k) := by
    intro eq
    apply change
    dsimp only [markAt]
    rw [eq]
  obtain ⟨v,e,eq⟩ := PairGrid.active (A:=j.A) g left kn ne
  have at₀ := g.point kn.le
  have at₁ := g.point (i:=k+1) kn
  have time : g.date (k+1) ∈ Set.Ioc a b :=
    ⟨at₀.1.trans_lt (g.strict _ _ (Nat.lt_succ_self _) kn),at₁.2.1⟩
  have m : member j.A x v := by
    unfold member
    rw [eq]
    exact left.live _ ⟨at₀.1,at₀.2.1⟩
  have ch : (j.markAt x (g.date (k+1))).age ≠ (j.markAt x v).age := by
    unfold markAt
    rw [eq]
    exact change
  have hue : (j.markAt x a).color = (j.markAt y a).color := by
    have h := (frame 0 (Nat.zero_le _)).fit
    rw [g.first] at h
    exact h
  obtain ⟨test,heard,earlier⟩ := j.actual_read pos left right prior time e ch
  have tone : (j.markAt x v).color = (j.markAt y v).color := by
    have one : (j.markAt x v).color = (j.markAt x a).color := by
      have h := j.run_tone left (t := g.date k) ⟨at₀.1,at₀.2.1⟩
      unfold markAt at h ⊢
      rw [eq]
      exact h
    have two : (j.markAt y v).color = (j.markAt y a).color := by
      rw [←earlier]
      exact j.run_tone right ⟨le_max_left _ _,max_le left.first (e.before.le.trans time.2)⟩
    exact one.trans (hue.trans two.symm)
  have act := j.clock_at (r:=r) e m (left.live _ ⟨at₁.1,at₁.2.1⟩)
    (by rwa [pos]) test (by rw [pos];exact tone) ch
  have free : (j.markAt x (g.date k)).frozen.val = 0 := by
    dsimp only at held
    rw [held k ik le_rfl]
    exact cold
  have due : (j.countAt x (g.date k)).val = 1 := by
    unfold countAt
    rw [←eq]
    apply Seam.paid act
    unfold markAt
    rw [eq]
    exact free
  exact (not_le.mpr paid) (Seam.short (X:=fun i => j.markAt x (g.date i))
    (C:=fun i => j.countAt x (g.date i)) (fun _ b => j.counter_back g left b) kn.le due free ik ki)

end Stage

end
end Gacs.Paper.Frontier
