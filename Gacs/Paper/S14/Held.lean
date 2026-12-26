module

public import Gacs.Paper.S14.Inward

/-! Constancy of the central Dominant field once
the center is no longer choosing. Use the same
actual pre-switch state even if the write itself
falls just after the lower endpoint of the interval. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {a : Reading s S D}
    (k : Computing a) {u t : Time} {i : ℤ}

include k

/-- A settled center bit survives even an
in-flight computation. The condition excluding fresh
coin reads begins one upper dwell before the date
at which the bit is to be retained. -/
theorem held_coin {d : Time} (e : a.start ≤ d)
    (noCoin : ∀ v ∈ Set.Icc d a.stop, ¬takeCoin (output a (center s) v))
    (l : d+a.M.P.upper ≤ u) (b : u ≤ t) (f : t ≤ a.stop) :
    (output a (center s) t).dominant = (output a (center s) u).dominant := by
  let p := site a (center s)
  let bad (y : Time) :=
    u < y ∧ y ≤ t ∧ switch a.h p y ∧
    (output a (center s) y).dominant ≠ (output a (center s) u).dominant
  have c : center s ∈ block a := k.cover
  have w : a.start ≤ u := e.trans (le_self_add.trans l)
  by_contra q
  have fail : (Set.ofPred bad).Nonempty := by
    obtain ⟨v,vt,s',eq,last'⟩ := latest k.right k.finiteChanges p t
    by_cases pu : u < v
    · refine ⟨v,pu,vt,s',?_⟩
      simpa only [output,show a.h (site a (center s)) t = a.h _ v from eq] using q
    obtain ⟨y,a',b',m⟩ := change_between k.right b
      (show a.h p t ≠ a.h p u from fun z => q (congrArg (fun y => (a.F y).dominant) z))
    exact False.elim (pu (a'.trans_le (last' y b' m)))
  have h : (Set.ofPred bad).Finite :=
    (k.finiteChanges p t).subset fun _ z => ⟨z.2.1,z.2.2.1⟩
  have hn : h.toFinset.Nonempty := ⟨fail.choose,h.mem_toFinset.mpr fail.choose_spec⟩
  let y := h.toFinset.min' hn
  have z : bad y := h.mem_toFinset.mp (Finset.min'_mem _ _)
  have g : ∀ v, bad v → y ≤ v :=
    fun v m => Finset.min'_le _ _ (h.mem_toFinset.mpr m)
  obtain ⟨uy,yt,sw,ne⟩ := z
  obtain ⟨v,sv,n,_⟩ := prior k.finiteChanges (zero_le.trans_lt uy) sw
  have eq : (output a (center s) v).dominant = (output a (center s) u).dominant ∧
      a.M.L.present (a.h p v) := by
    by_cases r : u < v
    · have ed : v ≤ t := n.1.le.trans yt
      exact ⟨by_contradiction (fun m => n.1.not_ge (g v ⟨r,ed,sv,m⟩)),
        (k.visible _ c _ ⟨w.trans r.le,ed.trans f⟩).1⟩
    · have same := throughout k.right n (le_of_not_gt r) uy
      exact ⟨congrArg (fun z => (a.F z).dominant) same.symm,
        same ▸ (k.visible _ c _ ⟨w,b.trans f⟩).1⟩
  obtain ⟨v',_,cut,lag,same,pr⟩ :=
    observation k.test k.right k.finiteChanges sv n eq.2
      (k.sound _ c _ ⟨w.trans uy.le,yt.trans f⟩)
  have dt := (lt_of_add_lt_add_right (l.trans_lt (uy.trans lag))).le
  have ve : v' ∈ era a := ⟨e.trans dt,le_self_add.trans (cut.trans (yt.trans f))⟩
  have final := (k.writes _ c _ ve _ pr).2.2
  have old : (germView a (center s) v').center = output a (center s) v' := rfl
  have ca := k.address _ c _ ve
  rw [passDominant,old,ite_eq_right (noCoin v' ⟨dt,ve.2⟩),
    ite_eq_left (Or.inr ca)] at final
  exact ne (final.trans ((congrArg (fun y => (a.F y).dominant) same).trans eq.1))

end
end Gacs.Paper.Fourteen
