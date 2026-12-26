module

public import Gacs.Paper.Gap15.EdgeLimit

/-! G → 15.17 → 16.1. Recover an actual last change of either of two neighboring letters. This supplies the initial backward step of the boundary. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus

open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
    {a b t u v : Time} {x y z o : ℤ} {j : Bool}

/-- The endpoint property is a test of two instantaneous letters.
It may inspect the whole physical control state of either one. -/
def localPair (A : Scene s S D) (x y : ℤ) (P : Time → Prop) :=
  ∀ u v, A.h x u = A.h x v → A.h y u = A.h y v → (P u ↔ P v)

/-- The first date of the final true run, and the physical states
on its left. Both positions may switch at that same date. -/
structure Entry (A : Scene s S D) (x y : ℤ) (P : Time → Prop) (a t b : Time) : Prop where
  after : a < b
  byTime : b ≤ t
  run : ∀ u ∈ Set.Icc b t, P u
  prior : ∃ z w, leftValue A.h x b z ∧ leftValue A.h y b w ∧
    (A.h x b ≠ z ∨ A.h y b ≠ w) ∧
    ∃ d, a ≤ d ∧ d < b ∧ ∀ u ∈ Set.Ioo d b, A.h x u = z ∧ A.h y u = w ∧ ¬P u

theorem localPair.entry {P : Time → Prop} (f : localPair A x y P)
    (g : Ground A) (atEnd : P t) (failed : ∃ u ∈ Set.Icc a t, ¬P u) :
    ∃ b, Entry A x y P a t b := by
  let B := {u | u ∈ Set.Icc a t ∧ ¬P u}
  have nz : B.Nonempty := failed
  have upper : ∀ u ∈ B, u ≤ t := fun _ z => z.1.2
  have bound : BddAbove B := ⟨t,fun u h => upper u h⟩
  let c := sSup B
  have stop : c ≤ t := csSup_le nz upper
  have start : a ≤ c := nz.choose_spec.1.1.trans (le_csSup bound nz.choose_spec)
  have fresh (u) (l : c < u) (r : u ≤ t) : P u :=
    by_contradiction fun n => l.not_ge (le_csSup bound
      (show u ∈ B from ⟨⟨start.trans l.le,r⟩,n⟩))
  have active : P c := by
    rcases stop.eq_or_lt with e|e
    · exact e.symm ▸ atEnd
    obtain ⟨i,ki,hi⟩ := g.regular.right x c
    obtain ⟨m,km,hm⟩ := g.regular.right y c
    obtain ⟨r,q,u⟩ := exists_between (lt_min e (lt_min ki km))
    obtain ⟨l,h⟩ := lt_min_iff.mp u
    obtain ⟨w,z⟩ := lt_min_iff.mp h
    exact (f r c (hi r q.le w) (hm r q.le z)).mp (fresh r q l.le)
  have strict : a < c := by
    have k : nz.choose < c := lt_of_le_of_ne (le_csSup bound nz.choose_spec)
      (fun eq => nz.choose_spec.2 (eq.symm ▸ active))
    exact nz.choose_spec.1.1.trans_lt k
  refine ⟨c,strict,stop,?_,?_⟩
  · intro u k
    exact k.1.eq_or_lt.elim (fun e => e ▸ active) (fun e => fresh u e k.2)
  obtain ⟨z,hz⟩ := prior_at A (x:=x) g.regular.right g.regular.finite (zero_le.trans_lt strict)
  obtain ⟨w,hw⟩ := prior_at A (x:=y) g.regular.right g.regular.finite (zero_le.trans_lt strict)
  obtain ⟨i,l,k⟩ := hz
  obtain ⟨m,r,h⟩ := hw
  let d := max a (max i m)
  have lt : d < c := max_lt strict (max_lt l r)
  have prior (u) (q : d < u) (v : u < c) : A.h x u = z ∧ A.h y u = w :=
    ⟨k u ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt q)) v,
      h u ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt q)) v⟩
  obtain ⟨v,mem,ok⟩ := exists_lt_of_lt_csSup nz lt
  have end' : v < c := lt_of_le_of_ne (le_csSup bound mem)
    (fun eq => mem.2 (eq.symm ▸ active))
  obtain ⟨p₁,p₂⟩ := prior v ok end'
  refine ⟨z,w,⟨i,l,k⟩,⟨m,r,h⟩,?_,d,le_max_left _ _,lt,?_⟩
  · by_contra! eq
    exact mem.2 ((f c v (eq.1.trans p₁.symm) (eq.2.trans p₂.symm)).mp active)
  intro u t'
  obtain ⟨u₁,u₂⟩ := prior u t'.1 t'.2
  exact ⟨u₁,u₂,mt (f u v (u₁.trans p₁.symm) (u₂.trans p₂.symm)).mp mem.2⟩

theorem freeLocal : localPair A x (Gap15.near A x j) (freeFace A x j) := by
  intro u v e d
  simp only [freeFace,member,atCell,e,d]

theorem CoveredStart.lastFree (e : CoveredStart A o x t j)
    (g : Ground A) (w : p.writes) (h : A.M.P.upper = s.high) :
    ∃ b, Entry A x (Gap15.near A x j) (freeFace A x j) (t-splitDuration s) t b :=
  freeLocal.entry g e.free (e.interrupted g w h)

end
end Gacs.Paper.Seventeen.Locus
