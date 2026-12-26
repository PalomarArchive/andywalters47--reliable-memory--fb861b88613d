module

public import Gacs.Paper.Gap15.Settlement

/-! G, §§15.16–17. Localize the only remaining physical event that could pay for a long opposing refill. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {n : ℕ} {b : Boundary p n}

namespace Boundary

/-- Just the discharge needed to reach beyond a prescribed
cut. It must be on the actual ancestry, not elsewhere in the
rectangle, and at a site that can see its right neighbor. -/
structure Breach (b : Boundary p n) (v : Event) (t : Time) (y x : ℤ) : Prop where
  atSite : y < v.x ∧ v.x ≤ y+armLength s
  before : v.x < x
  dates : b.time 0 ≤ v.t ∧ t ≤ b.endTime
  fit : baseAt A v = b.baseHere 0
  released : Release p v t
  right : (atCell A v).kind = .member ∧ joined A (v.x+A.M.B) v.t
  shared : loadAt p ⟨v.x+A.M.B,v.t⟩ ≤ loadAt p v

/-- Every complete arm interval between the cut and the
survivor requires a real positive-load reset. This quantifies
over checkpoints, without assuming a straight history. -/
theorem required (d : Protocol p) (h : b.Exit 0) (path : b.Moving) (w : b.Rival 0)
    (ctl : p.controls) {x y : ℤ} (l : inside (b.strip 0) x)
    (z : belonging A (b.baseHere 0) x b.endTime)
    (start : b.site 0 ≤ y) (e : y+armLength s < x) :
    ∃ v t, b.Breach v t y x := by
  obtain ⟨r,a,t₀,k,c⟩ := lineage d h path w l z
  have first := (anchor_bounds p r).1.trans (a.le.trans start)
  have last : y < anchor p ⟨x,b.endTime⟩ := by
    have f : x ≤ anchor p ⟨x,b.endTime⟩ + armLength s :=
      (anchor_bounds p ⟨x,b.endTime⟩).2
    omega
  obtain ⟨v,q,le₀,j,le₁,_,_,past,bound,t,st,_,rel⟩ :=
    older.paid d (h.test n le_rfl).width ctl c k first last
  have tm := st.trans (older_dates le₁)
  have start' := t₀.trans (older_dates le₀)
  have fit : baseAt A v = b.baseHere 0 := j.1.2.1
  have place := bound.trans_lt e
  have low : 0 < addrAt A v := by
    have p₀ := h.start.trans (start.trans_lt past).le
    have p₁ := start.trans_lt past
    have p₂ : v.x-addrAt A v*s.B = b.baseHere 0 := fit
    exact pos_of_mul_pos_left (b := (s.B:ℤ)) (by have := h.start; omega) (by positivity)
  have less : addrAt A v < addrAt A ⟨x,b.endTime⟩ := by
    have e₀ : v.x-addrAt A v*s.B = b.baseHere 0 := fit
    have e₁ : x-addrAt A ⟨x,b.endTime⟩*s.B = b.baseHere 0 := z.1
    exact (mul_lt_mul_iff_of_pos_right (show (0:ℤ) < s.B by
      exact_mod_cast (limits s).2.1)).mp (by omega)
  have a₀ := addressBefore (show x < b.site n from l.2)
    (show baseAt A ⟨x,b.endTime⟩ = baseAt A ⟨b.site n,b.endTime⟩ from z.1)
  have a₁ : addrAt A ⟨b.site n,b.endTime⟩ < s.Q := h.inner.2
  have share := rel.joinRight low (by omega)
  exact ⟨v,t,⟨past,bound⟩,place,⟨start',tm⟩,fit,rel,⟨rel.kind,share.1⟩,share.2⟩

end Boundary

end
end Gacs.Paper.Gap15
