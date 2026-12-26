module

public import Gacs.Paper.Frontier.Snapshot
public import Gacs.Paper.Gap15.FreshRead

/-! G → F. Supply genuine decoding dates from recovered cells and separate overlapping live origins. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {c : Controls r} {M : Ten.Rob L.S L.D}
    {x y : ℤ} {a b u v t : Time}

/-- Only occupancy and local residues are needed to exclude
an overlapping decoding. No synchronization assumption. -/
def occupies (s : Level) (L : Layer) (h : History ℤ L.S)
    (f : L.S → Cell s) (x : ℤ) (t : Time) :=
  ∀ i < s.Q,
    let z := h (Nineteen.place s x i) t
    L.L.present z ∧ index (f z).toHead = (i:ℤ)

/-- A decodable member row supplies occupancy and address residues. -/
theorem occupied (e : cohort r h x t) : occupies s L h r.state x t :=
  fun i k => ⟨(e.2 i k).1,e.1.2 i k⟩

/-- The two overlapping lower footprints have to agree
on address zero, even for off-grid origins. -/
theorem separated (d : Regular L.L.vacancy s.B h)
    (f : L.S → Cell s)
    (b : occupies s L h f x t) (g : occupies s L h f y t)
    (l : x < y) : x+(s.next.B:ℤ) ≤ y := by
  by_contra! k
  rw [(limits s).1,Nat.cast_mul] at k
  obtain ⟨i,j,u,p⟩ := SelfOrg.locate (X := s.Q) (limits s).2.1 l.le k
  have q : 0 < s.Q := by have := (stages s).1; omega
  obtain ⟨ai,ei⟩ := b i j
  obtain ⟨az,ez⟩ := g 0 q
  have eq : Nineteen.place s y 0 = y := by simp [Nineteen.place]
  rw [eq] at az ez
  have u' : Nineteen.place s x i = y := by
    by_contra z
    exact p.not_ge (d.legal t _ _ ai az (lt_of_le_of_ne u z))
  rw [u'] at ei
  have zero : i = 0 := by omega
  simp [Nineteen.place,zero] at u'
  exact l.ne u'

/-- The successor guard tests the same area for three more lower dwells. -/
def TailClean (s : Level) (L : Layer) (h : History ℤ L.S) (x : ℤ) (b : Time) :=
  ∀ i, Nineteen.tested s x i → ∀ z, b < z → z ≤ b+3*s.high → h i z ∉ L.L.bad

/-- Evidence needed at an actual repair date b, possibly
between cell updates. The clean interval includes one more
upper period for the final lower switch. -/
structure Usable (r : Reader s L U) (h : History ℤ L.S)
    (c : Controls r) (M : Ten.Rob L.S L.D) (x : ℤ) (v b a : Time) : Prop where
  change : v+M.P.upper ≤ b
  limit : b ≤ a
  clear : ∀ i, Nineteen.tested s x i → ∀ z ≤ b,
    b < z+Fifteen.splitT Fifteen.paidIsland s.high+M.P.upper → h i z ∉ L.L.bad
  ahead : TailClean s L h x b
  endView : Gap15.viewed (scene r h c M) x b
  samePeriod : noCut s (stateRow r h x b)

/-- A usable §17.2 repair contributes a genuine new §19.5
candidate at a switch. No postulated candidate is an input. -/
theorem candidate_after (d : Regular L.L.vacancy s.B h)
    (w : M.B = s.B) (letter : M.L = L.L)
    (g : Fifteen.Ground (scene r h c M))
    (k : Seventeen.addressed (scene r h c M) x b)
    (q : Usable r h c M x v b a) : ∃ z, v < z ∧ z ≤ a ∧ candidate r h x z := by
  have members' := members_of_addressed w letter g k q.samePeriod
  have pos : 0 < s.Q := by have := (stages s).1; omega
  have live := k.1.1.1 0 pos
  simp only [Seventeen.row,Seventeen.baseAt,Nat.cast_zero,zero_mul,add_zero,Fifteen.atCell] at live
  obtain ⟨i,ei,lag,swi⟩ := Gap15.recent_live g q.endView live
    (le_add_self.trans q.change)
  obtain ⟨z,zt,sw,row⟩ := finalStamp d x b
  have sub : i ≤ z := by
    by_contra! r₀
    obtain ⟨_,⟨p,u,l⟩,ne⟩ := swi.resolve_left (zero_le.trans_lt r₀).ne'
    obtain ⟨j,m,e⟩ := exists_between (max_lt r₀ u)
    have pos' : Nineteen.place s x 0 = x := by simp [Nineteen.place]
    have c₀ := row 0 pos j ((le_max_left _ _).trans m.le) (e.le.trans ei)
    have c₁ := row 0 pos i r₀.le ei
    rw [pos'] at c₀ c₁
    exact ne (c₁.trans (c₀.symm.trans (l j ((le_max_right _ _).trans_lt m) e)))
  refine ⟨z,(lt_of_add_lt_add_right (q.change.trans_lt lag)).trans_le sub,zt.trans q.limit,
    sw,?_,(hold_members members' (fun j hj => row _ hj z le_rfl zt)).cohort⟩
  intro y hy p hp kl
  rcases le_or_gt p b with early|late
  · exact q.clear _ (Nineteen.direct_in_tested _ hy) p early
      (lag.trans (add_lt_add_left (sub.trans_lt kl) _))
  exact q.ahead _ (Nineteen.direct_in_tested _ hy) p late (hp.trans (add_le_add_left zt _))

end
end Gacs.Paper.Frontier
