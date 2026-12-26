module

public import Gacs.Paper.S14.Recent

/-! Apply 13.1 and 14.1 to the same observation.
Depth greater than one and a clear side announcement in
(14.1) can certify a non-dying sibling at the old read,
with precise lag. A missing neighbor's stale Dying
report is not by itself evidence of support. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Rob Input)

variable {s : Level} (u : Input (Actor s)) (j : Bool)

def interior := paired (basis u) j ∧ ¬endCell j u.center.toHead
def probe := watch (interior u j) ((u.side j).depth j)

/-- An updated measured depth exceeds one exactly
when the actual read detects a sibling within this
colony. The old counter on that side can be arbitrary. -/
theorem seen_pair : 1 < (probe u j).val ↔ interior u j := by
  have k : 0 < ((u.side j).depth j).val := ((u.side j).depth j).property.1
  exact (watch_iff _ _ (by decide : 0+1 < healSpan)).trans (and_iff_left k)

/-- An updated clear report together with this
counter makes the observed sibling non-dying. -/
theorem seen_support (l : interior u j) (d : (observeDeath u).side j = false) :
    u.adjacent j ∧ siblings u.center.toCell (u.side j).toCell j ∧
      ¬endCell j u.center.toHead ∧ (u.side j).dying.self = false := by
  obtain ⟨⟨a,b⟩,c⟩ := l
  refine ⟨a,b,c,?_⟩
  have w : (u.side j).kind ≠ .vac := b.2.1.1
  simpa [observeDeath,watchDying,w] using d

/-- A measured depth: at most the count through an interior sibling. The rear may
withhold part of it under a condition which this view does not show. -/
def Lent (d : Depth) : Prop := d.val ≤ (probe u j).val

variable {u j} in
/-- A depth above the threshold was read through an interior sibling of large depth. -/
theorem Lent.high {d : Depth} {k : ℕ} (h : Lent u j d) (l : k+1 < healSpan)
    (deep : k+1 < d.val) : interior u j ∧ k < ((u.side j).depth j).val :=
  (watch_iff _ _ l).mp (deep.trans_le h)

variable {u j} in
/-- Without an interior sibling the measured depth is one. -/
theorem Lent.one {d : Depth} (h : Lent u j d) (no : ¬interior u j) : d.val = 1 := by
  have low := d.property.1
  unfold Lent probe watch at h
  rw [ite_eq_right no] at h
  simp only [count] at h
  omega

variable {u j} in
theorem Lent.seen {d : Depth} (h : Lent u j d) (l : 1 < d.val) : interior u j :=
  (h.high (by decide : 0+1 < healSpan) l).1

variable {S D : Type} (M : Rob S D) (F : S → Actor s)
    {h : History ℤ S} {y : ℤ} {t : Time}

def watches :=
  ∀ (w : Config ℤ S) x z,
    Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B w x) z →
    ∀ m, Lent (view M.L F M.B w x) m ((F z).depth m) ∧
      (F z).dying.side m = (observeDeath (view M.L F M.B w x)).side m

/-- For a donor occupied over the last upper
period, after that much uptime, the two stored tests
yield an actual backup at distance B on the same
earlier read. Its lag is bounded on both sides. -/
theorem backup (p : passed M h) (r : rightConstant h) (f : finiteSwitches h)
    (a : up M h y t) (b : observed M h y t) (q : M.P.upper ≤ t)
    (rule : watches M F)
    (l : 1 < ((F (h y t)).depth j).val) (d : (F (h y t)).dying.side j = false) :
    ∃ v, v+M.P.lower/4 ≤ t ∧ t < v+2*M.P.upper ∧
      let z := Ten.shift y j M.B
      seenLetter M.L (h z v) ∧ siblings (F (h y v)).toCell (F (h z v)).toCell j ∧
      ¬endCell j (F (h y v)).toHead ∧ (F (h z v)).dying.self = false := by
  obtain ⟨v,i,k,o⟩ := last_read p r f a b q
  obtain ⟨e,g⟩ := rule _ _ _ o j
  rw [g] at d
  obtain ⟨t',u',v',w'⟩ := seen_support _ _ (e.seen l) d
  obtain ⟨_,seen,m⟩ := location M.L F t'
  rw [m] at u' w'
  exact ⟨v,i,k,seen,u',v',w'⟩

end
end Gacs.Paper.Fourteen
