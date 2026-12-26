module

public import Gacs.Paper.S20.Stopped

/-! Consumer F. Randomize of 19.7
replaces the encoded Rand location in
the installed utility record. Use the
actual occupied same-date snapshot.
Payload and other utility bits need
not be predicted by the selector. -/

@[expose] public section

namespace Gacs.Paper.Twenty

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L A : Layer} (r : Reader s L A)

structure RandSlot where
  read : r.tracks.util.Data → Bool
  put : Bool → r.tracks.util.Data → r.tracks.util.Data
  writes : ∀ b t, read (put b t) = b
  field : ∀ t v, A.L.rand (r.tracks.pack t v) = read t

variable (slot : RandSlot r) (h : History ℤ L.S)

/-- The installed utility packet at an
occupied switch gives precisely the bit
written by Randomize, even with errors
within the permitted symbol pairs. -/
theorem rand_at {x : ℤ} {a u v : Time} (d : discrete h) (safe : protectedReads r h)
    (g : guarded r h x a false) (p : paired r h x a u v)
    (live : A.L.present (decoded r h x v)) {t : r.tracks.util.Data} {j : Bool}
    (b : Nineteen.close r.tracks.util (Nineteen.block s L h x v) (slot.put j t)) :
    A.L.rand (decoded r h x v) = j := by
  have l := (first r h p).1.trans p.2.2.1.1.le
  obtain ⟨c,m,z⟩ := capture_at_switch r h d live p.2.2.1.2.1 (read_prior r h safe g l p.2.2.2)
  rw [z,raw_at r h d c,content,r.tracks.painted_rand,letter,ite_eq_left m,slot.field,(unpack_close _ b).1,slot.writes]

variable {b : Bottom} {c : ℝ} (q : Scheme b) (m : Trial b c)
    (n : ℕ) (x : ℤ) (a : Time) (sl : RandSlot (q.read n))

def draws (e : Anchor q m n x a) :=
  ∀ w ∈ crop q m n x a, ∀ u v, SelfOrg.guarded (scheme q) m (n+1) x a w u v →
    ∃ k t z, Ten.dates12 (layer (scheme q) n).L (rob (scheme q) m n).P
        (hist (scheme q) n w) x (e.when w) k t ∧
      (layer (scheme q) n).L.present (hist (scheme q) n w x t) ∧
      Nineteen.close (q.read n).tracks.util
        (Nineteen.block (atLevel b n) (layer (scheme q) n) (hist (scheme q) n w) x v)
        (sl.put (SelfOrg.bitAt (scheme q) n x w t) z)

/-- Prefix consistency of the lower
anchor and its encoded first-cell bit
give the actual stopped copy required
in E. No upper bias estimate is assumed. -/
theorem randomize (safe : ∀ w ∈ crop q m n x a,
    protectedReads (q.read n) (hist (scheme q) n w)) (e : Anchor q m n x a) (k : draws q m n x a sl e) :
    Nonempty (Randomize (scheme q) m n x a) := by
  refine ⟨⟨_,stopped q m n x a e,fits q m n x a e,?_⟩⟩
  intro w j g p u v l
  have z : w ∈ crop q m n x a := ⟨j,g,p,u,v,l⟩
  obtain ⟨i,t,d,a₀,a₁,a₂⟩ := k w z u v l
  refine ⟨_,i,t,picked q m n x a e z,⟨lower_clean q m n x a e z,a₀,a₁⟩,?_⟩
  exact rand_at (q.read n) sl _ (grid q w n) (safe w z) l.1 l.2.1 l.2.2 a₂

end
end Gacs.Paper.Twenty
