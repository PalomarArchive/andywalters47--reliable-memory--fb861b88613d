module

public import Gacs.Paper.S17.StripTests
public import Gacs.Paper.S17.OlderRow

/-! G → F. The actual earlier member row blocks both pending activations and unchanged residues even at an off-grid competitor. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Seventeen.Locus
variable {c : Controls r} {M : Ten.Rob L.S L.D}

/-- A different overlapping origin cannot encode this same
lower address residue, even before any legalization checks. -/
theorem different_index {i : ℕ} {g : Head s} (apart : x ≠ y)
    (touch : |y-x| < (s.next.B:ℤ)) (base : Twelve.origin (Nineteen.place s x i) g = y) :
    index g ≠ (i:ℤ) := by
  intro eq
  have k := Int.emod_add_mul_ediv g.addr.val (s.Q:ℤ)
  change g.addr.val % (s.Q:ℤ) = (i:ℤ) at eq
  rw [eq] at k
  have div : (s.next.B:ℤ) ∣ x-y := by
    refine ⟨g.addr.val/(s.Q:ℤ),?_⟩
    rw [←base,(limits s).1,Nat.cast_mul,Twelve.origin,Nineteen.place]
    linear_combination - (s.B:ℤ)*k
  have pos : 0 < |x-y| := abs_pos.mpr (sub_ne_zero.mpr apart)
  have z : (s.next.B:ℤ) ∣ |x-y| := by
    rcases le_total 0 (x-y) with a|a
    · rwa [abs_of_nonneg a]
    rw [abs_of_nonpos a]
    exact dvd_neg.mpr div
  exact (Int.le_of_dvd pos z).not_gt (by rwa [abs_sub_comm])

/-- Any other physically occupied lower site in the old
body must be precisely one of its old member sites. -/
theorem subsite (d : Regular L.L.vacancy s.B h) (row : cohort r h x v)
    (lo : x ≤ z) (hi : z < x+s.next.B) (on : L.L.present (h z v)) :
    ∃ i < s.Q, Nineteen.place s x i = z := by
  rw [(limits s).1,Nat.cast_mul] at hi
  obtain ⟨i,k,g,f⟩ := SelfOrg.locate (X:=s.Q) (limits s).2.1 lo hi
  refine ⟨i,k,?_⟩
  by_contra no
  exact f.not_ge (d.legal v _ _ (row.2 _ k).1 on (lt_of_le_of_ne g no))

/-- A cell inside the earlier body cannot be the latent
recipient of a straddling animation or belong to the new origin. -/
theorem body_blocks
    (d : Regular L.L.vacancy s.B h)
    (on : ∀ w, (c.actor w).kind ≠ .vac → L.L.present w)
    (row : cohort r h x v) (apart : x ≠ y) (touch : |y-x| < (s.next.B:ℤ))
    (lo : x ≤ z) (hi : z < x+s.next.B) :
    barrier (scene r h c M) y z v := by
  constructor
  · intro bad
    have a : (c.actor (h z v)).kind = .latent := bad
    obtain ⟨i,k,rfl⟩ := subsite d row lo hi (on _ (by rw [a]; decide))
    have b := (row.2 i k).2
    change (r.state (h _ v)).kind = .member at b
    rw [←c.observed] at b
    exact (show Kind.latent ≠ .member by decide) (a.symm.trans b)
  intro t k obs
  obtain ⟨i,g,rfl⟩ := subsite d row lo hi (on _ obs.1.1)
  apply different_index apart touch k.1
  have old := row.1.2 i g
  rw [stateRow,←c.observed] at old
  exact obs.2.symm.trans old

end
end Gacs.Paper.Frontier
