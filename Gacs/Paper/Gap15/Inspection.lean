module

public import Gacs.Paper.Gap15.QuietStock
public import Gacs.Paper.S17.RimClock

/-! G → F. A common undamaged interval for two stamps and a narrow path from each stamp to that interval. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {i k : ℕ}

variable {o : ℤ} {dir : Bool} {c : Time}

/-- Before c the four-percent band can be inspected directly.
From c to the stamp, only one of the two disjoint collars is needed. -/
structure InspectionBand (r : Reader s L U) (h : History ℤ L.S)
    (o : ℤ) (i : ℕ) (dir : Bool) (a c b : Time) : Prop where
  ready : 2*s.high ≤ a
  room : a+100000000000*s.high ≤ c
  first : c ≤ b
  span : b ≤ a+reachSpan s
  addr : i < s.Q
  row : cohort r h o b
  edge : Outer s o (Nineteen.place s o i) dir
  pre : ∀ z, 25*|z-Nineteen.place s o i| ≤ (s.next.B:ℤ) → Quiet s L h z a c
  path : ∃ n ≤ 6, ∀ k ≤ 120,
    Quiet s L h ((Locus.ray s (Nineteen.place s o i) dir).place (32*n+k)) a b

theorem ray_distance (s : Level) (y : ℤ) (dir : Bool) (k : ℕ) :
    |(Locus.ray s y dir).place k-y| = (k:ℤ)*s.B := by
  cases dir <;> simp [Locus.ray,sign]

theorem InspectionBand.inner (m : InspectionBand r h o i dir a c b)
    (n : ℕ) (small : n ≤ 6) (k : ℕ) (within : k ≤ 120) :
    Quiet s L h ((Locus.ray s (Nineteen.place s o i) dir).place (32*n+k)) a c := by
  apply m.pre
  apply inspect (n:=32*n+k) (by have := reach_modulus s;omega)
  exact (ray_distance _ _ _ _).le

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)

/-- The full row gives the raw address at every verified
offset, by the legal placement of its most recent live update. -/
theorem quiet_stamp (f : Gap15.funded j.s) (row : cohort j.r j.h o b)
    (sect : sector j.s o x dir) (q : Quiet j.s j.L j.h x a b)
    (ready : 2*j.s.high ≤ a) (date : a ≤ b) :
    Gap15.belonging j.A o x b := by
  obtain ⟨g,rfl,⟨lo,hi⟩,_⟩ := sect
  have place : o+g*j.s.B = Nineteen.place j.s o g.toNat := by
    unfold Nineteen.place;rw [Int.toNat_of_nonneg lo]
  rw [place] at q ⊢
  have k : g.toNat < j.s.Q := by omega
  let z := Nineteen.place j.s o g.toNat
  have m : (atCell j.A ⟨z,b⟩).kind = .member := (row.2 _ k).2
  have live : (atCell j.A ⟨z,b⟩).kind.live := by rw [m]; trivial
  have early : j.A.M.P.upper ≤ b := by
    rw [two_mul] at ready
    exact le_self_add.trans (ready.trans date)
  obtain ⟨_,_,_,act⟩ :=
    Gap15.recent_input j.ground (j.quiet_see q ready date le_rfl) live early
  have legal := (j.protocol f).table.place _ _ act live
  have inner := (Twelve.placed z _ legal).1 m
  have res : index (atCell j.A ⟨z,b⟩).toHead = (g.toNat:ℤ) := row.1.2 _ k
  refine ⟨inner.symm.trans ?_,m⟩
  change z-index (atCell j.A ⟨z,b⟩).toHead*j.s.B = o
  rw [res]
  unfold z Nineteen.place
  ring

end Stage

end
end Gacs.Paper.Frontier
