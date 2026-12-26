module

public import Gacs.Paper.S17.MemberLine

/-! G → 16.1 step 3. A supported member at a nearby address either reaches the disputed pitch or exposes a physical edge before it. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

variable {j : Bool}

/-- A true sibling link advances the row by a pitch. The
address and the physical origin belong to the same period. -/
theorem RunTo.step (r : RunTo A o x y t j (i+1))
    (w : A.M.B = s.B)
    (leg : Twelve.legal (atCell A ⟨Gap15.near A x j,t⟩).toHead)
    (kin : siblings (atCell A ⟨x,t⟩) (atCell A ⟨Gap15.near A x j,t⟩) j) :
    RunTo A o (Gap15.near A x j) y t j i := by
  have m := (inward (c := atCell A ⟨x,t⟩) r.inner r.inside).1
  obtain ⟨mem,addr,age⟩ := next_member r.member.2 r.cut m leg kin
  have eq : Gap15.near A x j = neighborSite s x j := by rw [site_eq]; unfold Gap15.near; rw [w]
  refine ⟨⟨?_,mem⟩,?_,?_,?_,age⟩
  · have f := (adjacent_origin x j _ _).mpr addr
    unfold consistent at f
    rw [←eq] at f
    exact f.symm.trans r.member.1
  · unfold addrAt
    rw [addr]
    exact m
  · rw [r.reaches,eq,Nat.cast_succ]
    unfold neighborSite
    ring
  unfold addrAt
  rw [addr,add_assoc,←one_add_mul]
  have k := r.inside
  rw [Nat.cast_succ,add_comm (i:ℤ)] at k
  exact k

/-- Actual lateral links between the ancestor and the edge.
The final index n counts pitches remaining to the disputed site.
Every consumed bond uses the actual age and address tests. -/
inductive Bond (A : Scene s S D) (o y z : ℤ) (t : Time) (j : Bool) (n : ℕ) :
    ℤ → ℕ → Prop
  | last : Bond A o y z t j n z n
  | move {x : ℤ} {i : ℕ} (row : RunTo A o x y t j (i+1))
      (kin : siblings (atCell A ⟨x,t⟩) (atCell A ⟨Gap15.near A x j,t⟩) j)
      (rest : Bond A o y z t j n (Gap15.near A x j) i) :
      Bond A o y z t j n x (i+1)

/-- The row search inspects only sites between the starting
address and the disputed pitch. Retain the direction on failure. -/
theorem RunTo.find (r : RunTo A o x y t j i) (w : A.M.B = s.B)
    (old : 2*A.M.P.upper ≤ t)
    (budget : away (atCell A ⟨x,t⟩) (m+i))
    (leg : ∀ z, |z-y| ≤ (i:ℤ)*s.B → (atCell A ⟨z,t⟩).kind.live →
      Twelve.legal (atCell A ⟨z,t⟩).toHead)
    (dry : ∀ z, |z-y| ≤ (i:ℤ)*s.B →
      clearArea A (z-collar s) (z+collar s) t (t+splitDuration s)) :
    belonging A o y t ∨ ∃ z, |z-y| ≤ (i:ℤ)*s.B ∧ WeakStart A o z t j ∧
      away (atCell A ⟨z,t⟩) m ∧ ∃ n ≤ i, 0 < n ∧ RunTo A o z y t j n ∧
        Bond A o y z t j n x i := by
  induction i generalizing x with
  | zero =>
    have eq : y = x := by simpa using r.reaches
    exact Or.inl (eq.symm ▸ r.member)
  | succ i ih =>
    have k := r.distance.le
    have inner := inward (c := atCell A ⟨x,t⟩) r.inner r.inside
    by_cases e : Gap15.joined A (faceSite A x j) t
    · have kt := joined_iff.mp e
      have dxy : |Gap15.near A x j-y| = (i:ℤ)*s.B := by
        have d : Gap15.near A x j-y = -((i:ℤ)*sign j*s.B) := by
          unfold Gap15.near
          rw [r.reaches,Nat.cast_succ,w,←site_eq]
          unfold neighborSite
          ring
        rw [d]
        cases j <;> simp [sign]
      have bound : (i:ℤ)*s.B ≤ ((i+1:ℕ):ℤ)*s.B := by gcongr; omega
      have h := r.step w (leg _ (dxy.le.trans bound) kt.2.1) kt
      have phase := (next_member (i:=m+i) r.member.2 budget inner.1
        (leg _ (dxy.le.trans bound) kt.2.1) kt).2.2
      exact (ih h phase (fun z l => leg z (l.trans bound))
        (fun z l => dry z (l.trans bound))).imp_right fun ⟨z,l,v,c,n,p,g,k,bond⟩ =>
          ⟨z,l.trans bound,v,c,n,p.trans (Nat.le_succ _),g,k,.move r kt bond⟩
    have base : o ≤ x := by
      rw [←r.member.1]
      exact sub_le_self _ (mul_nonneg r.inner.1 (by simp))
    exact Or.inr ⟨x,k,⟨r.member,r.inner,base,inner.2,e,old,dry _ k⟩,
      by unfold away at budget ⊢; omega,i+1,le_rfl,Nat.succ_pos _,r,.last⟩

end
end Gacs.Paper.Seventeen.Locus
