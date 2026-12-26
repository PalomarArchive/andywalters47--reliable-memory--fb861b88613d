module

public import Gacs.Paper.Gap15.OuterBand
public import Gacs.Paper.Gap15.JointSlice

/-! G → F. Put the disputed pitches and their inward observation collars strictly inside the two outward sectors. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {i k : ℕ}

/-- On either side every inward offset up to 512, including
all the off-island collars, is in the same outward sector. -/
def Outer (s : Level) (o y : ℤ) (r : Bool) :=
  ∀ m ≤ 512, sector s o ((Locus.ray s y r).place m) r

theorem Outer.start {o : ℤ} {d : Bool} (h : Outer s o y d) : sector s o y d := by
  simpa [Locus.ray] using h 0 (Nat.zero_le _)

/-- When the second body is farther right, any two overlapping
lower pitches lie well outside the central Heal allowance. -/
theorem inward_side (l : x < y) (m : 3*(s.next.B:ℤ) < 4*|y-x|)
    (ix : i < s.Q) (_iy : k < s.Q)
    (near : |Nineteen.place s x i-Nineteen.place s y k| < (s.B:ℤ)) :
    Outer s x (Nineteen.place s x i) false ∧ Outer s y (Nineteen.place s y k) true := by
  have pos : 0 < (s.B:ℤ) := by exact_mod_cast (limits s).2.1
  have big := reach_modulus s
  rw [(limits s).1,Nat.cast_mul,abs_of_pos (sub_pos.mpr l)] at m
  unfold Nineteen.place at near
  rw [abs_lt] at near
  have skew : 3*(s.Q:ℤ) < 4*((i:ℤ)-k+1) := by
    apply lt_of_mul_lt_mul_right _ pos.le
    rw [mul_assoc,mul_assoc,add_mul,sub_mul,one_mul]
    omega
  constructor
  · intro n h
    refine ⟨(i:ℤ)-n,?_,?_,?_⟩
    · simp only [Locus.ray,Nineteen.place,sign,Bool.false_eq_true,ite_false]
      ring
    · unfold innerAddr;omega
    · simp only [Bool.false_eq_true,ite_false,center];omega
  intro n h
  refine ⟨(k:ℤ)+n,?_,?_,?_⟩
  · simp only [Locus.ray,Nineteen.place,sign,ite_true]
    ring
  · unfold innerAddr;omega
  · simp only [ite_true,center];omega

/-- Choose the two actual conflicting pitches, carrying the
whole inward reserve and both directions. -/
theorem sides (e : Overlap r h) (thin : 3*(s.next.B:ℤ) < 4*|e.other-e.left|) :
    ∃ i < s.Q, ∃ k < s.Q, ∃ d,
      |Nineteen.place s e.left i-Nineteen.place s e.other k| < (s.B:ℤ) ∧
      Outer s e.left (Nineteen.place s e.left i) d ∧
      Outer s e.other (Nineteen.place s e.other k) (!d) := by
  obtain ⟨i,ix,k,iy,near⟩ := crossing_pair e.apart e.distance
  rcases e.apart.lt_or_gt with l|l
  · exact ⟨i,ix,k,iy,false,near,inward_side l thin ix iy near⟩
  rw [abs_sub_comm] at thin
  have rev := inward_side l thin iy ix (by rwa [abs_sub_comm])
  exact ⟨i,ix,k,iy,true,near,rev.2,rev.1⟩

end
end Gacs.Paper.Frontier
