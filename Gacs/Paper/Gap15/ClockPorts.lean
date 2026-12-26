module

public import Gacs.Paper.Gap15.ClockFront
public import Gacs.Paper.S17.WholeJoint

/-! G · §16.4 → §20.2. A complete ordinary row excludes every cross-period refusal at age zero. At an end, the modulo address test itself rules out the false split, independently of what is outside. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}


/-- A split address is an ordinary integer displacement after
taking the two residues. It cannot continue out of the row. -/
theorem end_no_split {d : Bool} {x y : Cell s} (bound : endCell d x.toHead) :
    ¬splitWork x y d := by
  intro h
  have l := h.address
  have size : (0:ℤ) < s.Q := by have := (stages s).1;omega
  have lower : 0 ≤ index y.toHead := Int.emod_nonneg _ size.ne'
  have upper : index y.toHead < s.Q := Int.emod_lt_of_pos _ size
  unfold endCell at bound
  rw [bound] at l
  cases d <;> simp only [sign,endAddr,Bool.false_eq_true,ite_false,ite_true] at l <;> omega

theorem ports_no_split {i : Ten.Input (Control.S s)} (bound : Stage.innerPorts i) :
    noSplitWait (Control.cells i) := by
  intro d _ sib _
  apply sib.2.2.1.resolve_right
  rcases bound d with e|g
  · exact end_no_split e
  intro a
  have c := g.2.2
  have hu : s.U = s.stop+4*s.Q := rfl
  have := (stages s).1
  rcases a.crossing with ⟨_,l⟩|⟨_,l⟩ <;>
    rcases c with ⟨_,k⟩|⟨_,k⟩ <;> unfold Thirteen.layer at k <;>
      unfold cutPair at l <;> omega

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)
variable {o : ℤ}

/-- Express an aligned member of any actual visible colony by
its physical body index. No occupancy at other sites is used. -/
theorem in_pitch (now : resident j.r j.h o ⟨x,v⟩)
    (m : (headAt j.r j.h ⟨x,v⟩).kind = .member) :
    ∃ k < j.s.Q, x = Nineteen.place j.s o k := by
  have std := j.legal_read x v
  have addr : innerAddr j.s (headAt j.r j.h ⟨x,v⟩).addr := by
    simpa only [Twelve.legal,m] using std
  let y := (headAt j.r j.h ⟨x,v⟩).addr.val
  refine ⟨y.toNat,by have r : y < (j.s.Q:ℤ) := addr.2;have := (stages j.s).1;omega,?_⟩
  unfold Nineteen.place
  rw [Int.toNat_of_nonneg (show 0 ≤ y from addr.1)]
  exact now.2.2

end Stage

end
end Gacs.Paper.Frontier
