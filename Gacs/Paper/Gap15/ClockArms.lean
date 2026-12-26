module

public import Gacs.Paper.Gap15.ClockAllow

/-! G · §16.4 → §20.2. The two possible extension kinds on each arm have four Q physical positions in total. A member is never counted as a growth position. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ}

/-- Physical position, extension kind and direction at the two
ends. The first index chooses channel or growth, the second
chooses the side. There is no time or cell identity in a key. -/
abbrev ArmPlace (s : Level) := Bool × Bool × Fin s.Q

def armAddress (m : ArmPlace s) : ℤ :=
  if m.2.1 then s.Q + (m.2.2.val:ℤ) else (m.2.2.val:ℤ)-s.Q

def armKind (m : ArmPlace s) : Kind :=
  if m.1 then .growth m.2.1 else .channel m.2.1

def armSite (s : Level) (o : ℤ) (m : ArmPlace s) := o + armAddress m * (s.B:ℤ)

def extended (o : ℤ) (m : ArmPlace j.s) (t : Time) :=
  let i : Event := ⟨armSite j.s o m,t⟩
  (headAt j.r j.h i).addr.val = armAddress m ∧ (headAt j.r j.h i).kind = armKind m

theorem arm_place {a : ℤ} {side : Bool}
    (g : usual s a) (d : arm s side a) (b : Bool) :
    ∃ m : ArmPlace s, armAddress m = a ∧
      (if b then Kind.growth side else Kind.channel side) = armKind m := by
  unfold usual at g
  cases side
  · change a < 0 at d
    refine ⟨(b,false,⟨(a+s.Q).toNat,by omega⟩),?_,rfl⟩
    change (↑(a+s.Q).toNat:ℤ)-s.Q = a
    omega
  change (s.Q:ℤ) ≤ a at d
  refine ⟨(b,true,⟨(a-s.Q).toNat,by omega⟩),?_,rfl⟩
  change (s.Q:ℤ)+(↑(a-s.Q).toNat:ℤ) = a
  omega

theorem on_arm (r : resident j.r j.h o ⟨x,t⟩)
    (out : (headAt j.r j.h ⟨x,t⟩).kind ≠ .member) :
    ∃ m : ArmPlace j.s, x = armSite j.s o m ∧ j.extended o m t := by
  let h := headAt j.r j.h ⟨x,t⟩
  have ex : ∃ m : ArmPlace j.s, armAddress m = h.addr.val ∧ h.kind = armKind m := by
    have law := j.legal_read x t
    have g := r.1
    have d := r.2.1
    cases k : (headAt j.r j.h ⟨x,t⟩).kind <;>
      simp [Twelve.legal,k,Kind.live] at g d law out
    · exact arm_place law.1 law.2.1 false
    · exact arm_place law.1 law.2 true
  obtain ⟨m,loc,kind⟩ := ex
  have l : x = armSite j.s o m := by unfold armSite;rw [loc];exact r.2.2
  refine ⟨m,l,?_⟩
  unfold extended
  rw [← l]
  exact ⟨loc.symm,kind⟩

end Stage

end
end Gacs.Paper.Frontier
