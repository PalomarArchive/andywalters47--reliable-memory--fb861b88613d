module

public import Gacs.Paper.Gap15.ClockArmCall
public import Gacs.Paper.Gap15.ClockCharge

/-! G · §16.4 → §20.2. Every actual channel or growth activation has a physical parent one pitch inward at the very same age. The child cannot advance against that read, so its first wait uses the existing blocked phase. The fresh extension carries no latent pin. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}


open Control (Follows cells)
open scoped Control
variable {d : Control.D s} {w : Ten.Input (Control.S s)}

theorem arm_kind {k : Kind} (live : k.live) (ng : k ≠ .germ) (out : k ≠ .member) :
    armSeed k := by
  cases k with
  | vac => exact (live.1 rfl).elim
  | latent => exact (live.2 rfl).elim
  | germ => exact (ng rfl).elim
  | member => exact (out rfl).elim
  | growth j | channel j => cases j <;> decide

theorem first_phase (call : Follows w d) (silent : w.center.2.kind = .latent)
    (live : d.kind.live) (ng : d.kind ≠ .germ) (out : d.kind ≠ .member) :
    marchLeft d.marchWait = Seventeen.pause ∧ d.repair.frozen.val = 0 := by
  have ext := arm_kind live ng out
  constructor
  · rw [call.kind] at ext
    obtain ⟨z,rfl⟩ := call.on live.1
    rw [put_march]
    have off : ¬Control.continuing w (Control.change w) := fun p => p.1.2 silent
    change marchLeft (if Control.continuing w (Control.change w) then _
      else Control.startMarch (Control.change w).kind) = _
    rw [ite_eq_right off,Control.startMarch,ite_eq_left ext]
    rfl
  obtain ⟨b,c,i,_,_,_,_,_,eq⟩ := call.nongerm silent live ng
  have zz : d.kind = c := congrArg (fun y : Cell s => y.kind) eq
  rw [zz] at ext
  change d.repair.toCell.frozen.val = _
  rw [eq]
  simp only [animate,ite_eq_left ext]

theorem parent_radius {c z : Cell s} {b g : Bool}
    (kind : c.kind = Fourteen.ext g (!b)) (law : Twelve.legal c.toHead)
    (loc : z.addr.val = c.addr.val + sign b) :
    (z.addr.val-center s).natAbs + 1 = (c.addr.val-center s).natAbs := by
  have size : 1 < s.Q := lt_of_lt_of_le (by decide) (stages s).1
  cases g <;> cases b <;>
    simp only [Fourteen.ext,Bool.not_false,Bool.not_true,ite_true] at kind <;>
    simp [Twelve.legal,kind,arm,sign,center] at law loc ⊢ <;> omega

/-- The parent still has the child's age at this very read.
Advancing only the child would break the observed sibling link. -/
theorem first_blocked {c z : Cell s} {b : Bool}
    (rad : (z.addr.val-center s).natAbs+1 = (c.addr.val-center s).natAbs)
    (eq : z.age = c.age) (pos : 0 < c.age.val) (young : c.age.val < s.U-1) :
    ¬ siblings (plus c) z b := by
  have e : (plus c).age.val = c.age.val+1 := (plus_age young).1
  have a : ¬Thirteen.ahead (plus c) z := by
    have k := congrArg (Nat.cast (R:=ℤ)) rad
    simp only [Nat.cast_add,Nat.cast_one,Int.natCast_natAbs] at k
    simp only [Thirteen.ahead,centerDist,(plus_age young).2.1]
    omega
  intro h
  rcases h.2.2.1 with ⟨⟨u,_⟩|⟨_,w,_⟩,_⟩|cut
  · exact a u
  · rw [eq,e] at w
    omega
  have p : 0 < z.age.val := eq.symm ▸ pos
  rcases cut.2 with ⟨_,u,_⟩|⟨_,u,_⟩ <;> omega


end
end Gacs.Paper.Frontier
