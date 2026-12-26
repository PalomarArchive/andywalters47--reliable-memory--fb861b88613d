module

public import Gacs.Paper.Gap15.ClockWarmTime
public import Gacs.Paper.Gap15.Quiet
public import Gacs.Paper.S17.NextLeader

/-! G · §16.4 → §20.2. A zero-age nonmember on an arm in the clear strip must have been there at every earlier observation past the initial collar. The clear strip pays the 5-pitch tests at the neighboring site. -/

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

def zeroArm (o x : ℤ) (v : Time) :=
  resident j.r j.h o ⟨x,v⟩ ∧ (headAt j.r j.h ⟨x,v⟩).kind ≠ .member ∧
    (headAt j.r j.h ⟨x,v⟩).age.val = 0

theorem zero_earlier (dry : j.clearBand o a b)
    (lo : a+2*j.s.high ≤ u) (uv : u ≤ v) (hi : v ≤ b)
    (now : j.zeroArm o x v) : j.zeroArm o x u := by
  by_contra early
  obtain ⟨t,l,h,sw,bad,prev⟩ := firstExit (P:=j.zeroFree o x) (x:=x)
    j.ground.regular.right j.ground.regular.finite uv (by
      intro f g h m
      exact Nat.pos_of_ne_zero (fun z => early ⟨⟨f,g,h⟩,m,z⟩)) (by
      intro p
      exact (p now.1.1 now.1.2.1 now.1.2.2 now.2.1).ne' now.2.2)
  have broken : j.zeroArm o x t := by
    by_contra no
    apply bad
    intro f g h m
    exact Nat.pos_of_ne_zero (fun z => no ⟨⟨f,g,h⟩,m,z⟩)
  obtain ⟨w,c,n,_⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt l) sw
  have old := (j.arm_back dry (lo.trans_lt l).not_ge (h.trans hi) broken.1 broken.2.1 c n).2.resolve_right
    (fun q => q.2.ne' broken.2.2)
  have same : j.h x (max w u) = j.h x w :=
    throughout j.ground.regular.right n (le_max_left _ _) (max_lt n.1 l)
  have good := prev _ (le_max_right _ _) (max_lt n.1 l)
  change j.zeroFree o x (j.h x (max w u)) at good
  rw [same] at good
  have pos := good old.1.1 old.1.2.1 old.1.2.2 old.2.1
  exact (lt_of_lt_of_le pos old.2.2).ne' broken.2.2

theorem arm_quiet (dry : j.clearBand o a b)
    (now : resident j.r j.h o ⟨x,v⟩) (near : |y-x| ≤ (j.s.B:ℤ))
    (lo : a+2*j.s.high ≤ u) (hi : t ≤ b) : Quiet j.s j.L j.h y u t := by
  intro z xz w left right
  apply dry z _ w _ (right.trans (add_le_add_left hi _))
  · obtain ⟨l,r⟩ := j.span_of_resident now
    have B : 0 < (j.s.B:ℤ) := by exact_mod_cast (limits j.s).2.1
    have low := mul_le_mul_of_nonneg_right l B.le
    have top := mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt r) B.le
    have q : (71:ℤ)*j.s.B ≤ j.s.Q*(j.s.B:ℤ) :=
      mul_le_mul_of_nonneg_right (by have := (stages j.s).1;omega) B.le
    have eq : x = o+(headAt j.r j.h ⟨x,v⟩).addr.val*j.s.B := now.2.2
    rw [abs_le] at near xz
    unfold reach
    rw [(limits j.s).1,Nat.cast_mul]
    constructor <;> linarith only [low,top,q,eq,near,xz,B]
  apply lt_of_add_lt_add_right (show a+2*j.s.high < w+3*j.s.high+2*j.s.high from ?_)
  rw [show w+3*j.s.high+2*j.s.high = w+5*j.s.high by ring]
  exact lo.trans_lt left


end Stage

end
end Gacs.Paper.Frontier
