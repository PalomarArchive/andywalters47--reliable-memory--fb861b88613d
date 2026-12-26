module

public import Gacs.Paper.Gap15.ClockArmBack

/-! G · §16.4 → §20.2. An old zero-age extension is the only possible source of a zero-age extension in a clean strip. Check for such an inherited defect once, at the edge of the observation collar. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

def zeroFree (o x : ℤ) (y : j.L.S) :=
  let h := (j.cell y).2.repair.toCell
  h.kind.live → h.kind ≠ .germ → x = o+h.addr.val*(j.s.B:ℤ) → h.kind ≠ .member →
    0 < h.age.val

def armStart (o : ℤ) (t : Time) :=
  ∀ x, j.zeroFree o x (j.h x t)

theorem arm_positive (dry : j.clearBand o a b) (init : j.armStart o (a+2*j.s.high))
    (long : a+2*j.s.high ≤ v) (hi : v ≤ b) : j.armStart o v := by
  intro x
  by_contra late
  obtain ⟨t,l,h,sw,bad,prev⟩ := firstExit (P:=j.zeroFree o x) (x:=x)
    j.ground.regular.right j.ground.regular.finite long (init x) late
  have broken : ∃ _ : resident j.r j.h o ⟨x,t⟩,
      (headAt j.r j.h ⟨x,t⟩).kind ≠ .member ∧
      ¬0 < (headAt j.r j.h ⟨x,t⟩).age.val := by
    by_contra all
    apply bad
    intro a b c d
    exact by_contradiction (fun k => all ⟨⟨a,b,c⟩,d,k⟩)
  obtain ⟨r,out,off⟩ := broken
  obtain ⟨u,c,n,_⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt l) sw
  have old := (j.arm_back dry l.not_ge (h.trans hi) r out c n).2.resolve_right (fun q => off q.2)
  have same : j.h x (max u (a+2*j.s.high)) = j.h x u :=
    throughout j.ground.regular.right n (le_max_left _ _) (max_lt n.1 l)
  have good := prev _ (le_max_right _ _) (max_lt n.1 l)
  change j.zeroFree o x (j.h x (max u (a+2*j.s.high))) at good
  rw [same] at good
  exact off (lt_of_lt_of_le (good old.1.1 old.1.2.1 old.1.2.2 old.2.1) old.2.2)

end Stage

end
end Gacs.Paper.Frontier
