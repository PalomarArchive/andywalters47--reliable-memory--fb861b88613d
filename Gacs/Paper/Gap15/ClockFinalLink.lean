module

public import Gacs.Paper.Gap15.ClockLast

/-! G · §16.4 → §20.2. The actual failed cut test forces an aligned home origin and a standard delay link. A split-work neighbor can never be the blocker at this old age. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}


theorem cut_link {o : ℤ} {dir : Bool}
    (was : resident r h o j) (top : (headAt r h j).age.val = s.U-1)
    (w : i.x = j.x + sign dir*s.B)
    (p : siblings (headAt r h j) (headAt r h i) dir)
    (b : ¬Control.acceptsCut (headAt r h j) (headAt r h i)) (k : ℕ) :
    resident r h o i ∧ DelayLink r h i j k k := by
  obtain ⟨work,del⟩ := final_block top p b
  have addr := work.2.1
  have span : |i.x-j.x| = s.B := by
    rw [w,add_sub_cancel_left,abs_mul,show |sign dir| = 1 by cases dir <;> decide]
    simp
  refine ⟨⟨p.2.1,fun e => was.2.1 (work.2.2.1.mpr e),?_⟩,span,?_⟩
  · rw [addr,add_mul,← add_assoc,← was.2.2,w]
  have level : |(radius r h i:ℤ) - radius r h j| ≤ 1 := by
    unfold radius
    rw [Int.natCast_natAbs,Int.natCast_natAbs,addr]
    have q := abs_abs_sub_abs_le_abs_sub ((headAt r h j).addr.val + sign dir-center s)
      ((headAt r h j).addr.val-center s)
    rw [show (headAt r h j).addr.val+sign dir-center s-((headAt r h j).addr.val-center s) =
      sign dir by ring] at q
    exact q.trans_eq (by cases dir <;> decide)
  have rad (p : Event) : centerDist (headAt r h p) = radius r h p := by simp [centerDist,radius]
  rw [abs_le] at level
  rcases del with ⟨e,g⟩|⟨e,g⟩
  · unfold ahead at g
    rw [rad,rad] at g
    exact .inl ⟨by unfold age;rw [e],by omega⟩
  unfold ahead at g
  rw [rad,rad] at g
  exact .inr ⟨by unfold age;omega,by omega⟩

open Control (Follows cells)
open scoped Control

theorem old_edge {w : Ten.Input (Control.S s)} {z : Control.D s}
    (a : Follows w z) (l : w.center.2.kind = .member) (nz : z.repair.age.val ≠ 0)
    (m : z.kind.live) (cold : (cells w).center.frozen.val = 0)
    (high : (cells w).center.age.val = s.U-1) :
    ¬Control.ending w ∧ (cells w).center.kind = z.kind ∧
    (cells w).center.addr = z.repair.addr ∧
    (cells w).center.age = z.repair.age ∧ Control.marchClock w = z.marchWait := by
  have live : w.center.2.kind.live := by rw [l];trivial
  have stay : Control.continuing w (Control.change w) := ⟨live,a.kind ▸ m⟩
  have out := a.head m.1
  rcases (a.survivor live m).2 with ⟨b,g⟩|⟨_,_,g⟩
  · rw [g] at out
    refine ⟨b,(congrArg Head.kind out).symm,(congrArg Head.addr out).symm,?_,?_⟩
    · have age : z.repair.age = Control.ageOut w := congrArg Head.age out
      rw [age,Control.ageOut,ite_eq_right (fun q => q.2 cold),Control.movement,Control.marchStep]
      simp only [ite_eq_right (show ¬((waitStep true w.center.2.marchWait).1 = true ∧
          mayMarch (cells w)) from fun h => h.2.2.1.ne high)]
    obtain ⟨_,rfl⟩ := a.on m.1
    rw [put_march]
    change _ = if Control.continuing w (Control.change w) then _ else _
    rw [ite_eq_left stay,ite_eq_right b]
  rw [g] at out
  exact False.elim (nz (congrArg Fin.val (congrArg Head.age out)))

end
end Gacs.Paper.Frontier
