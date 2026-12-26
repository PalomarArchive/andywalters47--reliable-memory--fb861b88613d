module

public import Gacs.Paper.Gap15.ClockReadout

/-! G · §16.4 → §20.2. A cold member still on the last age can wait only on an actual previous sibling. At the terminal age safeCut replaces mayMarch. The paid directions are unchanged. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}


open Control (cells)
open scoped Control

theorem final_block {x y : Cell s} {d : Bool} (old : x.age.val = s.U-1)
    (link : siblings x y d) (wait : ¬Control.acceptsCut x y) :
    sameWork x y d ∧
      ((y.age = x.age ∧ ahead y x) ∨ (y.age.val+1 = x.age.val ∧ ahead x y)) := by
  have off : ¬splitWork x y d := by
    intro l
    rcases l.2 with ⟨_,e,_⟩|⟨a,h,_⟩
    · have := stages s;omega
    exact wait (.inl ⟨a,h⟩)
  have work := link.2.2.1.resolve_right off
  refine ⟨work,?_⟩
  rcases work.1 with ⟨a,h⟩|⟨a,h⟩
  · right
    have no : y.age.val ≠ s.U-1 := fun u => wait (.inr ⟨a,u⟩)
    unfold Thirteen.layer at h
    exact ⟨by omega,a⟩
  unfold Thirteen.layer at h
  have := y.age.isLt
  exact .inl ⟨Fin.ext (by omega),a⟩

theorem final_step {w : Ten.Input (Control.S s)}
    (high : (cells w).center.age.val = s.U-1)
    (member : w.center.2.kind = .member) (cold : (cells w).center.frozen.val = 0)
    (held : ¬Control.ending w)
    (eligible : (cells w).center.doomed = true → (cells w).center.addr.val = center s) :
    marchLeft (Control.marchClock w) + 1 ≤ marchLeft w.center.2.marchWait ∨
    (marchLeft (Control.marchClock w) ≤ Seventeen.pause ∧
      ∃ d, w.adjacent d = true ∧ ((cells w).side d).kind = .member ∧
        siblings (cells w).center ((cells w).side d) d ∧
        ¬Control.acceptsCut (cells w).center ((cells w).side d)) := by
  have can (safe : Control.safeCut w)
      (pay : (cells w).center.doomed = false → w.center.2.marchWait.val = 1) : False :=
    held ⟨high,fun c => c.1 member,by simp [Control.channel,member],.inl cold,safe,fun _ => pay,fun _ m => .inl (eligible m)⟩
  have dec (n : Counter p₁) (ne : n.val ≠ 1) :
      marchLeft (waitStep true n).2 + 1 ≤ marchLeft n := by
    by_cases z : n.val = 0
    · simp [marchLeft,waitStep,z,loaded,p₁,p₀]
    have back : n.val-1 ≠ 0 := by omega
    simp only [marchLeft,waitStep,Bool.not_true,Bool.false_or,decide_eq_true_eq,z,ne,back,ite_false]
    omega
  by_cases ok : Control.safeCut w
  · have fate : (cells w).center.doomed = false := by
      by_contra e
      exact can ok (fun q => (e q).elim)
    have step : Control.paidCut w := ⟨high,member,fate,cold,ok⟩
    rw [Control.march_member w member,ite_eq_left step]
    exact .inl (dec _ (fun e => can ok (fun _ => e)))
  have no : ¬Control.paidCut w := fun h => ok h.2.2.2.2
  have stall : ¬mayMarch (cells w) := fun b => b.2.1.ne high
  rw [Control.march_member w member,ite_eq_right no,Control.movement,Control.marchStep]
  dsimp only
  split
  · right
    refine ⟨by decide,?_⟩
    unfold Control.safeCut at ok
    push Not at ok
    obtain ⟨_,_,d,p,mem,sib,refused⟩ := ok
    exact ⟨d,p,mem,sib,refused⟩
  rename_i no
  exact .inl (dec _ (fun b => no ⟨by omega,b.le.trans (by decide),stall⟩))

end
end Gacs.Paper.Frontier
