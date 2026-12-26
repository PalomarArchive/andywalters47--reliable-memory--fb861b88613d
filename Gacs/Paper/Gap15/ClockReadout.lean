module

public import Gacs.Paper.Gap15.ClockInterior

/-! G · §16.4 → §20.2. A real blocked call at an ordinary age charges its actual old neighbor in the same address frame. This includes the extensions beyond either end. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)

def openWait (x : ℤ) (w v : Time) :=
  eligible (headAt j.r j.h ⟨x,w⟩)
    (∀ t, w ≤ t → t < v → noSplitWait (Control.cells (j.inputAt x t)))

theorem open_of_interior {w : Time} (old : interior (headAt j.r j.h ⟨x,w⟩)) :
    j.openWait x w v := ⟨old.1,old.2.1,.inl old.2.2.1,old.2.2.2⟩

def calls (x : ℤ) (t : Time) := marchLeft (j.data x t).marchWait

/-- Between two observed continuing live cells, the same age and
radius pay for a decrement. A stall reaching outside the first
case identifies the exact physical neighbor at the earlier read. -/
theorem running_step {o : ℤ} (k : ℕ)
    (act : Control.Follows (j.inputAt x u) (j.data x v))
    (old : eligible (Control.cells (j.inputAt x u)).center (noSplitWait (Control.cells (j.inputAt x u))))
    (now : resident j.r j.h o ⟨x,v⟩) :
    let q : Event := ⟨x,u⟩
    let z : Event := ⟨x,v⟩
    resident j.r j.h o q ∧ radius j.r j.h z = radius j.r j.h q ∧
    ((age j.r j.h z k = age j.r j.h q k ∧ j.calls x v + 1 ≤ j.calls x u) ∨
     (age j.r j.h q k+1 = age j.r j.h z k ∧ j.calls x v ≤ p₁) ∨
     (age j.r j.h z k = age j.r j.h q k ∧ j.calls x v ≤ Seventeen.pause ∧
       ∃ y, resident j.r j.h o ⟨y,u⟩ ∧ DelayLink j.r j.h ⟨y,u⟩ q k k)) := by
  dsimp only
  let w := j.inputAt x u
  have alive : (j.data x v).kind.live := now.1
  have high : (Control.cells w).center.age.val < j.s.U-1 := old.2.2.2.1
  have cold : (Control.cells w).center.frozen.val = 0 := old.2.1
  obtain ⟨kind,addr,a,n⟩ := open_motion act old.1 alive cold high
  have was : resident j.r j.h o ⟨x,u⟩ := by
    refine ⟨old.1,fun e => now.2.1 (kind.symm.trans e),?_⟩
    change x = o + (Control.cells w).center.addr.val * (j.s.B:ℤ)
    rw [addr]
    exact now.2.2
  refine ⟨was,congrArg (fun a : Address j.s => (a.val-center j.s).natAbs) addr.symm,?_⟩
  let q := shoulderMarch (Control.cells w) w.center.2.marchWait
  have a' : q.1.age = (j.data x v).repair.age := a
  have n' : q.2 = (j.data x v).marchWait := n now.2.1 old.2.2.2.2
  have level (c : q.1.age = (Control.cells w).center.age) :
      age j.r j.h ⟨x,v⟩ k = age j.r j.h ⟨x,u⟩ k :=
    congrArg (fun t : Age j.s => t.val + k*j.s.U) (a'.symm.trans c)
  rcases march_cases (Control.cells w) w.center.2.marchWait cold high with
    ⟨s,c⟩|⟨s,c⟩|⟨s,c,b,on,pair,stop⟩
  · exact .inl ⟨level s,by unfold calls;rw [← n'];exact c⟩
  · refine .inr (.inl ⟨?_,by unfold calls;rw [← n'];exact c⟩)
    change (Control.cells w).center.age.val + k*j.s.U+1 = (j.data x v).repair.age.val + k*j.s.U
    rw [← a',show q.1.age.val = _ from s,add_right_comm]
  refine .inr (.inr ⟨level s,by unfold calls;rw [← n'];exact c,Ten.shift x b j.M.B,?_,?_⟩)
  all_goals
    have adj : (j.inputAt x u).adjacent b = true := on
    have seen : ((j.inputAt x u).side b).2 = j.data (Ten.shift x b j.M.B) u := (nearby adj).2
    have read : (Control.cells w).side b = headAt j.r j.h ⟨Ten.shift x b j.M.B,u⟩ :=
      congrArg (fun z => z.repair.toCell) seen
    have work := old.input b adj pair stop
    rw [read] at pair stop work
    have l : Ten.shift x b j.M.B = x+sign b*j.s.B := by
      change Ten.shift x b j.s.B = _
      cases b <;> simp [Ten.shift,sign,sub_eq_add_neg]
  · exact same_base (u:=b) was work l pair
  exact wait_link (dir:=b) was.2.1 work old.2.2.2.1 l pair stop k

end Stage

end
end Gacs.Paper.Frontier
