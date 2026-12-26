module

public import Gacs.Paper.Time19.PressureYoungGoal

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section


namespace Pressure
open Control
open Ten (Input)

variable {p : Design} {δ : ℝ} {j : Stage p δ} {x c y : ℤ} {a b t u v q : Time}
  {r : Bool} {i : Address j.s}

theorem germPrev (on : j.present (body j c i.val) q)
    (step : Follows (atCol j c i.val q) (col j c i.val t))
    (live : (col j c i.val t).kind = .germ)
    (addr : (col j c i.val t).core.val.addr = i) :
    (col j c i.val t).core.val.age.val = 0 ∨
      ∃ z : Address j.s, (col j c z.val q).kind = .germ ∧
        (col j c z.val q).core.val.addr = z ∧
        (col j c i.val t).core.val.age.val ≤ (col j c z.val q).core.val.age.val + 1 := by
  let u := atCol j c i.val q
  let d := col j c i.val t
  have alive : d.kind.live := by change (col _ _ _ _).kind.live;rw [live];decide
  by_cases l : u.center.2.kind.live
  · have prev : change u = proceed u d.death := by
      rcases (step.survivor l alive).2 with w|⟨_,_,h⟩
      · exact w.2
      have new := step.kind.symm.trans live
      rw [h] at new
      exact Kind.noConfusion new
    have head : d.core.val.toHead = (change u).core.val.toHead := step.head alive.1
    rw [prev] at head
    have same : u.center.2.kind = .germ := (congrArg Head.kind head).symm.trans live
    have label := congrArg Head.addr head
    change d.core.val.addr = u.center.2.core.val.addr at label
    have age : d.core.val.age = ageOut u := congrArg Head.age head
    exact .inr ⟨i,same,label.symm.trans addr,
      (congrArg Fin.val age).le.trans (advance (i:=u) same)⟩
  have old : u.center.2.kind = .latent :=
    Classical.byContradiction fun h => l ⟨(p.present _ _).mp on,h⟩
  rcases step.germ old live with start|⟨r,z,m,source,position,write⟩
  · exact .inl (congrArg (fun h => h.age.val) start)
  have place := congrArg (fun c => c.addr) write
  change d.core.val.addr = z at place
  have side : (u.side r).2.kind = .germ := source
  have same : (u.side r).2.core.val.addr.val = z.val + sign r := position
  have copy := congrArg (fun c => c.age) write
  change d.core.val.age = (u.side r).2.core.val.age at copy
  obtain ⟨-,actual⟩ := Stage.nearby (j:=j) (x:=body j c i.val) (t:=q)
    (((animate_iff _ _).mp m.2).2.2)
  change (u.side r).2 = j.data (donor j (body j c i.val) r) q at actual
  let a := (u.side r).2.core.val.addr
  have key : a.val = i.val + sign r := by rw [←addr,place]; exact same
  have read : col j c a.val q = (u.side r).2 := by
    rw [donorBody] at actual
    rw [col,key]
    exact actual.symm
  right
  refine ⟨a,?_⟩
  rw [read]
  exact ⟨side,rfl,(congrArg Fin.val copy).le.trans (Nat.le_succ _)⟩
end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
