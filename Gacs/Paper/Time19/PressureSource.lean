module

public import Gacs.Paper.Time19.PressureOldLive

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

variable {s : Level} {i : Input (Control.S s)} {d : D s}

def source (i : Input (Control.S s)) (d : D s) : Prop :=
  (d.core.val.age.val = 0 ∧ d.kind = .germ) ∨
  (d.core.val.age.val = 0 ∧ i.center.2.kind.live ∧ i.center.2.core.val.age.val = s.U-1) ∨
  (i.center.2.kind.live ∧ d.core.val.addr = i.center.2.core.val.addr ∧
    d.core.val.age = ageOut i ∧ d.kind = i.center.2.kind) ∨
  (∃ r, i.adjacent r = true ∧ (i.side r).2.kind.live ∧
    (i.side r).2.core.val.addr.val = d.core.val.addr.val + sign r ∧
    d.core.val.age = (i.side r).2.core.val.age ∧
    ((i.side r).2.kind = .germ → d.kind = .germ))

theorem sourceOf (step : Follows i d) (old : i.center.2.kind ≠ .vac)
    (live : d.kind.live) : source i d := by
  by_cases alive : i.center.2.kind.live
  · have eq : d.core.val.toHead = (change i).core.val.toHead := step.head live.1
    rcases (step.survivor alive live).2 with ⟨-,prev⟩|⟨endAt,_,prev⟩
    · rw [prev] at eq
      right; right; left
      have ad := congrArg Head.addr eq
      have ag := congrArg Head.age eq
      have kind := congrArg Head.kind eq
      exact ⟨alive,ad,ag,kind⟩
    rw [prev] at eq
    right;left
    have ag := congrArg (fun x => x.age.val) eq
    exact ⟨ag,alive,endAt.1⟩
  have lat : i.center.2.kind = .latent := Classical.byContradiction fun h => alive ⟨old,h⟩
  by_cases germ : d.kind = .germ
  · rcases step.germ lat germ with start|⟨r,z,m,src,pos,write⟩
    · exact .inl ⟨congrArg (fun x => x.age.val) start,germ⟩
    have on : (i.side r).2.kind.live := by
      change (i.side r).2.kind = .germ at src
      rw [src];decide
    have place := congrArg (fun c => c.addr.val) write
    have copy := congrArg (fun c => c.age) write
    change d.core.val.addr.val = z.val at place
    right;right;right
    refine ⟨r,((animate_iff _ _).mp m.2).2.2,on,?_,copy,fun _ => germ⟩
    rw [place];exact pos
  obtain ⟨r,k,z,_,_,ad,pos,valid,write⟩ := step.nongerm lat live germ
  have place := congrArg (fun c => c.addr.val) write
  have copy := congrArg (fun c => c.age) write
  have kind := congrArg (fun c => c.kind) write
  change d.core.val.addr.val = z.val at place
  right;right;right
  refine ⟨r,((animate_iff _ _).mp ad).2.2,valid.2.1,?_,copy,fun h => kind.trans (valid.2.2.1.mpr h)⟩
  rw [place];exact pos
end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
