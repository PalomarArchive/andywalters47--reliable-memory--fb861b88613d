module

public import Gacs.Paper.Frontier.HueDesire

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace FirstHue
open Control Stage
set_option maxHeartbeats 820000

variable {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s} {k : ℕ}

def Hushed (i : Ten.Input (Control.S s)) :=
  ∀ b, i.adjacent b = true → (i.side b).2.repair.wish (!b) = .latent

theorem sleeper {e : Edit s} (lat : i.center.2.kind = .latent)
    (h : Hushed i) (w : Wake i e) (on : e.kind ≠ .vac) :
    e.core.val.color = i.center.2.core.val.color ∧
    (e.kind.live → e.kind = .germ ∧ e.core.val.addr.val = center s ∧ e.core.val.age.val = 0) := by
  cases w with
  | start => exact ⟨rfl, fun _ => ⟨rfl,rfl,rfl⟩⟩
  | hold => exact ⟨rfl,fun e => False.elim (e.2 lat)⟩
  | gone => exact (on rfl).elim
  | member b q adj _ => exact False.elim (Kind.noConfusion ((h b adj).symm.trans q.2.1))
  | expand b _ _ _ q adj _ _ =>
    rcases q with ⟨_,g⟩|⟨v,_,g⟩
    · exact False.elim (Kind.noConfusion ((h b adj).symm.trans g.2.1))
    have e : Kind.latent = Fourteen.ext v (!b) := (h b adj).symm.trans g.1.2.2.2.1
    cases v <;> contradiction

/-- A surviving physical switch preserves the centre and hue. Age
increases by at most one. No assumption on the program result bits. -/
theorem updateQuiet (big : 2*SelfOrg.cost ≤ s.plan.R) (small : k ≤ 3000)
    (old : Quiet i.center.2 k) (on : i.center.2.kind ≠ .vac)
    (step : Follows i z) (has : z.kind ≠ .vac) (h : Hushed i) :
    Quiet z (k+1) ∧ z.core.val.color = i.center.2.core.val.color := by
  have head : z.core.val.toHead = (change i).core.val.toHead := step.head has
  by_cases l : i.center.2.kind = .latent
  · have w := sleeper l h (change_latent i step.clean l) (step.kind ▸ has)
    refine ⟨?_,(congrArg Head.color head).trans w.1⟩
    intro alive
    obtain ⟨g,u,a⟩ := w.2 (step.kind ▸ alive)
    refine ⟨step.kind.trans g,?_,?_,silence big small old on step alive⟩
    · exact (congrArg (fun x => x.addr.val) head).trans u
    · exact le_trans ((congrArg (fun x => x.age.val) head).trans a).le (Nat.zero_le _)
  have live : i.center.2.kind.live := ⟨on,l⟩
  refine ⟨?_,step.live_hue live has⟩
  intro alive
  obtain ⟨g,addr,young,_⟩ := old live
  have q : s.plan.R ≤ s.Q := Nat.le_of_dvd
    (by have := (stages s).1;omega) (dvd_pow_self _ (by omega : s.n+2 ≠ 0))
  have scale : s.stop + 4*s.Q = s.U := rfl
  have before : ¬ending i := by
    intro c
    have endage : i.center.2.core.val.age.val = s.U-1 := c.1
    norm_num [SelfOrg.cost] at big
    omega
  obtain ⟨_,a⟩ := ((step.survivor live alive).2).resolve_right (fun e => before e.1)
  rw [a] at head
  have dur := age_limit (i:=i) (fun w => Kind.noConfusion (g.symm.trans w))
  refine ⟨(congrArg Head.kind head).trans g,(congrArg (fun x => x.addr.val) head).trans addr,
    ?_,silence big small old on step alive⟩
  exact le_trans (congrArg (fun x => x.age.val) head).le
    (dur.trans (Nat.succ_le_succ young))

end FirstHue

end
end Gacs.Paper.Frontier
