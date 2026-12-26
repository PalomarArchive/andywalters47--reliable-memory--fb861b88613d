module

public import Gacs.Paper.Frontier.GlassConsecutive
public import Gacs.Paper.Gap15.ClockRepeatWord

/-! §§16.4,19.5 → §20.2. Eliminate the actual pending-duplicate branch whenever the two captured blocks match consecutive periods of this same literal execution, up to the specified observation damage. Matching times and the synchronized run remain separate obligations. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open Eleven Twelve Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Parity
open Seventeen Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section
namespace Ribbon
open Parity.Height
variable {s : Level} {r : ℕ}


open Live.Access Live.Desk Live.Desk.Wave Live.Systematic
open RS

open Systematic.Clean
open Live.Desk.Wave.Drainage

variable {P : Tower} {n : ℕ} {p : Access.Plan} {m : ℕ} {v : Literal p m}
  {d : Seed (P.lev n)} {x : ℤ} {z : Higher (P.lev n)} {k : ℕ}
variable {ok : Scale P.plan r} {room : Ribbon.Room (P.lev (n+1)) r}
  {u w : Time} {y : ℤ} {t : ℕ}
  {h : Gacs.Paper.History ℤ (P.floor (n+1)).S}


variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Syntax.literal 305 128))
    {δ : ℝ} {j : Stage a.design δ} (e : j.Pending)
    {z : Higher (a.frame.lev n)} {d : Seed (a.frame.lev n)}

/-- A legal step toggles the tick. No paint hides that. -/
theorem repainted {l : Level} {q : Upper.Sizes} {R : Nine.Rules} {F : Nine.Params} {i : Ten.Input (Upper.Raw l q)}
    {f t : Upper.Raw l q} (home : i.center = f) (next : t.2 = Upper.rule q R F i) (on : f.2.1.kind ≠ .vac) (b c : Bool) :
    Upper.stain b f ≠ Upper.stain c t := by
  intro same
  have tick (b : Bool) (y : Upper.Raw l q) : (Upper.stain b y).2.1.tick = y.2.1.tick := by
    unfold Upper.stain; split <;> rfl
  have kinds : f.2.1.kind = t.2.1.kind := (Upper.stain_kind b f).symm.trans
    ((congrArg (fun y : Upper.Raw l q => y.2.1.kind) same).trans (Upper.stain_kind c t))
  have ticks : f.2.1.tick = t.2.1.tick := (tick b f).symm.trans
    ((congrArg (fun y : Upper.Raw l q => y.2.1.tick) same).trans (tick c t))
  have live : (Upper.rule q R F i).1.kind ≠ .vac := by rw [← next,← kinds]; exact on
  have toggled : (Upper.rule q R F i).1.tick = !i.center.2.1.tick := by
    rw [Upper.rule_head,Control.put_kind] at live
    rw [Upper.rule_head,Control.put_tick]
    exact Control.toggle _ live
  rw [← next,← ticks,home] at toggled
  exact (Bool.not_eq_self _).mp toggled.symm

theorem noDuplicate (level : j.n = n+1)
    (step : AtPeriod a.frame n (Syntax.literal 305 128) d z a.scale k)
    (after : AtPeriod a.frame n (Syntax.literal 305 128) d z a.scale (k+1))
    (alive : Clean.live d.paint (upperHistory (Syntax.literal 305 128) d.coins z k))
    (root : Turn.seat (a.frame.lev n).next x = 0)
    (matchRows : covers a.frame n (Syntax.literal 305 128) d
      (a.design.history (n+1) j.w) x e.y k u w) (center : Time) :
    ¬e.Duplicate u center w := by
  rintro dup
  have same := dup.same
  have active := dup.active
  have first := dup.old.1.1
  have last := dup.fresh
  clear dup
  cases j with
  | mk trial index word start legal =>
    change index = n+1 at level
    subst index
    obtain ⟨i,home,_,next⟩ := step.legal (room:=a.headerWidth (n+1)) after rfl alive root first last matchRows
    exact repainted home next (fun gone => active ((Upper.stain_kind _ _).trans gone)) _ _ same

theorem installedNoDuplicate (level : j.n = n+1)
    (z : Higher (a.frame.lev n)) (b : Bool) (coins : ℕ → ℤ → Bool) (spare : Extra (a.frame.lev n))
    (viable : ∀ i ≤ k, Clean.live b (upperHistory (Syntax.literal 305 128) coins z i))
    (root : Turn.seat (a.frame.lev n).next x = 0)
    (matchRows : covers a.frame n (Syntax.literal 305 128)
      (enter (P:=a.frame) (n:=n) a.scale (Clean.expand z) b coins spare)
      (a.design.history (n+1) j.w) x e.y k u w) (center : Time) :
    ¬e.Duplicate u center w := by
  exact noDuplicate a e level
    (runs a n z b coins spare k (fun i h => viable i h.le))
    (runs a n z b coins spare (k+1) (fun i h => viable i (Nat.le_of_lt_succ h)))
    (viable k le_rfl) root matchRows center


end Ribbon
end
end Gacs.Paper.Frontier

