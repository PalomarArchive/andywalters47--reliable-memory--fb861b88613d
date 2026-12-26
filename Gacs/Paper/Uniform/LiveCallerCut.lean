module

public import Gacs.Paper.Uniform.LiveCallerRails

/-! §§13.3,19.12. On a continuing, unfrozen member an old final age and a new zero age require the paid cut. An ordinary March cannot wrap. Conversely any nonterminal old age or strictly positive new age excludes the copy. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Caller
open Twelve Thirteen Seventeen Template Systematic
open scoped Classical Template.Eval Control
noncomputable section
variable {s : Level} {p : Access.Plan} {i : Ten.Input View}


open Control
variable {q : Ten.Input (Control.S s)} {z : Control.D s}

theorem mustFinish (f : Follows q z)
    (live : q.center.2.kind = .member) (kept : z.kind = .member)
    (cold : q.center.2.core.val.frozen.val = 0)
    (last : q.center.2.core.val.age.val = s.U-1) (zero : z.core.val.age.val = 0) :
    ending q := by
  have m : q.center.2.kind.live := by rw [live];trivial
  have l : z.kind.live := by rw [kept];trivial
  rcases (f.survivor m l).2 with old|fresh
  · have e := f.head l.1
    rw [old.2] at e
    have ag : z.core.val.age = ageOut q := congrArg Head.age e
    have frozen : (cells q).center.frozen.val = 0 := cold
    have final : (cells q).center.age.val = s.U-1 := last
    rw [ageOut,ite_eq_right (fun g => g.2 frozen),movement,marchStep] at ag
    dsimp only at ag
    split at ag
    · rename_i g;exact (g.2.2.1.ne final).elim
    have same : z.core.val.age.val = (cells q).center.age.val := congrArg Fin.val ag
    have := stages s
    omega
  exact fresh.1

def copiedNow (s : Level) {k : ℕ} (i : Ten.Input (Live.Cell s k)) :=
  let raw := ports i Live.Cell.raw
  let d := Control.step s raw
  decide (Control.ending (Control.masked raw) ∧ d.kind = .member ∧ d.core.val.age.val = 0)

variable {k : ℕ} (cfg : Live.Config) (run : Need → Rows) (i : Ten.Input (Live.Cell s k))

theorem yes (live : i.center.raw.2.kind = .member)
    (kept : (switchWith run cfg i).control.kind = .member)
    (cold : i.center.raw.2.core.val.frozen.val = 0)
    (last : i.center.raw.2.core.val.age.val = s.U-1)
    (zero : (switchWith run cfg i).control.core.val.age.val = 0) :
    copiedNow s i = true := by
  let r := ports i Live.Cell.raw
  let d := (switchWith run cfg i).control
  have f : Follows (Control.masked r) d := by
    rw [Control.masked_eq]
    exact with_result r (switchWith run cfg i).effect.vote
  have close := mustFinish f live kept cold last zero
  have h : d = put (Control.step s r) (switchWith run cfg i).effect.vote := rfl
  change d.kind = _ at kept
  change d.core.val.age.val = 0 at zero
  rw [h,put_kind] at kept
  rw [h,put_core] at zero
  exact decide_eq_true ⟨close,kept,zero⟩

theorem no (never : i.center.raw.2.core.val.age.val ≠ s.U-1 ∨
    (switchWith run cfg i).control.core.val.age.val ≠ 0) :
    copiedNow s i = false := by
  apply decide_eq_false
  intro h
  rcases never with early|late
  · exact early h.1.1
  apply late
  change (put (Control.step s (ports i Live.Cell.raw)) _).core.val.age.val = 0
  rw [put_core]
  exact h.2.2


end
end Gacs.Paper.Uniform.Live.Caller

