module

public import Gacs.Paper.Frontier.CallerBits

/-! §19.5–12 → §20. The physical low-age test applies at all header pitches of a captured word, including at the base. Carry each requested Hold rail along its own column and its own interval. Other registers may disagree even outside the two permitted observation scars. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}


open Live.Parity
set_option maxRecDepth 3200
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
variable {x : ℤ} {t : Time}

theorem young (h : Nineteen.captures j.r j.h x t) {i : ℕ} (e : i < j.s.Q) :
    (j.cell (j.h (Nineteen.place j.s x i) t)).2.core.val.age.val < j.s.compute := by
  have b := h.2.1.now
  have l := Wave.Scheduled.allLow b.1.2.1 b.2 i e
  have d : 3*j.s.Q < j.s.compute := by have := Desk.Wave.priceMail j.s; omega
  exact l.trans_lt d

def FromHold (x : ℤ) (t : Time) (z : j.U.S) :=
  ∃ base : Fin 2 → ℕ, ∀ (g : Scalar.Symbols j.s) (k : Scalar.Bits j.s a.degree),
    let i := offset j.s g k
    let y := Nineteen.place j.s x i
    ¬Hits base i → ∃ u,
      Protected a j y u t ∧
      j.s.growing ≤ (j.cell (j.h y u)).2.core.val.age.val ∧
      (bank a.frame j.n (j.h y u)).narrow (Slot.box Slot.hold (Scalar.rail j.s g)) =
        Ribbon.symbols j.s a.scale z g k

theorem link (P : Tower) (n : ℕ) (v : Block (P.floor n).S (P.lev n).Q)
    (i : ℕ) (e : i < (P.lev n).Q) (bit : ℕ) :
    (Ribbon.sites P n v i).narrow bit = (bank P n (v ⟨i,e⟩)).narrow bit := by
  rw [Ribbon.sites,dite_eq_left e,narrow]

theorem carries {z : j.U.S} (h : Nineteen.captures j.r j.h x t) (source : FromHold a j x t z) :
    Covered (P:=a.frame) (n:=j.n) a.scale (Nineteen.block j.s j.L j.h x t) z := by
  obtain ⟨base,supplied⟩ := source
  refine ⟨base,fun g k unhurt => ?_⟩
  obtain ⟨u,keep,late,e⟩ := supplied g k unhurt
  have inside : offset (a.frame.lev j.n) g k < (a.frame.lev j.n).Q :=
    Scalar.inside (s:=a.frame.lev j.n) a.scale g k
  have eq := deliverHold a j keep late (young a j h inside) (Scalar.rail j.s g)
  exact (link a.frame j.n (Nineteen.block j.s j.L j.h x t) _ inside _).trans (eq.trans e)

theorem receipt {z : j.U.S} (h : Nineteen.captures j.r j.h x t) (source : FromHold a j x t z)
    (good : z.2.1.kind = .vac → z = Upper.vacancy (a.frame.lev j.n).next (Upper.aux (a.frame.lev j.n) (a.frame.slots j.n))) :
    let w := Nineteen.block j.s j.L j.h x t
    Nineteen.accepted j.r.tracks w ∧ letter j.r.tracks w = z :=
  read (P:=a.frame) (n:=j.n) a.scale _ _ (a.headerWidth j.n) (carries a j h source) good


end
end Gacs.Paper.Frontier.Caller

