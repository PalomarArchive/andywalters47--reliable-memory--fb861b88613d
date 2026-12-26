module

public import Gacs.Paper.Frontier.GlassAdvance

/-! §19.5 → §20.2. Read both ends of any completed period on the real installed-width trajectory. The two visits may each suffer two independent choices of arbitrary length-21 substitutions at observation. No independence assumption or in-run corruption is involved. -/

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

namespace AtPeriod
variable {ok : Scale P.plan r}
variable (step : AtPeriod P n v d z ok k)

    (after : AtPeriod P n v d z ok (k+1)) (room : Ribbon.Room (P.lev (n+1)) r)
    (same : P.program.rules = (machine v).rules Template.calls)
    (alive : Clean.live d.paint (upperHistory v d.coins z k))
include step after room same alive

theorem captures (i : ℤ)
    {a b : Block (P.floor (n+1)).S (P.lev (n+1)).Q}
    (old : burst 21 2 a (window P n v d (Clean.anchor (P.lev n) i) (Drainage.startAt (P.lev n).next k)))
    (now : burst 21 2 b (window P n v d (Clean.anchor (P.lev n) i) (Drainage.startAt (P.lev n).next (k+1)))) :
    let w := (wires P (n+1) ok room).reader.tracks
    let run := Turn.Powered.run (machine v) (reduce z) (sampledAt p (P.lev n) d.coins)
    Nineteen.accepted w a ∧ Nineteen.accepted w b ∧
      Nineteen.letter w a = run k i ∧ Nineteen.letter w b = run (k+1) i ∧
      Ten.allowed (P.floor (n+2)).L (P.floor (n+2)).Tr
        (Nineteen.letter w a) (Nineteen.letter w b) ∧
      Nineteen.letter w b ≠ Nineteen.letter w a := by
  let u := Clean.expand (upperHistory v d.coins z k)
  let j := Clean.anchor (P.lev n) i
  have l : honest u d.paint := Clean.allowed alive
  have r := Clean.anchor_root (P.lev n) i
  have q := upperAt (P:=P) (n:=n) (z:=z) step.opens r
  have g : (projecting P n (u j)).2.1.kind = .vac → projecting P n (u j) = Upper.vacancy _ _ :=
    fun f => ((l _ r).1.1 f).elim
  have g' : (projecting P n (Clean.expand (upperHistory v d.coins z (k+1)) j)).2.1.kind = .vac →
      projecting P n (Clean.expand (upperHistory v d.coins z (k+1)) j) = Upper.vacancy _ _ := by
    rw [← q]
    exact occupied (P:=P) (n:=n) (v:=v) (Draw.coin p step.opens.nextSeed j) (Systematic.valid u l r).2
  obtain ⟨acc,ae⟩ := agrees room g (step.word _ r) old
  obtain ⟨bcc,be⟩ := agrees room g' (after.word _ r) now
  refine ⟨acc,bcc,?_,?_,?_⟩
  · rw [ae,← acts]
    unfold u j
    rw [Clean.expand_anchor]
    rfl
  · rw [be,← acts]
    unfold j
    rw [Clean.expand_anchor]
    rfl
  rw [ae,be,← q]
  have h := permitted (d:=step.opens.nextSeed) same l r
  exact ⟨h,(P.floor (n+2)).valid.changes (l _ r).1.1 h⟩

theorem reading (i : ℤ) :
    let read := readers P n v d ok room
    let run := Turn.Powered.run (machine v) (reduce z) (sampledAt p (P.lev n) d.coins)
    let s := (P.lev n).next
    read (Drainage.startAt s k) i = run k i ∧
    read (Drainage.startAt s (k+1)) i = run (k+1) i ∧
    Ten.allowed (P.floor (n+2)).L (P.floor (n+2)).Tr
      (read (Drainage.startAt s k) i) (read (Drainage.startAt s (k+1)) i) ∧
    read (Drainage.startAt s (k+1)) i ≠ read (Drainage.startAt s k) i := by
  dsimp only [readers]
  erw [← observe P n v d _ (Clean.anchor (P.lev n) i),← observe P n v d (Drainage.startAt (P.lev n).next (k+1)) (Clean.anchor (P.lev n) i)]
  have eq (w : Block (P.floor (n+1)).S (P.lev (n+1)).Q) : burst 21 2 w w :=
    ⟨fun _ => 0,fun _ c => (c rfl).elim⟩
  exact (step.captures after room same alive i (eq _) (eq _)).2.2
end AtPeriod

end Ribbon
end
end Gacs.Paper.Frontier

