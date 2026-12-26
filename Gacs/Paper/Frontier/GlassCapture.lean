module

public import Gacs.Paper.Frontier.GlassNamed

/-! §19.5 → §20.2. The two actual encoded rows can be replaced by two damaged observations, each with up to two arbitrary 21-site intervals. This controls observation damage only. It does not repair execution damage or supply the date and interval hypotheses for an arbitrary pair of captures. -/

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

variable {P : Tower} {n : ℕ} {p : Access.Plan} {m : ℕ} {v : Literal p m}
  {d : Seed (P.lev n)} {x : ℤ} {u : UpperRow (P.lev n)} {t : ℕ}

theorem agrees {ok : Scale P.plan r} (room : Ribbon.Room (P.lev n) r)
    {z : (P.floor (n+1)).S} (good : z.2.1.kind = .vac → z = Upper.vacancy (P.lev n).next (Upper.aux (P.lev n) (P.slots n)))
    {a b : Block (P.floor n).S (P.lev n).Q}
    (e : encoded (p:=P) (n:=n) ok b z) (hit : burst 21 2 a b) :
    let w := (wires P n ok room).reader.tracks
    Nineteen.accepted w a ∧ Nineteen.letter w a = z := by
  have q : Nineteen.close (utilPacket P n ok) a (scalarInput (P.lev n) r z) := by
    have g := damaged_header ok hit
    rw [show _ = _ from e] at g
    exact g
  exact ⟨(scalar_accepted ok room a).mpr (unpack_close _ q).2,read_damaged ok room z good e hit⟩

theorem captured {ok : Scale P.plan r} {room : Ribbon.Room (P.lev (n+1)) r}
    {z : Clean.Higher (P.lev n)} (live : Clean.live d.paint z)
    (step : Passage P n v d ok room z) (i : ℤ)
    {a b : Block (P.floor (n+1)).S (P.lev (n+1)).Q}
    (old : burst 21 2 a (window P n v d (Clean.anchor (P.lev n) i) 0))
    (now : burst 21 2 b (window P n v d (Clean.anchor (P.lev n) i) (Rest.common (P.lev n).next))) :
    let w := (wires P (n+1) ok room).reader.tracks
    Nineteen.accepted w a ∧ Nineteen.accepted w b ∧
      Ten.allowed (P.floor (n+2)).L (P.floor (n+2)).Tr
        (Nineteen.letter w a) (Nineteen.letter w b) ∧
      Nineteen.letter w b ≠ Nineteen.letter w a := by
  let u := Clean.expand z
  let k := Clean.anchor (P.lev n) i
  have r := Clean.anchor_root (P.lev n) i
  have g : (projecting P n (u k)).2.1.kind = .vac → projecting P n (u k) = Upper.vacancy _ _ :=
    fun f => ((Clean.allowed live _ r).1.1 f).elim
  have g' : (projecting P n (outgoing v d u k)).2.1.kind = .vac → projecting P n (outgoing v d u k) = Upper.vacancy _ _ :=
    occupied (P:=P) (n:=n) (v:=v) (Draw.coin p d k) (Systematic.valid u (Clean.allowed live) r).2
  obtain ⟨acc,ae⟩ := agrees room g (step.1 _ r) old
  obtain ⟨bcc,be⟩ := agrees room g' (step.2.1 _ r) now
  refine ⟨acc,bcc,?_⟩
  rw [ae,be]
  have h := step.2.2.2 i
  have l := read_damaged ok room _ g (step.1 _ r)
    (v:=window P n v d k 0) ⟨fun _ => 0,fun _ c => (c rfl).elim⟩
  have u' := read_damaged ok room _ g' (step.2.1 _ r)
    (v:=window P n v d k (Rest.common (P.lev n).next))
    ⟨fun _ => 0,fun _ c => (c rfl).elim⟩
  have A : readers P n v d ok room 0 i = projecting P n (u k) := by
    rw [readers,← observe P n v d 0 k]
    exact l
  have B : readers P n v d ok room (Rest.common (P.lev n).next) i =
      projecting P n (outgoing v d u k) := by
    rw [readers,← observe P n v d _ k]
    exact u'
  rw [← A,← B]
  exact h


end Ribbon
end
end Gacs.Paper.Frontier

