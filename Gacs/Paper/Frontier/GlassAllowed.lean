module

public import Gacs.Paper.Frontier.GlassSwitch

/-! §19.5 → §20.2. Two intact observations of this old/new pair meet the exact legal-update predicate in the capture argument. This does not identify the captured stamps in an arbitrary history with this pair. -/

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

/-- Between open contacts nothing is repainted. -/
theorem tone_open {l : Level} {a : Upper.Sizes} (i : Ten.Input (Upper.Raw l a)) (h : ∀ k, i.adjacent k = true) :
    Upper.tone i = i := by
  by_cases e : i.center.2.1.kind = .vac
  · exact Upper.tone_vac e
  rw [Upper.tone_live e]
  have side : (fun k => Upper.stain (i.adjacent k && Upper.hue (i.side k)) (i.side k)) = i.side := by
    funext k
    rw [h k,Bool.true_and]
    unfold Upper.stain
    split
    · rfl
    exact Upper.dye_self _
  rw [side]

theorem permitted (same : P.program.rules = (machine v).rules Template.calls)
    (live : honest u d.paint) (b : Turn.seat (P.lev n).next x = 0) :
    Ten.allowed (P.floor (n+2)).L (P.floor (n+2)).Tr
      (projecting P n (u x)) (projecting P n (outgoing v d u x)) := by
  let i : Ten.Input (P.floor (n+2)).S :=
    WidthZero.input _ _ (Systematic.triple u x)
  refine ⟨i,rfl,⟨fun bad => (live x b).1.1 bad.1,
    fun k bad => (live _ (peer_root b k)).1.1 bad.1⟩,?_⟩
  change (projecting P n (Clean.oneStep v (Draw.coin p d x) (Systematic.triple u x))).2 =
    Upper.tr (P.lev (n+1)) (P.slots (n+1)) P.program.rules (P.args (n+1)) (Upper.tone i)
  rw [tone_open i (fun _ => rfl),commute,same]
  rfl

theorem changed (same : P.program.rules = (machine v).rules Template.calls)
    (live : honest u d.paint) (b : Turn.seat (P.lev n).next x = 0)
    {ok : Scale P.plan r} (room : Ribbon.Room (P.lev (n+1)) r)
    {w w' : Block (P.floor (n+1)).S (P.lev (n+1)).Q}
    (first : encoded (p:=P) (n:=n+1) ok w (projecting P n (u x)))
    (second : encoded (p:=P) (n:=n+1) ok w' (projecting P n (outgoing v d u x))) :
    let reader := Nineteen.letter (wires P (n+1) ok room).reader.tracks
    Ten.allowed (P.floor (n+2)).L (P.floor (n+2)).Tr (reader w) (reader w') ∧
      reader w' ≠ reader w := by
  dsimp only
  have h := permitted (d:=d) same live b
  have g : (projecting P n (u x)).2.1.kind = .vac → projecting P n (u x) = Upper.vacancy _ _ := fun n => ((live _ b).1.1 n).elim
  have g' : (projecting P n (outgoing v d u x)).2.1.kind = .vac → projecting P n (outgoing v d u x) = Upper.vacancy _ _ :=
    occupied (P:=P) (n:=n) (v:=v) (Draw.coin p d x) (Systematic.valid u live b).2
  rw [read_damaged ok room _ g first (v:=w) ⟨fun _ => 0,fun _ a => (a rfl).elim⟩,
    read_damaged ok room _ g' second (v:=w') ⟨fun _ => 0,fun _ a => (a rfl).elim⟩]
  exact ⟨h,(P.floor (n+2)).valid.changes (live _ b).1.1 h⟩


end Ribbon
end
end Gacs.Paper.Frontier

