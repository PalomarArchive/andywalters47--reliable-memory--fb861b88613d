module

public import Gacs.Paper.Frontier.GlassAllowed
public import Gacs.Paper.Frontier.Deployed

/-! §§18–19.12 → F. Positive simulated floors only. The installed 305/128 program and its reader accept the embedded clean row and give a distinct legal update at every colony after one complete skewed work period. The old parity was encoded at entry. The new parity came from physical execution. -/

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

def Passage (P : Tower) (n : ℕ) {p : Access.Plan} {m : ℕ} (v : Literal p m)
    (d : Seed (P.lev n)) (ok : Scale P.plan r) (room : Ribbon.Room (P.lev (n+1)) r)
    (z : Higher (P.lev n)) :=
  let u := Clean.expand z
  let final := Rest.common (P.lev n).next
  let read := readers P n v d ok room
  intact P n v d u 0 ok ∧ intact P n v d (outgoing v d u) final ok ∧
    switched P n v d ok room z ∧
    ∀ i, Ten.allowed (P.floor (n+2)).L (P.floor (n+2)).Tr (read 0 i) (read final i) ∧
      read final i ≠ read 0 i

variable {g : Goal} {K : ℕ}

theorem passage (a : Assembly.Sized g K (Syntax.literal 305 128)) (n : ℕ)
    (z : Higher (a.frame.lev n)) {b : Bool} (live : Clean.live b z)
    (coins : ℕ → ℤ → Bool) (spare : Extra (a.frame.lev n)) :
    Passage a.frame n (Syntax.literal 305 128)
      (enter (P:=a.frame) (n:=n) a.scale (Clean.expand z) b coins spare)
      a.scale (a.headerWidth (n+1)) z := by
  let P := a.frame
  let v := Syntax.literal 305 128
  let s := P.lev n
  let d := enter (P:=P) (n:=n) a.scale (Clean.expand z) b coins spare
  have funds : ∀ y : Wave.Triple s, Funded v (task y) := a.funded n
  have cap : Slot.boxes ≤ mailCount s := Store.slots s (show 129 ≤ a.layout.h from a.width.ge)
  have old := populated (P:=P) (n:=n) v a.scale (Clean.expand z) b coins spare
  have empty := started (P:=P) (n:=n) v a.scale (Clean.expand z) b coins spare funds rfl
  obtain ⟨post,step⟩ := execute a.scale (a.headerWidth (n+1)) rfl rfl rfl cap funds live empty old
  refine ⟨old,post,step,?_⟩
  intro i
  have b := Clean.anchor_root s i
  dsimp only [readers]
  erw [← observe P n v d 0 (Clean.anchor s i),
    ← observe P n v d (Rest.common s.next) (Clean.anchor s i)]
  exact changed (d:=d) rfl (Clean.allowed live) b (a.headerWidth (n+1)) (old _ b) (post _ b)

def frame305 (g : Goal) := Assembly.build g (2^19) le_rfl (Syntax.literal 305 128)

theorem installed305 (g : Goal) : Assembly.parity.design g = (frame305 g).design := rfl

theorem clean305 (g : Goal) (n : ℕ) (z : Higher ((frame305 g).frame.lev n))
    {b : Bool} (live : Clean.live b z) (coins : ℕ → ℤ → Bool)
    (spare : Extra ((frame305 g).frame.lev n)) :
    let a := frame305 g
    Passage a.frame n (Syntax.literal 305 128)
      (enter (P:=a.frame) (n:=n) a.scale (Clean.expand z) b coins spare)
      a.scale (a.headerWidth (n+1)) z :=
  passage (frame305 g) n z live coins spare


end Ribbon
end
end Gacs.Paper.Frontier

