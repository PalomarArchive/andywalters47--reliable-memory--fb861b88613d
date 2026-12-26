module

public import Gacs.Paper.Frontier.WorkBandTrailer

/-! §19.5 to §20.2. Feed the physical processor using actual decoder output during send and the two independently read latch pins. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

namespace Loading
open Systematic
variable {c : Live.Visit} {d k h : ℕ}

def ports (j : Stage D δ) (o : ℤ) (lo hi : Time) (r : Fin 3) (z : Ten.Input j.U.S) :=
  ∀ side, let i := (links j).stem+1+Bool.toNat side
          i < (links j).word → receivesAt j o lo hi i r side (z.adjacent side)

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)

def arguments (j : Stage D δ) (o : ℤ) (lo hi : Time) (r : Fin 3) (z : Ten.Input j.U.S) :=
  ∀ i < (links j).word, i ≤ (links j).stem →
    ∀ w ∈ Set.Icc lo hi, sendAge j.s r ≤ heightAt j o i w →
      heightAt j o i w < resetAge j.s r →
    ∀ l (y : Fin 3), (getPins j o i w l).data y.val =
      Upper.readBit (Desk.narrow (Desk.raw (message D.toTower j.n z) y.val)) i

variable (b : Passage j o lo hi pivot r) {z : Ten.Input j.U.S}
include b

set_option maxHeartbeats 540000 in
theorem inletAt (fee : launchRoom j o lo r) (data : arguments j o lo hi r z) (mail : ports j o lo hi r z) :
    Feeds j o lo hi r z := by
  intro k active u date region l
  let i := k%(links j).word
  let pitch := getPins j o i u l
  let arg := message a.frame j.n z
  have eq := sized a
  have cost' := cost eq j.n z
  have bound : (links j).base+3*(links j).word < j.s.Q := cost'.1
  have within : i < (links j).word := Nat.mod_lt _ (by omega)
  have on : i < j.s.Q := by omega
  have atDay := travel b.room cost'.2 active le_rfl region
  have side (d : Bool) (here : i = (links j).stem+1+d.toNat) :
      pitch.adj d = arg.data.adjacent d := by
    have atPort : receivesAt j o lo hi i r d (z.adjacent d) := by
      rw [here]
      exact mail d (here ▸ within)
    exact sideRead a j b on fee l d _ date atDay.2.1 atDay.2.2.1 atPort
  have data' : Desk.decoded arg i {pitch with adj := arg.data.adjacent} := by
    refine ⟨fun x h => ?_,rfl⟩
    exact data i within h u date atDay.2.1 atDay.2.2.1 l x
  have hit := aligned (machine (Live.Recover.Receiver.literal 305 128)) (message a.frame j.n z)
    {pitch with adj := arg.data.adjacent} k active data'
  erw [←sizeOfInput (n:=j.n) eq.rule z,triple (n:=j.n) (P:=a.frame) z] at hit
  exact (adjOnly (links j) k pitch arg.data.adjacent side).trans hit

end Loading

end
end Gacs.Paper.Frontier.WorkBand
