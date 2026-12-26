module

public import Gacs.Paper.Uniform.LiveRecoverPoint

/-! §19.5. Sixteen single-bit orders at each address implement the valid-record copy, clean vacancy and idle fallback. Even a malformed record preserves the supplied utility and draw. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Test
open Gacs.Strong (Word)
open Twelve Parity
variable {H s i j t a n u m b k r l : ℕ} {x : Parity.Trace}
set_option synthInstance.maxSize 1024

namespace Point
local instance : NeZero Slot.boxes := ⟨by decide⟩

def patch (d : Addr) (control blank idle : Bool) : Code :=
  [(115,.fill true),(116,.xor 115 113),(117,.and 112 116),
   (118,.and 112 113),(119,.and 118 114),(120,.xor 115 117),
   (121,.xor 115 119),(122,.fill blank),
   (123,if control then .fill idle else .read 96),
   (124,.and 119 122),(125,.and 121 123),(126,.xor 124 125),
   (127,.and 120 126),(116,.and 117 96),(118,.xor 116 127),(d,.read 118)]

def mix (control blank idle good vac noDraw raw : Bool) :=
  if good && !vac then raw else if good && vac && noDraw then blank
  else if control then idle else raw

theorem switches (blank spare yes no a : Bool) :
    ((yes && a) ^^ ((!yes) && ((no && blank) ^^ ((!no) && spare)))) =
      (if yes then a else if no then blank else spare) := by
  cases yes <;> cases no <;> simp

set_option maxRecDepth 2800 in
theorem selected (d : Addr) (ctl blank latent : Bool) (v : Memory) :
    ((patch d ctl blank latent).foldl evaluate v) d =
      mix ctl blank latent (v 112) (v 113) (v 114) (v 96) := by
  let choice := v 112 && !v 113
  let wipe := v 112 && v 113 && v 114
  have sw := switches blank (if ctl then latent else v 96) choice wipe (v 96)
  change _ = (if choice then v 96 else if wipe then blank else if ctl then latent else v 96)
  rw [← sw]
  simp only [patch,List.foldl_cons,List.foldl_nil,evaluate,ite_true]
  cases ctl <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    simp only [choice,← Bool.true_xor] <;> rfl

def sweep (d : Addr) (D : ℕ) (blank idle : Line) : Job :=
  program (fun i => patch d (decide (i<D)) (blank i) (idle i))

theorem writtenOut {d : Addr} {D : ℕ} {blank idle : Line}
    (p : Plays H x t 16 (sweep d D blank idle)) (e : i < H) :
    x (t+16) i d.val = mix (decide (i<D)) (blank i) (idle i)
      (x t i 112) (x t i 113) (x t i 114) (x t i 96) := by
  have q := executes (c := fun j => patch d (decide (j<D)) (blank j) (idle j)) p e rfl
  exact (congrFun q d).trans (selected d _ _ _ _)

end Point

end Gacs.Paper.Uniform.Live.Recover.Test

