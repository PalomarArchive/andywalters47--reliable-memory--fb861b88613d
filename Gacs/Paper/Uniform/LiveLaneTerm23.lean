module

public import Gacs.Paper.Uniform.LiveTapTerm23
public import Gacs.Paper.Uniform.LiveRadio

@[expose] public section

/- Eight transports for arbitrary edits, then the Pace edits. -/
namespace Gacs.Paper.Uniform.Live.Fit23
open Twelve Template Access Pace23
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000

variable {m : ℕ}

def eight (u : Bool → Bool → Field → Mutation) : Orders :=
  (u true true .pay).write true true .pay ((u true true .util).write true true .util
  ((u true false .pay).write true false .pay ((u true false .util).write true false .util
  ((u false true .pay).write false true .pay ((u false true .util).write false true .util
  ((u false false .pay).write false false .pay ((u false false .util).write false false .util {})))))))

def eightF {u : Bool → Bool → Field → Sample → Mutation} (e : ∀ k l f, Action m 118 (u k l f)) :
    Wiring m 136 (fun x => eight (fun k l f => u k l f x)) :=
  let a := ((e false false .util).widen (n := 118)).transport false false .util (Wiring.clear (m := m) (d := 119))
  let b := ((e false false .pay).widen (n := 120)).transport false false .pay a
  let c := ((e false true .util).widen (n := 122)).transport false true .util b
  let d := ((e false true .pay).widen (n := 124)).transport false true .pay c
  let f := ((e true false .util).widen (n := 126)).transport true false .util d
  let g := ((e true false .pay).widen (n := 128)).transport true false .pay f
  let h := ((e true true .util).widen (n := 130)).transport true true .util g
  ((e true true .pay).widen (n := 132)).transport true true .pay h

theorem lanes_eight (s : Level) (v : Ten.Input View) : Deck23.lanes s v {} =
    eight (fun k l f => (Pace23.physical s (ports v View.card) k l).edit f) := by
  unfold Deck23.lanes eight
  generalize (fun k l => Pace23.physical s (ports v View.card) k l) = c
  simp only [List.foldl_cons,List.foldl_nil]

def lanesF (m : ℕ) : Wiring m 136 (fun x => Deck23.lanes x.s (V x) {}) :=
  (eightF (fun k l f => editF m k l f)).rename (fun x => (lanes_eight x.s (V x)).symm)

end
end Gacs.Paper.Uniform.Live.Fit23
