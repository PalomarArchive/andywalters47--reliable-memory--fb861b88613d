module

public import Gacs.Paper.Frontier.Named

/-! §19.5 → L. A fixed choice for the first eleven fields of Frontier. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Assembly
open Eleven SelfOrg Twelve Nineteen Twenty Gacs.Paper.Uniform
open Live
open scoped Classical
noncomputable section

/-- The displayed color for a design given by an equation, so that no kernel unfolds the machine. -/
theorem hue_at {p : Access.Plan} {v : Access.Literal p 128} {K : ℕ} {g : Goal} (x : Sized g K v) {r : Design}
    (e : r = x.design) (n : ℕ) (t : (r.wire n).header.Data) (a : ∀ i, ((r.wire n).payload i).Data) :
    ((r.floor (n+1)).display ((r.reader n).tracks.pack t a)).color 0 = (r.wire n).hue t := by
  subst e
  exact x.hue n t a

theorem hue_all {p : Access.Plan} {v : Access.Literal p 128} {K : ℕ} (x : ∀ g, Sized g K v) {r : Goal → Design}
    (e : ∀ g, r g = (x g).design) (g : Goal) (n : ℕ) (t : ((r g).wire n).header.Data)
    (a : ∀ i, (((r g).wire n).payload i).Data) :
    (((r g).floor (n+1)).display (((r g).reader n).tracks.pack t a)).color 0 = ((r g).wire n).hue t :=
  hue_at (x g) (e g) n t a

/-- The chosen designs, under a name. -/
@[reducible] def designs {p : Access.Plan} {v : Access.Literal p 128} {K : ℕ} (pick : ∀ g, Sized g K v) (g : Goal) : Design :=
  (pick g).design

/-- The program is fixed before choosing a layout for each exponent.
Each numerical witness is chosen once, for all levels, histories and
perturbations. No assumption about the success of a work period enters
this construction. -/
def install {p : Access.Plan} (v : Access.Literal p 128) (K : ℕ) (pos : 2^19 ≤ K)
    (pick : ∀ g, Sized g K v := fun g => build g K pos v) :
    Installation where
  design := designs pick
  instructions g := (pick g).text
  resources g := ((pick g).front (pick g).cable).1
  large g := ((pick g).front (pick g).cable).2.1
  enough g := ((pick g).front (pick g).cable).2.2.1
  room g := ((pick g).front (pick g).cable).2.2.2.1
  fixed g := ((pick g).front (pick g).cable).2.2.2.2.1
  funds g := ((pick g).front (pick g).cable).2.2.2.2.2
  stores g := (pick g).stores
  random g := (pick g).random
  hue := hue_all (r:=designs pick) pick (fun _ => rfl)

/-- This particular program includes the stripe parity gates and the
305Q setup allowance. Its input side still uses direct systematic bits.
K = 2^19 suffices here for installation alone. -/
def parity : Installation :=
  install (Parity.Syntax.literal 305 128) (2^19) le_rfl

end
end Gacs.Paper.Frontier.Assembly
