module

public import Gacs.Paper.Uniform.LiveRestCommon

/-! §§19–20. On any clean synchronous tiling storing live upper inputs, one funded literal program at every level puts the entire next narrow word in Util at one common physical time. It includes the selected Rand bit. No assertion about broad payload execution, full parity or damaged starts. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

open Seventeen Desk Desk.Wave
open scoped Template.Eval

open Frontier
variable {s : Level} {p : Plan} {m : ℕ} {v : Literal p m} {d : Seed s}
    {x i : ℤ} {y : Wave.Triple s} {t : ℕ}


def Settled (v : Literal p m) (d : Seed s) (u : UpperRow s) :=
  ∀ x, Turn.seat s.next x = 0 →
    (fun j : Draw.Strip s => (d.memo v x (Rest.common s.next) j.val).narrow 2) =
      Desk.narrow (s:=s.next) (a:=slots Access.fixed s.next)
        (d.coins (Draw.first p s.next) x, Table.output (machine v) (task (triple u x)))

theorem settles (codec : p.codec = wires) (mode : p.mode = .guarded)
    (fund : ∀ y : Wave.Triple s, Funded v (task y))
    {u : UpperRow s} {paint : Bool} (ok : honest u paint) (coins : ℕ → ℤ → Bool) (wide : Extra s) :
    Settled v (seed u paint coins wide) u := by
  have g := allRead v u paint coins wide codec mode fund ok
  have h : Colonies v (seed u paint coins wide) := fun k b => ⟨triple u k,g k b⟩
  exact fun k b => Rest.simultaneous h codec mode (g k b)

theorem firstFinish (setup : ℕ) (c : ℝ) (hc : 1 < c)
    (K : ℕ) (positive : 2^19 ≤ K) (cutoff : ℕ) :
    ∃ g : Eleven.Layout, Lift21.Margins c g ∧ g.K = K ∧ g.h = 129 ∧ cutoff ≤ g.R ∧
      ∀ n (u : UpperRow ⟨g,n⟩), ∀ paint, honest u paint →
        ∀ coins wide, Operates (literal setup 128) u paint coins wide ∧
          Held (literal setup 128) (seed u paint coins wide) u ∧
          Settled (literal setup 128) (seed u paint coins wide) u := by
  obtain ⟨g,a,b,h,l,w⟩ := sized setup c hc K positive cutoff
  refine ⟨g,a,b,h,l,?_⟩
  intro n u paint ok coins wide
  exact ⟨operates (literal setup 128) u paint coins wide rfl rfl (w n) ok,
    holds rfl rfl (w n) ok coins wide,settles rfl rfl (w n) ok coins wide⟩

end
end Gacs.Paper.Uniform.Live.Systematic
