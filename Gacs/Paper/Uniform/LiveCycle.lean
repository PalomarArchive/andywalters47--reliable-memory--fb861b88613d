module

public import Gacs.Paper.Uniform.LiveTriples

/-! G and I → F. One fixed systematic program and one infinite
layout. Through the first Finish the control tiling stays full.
All live-neighbor command jobs and result latches use the original
upper symbols without assuming any alignments of post boxes or
reads. This is a clean tiled start, not the latent start of 3.1. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

open Seventeen Desk Desk.Wave
open scoped Template.Eval

open Frontier

def occupants (s : Level) (b f : ℤ → Bool) : UpperRow s :=
  fun x => (f x,(Turn.tiled s.next.next (b x) x).2,fun _ => false)

theorem nonempty (s : Level) (b : Bool) (f : ℤ → Bool) : honest (occupants s (fun _ => b) f) b :=
  fun _ _ => ⟨by change Kind.member.live; decide,rfl⟩

theorem allLevels (setup : ℕ) (c : ℝ) (hc : 1 < c)
    (K : ℕ) (positive : 2^19 ≤ K) (cutoff : ℕ) :
    ∃ g : Eleven.Layout, Lift21.Margins c g ∧ g.K = K ∧ g.h = 129 ∧ cutoff ≤ g.R ∧
      ∀ n (u : UpperRow ⟨g,n⟩), ∀ paint, honest u paint →
        ∀ coins wide, Operates (literal setup 128) u paint coins wide := by
  obtain ⟨g,a,b,h,r,w⟩ := sized setup c hc K positive cutoff
  exact ⟨g,a,b,h,r,fun n u paint hu coins wide =>
    operates (literal setup 128) u paint coins wide rfl rfl (w n) hu⟩


end
end Gacs.Paper.Uniform.Live.Systematic
