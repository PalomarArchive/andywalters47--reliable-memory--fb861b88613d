module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetChainEntry

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}


open Stage.RecoveryWindow


open Spread
variable {m : ℕ} {dir : Bool}


namespace Spine

variable {y : ℤ}

namespace Passage
open Seventeen.Locus

namespace Chain

theorem firm.flip (h : firm (g:=g) j o x D a v) :
    firm (g:=g) j o (near j.A x D) (!D) a v := by
  unfold firm at *
  rw [opposite_pitch,Bool.not_not]
  rcases h with ⟨hit,w,aw,late,l,r⟩|left|right
  · exact .inl ⟨opposite_contact.mpr hit,w,aw,late,r,l⟩
  · exact .inr (.inr left)
  exact .inr (.inl right)

theorem firm.here (h : firm (g:=g) j o x D a v) : belonging j.A o x v := by
  rcases h with ⟨_,w,_,late,l,_⟩|⟨u,w,e,_⟩|⟨u,w,e,r⟩
  · exact l _ ⟨le_self_add.trans late,le_rfl⟩
  · exact e.kept _ ⟨e.latest,le_rfl⟩
  rw [opposite_pitch] at r
  exact r _ ⟨e.prior.le.trans e.latest,le_rfl⟩

theorem grantEdge.contact (e : grantEdge (g:=g) j o x D a v)
    (L : Lane (g:=g) j o x a b) (R : Lane (g:=g) j o (near j.A x D) a b)
    (vb : v ≤ b) : j.contact x D v := by
  obtain ⟨u,w,gift,run⟩ := e
  exact grantLink L R vb gift ⟨gift.latest,le_rfl⟩ (fun _ h => (run _ h).2)

theorem firm.contact (h : firm (g:=g) j o x D a v)
    (L : Lane (g:=g) j o x a b) (R : Lane (g:=g) j o (near j.A x D) a b)
    (vb : v ≤ b) : j.contact x D v := by
  rcases h with old|left|right
  · exact old.1
  · exact left.contact L R vb
  exact opposite_contact.mp (right.contact R (by rwa [opposite_pitch]) vb)

theorem glue {P : Time → Prop}
    (l : ∀ z ∈ Set.Icc u v, P z) (r : ∀ z ∈ Set.Icc v t, P z) :
    ∀ z ∈ Set.Icc u t, P z := by
  intro z h
  exact (le_total z v).elim (fun k => l _ ⟨h.1,k⟩) (fun k => r _ ⟨k,h.2⟩)

theorem grantEdge.extend (e : grantEdge (g:=g) j o x D a u) (uv : u ≤ v)
    (l : ∀ z ∈ Set.Icc u v, belonging j.A o x z)
    (r : ∀ z ∈ Set.Icc u v, belonging j.A o (near j.A x D) z) :
    grantEdge (g:=g) j o x D a v := by
  obtain ⟨p,w,gift,run⟩ := e
  exact ⟨p,w,⟨gift.first,gift.read,gift.latest.trans uv,gift.early,
    gift.change,gift.grant,glue gift.kept l⟩,glue run r⟩

/-- Neither a retained ordinary pair nor either orientation of a
living parent and child can lose a counted link. -/
theorem firm.extend (e : firm (g:=g) j o x D a u)
    (L : Lane (g:=g) j o x a b) (R : Lane (g:=g) j o (near j.A x D) a b)
    (uv : u ≤ v) (vb : v ≤ b) (l : ∀ z ∈ Set.Icc u v, belonging j.A o x z)
    (r : ∀ z ∈ Set.Icc u v, belonging j.A o (near j.A x D) z) :
    firm (g:=g) j o x D a v := by
  rcases e with ⟨hit,w,aw,late,h,k⟩|left|right
  · have hold := glue h l
    have stay := glue k r
    have wv := (le_self_add.trans late).trans uv
    exact .inl ⟨Lasting.permanent (Sprout.funds j)
      (L.run aw wv vb (fun _ d => (hold _ d).2))
      (R.run aw wv vb (fun _ d => (stay _ d).2))
      ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans late)
      uv hit,w,aw,late.trans uv,hold,stay⟩
  · exact .inr (.inl (left.extend uv l r))
  exact .inr (.inr (right.extend uv r (by rwa [opposite_pitch])))

end Chain

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

