module

public import Cont32.Frames

@[expose] public section

#carry Gacs.Paper.Frontier.Design.history Gacs.Paper.Frontier.Stage Gacs.Paper.Frontier.Stage.M Gacs.Paper.Frontier.Stage.h Gacs.Paper.Frontier.Stage.present
  Gacs.Paper.Nineteen.decoded Gacs.Paper.Frontier.Stage.startBirth
  Gacs.Paper.Frontier.Design.lev Gacs.Paper.Frontier.FirstHue.cap

/-! The first rows of the machine on a ground. -/
namespace Moved.Gacs.Paper.Frontier.Stage
open Cont32 _root_.Gacs.Paper _root_.Gacs.Paper.SelfOrg _root_.Gacs.Paper.Eleven _root_.Gacs.Paper.Frontier
open _root_.Gacs.Paper.Twelve _root_.Gacs.Paper.Thirteen _root_.Gacs.Paper.Nineteen _root_.Gacs.Paper.Seven
open scoped Classical
noncomputable section
variable (G : Ground) {p : Design} {d : ℝ}

theorem at_zero (m : SelfOrg.Trial G p.base d) (w : SelfOrg.Sample G p.base) (start : w ∈ SelfOrg.starts G m)
    (n : ℕ) (x : ℤ) :
    (p.cell n (Carried.Gacs.Paper.Frontier.Design.history G p n w x 0)).2.kind = .vac ∨
      Control.firstRead (p.cell n (Carried.Gacs.Paper.Frontier.Design.history G p n w x 0)).2 := by
  induction n generalizing x with
  | zero =>
    right
    have k : Carried.Gacs.Paper.Frontier.Design.history G p 0 w x 0 = (p.base.init m.msg,false) :=
      SelfOrg.mark_start G start x
    rw [k]
    change Control.firstRead (unpack p.low p.cells (p.seed m.msg)).2
    rw [_root_.Gacs.Paper.Frontier.unpack,Chip.seed,Seven.det_attach,round_trip]
    exact ⟨rfl,rfl,fun _ _ => (by decide : (loaded Gap15.growDelay).val ≠ 1)⟩
  | succ n ih =>
    left
    have h : ¬(Carried.Gacs.Paper.Nineteen.choices G (p.reader n) (Carried.Gacs.Paper.Frontier.Design.history G p n w) x ⌊(0:Time)⌋₊).Nonempty := by
      rintro ⟨z,v⟩
      obtain ⟨r,f⟩ := Finset.mem_filter.mp v
      have e : z = 0 := by simpa using r
      subst z
      have q := (f.2.2.2.2 0 (show 0 < (p.lev n).Q from by
        have := (stages (p.lev n)).1; omega)).2
      change (p.cell n (Carried.Gacs.Paper.Frontier.Design.history G p n w (Nineteen.place (p.lev n) x 0) ↑(0:ℕ))).2.kind = .member at q
      rw [Nat.cast_zero] at q
      rcases ih (Nineteen.place (p.lev n) x 0) with t|t
      · exact Kind.noConfusion (t.symm.trans q)
      exact Kind.noConfusion (t.1.symm.trans q)
    change (p.cell (n+1) (Carried.Gacs.Paper.Nineteen.decoded G (p.reader n) (Carried.Gacs.Paper.Frontier.Design.history G p n w) x 0)).2.kind = .vac
    unfold Carried.Gacs.Paper.Nineteen.decoded filterConflicts
    split
    · rfl
    unfold atTime Carried.Gacs.Paper.Nineteen.proposal
    split
    · rfl
    split
    · exact (h (by assumption)).elim
    rfl

variable {j : Carried.Gacs.Paper.Frontier.Stage G p d}

theorem bottom_occupied {x : ℤ} {u : Time} (low : j.n = 0) (h : u < (Carried.Gacs.Paper.Frontier.Stage.M G j).P.upper) :
    Carried.Gacs.Paper.Frontier.Stage.present G j x u := by
  refine Carried.Gacs.Paper.Frontier.Stage.rec (motive := fun j => j.n = 0 → u < (Carried.Gacs.Paper.Frontier.Stage.M G j).P.upper → Carried.Gacs.Paper.Frontier.Stage.present G j x u) (fun m n w k e low h => ?_) j low h
  change n = 0 at low
  subst n
  change u < ((Eleven.upper G p.plan.R 0 : ℕ) : Time) at h
  rw [Eleven.upper] at h
  change (Ten.mark G p.base.tr w x u).2 ≠ true
  intro bad
  exact Bool.false_ne_true ((G.early p.base.tr w x u h).symm.trans bad)

theorem noFirstPhysicalBirth (level : j.n = 0) (x : ℤ) (t : Time) (h : t ≤ (Carried.Gacs.Paper.Frontier.Stage.M G j).P.upper) :
    ¬ _root_.Gacs.Paper.Ten.birth (Carried.Gacs.Paper.Frontier.Stage.M G j).L (Carried.Gacs.Paper.Frontier.Stage.h G j) x t := by
  rintro ⟨_,y,⟨u,lt,still⟩,vac⟩
  obtain ⟨v,after,before⟩ := exists_between lt
  have old := still v after before
  rw [← old] at vac
  exact vac (bottom_occupied G (x := x) level (before.trans_le h))

end
end Moved.Gacs.Paper.Frontier.Stage

namespace Moved.Gacs.Paper.Frontier
open Cont32 _root_.Gacs.Paper _root_.Gacs.Paper.SelfOrg _root_.Gacs.Paper.Eleven _root_.Gacs.Paper.Frontier
noncomputable section
variable (G : Ground) (f : Layout) (n : ℕ)

theorem Cradle.Splice.startupCap : (Carried.Gacs.Paper.SelfOrg.start G f n:Time) < ((3000+1:ℕ):Time)*Eleven.lower G f.R n := by
  have h := (Carried.Gacs.Paper.SelfOrg.rise_bounds G f n).2
  have p := (Eleven.scales_pos G f.large n).2.1
  have r := Eleven.Layout.tight G f n
  cases n with
  | zero =>
    have : (0:ℕ) < (3000+1) * Eleven.lower G f.R 0 := by positivity
    simpa [Carried.Gacs.Paper.SelfOrg.start,Carried.Gacs.Paper.SelfOrg.rise] using (by exact_mod_cast this : (0:Time) < ((3000+1) * Eleven.lower G f.R 0 : ℕ))
  | succ n => exact Carried.Gacs.Paper.Frontier.FirstHue.cap G f n
end
end Moved.Gacs.Paper.Frontier
