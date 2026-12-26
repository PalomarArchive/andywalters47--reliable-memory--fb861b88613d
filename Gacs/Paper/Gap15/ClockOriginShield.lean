module

public import Gacs.Paper.Gap15.ClockOriginLaunch

/-! G · §19.5 → §20.2. Even an interruption at the capture itself leaves an interior band with a four-thousand-width age reserve throughout the recovery window. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m : ℕ} {i j : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


variable {w : Time}


open Gap15 Fifteen

def shielded (w : Time) (i : ℕ) :=
  ∀ t ∈ Set.Icc w (w+62000000*j.s.high),
    j.Strip e.y i 100000000 t ∧ j.openAge e.y i t

theorem shield (f : Gap15.funded j.s) (room : 400000000 ≤ j.s.plan.R)
    (cost : 3*j.s.high ≤ w) (fresh : e.freshRow w)
    (paid : j.protectedBand e.y e.a (leadIn j.s w) e.v)
    (stop : w+62000000*j.s.high ≤ e.v) : ∃ i, Core j.s i ∧ e.shielded w i := by
  obtain ⟨i,core,guard⟩ := e.refuge paid room
  have clean : j.cleanStrip e.y i 1000000000 (seedAt j.s w) (w+62000000*j.s.high) :=
    guard.sub le_rfl le_rfl stop
  have start : seedAt j.s w ≤ w := le_self_add.trans (seed_date cost).le
  have safe := reserve_cone (m:=100000000) (n:=900000000) f core.space (seed_date cost).le
    (fun t h => ⟨(fresh t h).1,fun k z => e.freshWide room fresh h
      (Nat.lt_of_succ_lt (around.inner core.space z).2)⟩)
    clean le_self_add (add_le_add le_rfl (retained_width j.s))
  have self : around i 0 i := ⟨le_rfl,le_rfl⟩
  have old := fresh w ⟨start,le_rfl⟩
  have young := core.young old.1 old.2
  refine ⟨i,core,?_⟩
  intro t h
  have ok := safe _ ⟨start.trans h.1,h.2⟩
  refine ⟨ok.1,?_⟩
  have mid {v : Time} (g : v ∈ Set.Icc w t) := safe v ⟨start.trans g.1,g.2.trans h.2⟩
  have run : MemberRun j.A (Nineteen.place j.s e.y i) w t :=
    ⟨j.ground,h.1,fun _ g => (mid g).1.life i (self.weaken (by decide)),
      fun v g => clean i (self.weaken (by decide)) v ⟨start.trans g.1,g.2.trans h.2⟩⟩
  have gain := j.body_drift (n:=62000000) run (by rw [Nat.cast_ofNat]; exact h.2)
    (fun _ g => (Nat.le_add_right _ _).trans_lt ((mid g).2 i (self.weaken (by decide))))
  change (stateRow j.r j.h e.y t i).age.val ≤
    (stateRow j.r j.h e.y w i).age.val + 2*62000000+2 at gain
  have q := fresh_charge (j:=j) room
  have sz := core.size
  unfold openAge
  omega

end Stage.Pending

end
end Gacs.Paper.Frontier
