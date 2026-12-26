module

public import Gacs.Paper.Time19.Activation
public import Gacs.Paper.Time19.Strategy

/-! A genuine first visit, on the same history and without a
starting germ assumption. No use of the success of the pursuit. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Lift21
open scoped Classical Control
noncomputable section

variable {p : Design} {δ : ℝ} {j : Stage p δ} {x y : ℤ} {t u v : Time}

theorem positive.incoming (g : positive j y t) (nearby : near p.plan j.n x y)
    (early : t ≤ openAt p.plan j.n 0) : incoming p j.n x j.w ⌊t⌋₊ y := by
  have e : j.h y t = j.h y ⌊t⌋₊ := Nineteen.grid p.qread j.w j.n y t
  unfold positive Stage.data at g
  rw [e] at g
  have occ : (j.cell (j.h y ⌊t⌋₊)).2.kind ≠ .vac := by rw [g.1];decide
  exact ⟨⟨nearby.1,nearby.2,(Nat.floor_le zero_le).trans early⟩,
    (p.present _ _).mpr occ,g⟩

theorem firstVisit (init : j.startBirth) (a : LocalInput j.trial p.orbit j.n x j.w)
    (e : seed j.trial p.orbit j.n x j.w y) :
    ∃ k y, incoming p j.n x j.w k y := by
  have on := ((j.display).mp e.2.2).1
  have b : 23*B p.plan.R j.n ≤ B p.plan.R (j.n+1) := (Eleven.step p.plan.large j.n).bigW
  have v := (scales_pos p.plan.large j.n).1
  have l := e.1
  have r : y + (B p.plan.R j.n : ℤ) ≤ x+2*(B p.plan.R (j.n+1):ℤ) := e.2.1
  have nearSeed : near p.plan j.n x y := by
    unfold near big
    omega
  obtain ⟨t,early,d|⟨u,o,g,q⟩⟩ := activated init a nearSeed.inside on
  · exact ⟨_,_,d.incoming nearSeed early⟩
  have small : near p.plan j.n x (Ten.shift y u j.M.B) := by
    change near p.plan j.n x (Ten.shift y u (B p.plan.R j.n))
    unfold near big Ten.shift
    split <;> omega
  obtain ⟨z,byThen,h⟩ := bidEarlier init a small.inside early o g q
  exact ⟨_,_,h.incoming small (byThen.trans early)⟩

theorem earlyGerm : EarlyGerm := by
  intro init g m n x p w h e
  let j : Stage p g.val := ⟨m,n,w,h.1.init,h.1.level⟩
  obtain ⟨y,d⟩ := e
  exact firstVisit (j:=j) (init g j) h.1 d

theorem initialWith (init : Seeded) :
    ∀ g (m : Trial (installed g).base g.val) (n : ℕ) (x : ℤ),
    let p := installed g
    let y := strategy g m n x
    ∀ w ∈ Lift21.pending m p.orbit n x, (∃ z, seed m p.orbit n x w z) →
      ∃ z, y.tag w 0 z ∧ z.date ≤ openAt p.plan n 0 :=
  initialOf (earlyGerm init)

theorem strategyPaid (init : Seeded) : Paid strategy := paidWith (earlyGerm init)

end
end Gacs.Paper.Frontier.Time19.Chase
