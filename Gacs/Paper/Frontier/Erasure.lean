module

public import Gacs.Paper.Frontier.Contact

/-! G → E. Real loss reads give the initiating physical cell, including signed nonadjacency, from the concrete rule. Charge wide guards on the whole attacker region. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

open Fifteen
namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)

variable {j} {x : ℤ} {t v : Time}

/-- The actual input, with its decision time and produced
center. The side flags are never freely chosen. -/
def Loss.read (b : j.Loss x v) :=
  ∃ u, b.prior < u ∧ u+j.M.P.lower/4 ≤ v ∧ v < u+j.M.P.upper ∧
    j.h b.y u = j.h b.y b.prior ∧
    Ten.produced j.M.L j.M.Tr (p.inputs j.n (atTime j.h u) b.y) (j.h b.y v)

theorem Loss.observation (b : j.Loss x v) (g : Fourteen.guard j.M j.h b.y v true) : b.read :=
  Fourteen.observation j.ok.2 j.ground.regular.right j.ground.regular.finite b.stamp
    b.event b.old g

/-- The whole region up to four body lengths away, including
each nonadjacent attacker, fits in the seven-body budget, even
on the wider side of the directed §10 damage test. -/
theorem pre_guard {a u : Time} {y : ℤ} (m : a < v+look p.base.plan j.n)
    (l : v ≤ u+2*j.M.P.upper) (k : u ≤ t) (g : safe j.w j.n x a t (9*B p.base.plan.R j.n))
    (loc : |y-x| ≤ 4*(j.M.B:ℤ)) : Fourteen.guard j.M j.h y u true := by
  apply Fourteen.cover
  rintro w f h ⟨z,pos,bad⟩
  have r := Ten.in_I.mp pos
  simp only [ite_true] at r
  have loc₀ := abs_le.mp loc
  have z₀ : |z-x| ≤ 9*(j.M.B:ℤ) := by rw [abs_le]; omega
  have dt : a < w+look p.base.plan j.n+6*j.M.P.upper := by
    have s := add_lt_add_left f (2*j.M.P.upper)
    exact (m.trans (add_lt_add_left (l.trans_lt s) _)).trans_eq (by ring)
  apply g z z₀ w (h.trans (add_le_add_left k _)) dt
  rw [← j.ok.1.2]
  exact (Ten.damage_iff _ _ z w).mpr bad

theorem safe_guard {a u : Time} {y : ℤ} (m : a < v+look p.base.plan j.n)
    (l : v ≤ u) (k : u ≤ t) (g : safe j.w j.n x a t (9*B p.base.plan.R j.n))
    (loc : |y-x| ≤ 4*(j.M.B:ℤ)) : Fourteen.guard j.M j.h y u true :=
  pre_guard m (l.trans le_self_add) k g loc

/-- Every tile loss has a genuine physical read. The exceptional
right sliver of the previous four-body guard is now covered. -/
theorem Loss.cover (b : j.Loss x v) {a : Time} (m : a < v+look p.base.plan j.n)
    (l : v ≤ t) (g : safe j.w j.n x a t (9*B p.base.plan.R j.n)) : b.read :=
  b.observation (safe_guard m le_rfl l g (by have := b.near; omega))

/-- Suppressing all read-side evidence except the selected
position would lose the nonadjacency needed in (21.4). -/
structure Removal (b : j.Loss x v) where
  when : Time
  dir : Bool
  source : ℤ
  time : b.prior < when ∧ when+j.M.P.lower/4 ≤ v ∧ v < when+j.M.P.upper
  wrote : Ten.produced j.M.L j.M.Tr (p.inputs j.n (atTime j.h when) b.y) (j.h b.y v)
  fromSide : Ten.neighbor j.M.L j.M.B (atTime j.h when) b.y dir source
  latent : (j.cell (j.h b.y when)).2.kind = .latent
  marked : (j.cell (j.h b.y when)).2.death.dying = true
  paid : Control.able (j.cell (j.h source when)).2 dir
  /-- Off the grid of the sender, or of another color above the bottom. -/
  missed : ¬(source = Ten.shift b.y dir j.M.B ∧
    (j.s.n = 0 ∨ (j.cell (j.h source when)).2.core.val.color = (j.cell (j.h b.y when)).2.core.val.color))

/-- The exact controller can erase an occupant only if a
live, nonadjacent source was actually read. The fresh result
write cannot turn a present output into a hole. -/
theorem Loss.removal (b : j.Loss x v) (r : b.read) : Nonempty (Removal b) := by
  obtain ⟨u,d,f,w,e,l⟩ := r
  obtain ⟨a,h⟩ := p.applied j.n _ _ l (p.contact j.n _ _ l.1)
  have old : j.M.L.present (j.h b.y u) := by rw [e]; exact b.old
  have k : (p.cell j.n (j.h b.y v)).2.kind = .vac :=
    by_contradiction (fun d => b.gone ((p.present _ _).mpr d))
  rw [h,Control.put_kind] at k
  obtain ⟨dorm,mark,o,n,s⟩ := Control.licensed _ ((p.present j.n _).mp old) k
  let m := atTime j.h u
  change Control.able (p.cell j.n (Ten.port j.M.L j.M.B m b.y o).1).2 o at s
  change (Ten.port j.M.L j.M.B m b.y o).2 = false at n
  by_cases r : ∃ y, Ten.neighbor j.M.L j.M.B m b.y o y
  · have v₀ : Ten.port j.M.L j.M.B m b.y o =
        (m r.choose,decide (r.choose = Ten.shift b.y o j.M.B ∧ j.M.L.fits (m b.y) (m r.choose))) := by
      rw [Ten.port,dite_eq_left r]
    rw [v₀] at s n
    exact ⟨⟨u,o,r.choose,⟨d,f,w⟩,l,r.choose_spec,dorm,mark,s,fun q => of_decide_eq_false n ⟨q.1,
      q.2.elim (fun low => p.fits_low low dorm _) (fun c => p.fits_ink j.n c.symm)⟩⟩⟩
  rw [Ten.port_of_absent _ r] at s
  have eq : p.cell j.n j.M.L.vacancy.vac = Control.vac j.s := p.peeks j.n
  exact (s.1.1 (congrArg (fun a => a.2.kind) eq)).elim

end Stage

end
end Gacs.Paper.Frontier
