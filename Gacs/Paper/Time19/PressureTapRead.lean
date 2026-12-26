module

public import Gacs.Paper.Time19.PressureTapHeld

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g}
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}

theorem writesTap (mid : i.val = center e.j.s) (old : stands e c i u)
    (now : stands e c i t) (read : Follows (atCol e.j c i.val u) (col e.j c i.val t))
    (change : flag e c i u ≠ flag e c i t) : tap e c i u := by
  let v := atCol e.j c i.val u
  have kind : v.center.2.sprout.kind = .germ := old.on
  have pos : v.center.2.sprout.addr.val = center e.j.s := old.addr.trans mid
  have eq : flag e c i t = dominantStep v := (readout read old.on now.on).2.2.2
  rw [dominantStep,ite_eq_right (not_not.mpr kind),ite_eq_left pos] at eq
  split at eq
  · rename_i h
    exact ⟨old,h.1,h.2.1⟩
  exact (change eq.symm).elim

theorem tapRead (seed : Seeded) (cap : b ≤ e.stop) (clear : steady e c b)
    (mid : i.val = center e.j.s) (early : t ≤ b) (st : stands e c i t)
    (diff : flag e c i t ≠ flag e c i b) :
    ∃ u ≤ b, tap e c i u ∧
      (t ≤ u ∨ e.j.h (body e.j c i.val) u = e.j.h (body e.j c i.val) t) ∧
      cooling (datedAge e c i u) (col e.j c i.val u).core.val.stageEnd.val (col e.j c i.val b) := by
  suffices ∀ n : ℕ, ∀ v : Time, ⌊v⌋₊ = n → t ≤ v → v ≤ b → flag e c i t ≠ flag e c i v →
      ∃ u ≤ b, tap e c i u ∧
      (t ≤ u ∨ e.j.h (body e.j c i.val) u = e.j.h (body e.j c i.val) t) ∧
      cooling (datedAge e c i u) (col e.j c i.val u).core.val.stageEnd.val (col e.j c i.val b) from
      this _ b rfl early le_rfl diff
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v date lo hi changed
    have later := clear.stay seed cap st lo hi
    obtain ⟨q,older,lag,_,read,hist⟩ := previous (seed g e.j) (clear i v hi later).1
      (hi.trans cap) later.on
    have gap := hist.either
    have before := (le_self_add.trans lag).trans hi
    have done (was : stands e c i q)
        (same : flag e c i t = flag e c i q) : tap e c i q :=
      writesTap mid was later read (same.symm.trans_ne changed)
    rcases le_total t q with low|last
    · by_cases same : flag e c i t = flag e c i q
      · have pay := done (clear.stay seed cap st low before) same
        exact ⟨q,before,pay,.inl low,coolThrough seed cap clear later hi
          (pay.cool seed (before.trans cap) (clear.earlier before) later read)⟩
      exact ih _ (older.trans_eq date) q rfl low before same
    have eq := (gap t ⟨last,lo⟩).resolve_right fun eq => changed (flag.eq eq)
    have pay := done (hist.atRead later st eq) (flag.eq eq)
    exact ⟨q,before,pay,.inr eq.symm,coolThrough seed cap clear later hi
      (pay.cool seed (before.trans cap) (clear.earlier before) later read)⟩

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
