module

public import Gacs.Paper.Time19.PressureSprint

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

theorem shortMarch : ShortMarch := by
  intro seed g e c b cap clear i u early old span
  let y := body e.j c i.val
  let a := datedAge e c i u
  have space := (clear i u early old).1
  have held : e.j.fundedAt y u b (sprint a) := by
    apply Stage.pay_calls _ early _ ⟨old.on,.inl le_rfl⟩
      (fun _ _ h => h.1.trans_ne (by decide : Kind.germ ≠ .vac))
    · intro v lo hi _ w _ _ _ read n spent prior
      have count : n+1 < 40 := by
        apply Stage.budget40 (j:=e.j) span
        rw [Nat.cast_succ]
        exact spent.trans (add_le_add_left hi _)
      exact prior.step (by omega) read (clear.stay seed cap old lo.le hi).on
    exact fun _ _ hi => dayGuard e.waiting.1 space.inside
      (((hi.trans cap).trans e.time).trans le_self_add)
  obtain ⟨n,_,h,_⟩ := held
  exact h.2.elim (fun l => l.trans (Nat.le_succ _)) And.left

theorem agesForward (seed : Seeded) (cap : b ≤ e.stop) (clear : steady e c b)
    (st : stands e c i t) (early : t ≤ b) : datedAge e c i t ≤ datedAge e c i b := by
  suffices ∀ n : ℕ, ∀ v : Time, ⌊v⌋₊ = n → t ≤ v → v ≤ b →
      datedAge e c i t ≤ datedAge e c i v from this _ b rfl early le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v date lo hi
    have later := clear.stay seed cap st lo hi
    obtain ⟨q,older,lag,_,read,hist⟩ := previous (seed g e.j) (clear i v hi later).1
      (hi.trans cap) later.on
    have gap := hist.either
    have before := le_self_add.trans lag
    have advanced (old : stands e c i q) : datedAge e c i q ≤ datedAge e c i v := by
      have fd := advances (i:=sight e.j (body e.j c i.val) q) old.on
      rw [←(readout read old.on later.on).2.1] at fd
      exact fd
    rcases le_total t q with old|last
    · have was := clear.stay seed cap st old (before.trans hi)
      exact (ih _ (older.trans_eq date) q rfl old (before.trans hi)).trans (advanced was)
    rcases gap t ⟨last,lo⟩ with prev|same
    · unfold datedAge col Stage.data
      rw [prev]
      exact advanced (hist.atRead later st prev)
    unfold datedAge col Stage.data
    rw [same]

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
