module

public import Gacs.Paper.Time19.PressureDonorAge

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

theorem birthClock : BirthClock := by
  intro seed g e c b cap clear i k r st h t first absent
  suffices ∀ n : ℕ, ∀ v : Time, ⌊v⌋₊ = n → t ≤ v → v ≤ b → stands e c i v →
      ∃ u ≤ v, t < u+e.j.s.high ∧ stands e c k u ∧ datedAge e c k u ≤ datedAge e c i v from
    this _ b rfl first le_rfl st
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v date start hi active
    obtain ⟨q,w,older,endAt,latest,same,_,hist,alive⟩ := switchView seed (hi.trans cap)
      (clear.earlier hi) active
    have intime := endAt.trans hi
    have inDay := latest.1.le.trans endAt
    have past := inDay.trans hi
    have after : t < w := lt_of_not_ge fun h =>
      absent (clear.stay seed cap alive h first)
    rcases previousKind latest.2.2.2 (((installed g).present _ _).mp latest.2.2.1) alive.on
      with old|born
    · have was : stands e c i q := hist.stood alive ⟨old,
        (congrArg Subtype.val (captured latest.2.2.2 old alive.on).1).symm.trans alive.addr⟩
      have first₁ : t ≤ q := le_of_not_gt fun bad =>
        absent (clear.stay seed cap was bad.le first)
      obtain ⟨u,low,price,own,age⟩ := ih _ (older.trans_eq date) q rfl first₁ past was
      exact ⟨u,low.trans inDay,price,own,age.trans
        (agesForward seed (hi.trans cap) (clear.earlier hi) was inDay)⟩
    obtain ⟨a,d,close,marked,age⟩ := donorAge seed (intime.trans cap) (clear.earlier intime)
      alive latest.2.2.2 born hist (st.offAt h)
    obtain ⟨rfl,rfl⟩ := h.forced (close.carry seed intime cap clear alive st)
    exact ⟨q,inDay,after.trans latest.2.1,marked,(age.symm.trans (datedAge.eq same.symm)).le⟩

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
