module

public import Gacs.Paper.S19.Half
public import Gacs.Paper.S19.QuietStamp
public import Gacs.Paper.Frontier.Snapshot

/-! §16.4 → §20.2. Objective tests on the actual end of the occupied dwell, conditional only on underlying computational checks. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

namespace DateProof
variable {M : Ten.Rob L.S L.D}

/-- At a complete protected reading, the entire row agrees
with that at the last physical update of the colony. At least
one pitch must switch in the preceding upper dwell. -/
theorem full_candidate (reg : Regular L.L.vacancy s.B h)
    (same : M.L = L.L) (width : M.B = s.B) (large : M.P.upper = s.high)
    (pass : Fourteen.passed M h)
    (ready : reserve s L h x t) (m : members r h x t) :
    ∃ v ≤ t, t < v+s.high ∧ candidate r h x v := by
  obtain ⟨v,vt,event,held⟩ := finalStamp (s:=s) reg x t
  have pos : 0 < s.Q := by have := (stages s).1; omega
  have on : L.L.present (h x t) := by
    simpa only [Nineteen.place,Nat.cast_zero,zero_mul,add_zero] using (m.2.2 _ pos).1
  have paid := ready.recent same width large pass on (b:=v) (by
    simpa only [Nineteen.place,Nat.cast_zero,zero_mul,add_zero] using held 0 pos)
  exact ⟨v,vt,paid,event,ready.unhurt_before paid vt,
    (hold_members m (fun i k => held i k v le_rfl vt)).cohort⟩

/-- The expiry alternative at the end of the occupied
upper period requires a prolonged loss of the actual
single-period member domain on a wholly protected interval.
The last accepted snapshot may precede or meet the left edge. -/
theorem empty_half (reg : Regular L.L.vacancy s.B h)
    (same : M.L = L.L) (width : M.B = s.B) (large : M.P.upper = s.high)
    (pass : Fourteen.passed M h)
    (cover : guarded r h x a false)
    (start : a < b+2*s.next.high)
    (room : b+Nineteen.lookback s ≤ a+3*s.next.high)
    (lost : ∀ t ∈ Set.Ioc b (b+Nineteen.lookback s), ¬candidate r h x t) :
    ∃ c ∈ ({b,b+halfRead s}:Set Time), secured s L h x c ∧
      ∀ t, middleRead s c t → ¬members r h x t := by
  obtain ⟨c,choice,good⟩ := secured_half cover start room
  have lo : b ≤ c ∧ c+halfRead s ≤ b+Nineteen.lookback s := by
    rw [two_halves,←add_assoc]
    rcases choice with rfl|eq
    · exact ⟨le_rfl,le_self_add⟩
    rw [Set.mem_singleton_iff.mp eq]
    exact ⟨le_self_add,le_rfl⟩
  refine ⟨c,choice,good,?_⟩
  intro t window full
  obtain ⟨v,vt,k,m⟩ := full_candidate reg same width large pass (good.window window) full
  have low : b+s.high ≤ t :=
    (add_le_add lo.1 (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 56000020))).trans window.1
  have hi : v ≤ c+halfRead s := vt.trans (le_self_add.trans window.2)
  exact lost v ⟨lt_of_add_lt_add_right (low.trans_lt k),hi.trans lo.2⟩ m

end DateProof

end
end Gacs.Paper.Frontier
