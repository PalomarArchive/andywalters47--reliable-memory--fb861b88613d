module

public import Gacs.Paper.S17.ShoulderLayer

/-! §14.22 → §17.2. The residual old Decaying flag is seen only immediately downstream of a higher load. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

namespace Solid
variable (h : j.Solid x a b)
include h

/-- By two upper periods of continuous support, the timer is fully
reset or the last active service read saw a strictly higher port. If
the flag remains, that read saw a strictly higher port. -/
theorem flag (g : k < j.s.Q) (room : a+2*j.s.high ≤ t) (end₁ : t ≤ b) :
    let y := Nineteen.place j.s x k
    (j.fields.delay (j.h y t) = loaded markDelay ∨
      ∃ w, a ≤ w ∧ w < t ∧ t < w+2*j.s.high ∧ Fourteen.higher (readAt j.fields y w)) ∧
    ((j.fields.repair (j.h y t)).decaying = true →
      ∃ w, a ≤ w ∧ w < t ∧ t < w+2*j.s.high ∧ Fourteen.higher (readAt j.fields y w)) := by
  let y := Nineteen.place j.s x k
  have r := (h.run g).until (le_self_add.trans room) end₁
  obtain ⟨w,e,d,z,auth⟩ := r.latest room
  obtain ⟨_,_,real,p⟩ := j.clearClock.update _ _ auth (r.active ⟨e,d.le⟩)
    (r.active ⟨r.first,le_rfl⟩)
  rw [real ⟨atTime j.h w,y,rfl⟩] at p
  have out := congrArg (fun u => (u.2.1,u.2.2.1)) p
  change (repairControl (readAt j.fields y w) (j.fields.delay (j.h y w))).2 =
    ((j.fields.repair (j.h y t)).decaying,j.fields.delay (j.h y t)) at out
  have quiet := h.covered g ⟨e,d.le.trans end₁⟩
  by_cases hi : Fourteen.higher (readAt j.fields y w)
  · exact ⟨.inr ⟨w,e,d,z,hi⟩,fun _ => ⟨w,e,d,z,hi⟩⟩
  rw [clear_mark _ _ quiet hi] at out
  exact ⟨.inl (congrArg Prod.snd out).symm,fun hp => False.elim
    (Bool.noConfusion ((congrArg Prod.fst out).trans hp))⟩

/-- The complete numerical price includes the two extra dwells for
the Decaying flag after the forty-three reductions of Healing. -/
theorem reset (inside : recessed j.s 44 k) (room : a+800000000000*j.s.high ≤ t)
    (end₁ : t ≤ b) :
    let y := Nineteen.place j.s x k
    (j.fields.repair (j.h y t)).healing.val = 0 ∧
    (j.fields.repair (j.h y t)).decaying = false ∧ j.fields.delay (j.h y t) = loaded markDelay := by
  have rate : (healSpan:Time)*tau (Control.releaseDelay+1) j.s.high+2*j.s.high ≤
      800000000000*j.s.high := by
    change (43:Time)*((((18195485089:ℕ):Time)+1) * j.s.high)+2*j.s.high ≤ _
    norm_num
    rw [←mul_assoc,←add_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have budget : a+(healSpan:Time)*tau (Control.releaseDelay+1) j.s.high+2*j.s.high ≤ t := by
    rw [add_assoc]; exact (add_le_add_right rate _).trans room
  have on : recessed j.s healSpan k := by
    unfold recessed at *
    change 43 ≤ k ∧ k+43 < _
    omega
  have low := h.layers healSpan le_rfl on (le_self_add.trans budget) end₁
  rw [Nat.sub_self] at low
  obtain ⟨fresh,test⟩ := h.flag (k:=k) (by unfold recessed at inside; omega)
    ((add_le_add_left le_self_add _).trans budget) end₁
  suffices calm : ¬∃ w, a ≤ w ∧ w < t ∧ t < w+2*j.s.high ∧
      Fourteen.higher (readAt j.fields (Nineteen.place j.s x k) w) by
    exact ⟨Nat.eq_zero_of_le_zero low,Bool.eq_false_iff.mpr (fun damaged => calm (test damaged)),
      fresh.resolve_right calm⟩
  rintro ⟨w,early,lt,last,r,more⟩
  have after := le_of_add_le_add_right (budget.trans last.le)
  have seen := h.bound_ports (n:=healSpan) inside ⟨early,lt.le.trans end₁⟩
    (fun _ g => h.layers healSpan le_rfl g after (lt.le.trans end₁)) r
  rw [Nat.sub_self] at seen
  exact more.2.not_ge (seen.trans (Nat.zero_le _))
end Solid
end Stage

end
end Gacs.Paper.Frontier
