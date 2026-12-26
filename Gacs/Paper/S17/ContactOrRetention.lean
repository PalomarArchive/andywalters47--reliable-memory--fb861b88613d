module

public import Gacs.Paper.S17.Flanks

/-! 17.2 → Crossing.steady and Frontier.exchange. Either two actual rooted lines already meet, all members have their legal addresses and persist through the sweep, or a specific nonmember age cut was read. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol ClearClock near loadAt)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {Y : Set ℤ} {j : Bool}
    {a b u v d t : Time} {f : Gap15.Fields A} {q n : ℕ} {w : Purging A}
variable {o : ℤ} {rim : Rims s} {i : ℕ}

namespace OldRow
variable (h : OldRow A o rim a) (r : RepairInterval A (rimSpace A o) a t) (p : Protocol f)
    (c : ClearClock f q) (cost : t < a+(q:Time)*A.M.P.lower) (life : LifeRules A p.kill)
include h r p c cost life

/-- The first paid return from the opposite side is itself a complete
healing date. No later permanence of the new link is needed here. -/
theorem already (ab : a ≤ b) (bt : b ≤ t) (contact : connectedNow A (rimSpace A o) a b) :
    addressed A o b := by
  obtain ⟨x,⟨i,iQ,e⟩,empty,both⟩ := contact
  subst x
  have gap := mt (h.visible i iQ).mpr empty
  have lhs := h.leftward r ab bt (i:=i) (by omega) (both false)
  have rhs := h.rightward r ab bt (i:=i) (by omega) (both true)
  have all : ∀ l, l < s.Q → member A (baseAt A o l) b := by
    intro l lq
    rcases lt_trichotomy l i with lt|eq|gt
    · exact (lhs l lt).1
    · subst l
      exact (both true).on.2
    cases l with
    | zero => omega
    | succ k => exact (rhs k (by omega) lq).1
  have data : ∀ l, l < s.Q → (row A o b l).kind = .member ∧ (row A o b l).addr.val = l :=
    fun l lq => ⟨all l lq,h.aligned r p c cost life lq ab bt (all _ lq)⟩
  refine ⟨⟨⟨?_,?_⟩,?_⟩,data⟩
  · intro l lq
    rw [(data _ lq).1]
    trivial
  · intro l lq
    rcases lt_or_ge l i with lt|le
    · exact (lhs l lt).2
    exact (rhs l le lq).2
  intro l lq
  rw [index,(data _ lq).2,Int.emod_eq_of_lt (by omega) (by omega)]

/-- The post-purge history only needs the old members retained through
the extra tail. An actual loss of a new member before d either gives
a fully addressed colony by t or forces the specified false cut. -/
theorem contact_or_retention (positive : positiveArms f) (fast : priorityKill f w)
    (time : d+11438*A.M.P.upper ≤ t) :
    falseCut A (rimSpace A o) a t ∨
    (∃ b ∈ Set.Icc a t, addressed A o b) ∨ Retained A o a d := by
  rcases r.retain_all p c cost positive life fast time with found|held
  · rcases r.double_root p c cost life found with cut|⟨b,ab,contact⟩
    · exact .inl cut
    exact .inr (.inl ⟨b,ab,h.already r p c cost life ab.1 ab.2 contact⟩)
  right
  right
  exact ⟨fun i iq b ab bd live y by₀ yd =>
    (held _ ⟨i,iq,rfl⟩ b ⟨ab,bd⟩ live).live _ ⟨by₀,yd⟩,
    fun _ iq _ ab bd => h.aligned r p c cost life iq ab (bd.trans (le_self_add.trans time))⟩

end OldRow

end
end Gacs.Paper.Seventeen
