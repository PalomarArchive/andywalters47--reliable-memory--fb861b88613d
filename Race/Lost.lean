module

public import Race.Near

/-! §21.9. The first loss of a home: its date, and how long the center stands after it. -/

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
variable {g : Goal} {e : Round g} {c : ℤ} {i k l m : Address e.j.s} {r : Bool} {a b t u v w T : Time}

theorem Cut.later {n : ℕ} (h : Cut e c r n a T) (ab : a ≤ b) (room : b + e.j.s.high ≤ T) : Cut e c r n b T :=
  ⟨room,fun t ht => h.prior t ⟨ab.trans ht.1,ht.2⟩,h.gone⟩

/-- The home L is whole up to the date n and not at n+1. A cell at distance D is lost then, and the center, which stands
up to w, is gone within D timers. -/
structure Falls (L : Life e) (n D : ℕ) (w : Time) : Prop where
  whole : ∀ s : Time, s < (↑(n+1):Time) → L.sound s
  gone : ¬L.sound (↑(n+1):Time)
  cell : ∀ s : Time, (↑(n+1):Time) ≤ s + 2*e.j.s.high → s < (↑(n+1):Time) → ∃ i, dist e.j i = D ∧ stands L.round L.c i s
  soon : w ≤ (↑(n+1):Time) + (D:Time)*drain e.j.s
  born : w < (↑(n+1):Time) ∨ (L.b:Time) + 4096*(D:Time)*e.j.s.high ≤ (↑(n+1):Time)

theorem nextGuard (L : Life e) (i : Address e.j.s) (z : ℤ) (h : |z-body e.j L.c i.val| ≤ 2*(e.j.M.B:ℤ)) :
    coreGuard (installed g).plan e.j.n e.x z := by
  have wide : 23*(e.j.M.B:ℤ) ≤ big (installed g).plan e.j.n := by
    exact_mod_cast (Eleven.step (installed g).plan.large e.j.n).bigW
  have space := L.home i
  unfold near at space
  rw [abs_le] at h
  rw [coreGuard,abs_le]
  omega

namespace Life
variable {L : Life e}

/-- Cells of a whole home are seen only after the birth of its center. -/
theorem after (seed : Seeded) (cap : t ≤ e.stop) (ok : L.sound t) (st : stands L.round L.c i t) : (↑(L.b+1):Time) ≤ t := by
  obtain ⟨z,label,on,_⟩ := centerAge (e:=L.round) seed cap ok ((ordered (e:=L.round) seed cap ok).paired t le_rfl) st
  obtain rfl : z = L.m := Subtype.ext (label.trans L.born.mid.symm)
  exact (Nat.cast_le.mpr (bornBefore on)).trans (Nat.floor_le zero_le)

/-- A cell far out says that the center is old. -/
theorem aged (seed : Seeded) (cap : t ≤ e.stop) (ok : L.sound t) (st : stands L.round L.c i t) :
    3*(e.j.s.plan.R*dist e.j i) ≤ 20*L.age t := by
  have floor := ageFloor seed (y:=body e.j L.c i.val) (fun z hz => nextGuard L i z hz) cap st.1
  have := center_eq (e:=e) st.mark
  change (centerDist (e.j.data (body e.j L.c i.val) t).sprout.toCell).toNat = _ at this
  rw [this] at floor
  have := (L.ages seed (after seed cap ok st) cap ok st).1
  change 3*(e.j.s.plan.R*dist e.j i) ≤ 20*ageAt e L.c i t at floor
  omega

theorem falls (seed : Seeded) (cap : t ≤ e.stop) (no : ¬L.sound t) (capW : w ≤ e.stop)
    (core : ∀ s : Time, (↑(L.b+1):Time) ≤ s → s ≤ w → here e L.c L.m s) :
    ∃ n D : ℕ, (↑(n+1):Time) ≤ t ∧ Falls L n D w := by
  have H := high_one e
  obtain ⟨i,q,n,le,s,_⟩ := firstFall (e:=L.round) seed L.home cap no
  have capT := le.trans cap
  let r : Bool := decide (center e.j.s ≤ i.val)
  have arm : onArm (e:=e) r i := by
    unfold onArm
    by_cases h : center e.j.s ≤ i.val
    · have : r = true := decide_eq_true h
      rw [this]; simpa using h
    · have : r = false := decide_eq_false h
      rw [this]; simp only [Bool.false_eq_true,ite_false]; omega
  obtain ⟨a,span,all,cut⟩ := s.cuts (e:=L.round) seed L.home capT arm
  have cut : Cut e L.c r (dist e.j i) a (↑(n+1)) := ⟨cut.room,cut.prior,cut.gone⟩
  change a + 2*e.j.s.high ≤ (↑(n+1):Time) at span
  have whole : ∀ s : Time, s < (↑(n+1):Time) → L.sound s := fun s h => Pressure.steady.until (e:=L.round) (by assumption : StartLoss L.round L.c i q n).first h
  have gone : ¬here e L.c i (↑(n+1):Time) := cut.gone i arm rfl
  -- one call before the loss
  have highT : e.j.s.high ≤ (↑(n+1):Time) :=
    (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 2)).trans (le_add_self.trans span)
  let o : Time := (↑(n+1):Time) - e.j.s.high
  have oT : o + e.j.s.high = (↑(n+1):Time) := tsub_add_cancel_of_le highT
  have less : o < (↑(n+1):Time) := by rw [←oT]; exact lt_add_of_pos_right _ (zero_lt_one.trans_le H)
  have ao : a ≤ o := by
    refine le_of_add_le_add_right (a:=e.j.s.high) (le_trans ?_ (span.trans_eq oT.symm))
    exact add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num)) _
  have st := all o ao less
  have okO := whole o less
  have capO := less.le.trans capT
  have bo := after seed capO okO st
  have ag := aged seed capO okO st
  have R1 : 400000000 ≤ e.j.s.plan.R := huge g
  have old (off : dist e.j i ≠ 0) : 68 ≤ L.age o ∧ 60000000*dist e.j i ≤ L.age o := by
    have := Nat.mul_le_mul_right (dist e.j i) R1
    omega
  have standO : here e L.c L.m o := (L.core seed bo capO okO).mark
  refine ⟨n,dist e.j i,le,whole,fun ok => ?_,fun s lo hi => ⟨i,rfl,all s ?_ hi⟩,?_,?_⟩
  · exact gone (ok.stay (e:=L.round) seed capT s.old s.before.le le_rfl).mark
  · exact le_of_add_le_add_right (span.trans lo)
  · by_cases off : dist e.j i = 0
    · obtain rfl : i = L.m := Subtype.ext (by have := L.zero; have := L.born.mid; unfold dist at *; omega)
      by_contra! far
      exact gone (core _ (bo.trans less.le) (le_self_add.trans far.le))
    by_contra! far
    have oW : o ≤ w := less.le.trans (le_self_add.trans far.le)
    have mids (k : Address e.j.s) (z : dist e.j k = 0) : k = L.m :=
      Subtype.ext (by have := L.zero; have := L.born.mid; unfold dist at *; omega)
    refine absurd ((cut.later ao oT.le).collapse seed L.home capW (fun t ht k z => ?_) fun t ht k z => ?_) far.le.not_gt
    · rw [mids k z]; exact core t (bo.trans ht.1) ht.2
    · rw [mids k z]
      have := older seed L.home (ht.2.trans capW) (less.le.trans ht.1)
        (fun s hs => core s (bo.trans hs.1) (hs.2.trans ht.2))
      have := (old off).1
      change 0 < ageAt e L.c L.m t
      change 68 ≤ ageAt e L.c L.m o at this
      omega
  · by_cases off : dist e.j i = 0
    · left
      obtain rfl : i = L.m := Subtype.ext (by have := L.zero; have := L.born.mid; unfold dist at *; omega)
      by_contra! far
      exact gone (core _ (bo.trans less.le) far)
    right
    have lng := long seed bo capO standO (old off).1
    refine le_trans (le_trans (add_le_add_right (mul_le_mul_of_nonneg_right ?_ zero_le) _) lng) less.le
    have := (old off).2
    exact_mod_cast (by omega : 4096*dist e.j i ≤ 65*L.age o)

end Life
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Life.falls
