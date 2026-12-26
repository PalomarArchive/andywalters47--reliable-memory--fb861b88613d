module

public import Gacs.Paper.S17.Watch

/-! §21.3 → second contact. A newborn issuer that keeps its facing sector empty pays its request in sixteen calls of the very same countdown that excludes early retries in §17.2. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Rob Input)
variable {s : Level} {S D : Type} {M : Rob S D} {h : History ℤ S}
    {x y w : ℤ} {a b t u v : Time} {j : Bool} {z : Issuer s M} {p : Portal s M}

def openDebt (q : Request) :=
  if rearmDebt < q.wait.val ∧ q.on = false then q.wait.val-594 else cost q

/-- A clear observation neither cancels an inspection nor
shortens a hard lock artificially. Even corrupt zero reloads
strictly decrease the service cost. -/
theorem open_charge (q : Request) :
    (openDebt q = 0 ↔ settled q) ∧
      (openDebt (requestStep false false q) = 0 ∨
        openDebt (requestStep false false q) < openDebt q) := by
  have s := service q false
  have p : ∀ z, openDebt z ≤ cost z := by
    intro z
    unfold openDebt
    split
    · rename_i h
      simp [cost,h.2,show z.wait.val ≠ 0 by have := h.1; omega]
    exact le_rfl
  unfold openDebt
  by_cases a : rearmDebt < q.wait.val ∧ q.on = false
  · have e := a.2
    have b : 603 < q.wait.val := a.1
    have n : ¬q.wait.val ≤ rearmDebt := not_le_of_gt a.1
    obtain ⟨l,k⟩ := regular q e (by omega)
    rw [ite_eq_left a]
    simp only [settled,e,Bool.false_eq_true,false_and,iff_false]
    refine ⟨by omega,Or.inr ?_⟩
    simp only [requestStep,e,Bool.false_eq_true,ite_false,Bool.false_or,
      decide_eq_true_eq,ite_eq_right n]
    split
    · rename_i m
      simp [m,rearmDebt,cost]
    rename_i m
    unfold rearmDebt at *
    simp only [k,l,and_true,ite_eq_left (show 603 < q.wait.val-1 by omega)]
    omega
  rw [ite_eq_right a]
  refine ⟨(info q).2,?_⟩
  rcases s with h₀|h₀
  · exact Or.inl (Nat.eq_zero_of_le_zero ((p _).trans h₀.le))
  exact Or.inr ((p _).trans_lt h₀)

/-- A birth from vacancy loads both 610 clocks. An empty
unmasked sector gives an actual request at every date past
the seventeenth upper period, including partial last dwells. -/
theorem short_call (z : Issuer s M) (j : Bool)
    (c : IntervalChecks M h x a t) (i : switch h x a)
    (e : cooldown z (h x a) j = creatingDelay)
    (free : ∀ b, a ≤ b → b ≤ t → ¬∃ y, Ten.neighbor M.L M.B (atTime h b) x j y)
    (time : a+17*M.P.upper ≤ t) :
    (z.fields (h x t)).creating j = true := by
  let f := fun w => if M.L.present w then openDebt (z.req w j) else 0
  have pay : acts M h x a t f := by
    intro b y l k pr
    by_cases h₀ : M.L.present y
    · have y₀ := c.occupied _ l k
      have q := z.action _ _ _ y₀ h₀ pr j
      have blank : ¬M.L.present M.L.vacancy.vac := fun y => y M.L.vacancy.empty
      have off := mt (z.occupied _).mpr blank
      have m : ¬seenLetter M.L M.L.vacancy.vac := fun h₁ => blank h₁.1
      simp [view,ports,Ten.neighborhood,Ten.port_of_absent _ (free _ l k),m,
        not_not.mp off,atTime,guarded_open] at q
      simp only [f,ite_eq_left h₀,ite_eq_left y₀,q]
      exact (open_charge _).2
    exact Or.inl (by simp [f,h₀])
  have start : f (h x a) ≤ 16 := by
    simp only [f,ite_eq_left (c.occupied _ le_rfl (le_self_add.trans time))]
    unfold cooldown creatingDelay at e
    split at e
    · contradiction
    rename_i n
    simp [openDebt,rearmDebt,n,e]
  have small (u : Time) (au : a ≤ u) (ut : u ≤ t) : f (h x u) ≤ 16 := by
    by_contra bad
    obtain ⟨v,av,vu,sw,out,earlier⟩ := firstExit c.regular c.finite
      (P := fun y => f y ≤ 16) au start bad
    obtain ⟨w,y,m,n⟩ := prior c.finite (zero_le.trans_lt av) sw
    have aw := n _ av i
    have vt := vu.trans ut
    obtain ⟨r,wr,rv,_,_,q⟩ := observation c.passed c.regular c.finite y m
      (c.occupied _ aw (m.1.le.trans vt)) (c.checks _ av.le vt)
    have pos := M.P.pos
    have lt := (lt_add_of_pos_right _ (by positivity : 0 < M.P.lower/4)).trans_le rv
    have ar := aw.trans wr.le
    have lim := earlier r ar lt
    have w₀ := pay r _ ar (lt.le.trans vt) q
    exact out (by omega)
  have capped : acts M h x a t (fun o => min (f o) 16) := by
    intro b y l k pr
    have s := small b l k
    have t₀ := pay _ _ l k pr
    dsimp only
    omega
  have done := ready c (N := 16) (fun _ => min_le_right _ _) capped (by
    norm_num [tau]; exact time)
  have n : f (h x t) = 0 := by omega
  simp only [f,ite_eq_left (c.occupied t (le_self_add.trans time) le_rfl)] at n
  rw [z.agrees]
  exact ((open_charge _).1.mp n).1

end
end Gacs.Paper.Seventeen
