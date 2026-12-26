module

public import Gacs.Paper.S17.Watch

/-! Lemma 14.7 → 17.2. Recover the last attempt despite a
replacement of the competing parent. Every actual later issuer
has reset or had an empty site within the same four periods. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Rob)
variable {s : Level} {S D : Type} {M : Rob S D} {h : History ℤ S}
    {x y w : ℤ} {a b t : Time} {j : Bool} {z : Issuer s M} {p : Portal s M}

/-- A 603-dwell hard lock lasts at least through the final
retry. The issuer must already be armed in the strict left limit. -/
theorem long_wait (k : 402*M.P.upper ≤ 403*M.P.lower) :
    403*M.P.upper ≤ 603*M.P.lower := by
  have o := M.P.ordered
  simp only [← NNReal.coe_le_coe,NNReal.coe_mul,NNReal.coe_ofNat] at k o ⊢
  have := M.P.lower.coe_nonneg
  linarith

/-- A second fresh obstruction excludes an issuing parent for
the third attempt. If it is the same base, adjacency or vacancy
gives a reset. Any distinct candidate was necessarily vacant
at the time of the second obstruction's birth. A last replacement
must either see the obstruction or arrive too late to issue. -/
theorem no_retry {exit : Time} {c₀ : Bool} (above : s.n ≠ 0) (r : Regular M.L.vacancy M.B h)
    (u : site x M.B j y) (v : site x M.B j w) (keep : keeps z)
    (tone : ∀ q, a ≤ q → q ≤ b → fair z c₀ (h (Ten.shift x (!j) M.B) q))
    (wrong : y = x → ∀ q, a ≤ q → q ≤ b → M.L.present (h y q) → ¬fair z c₀ (h y q))
    (g : Fresh p h y a t) (o : fathered z h y a j)
    (live : ∀ b, (p.station b).kind.live → b ∉ M.L.latent)
    (bids : FirstBids p)
    (donor : ∀ q, a ≤ q → q ≤ b → M.L.present (h (Ten.shift x (!j) M.B) q))
    (weak : ∀ q, a ≤ q → q ≤ b → (p.repair (h y q)).kind ≠ .member)
    (duty : ∀ q, a ≤ q → q < exit → M.L.present (h y q))
    (end₀ : exit ≤ b) (retry : b ≤ exit+5*M.P.upper)
    (d : ∀ q, a ≤ q → q ≤ b → guard M h (Ten.shift w j M.B) q true)
    (m : ∀ q, a < q → q ≤ b → Ten.birth M.L h (Ten.shift w j M.B) q →
      (p.station (h (Ten.shift w j M.B) q)).kind = .latent ∧
      (p.station (h (Ten.shift w j M.B) q)).passive.val ≠ 1 ∧
      cooldown z (h (Ten.shift w j M.B) q) (!j) = creatingDelay)
    (l : a+4*M.P.upper < b) (h₀ : b ≤ t) (k : b ≤ a+403*M.P.upper) :
    ¬issued z h w b j := by
  intro n
  let c := Ten.shift w j M.B
  have y₀ : ∃ q, a ≤ q ∧ q ≤ a+4*M.P.upper ∧ locked z h c q (!j) := by
    by_cases e : y = w
    · have eq : Ten.shift c (!j) M.B = y := by
        cases j <;> simp [c,Ten.shift,e]
      refine reset (p := p) (t := a+4*M.P.upper) z above keep ?_ (fun _ k₀ => live _ (by simp [k₀,Kind.live])) r.legal
        (fun q i f => d q i (f.trans l.le)) le_rfl ?_
      swap
      · rw [eq]
        obtain ⟨⟨_,v₀,lv,old,_⟩,dye⟩ := o
        subst e
        exact ⟨v₀,lv,old,dye _ lv⟩
      rw [eq]
      exact ⟨g.pass,g.r,g.f,fun _ i f => g.d _ i (f.trans (l.le.trans h₀)),
        fun _ i f => g.g _ i (f.trans (l.le.trans h₀)),g.ratio,g.onset,g.new⟩
    exact ⟨a,le_rfl,le_self_add,Or.inl (fun E => e (lone_creator_site r u v (coexists o.1) E))⟩
  obtain ⟨q,lo,hi,ban⟩ := y₀
  obtain ⟨letter,⟨s₀,d₀,left⟩,oc,f⟩ := n.2
  obtain ⟨i,y₁,y₂⟩ := exists_between (max_lt d₀ (hi.trans_lt l))
  have eq := left i ((le_max_left _ _).trans_lt y₁) y₂
  rw [←eq] at oc f
  have qi := (le_max_right _ _).trans y₁.le
  have when : i < a+603*M.P.lower :=
    y₂.trans_le (k.trans (add_le_add_right (long_wait g.ratio) _))
  by_cases through : ∀ u, q ≤ u → u ≤ i → M.L.present (h c u)
  · obtain ⟨sw,hit⟩ := ban.resolve_left (not_not.mpr (through q le_rfl qi))
    have h₁ : IntervalChecks M h c q i :=
      ⟨g.pass,r.right,r.finite,through,fun _ l₁ k₁ => d _ (lo.trans l₁) (k₁.trans y₂.le)⟩
    exact paid_lock z (!j) h₁ qi sw f (when.trans_le (add_le_add_left lo _)) hit
  push Not at through
  obtain ⟨s,qs,si,empty⟩ := through
  obtain ⟨e,se,ei,birth,sw,life⟩ := last_birth r si empty oc
  have ae := (lo.trans qs).trans_lt se
  have ck : IntervalChecks M h c e i :=
    ⟨g.pass,r.right,r.finite,life,fun _ l₁ k₁ => d _ (ae.le.trans l₁) (k₁.trans y₂.le)⟩
  obtain ⟨init,new,fresh₀⟩ := m e ae (ei.trans y₂.le) birth
  obtain ⟨start,pay⟩ := born_debt z (!j) ck ei sw f fresh₀
  have budget : e+4*M.P.upper+5*M.P.upper ≤ e+16*M.P.lower := by
    rw [add_assoc,←add_mul]
    apply add_le_add_right
    calc
      _ ≤ 5*(2*M.P.upper) := by
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
      _ ≤ 5*(3*M.P.lower) := mul_le_mul_of_nonneg_left (coarse g.ratio) zero_le
      _ ≤ _ := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have pre := lt_of_add_lt_add_right (budget.trans_lt (pay.trans_lt (y₂.trans_le retry)))
  have cap := le_self_add.trans (budget.trans pay)
  have bound := pre.le.trans end₀
  obtain ⟨u',v',l₁,k₁,m₁,y,z₁⟩ := witnessed z above r u v
    (fun _ l₂ k₂ => tone _ l₂ (k₂.trans bound))
    (fun e _ l₂ k₂ => wrong e _ l₂ (k₂.trans bound)) g bids live
    (fun _ l₂ k₂ => donor _ l₂ (k₂.trans bound))
    (fun _ l₂ k₂ => weak _ l₂ (k₂.trans bound))
    (fun _ l₂ k₂ => duty _ l₂ (k₂.trans_lt pre))
    ⟨ck.passed,ck.regular,ck.finite,fun _ g₁ g₂ => life _ g₁ (g₂.trans cap),
      fun _ g₁ g₂ => ck.checks _ g₁ (g₂.trans cap)⟩
    sw init new ae.le (bound.trans h₀)
  exact z₁ (blind z (!j) ck sw f (when.trans_le (add_le_add_left ae.le _)) (coarse g.ratio)
    start l₁ k₁ (m₁.trans cap) m₁ y)

end
end Gacs.Paper.Seventeen
