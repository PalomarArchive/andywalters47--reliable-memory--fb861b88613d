module

public import Gacs.Paper.S17.Terminal

/-! §17.2 → no_retry. Identify the two real ports in the opposing strips. An early replacement sees the germ. A late replacement would need to supply a member bid itself to keep that germ invisible. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Rob Input)
variable {s : Level} {S D : Type} {M : Rob S D} {h : History ℤ S}
    {x y w : ℤ} {a b t u v : Time} {j : Bool} {z : Issuer s M} {p : Portal s M}

/-- A visible surviving obstacle is observable even off grid.
Every base in the issuer strip is less than two body widths
from every possible base of the obstacle. -/
theorem across_view (z : Issuer s M) (r : Regular M.L.vacancy M.B h)
    (l : site x M.B j y) (k : site x M.B j w)
    (g : guard M h (Ten.shift w j M.B) v true)
    (o : M.L.present (h (Ten.shift w j M.B) v)) (e : seenLetter M.L (h y v)) :
    ((view M.L z.fields M.B (atTime h v) (Ten.shift w j M.B)).side (!j)).kind ≠ .vac := by
  have n : Ten.neighbor M.L M.B (atTime h v) (Ten.shift w j M.B) (!j) y := by
    refine ⟨o,e.1,?_,?_⟩
    · have width := M.width
      cases j <;> simp [Ten.shift,Ten.nearSide,site,strip] at l k ⊢ <;> omega
    intro b d m
    have pos := M.P.pos.trans_le M.P.ordered
    apply g v le_rfl le_self_add v ⟨lt_add_of_pos_right _ (by positivity),le_self_add⟩
    refine ⟨b,Ten.in_I.mpr ?_,m⟩
    cases j <;> simp [Ten.straddles,Ten.shift,site,strip] at d l k ⊢ <;> omega
  simpa [view,ports,Ten.neighborhood,Ten.port_of_neighbor M.L (r.legal v) n,atTime,e]
    using (z.occupied _).mp e.1

/-- An adjacent offer prolonging an off-grid blocker can come
only from the currently present opposing issuer. On the other
side the old donor excludes an aligned neighbor. -/
theorem across_bid {c : Bool} (z : Issuer s M) (above : s.n ≠ 0) (r : Regular M.L.vacancy M.B h) (l : site x M.B j y)
    (k : site x M.B j w) (d : M.L.present (h (Ten.shift x (!j) M.B) v))
    (tone : fair z c (h (Ten.shift x (!j) M.B) v))
    (wrong : y = x → M.L.present (h y v) → ¬fair z c (h y v))
    (o : M.L.present (h (Ten.shift w j M.B) v)) {i : Bool}
    (e : offer (localView p h y v) i) (a₀ : (localView p h y v).adjacent i = true) :
    (p.repair (h (Ten.shift w j M.B) v)).kind = .member ∧
      (p.repair (h (Ten.shift w j M.B) v)).wish (!j) = .member := by
  obtain ⟨here,b,q⟩ := location (w := atTime h v) (x := y) (B := M.B) (j := i)
    M.L (fun o => (p.repair o).toActor) a₀
  have m : M.L.present (h (Ten.shift y i M.B) v) := b.1
  have same : i = j := by
    rcases l with e₀|l
    · by_contra ne
      have opp : i = !j := by cases i <;> cases j <;> simp_all
      subst opp
      subst e₀
      exact wrong rfl here (fits_fair above
        (location_fits (w := atTime h v) M.L (fun o => (p.repair o).toActor) a₀) tone)
    have n := r.legal v _ _ m d
    have u := r.legal v _ _ d m
    cases i <;> cases j <;> simp [Ten.shift,strip] at l n u ⊢ <;> omega
  subst i
  have loc := lone_creator_site r l k m o
  subst w
  have e₁ : ((localView p h y v).side j).toActor =
      (p.repair (h (Ten.shift y j M.B) v)).toActor := q
  exact ⟨(congrArg (fun z => z.kind) e₁.symm).trans e.1.1,
    (congrArg (fun z => z.wish (!j)) e₁.symm).trans e.2.1⟩

/-- Within four upper periods after a replacement birth,
some real occupied switch must have read the obstruction.
The early case uses the germ interval, the late case rules out
prolonged invisibility by the three-switch member-bid price. -/
theorem witnessed {c₀ : Bool} (z : Issuer s M) (above : s.n ≠ 0) (r : Regular M.L.vacancy M.B h)
    (l : site x M.B j y) (k : site x M.B j w)
    (tone : ∀ i, a ≤ i → i ≤ b+4*M.P.upper → fair z c₀ (h (Ten.shift x (!j) M.B) i))
    (wrong : y = x → ∀ i, a ≤ i → i ≤ b+4*M.P.upper → M.L.present (h y i) → ¬fair z c₀ (h y i))
    (g : Fresh p h y a t) (bids : FirstBids p)
    (live : ∀ o, (p.station o).kind.live → o ∉ M.L.latent)
    (d : ∀ i, a ≤ i → i ≤ b+4*M.P.upper → M.L.present (h (Ten.shift x (!j) M.B) i))
    (weak : ∀ i, a ≤ i → i ≤ b+4*M.P.upper → (p.repair (h y i)).kind ≠ .member)
    (onDuty : ∀ i, a ≤ i → i ≤ b+4*M.P.upper → M.L.present (h y i))
    (c : IntervalChecks M h (Ten.shift w j M.B) b (b+4*M.P.upper))
    (start : switch h (Ten.shift w j M.B) b)
    (init : (p.station (h (Ten.shift w j M.B) b)).kind = .latent)
    (new : (p.station (h (Ten.shift w j M.B) b)).passive.val ≠ 1)
    (ab : a ≤ b) (bt : b+4*M.P.upper ≤ t) :
    ∃ u v, b ≤ u ∧ u < v ∧ v ≤ b+4*M.P.upper ∧
      Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B (atTime h u) (Ten.shift w j M.B))
        (h (Ten.shift w j M.B) v) ∧
      ((view M.L z.fields M.B (atTime h u) (Ten.shift w j M.B)).side (!j)).kind ≠ .vac := by
  have pos := M.P.pos
  have two : b+2*M.P.upper ≤ b+4*M.P.upper :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have h₁ : b+M.P.upper ≤ b+4*M.P.upper := by
    rw [two_mul,←add_assoc] at two; exact le_self_add.trans two
  rcases le_or_gt b (a+2*M.P.upper) with early|late
  · let v := a+4*M.P.upper
    have bv : b+M.P.upper ≤ v := by
      calc
        _ ≤ a+2*M.P.upper+M.P.upper := add_le_add_left early _
        _ ≤ a+2*M.P.upper+2*M.P.upper := by rw [two_mul]; exact add_le_add_right le_self_add _
        _ = _ := by unfold v; ring
    have cap : v ≤ b+4*M.P.upper := add_le_add_left ab _
    obtain ⟨u,uv,vu,y₀⟩ := last_read c.passed c.regular c.finite
      (show up M h (Ten.shift w j M.B) v from
        fun _ i m => c.occupied _ (le_of_add_le_add_right (bv.trans m)) (i.trans cap))
      (fun _ i m => c.checks _ (le_of_add_le_add_right (bv.trans m.le)) (i.trans cap))
      (le_add_self.trans bv)
    have au : a+2*M.P.upper < u := lt_of_add_lt_add_right
      ((show a+2*M.P.upper+2*M.P.upper = v by unfold v; ring).trans_lt vu)
    have bu := early.trans au.le
    have uv' := (lt_add_of_pos_right _ (by positivity : 0 < M.P.lower/4)).trans_le uv
    have ub := uv'.le.trans cap
    have visible := (shows_germ g (fun _ e => live _ (by simp [e,Kind.live]))
      (le_self_add.trans au.le) (ub.trans bt) uv'.le).2 au.le
    exact ⟨u,v,bu,uv',cap,y₀,across_view z r l k (c.checks _ bu ub)
      (c.occupied _ bu ub) visible⟩
  obtain ⟨v,_,m,_,u,bu,uv,_,_,_,pr⟩ := next_read c start le_rfl h₁
  have high := m.trans h₁
  have ub := uv.le.trans high
  refine ⟨u,v,bu.le,uv,high,pr,across_view z r l k (c.checks _ bu.le ub)
    (c.occupied _ bu.le ub) ?_⟩
  by_contra hidden
  have run : IntervalChecks M h y a (b+4*M.P.upper) :=
    ⟨g.pass,g.r,g.f,onDuty,fun _ i e => g.d _ i (e.trans bt)⟩
  have h₀ := terminal_of_hidden g run weak live bt (late.le.trans bu.le) ub hidden
  obtain ⟨v₀,bv,vb,i,o,p₀⟩ := needed_bid g run weak bt ab bu.le (uv.le.trans m) two h₀
  have bound := vb.le.trans two
  obtain ⟨mem,wish⟩ := across_bid z above r l k (d _ (ab.trans bv.le) bound)
    (tone _ (ab.trans bv.le) bound) (fun e => wrong e _ (ab.trans bv.le) bound)
    (c.occupied _ bv.le bound) o p₀
  have pay := bid_delay bids ⟨c.passed,c.regular,c.finite,
    fun _ i y₀ => c.occupied _ i (y₀.trans bound),fun _ i y₀ => c.checks _ i (y₀.trans bound)⟩
    start init new bv.le mem wish
  exact vb.not_ge ((add_le_add_right (coarse g.ratio) _).trans pay)

end
end Gacs.Paper.Seventeen
