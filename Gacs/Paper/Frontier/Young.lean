module

public import Gacs.Paper.Frontier.Second
public import Gacs.Paper.Frontier.Count

/-! G → §21.3. The arm's first aligned birth cannot be silently loaded as an old extension. It is either new or a young germ, visible for the second paid attempt. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

namespace Stage
variable {p : Design} {d : ℝ} {j : Stage p d}

namespace Raid
variable {f : Drop j} (c : Raid f)


variable {b t : Time}

/-- The actual current local deadline has 24 upper periods. -/
theorem allowance (q : f.v ≤ b) (l : t ≤ f.v+look p.base.plan j.n) :
    t ≤ b+29*j.M.P.upper := by
  have r : look p.base.plan j.n = 28*j.M.P.upper := by
    unfold look
    change (↑(26:ℕ)+2:Time)*j.M.P.upper = _
    norm_num
  rw [r] at l
  exact l.trans (add_le_add q (mul_le_mul_of_nonneg_right (by norm_num) zero_le))

/-- If the aligned child lies in the tile, the gap already
ended. Otherwise its next aligned site lies in the tile. -/
theorem forward_empty (far : c.r.head + (j.M.B:ℤ) ≤ -(j.M.B:ℤ))
    (l : f.v ≤ t) (k : t ≤ f.t) : ¬j.present c.nextBase t := by
  intro y
  apply f.gap.2.2 _ l k
  refine ⟨c.nextBase,_,?_,j.display.mpr ⟨y,rfl⟩⟩
  change |c.nextBase - f.x| < (j.M.B:ℤ)
  rw [←SelfOrg.offset_abs c.r.aim,c.next_pos,abs_lt]
  have r := c.r.reach
  omega

def young (n : ℕ) (z : Control.D j.s) :=
  (n = 0 ∧ Control.firstRead z) ∨ (Control.reserve z (48-n) ∧ z.kind = .germ)

/-- Only an adjacent germ can transmit age, and it can only
be the original attacker. No forward material is available.
Earlier source ages suffice, avoiding a simultaneous induction
between the two columns. -/
theorem child (far : c.r.head + (j.M.B:ℤ) ≤ -(j.M.B:ℤ))
    (born : Ten.birth j.M.L j.h c.front b)
    (legal : Ten.validStep j.M.L j.M.Tr j.h c.front b)
    (l : f.v ≤ b) (k : b ≤ t) (h : t ≤ f.t) (u : t ≤ f.v+look p.base.plan j.n)
    (parent : ∀ y, b < y → y < t → Control.reserve (j.data c.r.source y) 48) :
    j.fundedAt c.front b t (young (j := j)) := by
  have sw : switch j.h c.front b := by
    obtain ⟨old,e,q⟩ := born.2
    exact .inr ⟨old,e,fun z => q (z ▸ born.1)⟩
  apply pay_calls _ k (fun _ i e => safe_guard f.recent (l.trans i.le) (e.trans h)
    f.intact c.front_in) (Or.inl ⟨rfl,initialized legal born⟩)
  · rintro _ x (⟨_,g⟩|⟨g,_⟩)
    · rw [g.1]; decide
    exact g.1.1
  intro v _ vt _ w wv _ key a n pay old
  have bw := key sw
  have r : n+1 < 45 := budget45 (allowance l (vt.trans u)) (by push_cast; exact pay)
  right
  rcases old with ⟨_,e⟩|⟨p₀,g⟩
  · have src (i : Bool) (d : (j.inputAt c.front w).adjacent i)
        (g : ((j.inputAt c.front w).side i).2.kind = .germ) :
        ((j.inputAt c.front w).side i).2.core.val.age.val + 48 < j.s.U := by
      obtain ⟨z,eq⟩ := nearby d
      by_cases e : i = c.r.aim
      · subst i
        exact (c.forward_empty far (l.trans bw.le) (wv.le.trans (vt.trans h)) z).elim
      have same : Ten.shift c.front i j.M.B = c.r.source := by
        unfold front
        cases i <;> cases q : c.r.aim <;> simp [Ten.shift,q] at e ⊢
      rw [same] at eq
      rw [eq] at g ⊢
      have life := parent _ bw (wv.trans_le vt)
      exact life.2.2.resolve_left (fun bad => Kind.noConfusion (bad.1.symm.trans g))
    have y := a.begins e src
    exact ⟨y.1.weaken (Nat.sub_le ..),y.2⟩
  rw [show 48-n = 48-(n+1)+1 from by omega] at p₀
  exact a.keeps_germ g p₀ (by omega)

/-- A landing at a legal birth is visible on every subsequent
sample at least one upper period later. Only the earlier sender
states and the same damage rectangle are used. -/
theorem shows (far : c.r.head + (j.M.B:ℤ) ≤ -(j.M.B:ℤ))
    (born : Ten.birth j.M.L j.h c.front b)
    (legal : Ten.validStep j.M.L j.M.Tr j.h c.front b)
    (l : f.v ≤ b) (k : b+j.M.P.upper ≤ t) (h : t ≤ f.t) (u : t ≤ f.v+look p.base.plan j.n)
    (parent : ∀ y, b < y → y < t → Control.reserve (j.data c.r.source y) 48) :
    seenLetter j.M.L (j.h c.front t) := by
  have service : IntervalChecks j.M j.h c.front b t := by
    refine ⟨j.ok.2,j.ground.regular.right,j.ground.regular.finite,?_,
      fun _ bv vt => safe_guard f.recent (l.trans bv) (vt.trans h) f.intact c.front_in⟩
    intro v bv vt
    obtain ⟨_,_,o,_⟩ := c.child far born legal l bv (vt.trans h) (vt.trans u)
      (fun _ y z => parent _ y (z.trans_le vt))
    apply (p.present j.n _).mpr
    rcases o with ⟨_,d⟩|⟨r,_⟩
    · change (j.data c.front v).kind ≠ .vac
      rw [d.1]; decide
    exact r.1.1
  obtain ⟨n,_,o,z⟩ := c.child far born legal l (le_self_add.trans k) h u parent
  rcases o with ⟨e,_⟩|⟨r,_⟩
  · have sw : switch j.h c.front b := by
      obtain ⟨old,y,q⟩ := born.2
      exact .inr ⟨old,y,fun h => q (h ▸ born.1)⟩
    obtain ⟨v,bv,vt,s,_⟩ := next_read service sw le_rfl k
    exact (z e _ bv (vt.trans k) s).elim
  exact j.ground.letters _ r.1

/-- While the original sender is protected on the earlier
interval the facing site cannot be a matching member. -/
theorem no_member (legal : ∀ y, f.v ≤ y → y ≤ t → Ten.birth j.M.L j.h c.front y →
      Ten.validStep j.M.L j.M.Tr j.h c.front y)
    (l : f.v ≤ t) (h : t ≤ f.t) (u : t ≤ f.v+look p.base.plan j.n)
    (parent : ∀ y, f.v ≤ y → y < t → Control.reserve (j.data c.r.source y) 48)
    (z : j.present c.front t) : (j.data c.front t).kind ≠ .member := by
  have far : c.r.head + (j.M.B:ℤ) ≤ -(j.M.B:ℤ) := by
    by_contra! k
    apply f.gap.2.2 _ l h
    refine ⟨c.front,_,?_,j.display.mpr ⟨z,rfl⟩⟩
    change |c.front-f.x| < (j.M.B:ℤ)
    rw [←SelfOrg.offset_abs c.r.aim,c.front_pos,abs_lt]
    have := c.r.reach
    omega
  obtain ⟨b,vb,bt,y⟩ := c.entry (Or.inl rfl) l z
  obtain ⟨_,_,o,_⟩ := c.child far y (legal _ vb bt y) vb bt h u
    (fun _ a v => parent _ (vb.trans a.le) v)
  rcases o with ⟨_,d⟩|⟨_,g⟩
  · rw [d.1]; decide
  rw [g]; decide

end Raid
end Stage
end
end Gacs.Paper.Frontier
