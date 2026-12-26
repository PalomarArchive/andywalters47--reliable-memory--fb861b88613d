module

public import Gacs.Paper.Frontier.Young

/-! G → §21.3. The sender survives the entire contact race. Before its first aligned birth its real request persists through every pending read, independently of pressure and the result register. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

namespace Stage
variable {p : Design} {d : ℝ} {j : Stage p d}

namespace Raid
variable {f : Drop j} (c : Raid f)


variable {t : Time}

/-- Before the loss the source reads nothing adjacent in front. A victim on the grid has the other color. -/
def clearBefore :=
  j.M.P.upper < f.v ∧ ∀ u, u < f.v → f.v < u+2*j.M.P.upper →
    (j.data c.r.source u).core.val.color = (j.data c.r.source c.r.when).core.val.color →
      (j.inputAt c.r.source u).adjacent c.r.aim = false

def legalFront :=
  ∀ b, f.v ≤ b → b ≤ f.t → Ten.birth j.M.L j.h c.front b →
    Ten.validStep j.M.L j.M.Tr j.h c.front b

def sourceChecks :=
  ∀ b, c.r.when < b → b ≤ f.t → guard j.M j.h c.r.source b true

theorem before_loss : c.r.when < f.v :=
  (lt_add_of_pos_right _ (by have := j.M.P.pos; positivity :
    0 < j.M.P.lower/4)).trans_le c.r.time.2.1

theorem total (u : t ≤ f.v+look p.base.plan j.n) :
    t ≤ c.r.when+29*j.M.P.upper := by
  have r : look p.base.plan j.n = 28*j.M.P.upper := by
    unfold look
    change (↑(26:ℕ)+2:Time)*j.M.P.upper = _
    norm_num
  rw [r] at u
  exact u.trans ((add_le_add_left c.r.time.2.2.le _).trans_eq (by ring))

/-- Survival of the source does not use its request. During this race the facing
letter is at most a germ, hence cannot participate in a backwards age correction. -/
theorem reserved (pre : c.clearBefore) (law : c.legalFront) (ok : c.sourceChecks)
    (l : f.v ≤ t) (h : t ≤ f.t) (u : t ≤ f.v+look p.base.plan j.n) :
    Control.reserve (j.data c.r.source t) 48 := by
  let P := fun (n : ℕ) (x : Control.D j.s) =>
    Control.reserve x (96-n) ∧ x.core.val.color = (j.data c.r.source c.r.when).core.val.color
  have live (w : Time) (wt : w ≤ t) (g : j.fundedAt c.r.source c.r.when w P) :
      Control.reserve (j.data c.r.source w) 48 := by
    obtain ⟨n,pay,o,_⟩ := g
    have k := budget45 (wt.trans (c.total u)) pay
    exact o.1.weaken (by omega)
  refine live t le_rfl (pay_calls P (c.before_loss.le.trans l)
    (fun _ i k => ok _ i (k.trans h)) ⟨c.r.paid.reserve,rfl⟩ (fun _ _ a => a.1.1.1) ?_)
  intro b ab bt prior y yb age _ step n paid old
  have k : n+1 < 45 := budget45 (bt.trans (c.total u)) (by push_cast; exact paid)
  have yt := yb.le.trans bt
  have earlier : f.v < y+2*j.M.P.upper := by
    have q := c.r.time.2.2.trans (add_lt_add_left (ab.trans age) j.M.P.upper)
    exact q.trans_eq (by ring)
  have still : ¬Seventeen.moves (Control.pulseRead (j.inputAt c.r.source y))
      (j.data c.r.source y).depth := by
    apply Control.no_correction (j := c.r.aim)
    intro ad
    obtain ⟨z,eq⟩ := nearby ad
    have vy : f.v ≤ y := le_of_not_gt (fun q => Bool.noConfusion ((pre.2 y q earlier old.2).symm.trans ad))
    change ((j.inputAt c.r.source y).side c.r.aim).2 = j.data c.front y at eq
    rw [eq]
    exact c.no_member (fun _ g r => law _ g (r.trans (yt.trans h))) vy (yt.trans h) (yt.trans u)
      (fun w vw wy => live w (wy.le.trans yt)
        (prior w (c.before_loss.le.trans vw) (wy.trans yb))) z
  have price : Control.reserve (j.data c.r.source y) (96-(n+1)+1) := by
    rw [show 96-(n+1)+1 = 96-n from by omega]
    exact old.1
  have now := (step.spend price (by omega) (fun _ => still)).1
  exact ⟨now,(step.live_hue old.1.1 now.1.1).trans old.2⟩

/-- Convert quantitative reserve into the signed attacker's
survival up to the earlier of contact or the look deadline. -/
theorem keeps (pre : c.clearBefore) (law : c.legalFront) (ok : c.sourceChecks) :
    c.r.survives f.t :=
  fun _ l h k => (p.present j.n _).mpr (c.reserved pre law ok l h k).1.1

omit c in
/-- A port reads the vacancy or a visible cell at least one and less than two bodies away. -/
theorem side_place {x : ℤ} {q : Time} (i : Bool) :
    (j.inputAt x q).side i = j.cell j.M.L.vacancy.vac ∨
      ∃ r, (r = Ten.shift x i j.M.B ∨ Seventeen.strip (Ten.shift x i j.M.B) j.M.B i r) ∧ seenLetter j.M.L (j.h r q) := by
  let w := atTime j.h q
  by_cases e : ∃ r, Ten.neighbor j.M.L j.M.B w x i r
  · have eq : (Ten.neighborhood j.M.L j.M.B w x).side i = w e.choose := by
      change (Ten.port j.M.L j.M.B w x i).1 = _
      rw [Ten.port,dite_eq_left e]
    by_cases l : seenLetter j.M.L (w e.choose)
    · refine .inr ⟨e.choose,?_,l⟩
      have n := e.choose_spec
      by_cases far : e.choose = Ten.shift x i j.M.B
      · exact .inl far
      right
      have legal : separated j.M.L.vacancy j.M.B w := j.ground.regular.legal q
      have o := legal _ _ n.1 n.2.1
      have o' := legal _ _ n.2.1 n.1
      have s := n.2.2.1
      have width := j.M.width
      cases i <;> simp only [Ten.nearSide,Seventeen.strip,Ten.shift,Bool.false_eq_true,ite_false,ite_true] at s far ⊢ <;>
        omega
    left
    change j.cell (if seenLetter j.M.L ((Ten.neighborhood j.M.L j.M.B w x).side i) then _ else _) = _
    rw [eq,ite_eq_right l]
  left
  have eq : (Ten.neighborhood j.M.L j.M.B w x).side i = j.M.L.vacancy.vac := by
    change (Ten.port j.M.L j.M.B w x i).1 = _
    rw [Ten.port,dite_eq_right e]
  change j.cell (if seenLetter j.M.L ((Ten.neighborhood j.M.L j.M.B w x).side i) then _ else _) = _
  split
  · exact congrArg j.cell eq
  · rfl

/-- **No live nonadjacent cell in front of the source** from its read on, for the whole look. -/
theorem unseen {q : Time} (g : c.early) (keep : c.r.survives f.t) (room : f.v+look p.base.plan j.n ≤ f.t)
    (from₀ : c.r.when ≤ q) (upTo : q ≤ f.v+look p.base.plan j.n)
    (clear : f.v ≤ q → ¬j.present c.front q) :
    (j.inputAt c.r.source q).side c.r.aim = j.cell j.M.L.vacancy.vac := by
  refine (side_place c.r.aim).resolve_right ?_
  rintro ⟨r,s,see⟩
  change r = c.front ∨ Seventeen.strip c.front j.M.B c.r.aim r at s
  rcases le_or_gt f.v q with l|l
  · rcases s with s|s
    · exact clear l (s ▸ see.1)
    exact c.collide room keep (c.interfering g keep room l upTo s see.1)
  have same : j.h c.loss.y q = j.h c.loss.y c.r.when := (throughout j.ground.regular.right c.loss.event
    (c.r.time.1.le.trans from₀) l).trans (throughout j.ground.regular.right c.loss.event c.r.time.1.le (from₀.trans_lt l)).symm
  have live : j.present c.loss.y q := by
    have e : j.h c.loss.y q = j.h c.loss.y c.loss.prior :=
      throughout j.ground.regular.right c.loss.event (c.r.time.1.le.trans from₀) l
    unfold Stage.present
    rw [e]
    exact c.loss.old
  have crowd := abs_lt.mp (c.crowded s)
  have eq : r = c.loss.y := by
    by_contra ne
    have legal : separated j.M.L.vacancy j.M.B (atTime j.h q) := j.ground.regular.legal q
    have o := legal _ _ see.1 live
    have o' := legal _ _ live see.1
    omega
  subst eq
  exact see.2 (by rw [same]; exact (p.latent_iff j.n _).mpr c.r.latent)

/-- The request of the source stays up as long as the front is empty. -/
theorem sender (pre : c.clearBefore) (law : c.legalFront) (ok : c.sourceChecks) (g₀ : c.early)
    (room : f.v+look p.base.plan j.n ≤ f.t)
    (l : f.v ≤ t) (h : t ≤ f.t) (u : t ≤ f.v+look p.base.plan j.n)
    (clear : ∀ y, f.v ≤ y → y ≤ t → ¬j.present c.front y) :
    ((j.data c.r.source t).req c.r.aim).on = true := by
  let P := fun (n : ℕ) (x : Control.D j.s) =>
    (Control.reserve x (96-n) ∧ x.core.val.color = (j.data c.r.source c.r.when).core.val.color) ∧
      (x.req c.r.aim).on = true
  have keep := c.keeps pre law ok
  obtain ⟨_,_,⟨_,y⟩,_⟩ : j.fundedAt c.r.source c.r.when t P := pay_calls_from P (c.before_loss.le.trans l)
    (fun _ i k => ok _ i (k.trans h)) ⟨⟨c.r.paid.reserve,rfl⟩,c.r.paid.2.2.1.1⟩ (fun _ _ a => a.1.1.1.1) (by
      intro b ab bt prior y yb age _ step late n paid old
      have k : n+1 < 45 := budget45 (bt.trans (c.total u)) (by push_cast; exact paid)
      have yt := yb.le.trans bt
      have earlier : f.v < y+2*j.M.P.upper := by
        have q := c.r.time.2.2.trans (add_lt_add_left (ab.trans age) j.M.P.upper)
        exact q.trans_eq (by ring)
      have off : (j.inputAt c.r.source y).adjacent c.r.aim = false := by
        refine Bool.eq_false_iff.mpr fun a => ?_
        obtain ⟨z,_⟩ := nearby a
        rcases lt_or_ge y f.v with q|q
        · exact Bool.noConfusion ((pre.2 y q earlier old.1.2).symm.trans a)
        exact clear y q yt z
      have still : ¬Seventeen.moves (Control.pulseRead (j.inputAt c.r.source y))
          (j.data c.r.source y).depth := by
        apply Control.no_correction (j := c.r.aim)
        intro ad
        rw [off] at ad
        exact Bool.noConfusion ad
      have price : Control.reserve (j.data c.r.source y) (96-(n+1)+1) := by
        rw [show 96-(n+1)+1 = 96-n from by omega]
        exact old.1.1
      have now := (step.spend price (by omega) (fun _ => still)).1
      refine ⟨⟨now,(step.live_hue old.1.1.1 now.1.1).trans old.1.2⟩,?_⟩
      have req := step.request price.1.1 now.1.1 c.r.aim
      have on : ((j.inputAt c.r.source y).center.2.req c.r.aim).on = true := old.2
      rw [req,off]
      rcases late with late|same
      case inr =>
        refine settled_stays _ _ _ ?_
        change settled ((j.data c.r.source y).req c.r.aim)
        rw [same]
        exact c.r.paid.2.2.1
      have dark : ((j.inputAt c.r.source y).side c.r.aim).2.kind = .vac := by
        rw [c.unseen g₀ keep room late (yt.trans u) (fun q => clear y q yt)]
        exact congrArg (fun v => v.2.kind) (p.peeks j.n)
      rw [guarded_free _ _ (.inr (by simp [dark])),requestStep,ite_eq_right (by simp),
        ite_eq_left (by simp [on])]
      simp [ordinaryRequest,on])
  exact y

/-- The actual attacker's continuing raw bit pays the first race
when the aligned position has not yet filled. -/
theorem launches (pre : c.clearBefore) (law : c.legalFront) (ok : c.sourceChecks) (g : c.early)
    (t : f.v+look p.base.plan j.n ≤ f.t) : c.launch := by
  intro empty
  refine ⟨c.r.aim,?_⟩
  intro v l h
  have k := h
  have d := k.trans (funded (f := f))
  have q := c.reserved pre law ok l (d.trans t) d
  have eq : Ten.shift c.front (!c.r.aim) j.M.B = c.r.source := by
    unfold front; cases c.r.aim <;> simp [Ten.shift]
  rw [eq]
  exact ⟨j.ground.letters _ q.1,c.sender pre law ok g t l (d.trans t) d (fun _ i m => empty _ i (m.trans k))⟩

/-- The same protected issuer and its activated arm suffice for
§21.3's second attempt. No visibility assumption remains. -/
theorem repeats (pre : c.clearBefore) (law : c.legalFront) (ok : c.sourceChecks)
    (t : f.v+look p.base.plan j.n ≤ f.t) : c.repeatBid := by
  apply c.second_clock pre.1 (c.keeps pre law ok) t
  intro far b l k born
  have cap := time_left (f := f) k
  have test := law b l (k.trans ((funded (f := f)).trans t)) born
  refine ⟨test,?_⟩
  intro a lo hi
  have end₀ : a ≤ f.v+look p.base.plan j.n :=
    hi.trans (le_self_add.trans cap)
  have early : b+j.M.P.upper ≤ a := by
    refine le_trans ?_ lo
    have z := mul_le_mul_of_nonneg_right (show (1:Time) ≤ 17 by norm_num)
      (zero_le : 0 ≤ j.M.P.upper)
    rw [one_mul] at z
    exact add_le_add_right z _
  exact c.shows far born test l early (end₀.trans t) end₀
    (fun _ h y => c.reserved pre law ok (l.trans h.le) (y.le.trans (end₀.trans t))
      (y.le.trans end₀))

end Raid
end Stage
end
end Gacs.Paper.Frontier
