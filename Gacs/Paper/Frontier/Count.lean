module

public import Gacs.Paper.Frontier.Contact
public import Gacs.Paper.Control.FirstRead
public import Gacs.Paper.Control.Inheritance

/-! G → §21.3. Count actual physical commitments from an arbitrary sample, permitting an already pending read at the sample and charging the full lower dwell thereafter. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

namespace Stage
variable {p : Design} {d : ℝ} {j : Stage p d}


abbrev data (j : Stage p d) (x : ℤ) (t : Time) := (j.cell (j.h x t)).2

abbrev inputAt (j : Stage p d) (x : ℤ) (t : Time) :=
  j.take (Fourteen.ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.h t) x))

def fundedAt (j : Stage p d) (x : ℤ) (a t : Time) (P : ℕ → Control.D j.s → Prop) :=
  ∃ n : ℕ, a+(n:Time)*j.M.P.lower ≤ t+j.M.P.lower ∧ P n (j.data x t) ∧
    (n = 0 → ∀ w, a < w → w ≤ t → ¬switch j.h x w)

variable {x : ℤ} {a t : Time}

/-- Induct up to the first bad switch, so a sender proof can use the
child's behavior up to the strictly earlier read, and conversely.
The bound is absolute, even if the first switch was pending at a.
A read before a still shows the state of the date a. -/
theorem pay_calls_from (P : ℕ → Control.D j.s → Prop) (l : a ≤ t)
    (check : ∀ u, a < u → u ≤ t → guard j.M j.h x u true)
    (init : P 0 (j.data x a)) (present : ∀ n y, P n y → y.kind ≠ .vac)
    (step : ∀ b, a < b → b ≤ t →
      (∀ w, a ≤ w → w < b → j.fundedAt x a w P) →
      ∀ u, u < b → b < u+j.M.P.upper → (switch j.h x a → a < u) →
      Control.Follows (j.inputAt x u) (j.data x b) →
      (a ≤ u ∨ j.data x u = j.data x a) →
      ∀ n : ℕ, a+((n:Time)+1)*j.M.P.lower ≤ b+j.M.P.lower →
        P n (j.data x u) → P (n+1) (j.data x b)) :
    j.fundedAt x a t P := by
  have reg : Regular j.M.L.vacancy j.M.B j.h := j.ground.regular
  let Bad := {b | a < b ∧ b ≤ t ∧ switch j.h x b ∧ ¬j.fundedAt x a b P}
  have F : Bad.Finite := (reg.finite x t).subset fun _ k => ⟨k.2.1,k.2.2.1⟩
  have reduce (v : Time) (av : a ≤ v) (vt : v ≤ t) (fail : ¬j.fundedAt x a v P) :
      ∃ w ∈ Bad, w ≤ v := by
    obtain ⟨w,wv,k,e,hi⟩ := latest reg.right reg.finite x v
    by_cases h : a < w
    · refine ⟨w,⟨h,wv.trans vt,k,?_⟩,wv⟩
      rintro ⟨n,pay,ok,still⟩
      apply fail
      refine ⟨n,pay.trans (add_le_add_left wv _),?_,fun z => (still z _ h le_rfl k).elim⟩
      unfold data at *
      rwa [e]
    have same : j.h x a = j.h x v := by
      by_contra g
      obtain ⟨z,az,zv,sw⟩ := change_between reg.right av (Ne.symm g)
      exact h (az.trans_le (hi _ zv sw))
    refine (fail ⟨0,by simpa using av.trans (le_self_add : v ≤ v+j.M.P.lower),?_,
      fun _ _ g z sw => h (g.trans_le (hi _ z sw))⟩).elim
    unfold data
    rw [←same]
    exact init
  by_contra fail
  obtain ⟨v,m,_⟩ := reduce t l le_rfl fail
  have ne : F.toFinset.Nonempty := ⟨v,F.mem_toFinset.mpr m⟩
  let b := F.toFinset.min' ne
  have bad : b ∈ Bad := F.mem_toFinset.mp (Finset.min'_mem _ _)
  obtain ⟨ab,bt,sw,no⟩ := bad
  have before (w : Time) (aw : a ≤ w) (wb : w < b) : j.fundedAt x a w P := by
    by_contra y
    obtain ⟨z,mem,zw⟩ := reduce w aw (wb.le.trans bt) y
    exact wb.not_ge ((Finset.min'_le _ _ (F.mem_toFinset.mpr mem)).trans zw)
  obtain ⟨r,stamp,rb,top⟩ := prior reg.finite (zero_le.trans_lt ab) sw
  have old : ∃ n, P n (j.data x r) ∧
      (n = 0 ∨ a+(n:Time)*j.M.P.lower ≤ r+j.M.P.lower) ∧ (a ≤ r ∨ j.data x r = j.data x a) := by
    rcases le_or_gt a r with y|y
    · obtain ⟨n,pay,ok,_⟩ := before r y rb.1
      exact ⟨n,ok,Or.inr pay,.inl y⟩
    have same : j.data x r = j.data x a := by
      unfold data
      rw [←throughout reg.right rb y.le ab]
    exact ⟨0,same ▸ init,Or.inl rfl,.inr same⟩
  obtain ⟨n,pr,paid,late⟩ := old
  have occ := (p.present j.n _).mpr (present _ _ pr)
  have ck := check _ ab bt
  obtain ⟨u,ru,lag,age,eq,w⟩ := observation j.ok.2 reg.right reg.finite stamp rb occ ck
  have ub : u < b := (lt_add_of_pos_right _ (by have := j.M.P.pos; positivity :
    0 < j.M.P.lower/4)).trans_le lag
  have price : a+((n:Time)+1)*j.M.P.lower ≤ b+j.M.P.lower := by
    rw [add_mul,one_mul,←add_assoc]
    rcases paid with z|y
    · simpa [z] using add_le_add_left ab.le j.M.P.lower
    exact add_le_add_left (y.trans (Fourteen.lower j.ok.2 stamp rb occ (own_guard _ ck))) _
  apply no
  refine ⟨n+1,by push_cast; exact price,step _ ab bt before _ ub age
    (fun q => (top _ ab q).trans_lt ru) (j.physical _ _ _ w)
    (late.imp (fun q => q.trans ru.le) (fun q => (congrArg (fun v => (j.cell v).2) eq).trans q)) _ price ?_,by simp⟩
  unfold data
  change j.h x u = j.h x r at eq
  rw [eq]
  exact pr

theorem pay_calls (P : ℕ → Control.D j.s → Prop) (l : a ≤ t)
    (check : ∀ u, a < u → u ≤ t → guard j.M j.h x u true)
    (init : P 0 (j.data x a)) (present : ∀ n y, P n y → y.kind ≠ .vac)
    (step : ∀ b, a < b → b ≤ t →
      (∀ w, a ≤ w → w < b → j.fundedAt x a w P) →
      ∀ u, u < b → b < u+j.M.P.upper → (switch j.h x a → a < u) →
      Control.Follows (j.inputAt x u) (j.data x b) →
      ∀ n : ℕ, a+((n:Time)+1)*j.M.P.lower ≤ b+j.M.P.lower →
        P n (j.data x u) → P (n+1) (j.data x b)) :
    j.fundedAt x a t P :=
  pay_calls_from P l check init present
    (fun b ab bt pr u ub age fr f _ => step b ab bt pr u ub age fr f)

/-- Even allowing the partially elapsed first dwell, there are
fewer than 40 commitments in a 25-upper-period interval. -/
theorem budget40 {n : ℕ} (k : t ≤ a+25*j.M.P.upper)
    (b : a+(n:Time)*j.M.P.lower ≤ t+j.M.P.lower) : n < 40 := by
  by_contra! y
  have h : 2*j.M.P.upper ≤ 3*j.M.P.lower := (limits j.s).2.2.2.2
  have r := mul_le_mul_of_nonneg_right (show (40:Time) ≤ n by exact_mod_cast y)
    (zero_le : 0 ≤ j.M.P.lower)
  have pos := j.M.P.pos
  rw [←NNReal.coe_lt_coe] at pos
  rw [←NNReal.coe_le_coe] at h k r b
  push_cast at pos h k r b
  linarith

/-- The same count for the whole contact race, 29 upper periods. -/
theorem budget45 {n : ℕ} (k : t ≤ a+29*j.M.P.upper)
    (b : a+(n:Time)*j.M.P.lower ≤ t+j.M.P.lower) : n < 45 := by
  by_contra! y
  have h : 2*j.M.P.upper ≤ 3*j.M.P.lower := (limits j.s).2.2.2.2
  have r := mul_le_mul_of_nonneg_right (show (45:Time) ≤ n by exact_mod_cast y)
    (zero_le : 0 ≤ j.M.P.lower)
  have pos := j.M.P.pos
  rw [←NNReal.coe_lt_coe] at pos
  rw [←NNReal.coe_le_coe] at h k r b
  push_cast at pos h k r b
  linarith

/-- An asserted adjacency in a masked read exposes exactly the
same occupied physical site one body width away. -/
theorem nearby {i : Bool} (q : (j.inputAt x t).adjacent i = true) :
    j.present (Ten.shift x i j.M.B) t ∧
    ((j.inputAt x t).side i).2 = j.data (Ten.shift x i j.M.B) t := by
  let w := atTime j.h t
  let r := Ten.neighborhood j.M.L j.M.B w x
  change (ports j.M.L r).adjacent i = true at q
  change _ ∧ (j.cell ((ports j.M.L r).side i)).2 = _
  have g : j.M.L.present r.center ∧ seenLetter j.M.L (r.side i) := by
    by_contra e
    simp [ports,e] at q
  rw [(unchanged _ _ _ g.1 g.2).1]
  have n : (Ten.port j.M.L j.M.B w x i).2 = true :=
    (unchanged _ _ _ g.1 g.2).2.symm.trans q
  by_cases y : ∃ z, Ten.neighbor j.M.L j.M.B w x i z
  · have e : Ten.port j.M.L j.M.B w x i =
        (w y.choose,decide (y.choose = Ten.shift x i j.M.B ∧ j.M.L.fits (w x) (w y.choose))) := by
      rw [Ten.port,dite_eq_left y]
    rw [e] at n
    have e₀ : y.choose = Ten.shift x i j.M.B := (of_decide_eq_true n).1
    rw [←e₀]
    refine ⟨y.choose_spec.2.1,?_⟩
    change (j.cell (Ten.port j.M.L j.M.B w x i).1).2 = _
    rw [e]; rfl
  rw [Ten.port_of_absent _ y] at n
  contradiction

/-- Above the bottom an asserted adjacency joins cells of one color. -/
theorem nearby_hue {i : Bool} (up : j.s.n ≠ 0) (q : (j.inputAt x t).adjacent i = true) :
    (j.data x t).core.val.color = (j.data (Ten.shift x i j.M.B) t).core.val.color := by
  let w := atTime j.h t
  let r := Ten.neighborhood j.M.L j.M.B w x
  change (ports j.M.L r).adjacent i = true at q
  have g : j.M.L.present r.center ∧ seenLetter j.M.L (r.side i) := by
    by_contra e
    simp [ports,e] at q
  have n : (Ten.port j.M.L j.M.B w x i).2 = true :=
    (unchanged _ _ _ g.1 g.2).2.symm.trans q
  by_cases y : ∃ z, Ten.neighbor j.M.L j.M.B w x i z
  · rw [Ten.port,dite_eq_left y] at n
    obtain ⟨at₀,fit⟩ := of_decide_eq_true n
    rw [at₀] at fit
    exact p.fits_up up fit
  rw [Ten.port_of_absent _ y] at n
  contradiction

/-- Above the bottom an occupied site keeps its color, also through dormancy. -/
theorem keep_hue (up : j.s.n ≠ 0) (l : a ≤ t) (check : ∀ u, a < u → u ≤ t → guard j.M j.h x u true)
    (on : ∀ u, a ≤ u → u ≤ t → j.present x u) :
    (j.data x t).core.val.color = (j.data x a).core.val.color := by
  obtain ⟨_,_,k,_⟩ := pay_calls
    (fun _ (y : Control.D j.s) => y.kind ≠ .vac ∧ y.core.val.color = (j.data x a).core.val.color) l check
    ⟨(p.present j.n _).mp (on a le_rfl l),rfl⟩ (fun _ _ h => h.1) (by
      intro b ab bt _ u _ _ _ act n _ old
      have new := (p.present j.n _).mp (on b ab.le bt)
      refine ⟨new,?_⟩
      rcases act.inherits old.1 new with h|⟨i,ad,h⟩
      · exact h.trans old.2
      exact (h.trans (congrArg (fun v : Control.D j.s => v.core.val.color) (nearby ad).2)).trans
        ((nearby_hue up ad).symm.trans old.2))
  exact k.2

/-- Birth from a physically empty site loads all clocks required
for first activation, including the two extension counters. -/
theorem initialized (k : Ten.validStep j.M.L j.M.Tr j.h x a)
    (b : Ten.birth j.M.L j.h x a) : Control.firstRead (j.data x a) := by
  obtain ⟨v,l,q⟩ := k
  obtain ⟨w,m,y⟩ := b.2
  obtain ⟨i,e,step⟩ := j.allowed q
  apply step.canonical _ ((p.present j.n _).mp b.1)
  rw [e,left_unique l m]
  exact by_contradiction (fun g => y ((p.present j.n _).mpr g))

end Stage
end
end Gacs.Paper.Frontier
