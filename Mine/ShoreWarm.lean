module

public import Mine.ShoreEdge
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! A latent site whose two neighbours are latent too starts a germ at its next switch. A member is born only on a site that
was latent for 131 lower dwells, so of three adjoining births the third is 62 dwells or more later than the first. -/

@[expose] public section

namespace Gacs.Paper.Control
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven Twelve Thirteen Fourteen
open Fifteen Seventeen
open Ten (Input)
open scoped ENNReal
section
variable {s : Level} {i : Input (S s)} {d : D s}

theorem other_blank (blank : ∀ j, (i.side j).2 = blankData s) : other i = germStart i := by
  have none' (j g : Bool) : ¬extRequest i j g := by
    intro t
    have h := t.2.2.2.1
    change (i.side j).2.repair.wish (!j) = _ at h
    rw [blank j] at h
    cases g <;> exact Kind.noConfusion h
  have none₁ (j g : Bool) : ¬dueExt i j g := fun h => none' j g h.1
  have none₂ (j : Bool) : ¬gOrder i j := by
    intro t
    have h := t.1
    change (i.side j).2.kind = .germ at h
    rw [blank j] at h
    exact Kind.noConfusion h
  simp [other_quiet i none',plainOther,none',none₁,none₂]

theorem Follows.wakes (a : Follows i d) (k : i.center.2.kind = .latent) (dead : ∀ j, ¬(i.side j).2.kind.live) :
    d.kind = .germ := by
  have blank (j : Bool) := a.clean j (dead j)
  have off (j : Bool) : ¬Seventeen.offer (read i) j := by
    intro q
    have h := q.1.1
    change (i.side j).2.kind = .member at h
    rw [blank j] at h
    exact Kind.noConfusion h
  have first : prefer i = germStart i := by
    rw [prefer,dite_eq_right (off false),dite_eq_right (off true),other_blank blank]
  rw [a.kind,change,ite_eq_right (by rw [k]; decide),ite_eq_left k,dormant,first]
  rfl
end
end Gacs.Paper.Control

namespace Gacs.Paper.Gap15.Dormant
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a u v : Time} {d : ℕ}

/-- `dim` from any opening date, with the latent letters themselves. -/
theorem asleep (w : Dormant A d) (g : Ground A)
    (clean : ∀ i ∈ Set.Ioc a v, switch A.h x i → tested A ⟨x,i⟩ ∧ Fourteen.guard A.M A.h x i true)
    (z : switch A.h x v) (f : (A.F (A.h x v)).kind = .latent) (n : ℕ) (bound : n + (w.wait (A.h x v)).val ≤ d) :
    ∃ b ≤ v, (b ≤ a ∨ b+(n:Time)*A.M.P.lower ≤ v) ∧ ∀ y ∈ Set.Icc b v, (A.F (A.h x y)).kind = .latent := by
  induction n generalizing v with
  | zero =>
    refine ⟨v,le_rfl,.inr (by simp),?_⟩
    rintro y ⟨l,u⟩
    rwa [le_antisymm u l]
  | succ n ih =>
    rcases le_or_gt v a with old|e
    · refine ⟨v,le_rfl,.inl old,?_⟩
      rintro y ⟨l,u⟩
      rwa [le_antisymm u l]
    obtain ⟨i,y,m,k⟩ := prior g.regular.finite (zero_le.trans_lt e) z
    obtain ⟨t,p⟩ := clean _ ⟨e,le_rfl⟩ z
    have b := priorWrite g y m (w.hidden _ f).1 t p
    obtain ⟨l,c⟩ := w.previous b f (by omega)
    have joined (b : Time) (h₀ : ∀ y ∈ Set.Icc b i, (A.F (A.h x y)).kind = .latent) :
        ∀ y ∈ Set.Icc b v, (A.F (A.h x y)).kind = .latent := by
      rintro j ⟨bj,jv⟩
      rcases le_or_gt j i with u|u
      · exact h₀ j ⟨bj,u⟩
      rcases jv.eq_or_lt with h₁|h₁
      · rwa [h₁]
      rwa [throughout g.regular.right m u.le h₁]
    rcases le_or_gt i a with early|ai
    · refine ⟨i,m.1.le,.inl early,joined i ?_⟩
      rintro y ⟨l',u⟩
      rwa [le_antisymm u l']
    obtain ⟨b,bi,q,h₀⟩ := ih (fun j u => clean j ⟨u.1,u.2.trans m.1.le⟩) y l (by omega)
    have pay := lower g.tests y m (w.hidden _ l).1 (own_guard _ p)
    refine ⟨b,bi.trans m.1.le,q.imp_right fun q => ?_,joined b h₀⟩
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact (add_le_add_left q _).trans pay
end
end Gacs.Paper.Gap15.Dormant

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} (j : Stage p d) {x : ℤ} {a b c t u v τ₀ τ₁ τ₂ : Time} {k : Bool} {O : ℤ}

/-- The site holds a latent letter. -/
def sleeps (x : ℤ) (t : Time) : Prop := (j.A.F (j.A.h x t)).kind = .latent

/-- Three adjoining sites are never all latent for two dwells. -/
theorem no_sleep (mid : ∀ t ∈ Set.Icc a b, j.sleeps x t)
    (side : ∀ k, ∀ t ∈ Set.Icc a b, j.sleeps (Gap15.near j.A x k) t) (long : a+2*j.s.high ≤ b)
    (view : ∀ t, a ≤ t → t ≤ b → Fifteen.tested j.A ⟨x,t⟩ ∧ Fourteen.guard j.A.M j.A.h x t true) : False := by
  have g := j.ground
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have scale : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have within (t : Time) (h : b ≤ t+j.A.M.P.upper) : a+j.s.high ≤ t := by
    refine le_of_add_le_add_right (a:=j.s.high) (le_trans ?_ h)
    rw [add_assoc,←two_mul]
    exact long
  have in₀ (t : Time) (h : b ≤ t+j.A.M.P.upper) : a ≤ t := le_self_add.trans (within t h)
  obtain ⟨v,vb,bv,sv⟩ := last_switch g.tests (x:=x) (t:=b)
    (fun t l h => ((j.sleeper).hidden _ (mid t ⟨in₀ t h,l⟩)).1)
    (fun t l h => (view t (in₀ t h.le) l).2) (le_trans (le_trans (by
      change j.s.high ≤ 2*j.s.high
      rw [two_mul]; exact le_self_add) le_add_self) long)
  have av := within v bv.le
  obtain ⟨i,si,next,_⟩ := prior g.regular.finite (pos.trans_le (le_add_self.trans av)) sv
  have hv := (view v (le_self_add.trans av) vb).2
  have iv := next.1
  -- the letter before the switch
  have was : j.sleeps x i := by
    have low := priorWrite g si next ((j.sleeper).hidden _ (mid v ⟨le_self_add.trans av,vb⟩)).1
      (view v (le_self_add.trans av) vb).1 hv
    obtain ⟨m,mi⟩ := exists_between (max_lt iv (lt_of_lt_of_le (lt_add_of_pos_right a pos) av))
    have am := (le_max_right _ _).trans_lt mi.1
    have im := (le_max_left _ _).trans_lt mi.1
    have same := throughout g.regular.right next im.le mi.2
    have := mid m ⟨am.le,mi.2.le.trans vb⟩
    unfold sleeps at this ⊢
    rwa [same] at this
  have here := ((j.sleeper).hidden _ was).1
  have iv' : v ≤ i+j.A.M.P.upper := upper g.tests next here (arm_self _ hv) g.regular.right
  have ai : a ≤ i := le_of_add_le_add_right (av.trans iv')
  obtain ⟨t,it,tv,_,same,made⟩ := observation g.tests g.regular.right g.regular.finite si next here hv
  have tv' : t ≤ v := le_self_add.trans tv
  have at' : t ∈ Set.Icc a b := ⟨ai.trans it.le,tv'.trans vb⟩
  have follow := j.physical (atTime j.A.h t) x _ made
  have germ := follow.wakes (mid t at') (by
    intro k live
    have seen : Fourteen.seenLetter j.A.M.L ((Fourteen.ports j.A.M.L
      (Ten.neighborhood j.A.M.L j.A.M.B (atTime j.A.h t) x)).side k) := j.ground.letters _ live
    have some' : Fourteen.seenLetter j.A.M.L (Ten.port j.A.M.L j.A.M.B (atTime j.A.h t) x k).1 := by
      by_contra off
      have gone : (Fourteen.ports j.A.M.L (Ten.neighborhood j.A.M.L j.A.M.B (atTime j.A.h t) x)).side k =
          j.A.M.L.vacancy.vac := ite_eq_right off
      rw [gone] at seen
      exact seen.1 j.A.M.L.vacancy.empty
    by_cases h : ∃ y, Ten.neighbor j.A.M.L j.A.M.B (atTime j.A.h t) x k y
    swap
    · rw [Ten.port_of_absent _ h] at some'
      exact some'.1 j.A.M.L.vacancy.empty
    obtain ⟨y,ny⟩ := h
    have sep := j.ok.1.1.legal t
    have port : Ten.port j.A.M.L j.A.M.B (atTime j.A.h t) x k = (j.A.h y t,decide (y = Ten.shift x k j.A.M.B ∧ j.A.M.L.fits (j.A.h x t) (j.A.h y t))) :=
      Ten.port_of_neighbor _ sep ny
    rw [port] at some'
    have asleep := (j.sleeper).hidden _ (side k t at')
    have one := ny.2.2.1
    have apart := sep x y ny.1 ny.2.1
    have apart' := sep y x ny.2.1 ny.1
    have two := sep y (Gap15.near j.A x k) ny.2.1 asleep.1
    have two' := sep (Gap15.near j.A x k) y asleep.1 ny.2.1
    have spot : y = Gap15.near j.A x k := by
      have step : Gap15.near j.A x k = if k then x+j.s.B else x-j.s.B := rfl
      change if k then x < y ∧ y < x+2*(j.s.B:ℤ) else x-2*(j.s.B:ℤ) < y ∧ y < x at one
      change x < y → x+(j.s.B:ℤ) ≤ y at apart
      change y < x → y+(j.s.B:ℤ) ≤ x at apart'
      change y < _ → y+(j.s.B:ℤ) ≤ _ at two
      change _ < y → _+(j.s.B:ℤ) ≤ y at two'
      rw [step] at two two' ⊢
      cases k <;> simp only [Bool.false_eq_true,ite_true,ite_false] at one two two' ⊢ <;> omega
    rw [spot] at some'
    exact some'.2 asleep.2)
  have now := mid v ⟨le_self_add.trans av,vb⟩
  exact Kind.noConfusion ((show (j.A.F (j.A.h x v)).kind = .germ from germ).symm.trans now)

/-- The site was latent for 131 lower dwells up to that date. -/
def rested (x : ℤ) (t : Time) : Prop :=
  ∃ a, a+131*j.s.low ≤ t ∧ ∀ u ∈ Set.Ico a t, j.sleeps x u

theorem rest_of_birth (f : funded j.s) (birth : Locus.Taken j.A x c b O u v k) (at' : a+132*j.s.high ≤ u)
    (clean : ∀ i ∈ Set.Ioc a u, Fifteen.tested j.A ⟨x,i⟩ ∧ Fourteen.guard j.A.M j.A.h x i true) :
    j.rested x v := by
  have g := j.ground
  obtain ⟨asleep,one,_⟩ := birth.grant.issued (birth.kept v ⟨le_rfl,birth.latest⟩).2 (j.protocol f).heal
  obtain ⟨z,zu,sz,same,top⟩ := latest g.regular.right g.regular.finite x u
  rw [same] at asleep one
  obtain ⟨β,βz,when',run⟩ := (j.sleeper).asleep g (a:=a) (fun i h _ => clean i ⟨h.1,h.2.trans zu⟩) sz asleep 131
    (by rw [show ((j.sleeper).wait (j.A.h x z)).val = 1 from one]; decide)
  have order : j.s.low ≤ j.s.high := j.M.P.ordered
  have uv : u ≤ v := le_self_add.trans birth.read
  refine ⟨β,?_,?_⟩
  · rcases when' with old|paid
    · refine ((add_le_add old ?_).trans at').trans uv
      exact mul_le_mul (by norm_num) order zero_le zero_le
    exact (show β+131*j.s.low ≤ z by exact_mod_cast paid).trans (zu.trans uv)
  rintro t ⟨l,h⟩
  have hold := birth.grant.2.2.2
  unfold sleeps
  rcases le_or_gt t z with e|e
  · exact run t ⟨l,e⟩
  rcases le_or_gt u t with e'|e'
  · rw [hold t ⟨e',h⟩,same]; exact asleep
  have still : j.A.h x t = j.A.h x z := by
    by_contra d'
    obtain ⟨r,o,w',p'⟩ := change_between g.regular.right e.le d'
    exact (top r (w'.trans e'.le) p').not_gt o
  rw [still]; exact asleep

/-- Of three adjoining births the last is at least 62 dwells later than the first. -/
theorem rest_gap (r₀ : j.rested (Gap15.near j.A x k) τ₀) (r₁ : j.rested x τ₁) (r₂ : j.rested (Gap15.near j.A x (!k)) τ₂)
    (one : τ₀ ≤ τ₁) (two : τ₁ ≤ τ₂) (view : ∀ t, a ≤ t → t ≤ τ₁ →
      Fifteen.tested j.A ⟨x,t⟩ ∧ Fourteen.guard j.A.M j.A.h x t true) (late : a+132*j.s.high ≤ τ₂) :
    τ₀+62*j.s.high ≤ τ₂ := by
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have order : j.s.low ≤ j.s.high := j.M.P.ordered
  have ratio : j.s.high ≤ 2*j.s.low := by
    have a := (limits j.s).2.2.2.2
    simp only [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_ofNat] at a ⊢
    linarith [(j.s.low).coe_nonneg]
  obtain ⟨β₀,h₀,s₀⟩ := r₀
  obtain ⟨β₁,h₁,s₁⟩ := r₁
  obtain ⟨β₂,h₂,s₂⟩ := r₂
  obtain ⟨α,hα⟩ := exists_add_of_le (le_add_self.trans h₂)
  rw [add_comm] at hα
  have le (β τ : Time) (h : β+131*j.s.low ≤ τ) (g : τ ≤ τ₂) : β ≤ α := by
    refine le_of_add_le_add_right (a:=131*j.s.low) ?_
    rw [←hα]; exact h.trans g
  have aα : a ≤ α := by
    refine le_of_add_le_add_right (a:=131*j.s.low) ?_
    rw [←hα]
    exact (add_le_add_right (mul_le_mul (by norm_num) order zero_le zero_le) _).trans late
  by_contra short
  have lt := not_le.mp short
  have room : α+3*j.s.high < τ₀ := by
    refine lt_of_add_lt_add_right (a:=62*j.s.high) (lt_of_le_of_lt ?_ lt)
    rw [hα,add_assoc]
    refine add_le_add_right ?_ _
    simp only [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_add] at ratio ⊢
    linarith [(j.s.low).coe_nonneg]
  have stop : α+2*j.s.high < τ₀ :=
    lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) room
  refine j.no_sleep (a:=α) (b:=α+2*j.s.high) (x:=x)
    (fun t h => s₁ t ⟨(le _ _ h₁ two).trans h.1,(h.2.trans_lt stop).trans_le one⟩) ?_ le_rfl
    (fun t l h => view t (aα.trans l) ((h.trans stop.le).trans one))
  intro c t h
  by_cases e : c = k
  · subst c
    exact s₀ t ⟨(le _ _ h₀ (one.trans two)).trans h.1,h.2.trans_lt stop⟩
  have e' : c = !k := by cases c <;> cases k <;> simp_all
  subst c
  exact s₂ t ⟨(le _ _ h₂ le_rfl).trans h.1,((h.2.trans_lt stop).trans_le one).trans_le two⟩
end
end Gacs.Paper.Frontier.Stage
