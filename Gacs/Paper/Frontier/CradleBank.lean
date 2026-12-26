module

public import Gacs.Paper.Frontier.CradleBankGoal

/-! §14.8. Charge 533 upper dwells per pitch towards one old writer, then rewind that column across the entire print interval. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {s : Level} {S D : Type} {A : Scene s S D}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {j : Bool}

/-- An old survivor at the target yields a continuous unbroken
nonmember prefix with the same modular address, including its calls. -/
theorem rewind (law : Table A) (orders : germOrders A)
    (c : Locus.Column A y a b) (seen : ∀ v ∈ Set.Icc a b, viewed A y v)
    (within : b ≤ a+reachSpan s) (base : Twelve.colony y (atCell A ⟨y,t⟩).toHead = o)
    (stock : Mature (atCell A ⟨y,t⟩) m) (pay : m+15000000*s.Q ≤ lossJ s)
    (upto : u ≤ t) (before : t ≤ b) : Bank A y o a u := by
  have d := c.short before
  have span := before.trans within
  have holds := d.old_unbroken law orders span stock (by omega)
  intro v past l
  rw [←c.high] at past
  have through := l.trans upto
  have sight := seen v ⟨le_self_add.trans past.le,through.trans before⟩
  have intact (r : Time) (p : r ∈ Set.Icc v t) :=
    d.old_live holds (past.trans_le p.1) p.2 law stock.live
  obtain ⟨h⟩ := d.lifetime (z':=⟨y,t⟩) through intact past le_rfl sight span
  have old := h.older_role law stock
  have idx := d.preserved law holds past through le_rfl
    (show presentResidue A y t (Locus.residue A y t) from ⟨stock.live,rfl⟩)
  refine ⟨⟨old.live,old.former,old.age.trans (Nat.add_le_add_left
    ((Nat.add_le_add_left h.charges m).trans pay) _)⟩,?_,?_⟩
  · unfold Twelve.colony
    rw [idx.2]
    exact base
  exact d.lifetime (z':=⟨y,u⟩) l (fun r k => intact r ⟨k.1,k.2.trans upto⟩)
    past upto sight span

theorem flows (stable : Fixed A) (h : Locus.Holding A x u t) :
    (atCell A ⟨x,u⟩).color = (atCell A ⟨x,t⟩).color := by
  have same (i : ℕ) (l : i ≤ h.n) :
      (A.F (h.letters 0)).color = (A.F (h.letters i)).color := by
    induction i with
    | zero => rfl
    | succ i ih => exact (ih (by omega)).trans (stable _ _ (h.move i l))
  change (A.F (A.h x u)).color = (A.F (A.h x t)).color
  rw [←h.first,←h.last]
  exact same _ le_rfl

/-- Work toward the desired pitch. No stride can use the
post-Finish blank date or cross a column outside the sight line. -/
theorem bank : BankGoal := by
  intro s S D A a b t u x y o i m j stable law orders clock kill scan window route stock limit
    past wait before
  induction i generalizing m x t with
  | zero =>
    have eq : y = x := by simpa using route.reach
    subst x
    obtain ⟨c,seen⟩ := scan 0 le_rfl
    simp only [Nat.cast_zero,zero_mul,sub_zero] at c seen
    have live := rewind law orders c seen window route.base stock (by omega) (u:=t) le_rfl before
    refine ⟨rewind law orders c seen window route.base stock (by omega) (le_self_add.trans wait) before,?_⟩
    intro v l z
    obtain ⟨_,_,⟨h⟩⟩ := live v l (z.trans (le_self_add.trans wait))
    exact flows stable h
  | succ i ih =>
    obtain ⟨c,seen⟩ := scan (i+1) le_rfl
    simp only [route.reach,add_sub_cancel_right] at c seen
    have col := c.short before
    obtain ⟨w,warm,eq⟩ := old_lag ((add_lt_add_left past _).trans_le wait)
    have earlier : a+A.M.P.upper < w := by rw [col.high]; exact le_self_add.trans_lt warm
    obtain ⟨v,r,pair,old,step⟩ := col.next_stock law orders clock kill (before.trans window)
      stock (by omega) route.internal earlier eq
      (fun v g => seen v ⟨le_self_add.trans (earlier.le.trans g.1),g.2.trans before⟩)
    have price : oldLag s (i+1) = oldLag s i+533*s.high := by simp [oldLag,add_mul]
    rw [price,←add_assoc] at wait
    have paid : u+oldLag s i ≤ w := le_of_add_le_add_right (wait.trans eq.ge)
    have trace := rewind law orders c seen window route.base stock (by omega) (u:=t) le_rfl before
    obtain ⟨_,_,⟨h⟩⟩ := trace v (le_self_add.trans_lt (warm.trans_le r.1)) r.2
    have same := (link_facts _ _ _ (contact pair).1).2.1.symm.trans (flows stable h)
    rw [←same]
    exact ih (fun n h => scan n (Nat.le_succ_of_le h))
      (route.next col.width step) old (by omega) (paid.trans r.1) (r.2.trans before)

end
end Gacs.Paper.Frontier.Cradle.Splice

