module

public import Cont.Clock

/-! A blocker born beside the arm under the candidate law: it wakes as a germ within one period and is in sight for 48 lower
dwells at least. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Control Gap15
open Ten (Input Rob)
open scoped Classical ENNReal
noncomputable section

section call
variable {s : Level} {i : Input (Control.S s)} {d : Control.D s} {n : ℕ}

def youngGerm (d : Control.D s) (n : ℕ) : Prop := Control.reserve d n ∧ d.kind = .germ

theorem young_same {d₀ : Control.D s} (k : d.kind = d₀.kind) (e : d.death = d₀.death) (a : d.core.val.age = d₀.core.val.age)
    (o : d.core.val.doomed = d₀.core.val.doomed) (y : youngGerm d₀ n) : youngGerm d n := by
  obtain ⟨⟨l,t,u⟩,g⟩ := y
  refine ⟨⟨k ▸ l,e ▸ t,?_⟩,k.trans g⟩
  rw [k,o,a]
  exact u

theorem Obeys.begins (o : Obeys i d) (h : firstRead i.center.2)
    (src : ∀ j, gOrder i j → (i.side j).2.core.val.age.val+48 < s.U) : youngGerm d 48 := by
  obtain ⟨d₀,f,k,e,a,u⟩ := o.old fun _ j c => Bool.noConfusion (h.2.1.symm.trans c.1)
  refine young_same k e a u ?_
  have g : d₀.kind = .germ := f.kind.trans (instant h)
  have l : d₀.kind.live := by simp [g,Kind.live]
  have w := change_latent _ f.clean h.1
  have start : (change i).death = fresh p₁ ∧ (change i).core.val.age.val+48 < s.U := by
    have gk := instant h
    generalize change i = c at w gk
    cases w with
    | start =>
      refine ⟨rfl,?_⟩
      change 0+48 < s.U
      have := (stages s).1
      unfold Level.U
      omega
    | hold => exact absurd (h.1.symm.trans gk) (by decide)
    | gone => exact absurd (show Kind.vac = Kind.germ from gk) (by decide)
    | member => exact absurd (show Kind.member = Kind.germ from gk) (by decide)
    | expand j k _ _ r _ _ _ =>
      refine ⟨rfl,src j ?_⟩
      rcases r with r|⟨g',r,q⟩
      · exact r.2
      · exact (h.2.2 _ _ q.2).elim
  have p := f.head l.1
  have de : d₀.death = (change i).death := by
    obtain ⟨x,rfl⟩ := f.on l.1
    rw [put_death]
    rfl
  refine ⟨⟨l,?_,Or.inr ?_⟩,g⟩
  · rw [de,start.1]; decide
  · rw [show d₀.core.val.age = (change i).core.val.age from congrArg Head.age p]
    exact start.2

theorem Obeys.keeps (o : Obeys i d) (y : youngGerm i.center.2 (n+1)) (small : n < 48) : youngGerm d n := by
  obtain ⟨d₀,f,k,e,a,u⟩ := o.old fun l => absurd (y.2.symm.trans l) (by decide)
  exact young_same k e a u (f.keeps_germ y.2 y.1 small)

end call

variable {s : Level} {S D : Type} {M : Rob S D} {z : Law s M} {h : History ℤ S} {y : ℤ} {b e o t : Time}

/-- A cell which stops being live is asleep and dying at that date. -/
theorem Law.falls (pass : passed M h) (legal : Regular M.L.vacancy M.B h) (oe : o < e) (clean : guard M h y e true)
    (lit : ∀ q, o ≤ q → q < e → (z.at' h y q).kind.live) (off : ¬(z.at' h y e).kind.live) :
    (z.at' h y e).kind = .latent ∧ (z.at' h y e).death.dying = true ∧
      ∃ v, v.kind.live ∧ (∃ q, o ≤ q ∧ q < e ∧ v = z.at' h y q) ∧ ∀ n, ¬youngGerm v (n+1) := by
  obtain ⟨d,od,de,sw,fail,_⟩ := firstExit legal.right legal.finite (P := fun v => (z.cell v).2.kind.live) oe.le (lit o le_rfl oe) off
  have ed : d = e := le_antisymm de (le_of_not_gt fun l => fail (lit d od.le l))
  subst ed
  obtain ⟨w,c,i,_⟩ := prior legal.finite (zero_le.trans_lt od) sw
  obtain ⟨q,oq,qd,same⟩ : ∃ q, o ≤ q ∧ q < d ∧ h y q = h y w := by
    rcases le_total o w with l|l
    · exact ⟨w,l,i.1,rfl⟩
    · exact ⟨o,le_rfl,od,throughout legal.right i l od⟩
  have live : (z.cell (h y w)).2.kind.live := same ▸ lit q oq qd
  have on : M.L.present (h y w) := (z.present _).mpr live.1
  obtain ⟨u,m,n,_,eq,made⟩ := observation pass legal.right legal.finite c i on clean
  have ob := z.writes (eq ▸ on) made
  have lu : (z.look h y u).center.2.kind.live := by
    change (z.cell (h y u)).2.kind.live
    rw [eq]; exact live
  obtain ⟨x₀,x₁⟩ := ob.sleeps lu off
  refine ⟨x₀,x₁,_,live,⟨q,oq,qd,by unfold Law.at'; rw [same]⟩,fun n yn => ?_⟩
  have yu : youngGerm (z.look h y u).center.2 (n+1) := by
    change youngGerm (z.cell (h y u)).2 (n+1)
    rw [eq]; exact yn
  obtain ⟨d₀,f,k,_⟩ := ob.old fun l => (lu.2 l).elim
  exact off (k ▸ f.covered_live yu.1)

def rest (d : Control.D s) : ℕ := Nat.findGreatest (youngGerm d) 48

theorem rest_zero {d : Control.D s} (no : ∀ n, ¬youngGerm d (n+1)) : rest d = 0 := by
  by_contra q
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero q
  have := Nat.findGreatest_of_ne_zero (P := youngGerm d) (n := 48) e (by omega)
  exact no n this

/-- **A newborn blocker stays in sight for 48 lower dwells** from the date at which it woke. -/
theorem Law.shows (pass : passed M h) (legal : Regular M.L.vacancy M.B h) (oe : o < e)
    (clean : ∀ q, o ≤ q → q ≤ e → guard M h y q true) (sw : switch h y o) (start : youngGerm (z.at' h y o) 48)
    (lit : ∀ q, o ≤ q → q < e → (z.at' h y q).kind.live) (off : ¬(z.at' h y e).kind.live) : o+48*M.P.lower < e := by
  obtain ⟨_,_,v,_,⟨q,oq,qe,ev⟩,none⟩ := z.falls pass legal oe (clean e oe.le le_rfl) lit off
  have f := debt_bound pass legal.right legal.finite (fun b l r => clean b l.le (r.trans qe.le)) oq sw
    (fun b l r => (z.present _).mpr (lit b l (r.trans_lt qe)).1) (fun v => rest (z.cell v).2) (by
      intro b l r _ u ou ub made
      have lu := lit u ou.le (ub.trans_le (r.trans qe.le))
      change rest (z.cell (h y u)).2 ≤ rest (z.cell (h y b)).2+1
      rcases Nat.eq_zero_or_eq_succ_pred (rest (z.cell (h y u)).2) with q₀|q₀
      · omega
      have yu := Nat.findGreatest_of_ne_zero (P := youngGerm (z.cell (h y u)).2) (n := 48) q₀ (by omega)
      have le : rest (z.cell (h y u)).2 ≤ 48 := Nat.findGreatest_le 48
      have yb := (z.writes ((z.present _).mpr lu.1) made).keeps yu (by omega)
      have := Nat.le_findGreatest (P := youngGerm (z.cell (h y b)).2) (n := 48) (by omega) yb
      change _ ≤ Nat.findGreatest _ 48+1
      omega)
  have r₀ : rest (z.cell (h y q)).2 = 0 := by
    have : v = (z.cell (h y q)).2 := ev
    rw [←this]; exact rest_zero none
  have r₁ : rest (z.cell (h y o)).2 = 48 := le_antisymm (Nat.findGreatest_le 48)
    (Nat.le_findGreatest (P := youngGerm (z.cell (h y o)).2) (n := 48) le_rfl start)
  rw [r₀,r₁] at f
  exact (by simpa using f : o+48*M.P.lower ≤ q).trans_lt qe

/-- A newborn wakes as a germ within two periods. -/
theorem Law.wakens (pass : passed M h) (legal : Regular M.L.vacancy M.B h) (clean : ∀ q, b ≤ q → q ≤ t → guard M h y q true)
    (there : M.L.present (h y b)) (sw : switch h y b) (new : firstRead (z.at' h y b)) (long : b+2*M.P.upper ≤ t)
    (src : ∀ q, b < q → q ≤ t → M.L.present (h y q) → ∀ j, gOrder (z.look h y q) j →
      ((z.look h y q).side j).2.core.val.age.val+48 < s.U) :
    ∃ o, b < o ∧ o ≤ b+2*M.P.upper ∧ switch h y o ∧ youngGerm (z.at' h y o) 48 ∧ ∀ q, b ≤ q → q < o → h y q = h y b := by
  have pos : 0 < M.P.upper := M.P.pos.trans_le M.P.ordered
  let m := b+2*M.P.upper
  have bm : b+M.P.upper ≤ m := add_le_add_right (by rw [two_mul]; exact le_self_add) _
  obtain ⟨q,bq,qm,ne⟩ : ∃ q, b ≤ q ∧ q ≤ m ∧ h y q ≠ h y b := by
    by_contra! same
    obtain ⟨b₁,b₁m,mb,sw₁⟩ := last_switch pass
      (show up M h y m from fun _ i f => (same _ (le_of_add_le_add_right (bm.trans f)) i) ▸ there)
      (fun _ i f => clean _ (le_of_add_le_add_right (bm.trans f.le)) (i.trans long)) (le_add_self.trans bm)
    have bb : b < b₁ := lt_of_add_lt_add_right (bm.trans_lt mb)
    rcases sw₁ with z₀|⟨v,⟨s₀,d₀,left⟩,off⟩
    · exact (zero_le.trans_lt bb).ne' z₀
    obtain ⟨i,i₀,i₁⟩ := exists_between (max_lt d₀ bb)
    have e := left i ((le_max_left _ _).trans_lt i₀) i₁
    have e₁ := same i ((le_max_right _ _).trans i₀.le) (i₁.le.trans b₁m)
    have e₂ := same b₁ bb.le b₁m
    exact off (e₂.trans (e₁.symm.trans e))
  obtain ⟨o,bo,oq,so,_,before⟩ := firstExit legal.right legal.finite (P := fun v => v = h y b) bq rfl ne
  obtain ⟨w,c,i,_⟩ := prior legal.finite (zero_le.trans_lt bo) so
  have bw : b ≤ w := by
    by_contra! l
    exact (i.2.2 b l sw).not_gt bo
  have ot := (oq.trans qm).trans long
  have e := before w bw i.1
  have on : M.L.present (h y w) := e ▸ there
  obtain ⟨u,wu,uo,_,eq,made⟩ := observation pass legal.right legal.finite c i on (clean o bo.le ot)
  have ut := (le_self_add.trans uo).trans ot
  have bu := bw.trans_lt wu
  refine ⟨o,bo,oq.trans qm,so,?_,before⟩
  refine (z.writes (eq ▸ on) made).begins ?_ (src u bu ut (eq ▸ on))
  change firstRead (z.cell (h y u)).2
  rw [eq,e]; exact new

end
end Gacs.Paper.SteadyBirth
