module

public import Channel.Cell
public import Channel.Yard
public import Gacs.Paper.Frontier.Erasure
public import Gacs.Paper.Frontier.Signal

/-! §21.3. The facts of `Yard` on `stay` and `drop`, from the rule. All dates are in a zone without damage. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal NNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {c R x y : ℤ} {T₀ E a b s t u : Time}

/-- No damage is near `c` from `T₀` to `E`. -/
def placid (j : Stage p d) (c R : ℤ) (T₀ E : Time) :=
  ∀ y, |y-c| ≤ R → ∀ t, T₀ ≤ t → t ≤ E → Fourteen.guard j.M j.h y t true

def grown (n : ℕ) (z : Control.D j.s) :=
  (n = 0 ∧ Control.firstRead z) ∨ (Control.reserve z (230-n) ∧ z.kind = .germ)

/-- A letter just after its birth: grown, and its creation timers have run for at most `n` calls. -/
def early (n : ℕ) (z : Control.D j.s) := grown (j := j) n z ∧ ∀ k, 16 ≤ quick (z.req k)+n

theorem grown.kind {n : ℕ} {z : Control.D j.s} (g : grown (j := j) n z) : z.kind = .latent ∨ z.kind = .germ :=
  g.imp (fun h => h.2.1) (fun h => h.2)

theorem count_calls {n N M : ℕ} (k : t ≤ a+(N:Time)*j.M.P.upper) (b : a+(n:Time)*j.M.P.lower ≤ t+j.M.P.lower)
    (big : 3*N+2 < 2*M) : n < M := by
  by_contra! y
  have h : 2*j.M.P.upper ≤ 3*j.M.P.lower := (limits j.s).2.2.2.2
  have r := mul_le_mul_of_nonneg_right (show (M:Time) ≤ n by exact_mod_cast y) (zero_le : 0 ≤ j.M.P.lower)
  have q := mul_le_mul_of_nonneg_left h (zero_le : 0 ≤ (N:Time))
  have v := mul_lt_mul_of_pos_right (show (3*N+2:Time) < 2*M by exact_mod_cast big) j.M.P.pos
  rw [←NNReal.coe_lt_coe] at v
  rw [←NNReal.coe_le_coe] at k r b q
  push_cast at k r b q v
  linarith

/-- The first letter of a birth. -/
theorem born_early (late : j.M.P.upper < b) (g : Fourteen.guard j.M j.h x b true) (e : Ten.birth j.M.L j.h x b) :
    early (j := j) 0 (j.data x b) := by
  obtain ⟨v,l,step⟩ := j.late_valid late g e
  obtain ⟨w,m,off⟩ := e.2
  obtain ⟨i,q,f⟩ := j.allowed step
  have vac : i.center.2.kind = .vac := by
    rw [q,left_unique l m]
    exact by_contradiction fun g => off ((p.present j.n _).mpr g)
  have nv := (p.present j.n _).mp e.1
  refine ⟨.inl ⟨rfl,f.canonical vac nv⟩,fun k => ?_⟩
  rw [(f.fresh vac nv).2.2.2 k,Control.quick_unloaded]

/-- **A newborn is grown for 150 periods.** -/
theorem newborn (z : placid j c R T₀ E) (warm : j.M.P.upper < T₀) (loc : |x-c| + j.M.B ≤ R) (e : Ten.birth j.M.L j.h x b)
    (Tb : T₀+j.M.P.upper ≤ b) (bt : b ≤ t) (tE : t ≤ E) (soon : t ≤ b+150*j.M.P.upper) :
    j.fundedAt x b t (early (j := j)) := by
  have T₀b : T₀ ≤ b := le_self_add.trans Tb
  have here : |x-c| ≤ R := by have := Int.natCast_nonneg j.M.B; omega
  have sw : switch j.h x b := by
    obtain ⟨old,e',q⟩ := e.2
    exact .inr ⟨old,e',fun z => q (z ▸ e.1)⟩
  apply pay_calls _ bt (fun q bq qt => z x here q (T₀b.trans bq.le) (qt.trans tE))
    (born_early (warm.trans_le T₀b) (z x here b T₀b (bt.trans tE)) e)
  · rintro n q ⟨g,_⟩
    rcases g.kind with k | k <;> rw [k] <;> decide
  intro v bv vt _ w wv _ key f n pay old
  have bw := key sw
  have small : n+1 < 230 := count_calls (N := 150) (by push_cast; exact vt.trans soon) (by push_cast; exact pay) (by norm_num)
  obtain ⟨g,q⟩ := old
  have next : Control.reserve (j.data x v) (230-(n+1)) ∧ (j.data x v).kind = .germ := by
    rcases g with ⟨_,g⟩ | ⟨g,k⟩
    · have y := f.begins_long g (fun i ad kg wish => by
        obtain ⟨_,eq⟩ := nearby ad
        rw [eq] at kg ⊢
        have wish' : (Control.actor (j.cell (j.h (Ten.shift x i j.M.B) w))).wish (!i) = .germ := by
          change (j.data (Ten.shift x i j.M.B) w).repair.toActor.wish (!i) = _
          rw [← eq]
          exact wish
        have m := SteadyBirth.germ_mute (j := j) warm (Tb.trans bw.le)
          (fun τ l1 l2 => z _ (by
            have := abs_sub_le (Ten.shift x i j.M.B) x c
            have : |Ten.shift x i j.M.B-x| = j.M.B := by cases i <;> simp [Ten.shift]
            omega) τ l1 (l2.trans (wv.le.trans (vt.trans tE)))) kg wish'
        have st := stages j.s
        have big : 4*j.s.Q ≤ j.s.U := by unfold Level.U; omega
        have m' : (j.data (Ten.shift x i j.M.B) w).core.val.age.val ≤ j.s.U-10200000000*j.s.Q := m
        have fin : (j.data (Ten.shift x i j.M.B) w).core.val.age.val + 230 < j.s.U := by omega
        exact fin)
      exact ⟨y.1.weaken (Nat.sub_le ..),y.2⟩
    · rw [show 230-n = 230-(n+1)+1 by omega] at g
      exact f.keeps_long k g (by omega)
  refine ⟨.inr next,fun k => ?_⟩
  have was : (j.inputAt x w).center.2.kind ≠ .vac := by
    change (j.data x w).kind ≠ .vac
    rcases g.kind with k | k <;> rw [k] <;> decide
  have pays := f.quick_pays was (by rw [next.2]; decide) k
  have := q k
  change 16 ≤ quick ((j.inputAt x w).center.2.req k)+n at this
  omega

/-- A site which was empty in the last 150 periods is empty or has a grown letter. -/
theorem since (z : placid j c R T₀ E) (warm : j.M.P.upper < T₀) (loc : |x-c| + j.M.B ≤ R) (Ts : T₀+j.M.P.upper ≤ s)
    (st : s ≤ t) (tE : t ≤ E) (soon : t ≤ s+150*j.M.P.upper) (no : ¬j.present x s) (o : j.present x t) :
    ∃ b, s < b ∧ b ≤ t ∧ j.fundedAt x b t (early (j := j)) ∧ Ten.birth j.M.L j.h x b := by
  obtain ⟨b,sb,bt,e,_⟩ := first_birth (M := j.M) j.ground.regular st no o
  exact ⟨b,sb,bt,newborn z warm loc e (Ts.trans sb.le) bt tE (soon.trans (add_le_add_left sb.le _)),e⟩

theorem since_kind (z : placid j c R T₀ E) (warm : j.M.P.upper < T₀) (loc : |x-c| + j.M.B ≤ R) (Ts : T₀+j.M.P.upper ≤ s)
    (st : s ≤ t) (tE : t ≤ E) (soon : t ≤ s+150*j.M.P.upper) (no : ¬j.present x s) :
    (j.data x t).kind ≠ .member ∧ ((j.data x t).kind = .latent → (j.data x t).death.dying = false) := by
  by_cases o : j.present x t
  · obtain ⟨b,_,_,⟨n,_,⟨g,_⟩,_⟩,_⟩ := since z warm loc Ts st tE soon no o
    rcases g with ⟨_,g⟩ | ⟨_,g⟩
    · exact ⟨by rw [g.1]; decide,fun _ => g.2.1⟩
    · exact ⟨by rw [g]; decide,fun k => Kind.noConfusion (g.symm.trans k)⟩
  · have v : (j.data x t).kind = .vac := by_contradiction fun q => o ((p.present j.n _).mpr q)
    exact ⟨by rw [v]; decide,fun k => Kind.noConfusion (v.symm.trans k)⟩

/-- **A newborn stays.** -/
theorem cordon_stays (z : placid j c R T₀ E) (warm : j.M.P.upper < T₀) (loc : |x-c| + j.M.B ≤ R) (Ts : T₀+j.M.P.upper ≤ s)
    (su : s ≤ u) (ut : u ≤ t) (soon : t ≤ s+150*j.M.P.upper) (tE : t ≤ E) (no : ¬j.present x s) (o : j.present x u) :
    j.present x t := by
  obtain ⟨b,sb,bu,e,_⟩ := first_birth (M := j.M) j.ground.regular su no o
  obtain ⟨n,_,⟨g,_⟩,_⟩ := newborn z warm loc e (Ts.trans sb.le) (bu.trans ut) tE (soon.trans (add_le_add_left sb.le _))
  apply (p.present j.n _).mpr
  rcases g.kind with k | k
  · change (j.data x t).kind ≠ .vac
    rw [k]; decide
  · change (j.data x t).kind ≠ .vac
    rw [k]; decide

/-- **No removal request in the first 5 periods.** -/
theorem calls_late (z : placid j c R T₀ E) (warm : j.M.P.upper < T₀) (loc : |x-c| + j.M.B ≤ R) (Ts : T₀+j.M.P.upper ≤ s)
    (st : s ≤ t) (tE : t ≤ E) (soon : t ≤ s+5*j.M.P.upper) (o : j.present x t) {k : Bool} (up : settled ((j.data x t).req k)) :
    j.present x s := by
  by_contra no
  have hH := j.M.P.upper.2
  obtain ⟨b,sb,bt,⟨n,pay,⟨_,q⟩,_⟩,_⟩ := since z warm loc Ts st tE (by
    refine soon.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) s)) no o
  have small : n < 9 := count_calls (N := 5) (by push_cast; exact soon.trans (add_le_add_left sb.le _)) pay (by norm_num)
  have := q k
  rw [Control.quick_settled up] at this
  omega

/-- **The remover cordon_stays for 80 periods.** The place between it and the lost body has no member before, by the lost body,
nor after, since a newborn is no member for a long time. So no correction moves the age of the remover. -/
theorem remover {v : Time} (z : placid j c R T₀ E) (warm : j.M.P.upper < T₀) (loc : |x-c| + 3*j.M.B ≤ R)
    (b : j.Loss x v) (r : Removal b) (Tr : T₀+2*j.M.P.upper ≤ r.when) (l : r.when ≤ t) (tE : t ≤ E)
    (soon : t ≤ r.when+80*j.M.P.upper)
    (ink : (j.data r.source r.when).core.val.color = (j.data b.y r.when).core.val.color) : j.present r.source t := by
  obtain ⟨g₀,hg⟩ : ∃ g₀, g₀+j.M.P.upper = r.when :=
    ⟨r.when-j.M.P.upper,tsub_add_cancel_of_le (le_trans (by rw [two_mul]; exact le_add_self.trans (le_add_self)) Tr)⟩
  have low : T₀+j.M.P.upper ≤ g₀ := by
    rw [← hg,two_mul,← add_assoc] at Tr
    exact le_of_add_le_add_right Tr
  have g₀g : g₀ ≤ r.when := hg ▸ le_self_add
  have T₀g : T₀ ≤ r.when := (le_self_add.trans low).trans g₀g
  obtain ⟨oy,oe,side,_⟩ := r.fromSide
  have near := abs_lt.mp b.near
  have miss : ¬r.source = Ten.shift b.y r.dir j.M.B := fun e => r.missed ⟨e,.inr ink⟩
  have s₁ : b.y < r.source → b.y+(j.M.B:ℤ) ≤ r.source := j.ground.regular.legal r.when _ _ oy oe
  have s₂ : r.source < b.y → r.source+(j.M.B:ℤ) ≤ b.y := j.ground.regular.legal r.when _ _ oe oy
  have loc' := abs_le.mp (show |x-c| ≤ R-3*j.M.B by omega)
  let f := Ten.shift r.source (!r.dir) j.M.B
  have fy : |f-b.y| < j.M.B ∧ f ≠ b.y := by
    rw [abs_lt]
    dsimp only [f]
    cases k : r.dir <;> simp [k,Ten.nearSide,Ten.shift] at side miss ⊢ <;> omega
  have ey : |r.source-b.y| < 2*j.M.B := by
    rw [abs_lt]
    cases k : r.dir <;> simp [k,Ten.nearSide] at side <;> omega
  have fy' := abs_lt.mp fy.1
  have ey' := abs_lt.mp ey
  have B₀ := Int.natCast_nonneg j.M.B
  -- the lost body was there one period before the call
  have y₀ : j.present b.y g₀ := by
    by_contra no
    have k := (since_kind z warm (x := b.y) (by rw [← le_sub_iff_add_le,abs_le]; omega) low g₀g (l.trans tE)
      (by rw [← hg]; exact add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num)) _) no).2 r.latent
    have m : (j.data b.y r.when).death.dying = true := r.marked
    rw [k] at m
    contradiction
  have f₀ : ¬j.present f g₀ := by
    intro o
    have a₁ : f < b.y → f+(j.M.B:ℤ) ≤ b.y := j.ground.regular.legal g₀ _ _ o y₀
    have a₂ : b.y < f → b.y+(j.M.B:ℤ) ≤ f := j.ground.regular.legal g₀ _ _ y₀ o
    have := fy.2
    omega
  have start : Control.reserve (j.data r.source r.when) 130 := r.paid.reserve_long
  obtain ⟨n,_,o,_⟩ : j.fundedAt r.source r.when t (fun n q => Control.reserve q (130-n)) := by
    apply pay_calls _ l (fun q bq qt => z _ (by rw [abs_le]; omega) q (T₀g.trans bq.le) (qt.trans tE)) start
      (fun _ _ q => q.1.1)
    intro v bv vt _ w wv wH _ call n pay old
    have small : n+1 < 122 := count_calls (N := 80) (by push_cast; exact vt.trans soon) (by push_cast; exact pay) (by norm_num)
    rw [show 130-n = 130-(n+1)+1 by omega] at old
    refine (call.spend_long old (by omega) (fun _ => Control.no_correction (j := !r.dir) fun ad => ?_)).1
    rw [(nearby ad).2]
    have w₀ : g₀ ≤ w := by
      have : g₀+j.M.P.upper < w+j.M.P.upper := by rw [hg]; exact bv.trans wH
      exact (lt_of_add_lt_add_right this).le
    refine (since_kind z warm (x := f) (by rw [← le_sub_iff_add_le,abs_le]; omega) low w₀ (wv.le.trans (vt.trans tE)) ?_ f₀).1
    refine (wv.le.trans (vt.trans soon)).trans ?_
    rw [← hg,add_assoc,← one_add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  exact (p.present j.n _).mpr o.1.1

/-- **The remover was there 5 periods before.** -/
theorem remover_before {v : Time} (z : placid j c R T₀ E) (warm : j.M.P.upper < T₀) (loc : |x-c| + 4*j.M.B ≤ R)
    (b : j.Loss x v) (r : Removal b) (Ts : T₀+j.M.P.upper ≤ s) (l : s ≤ r.when) (tE : r.when ≤ E)
    (soon : r.when ≤ s+5*j.M.P.upper) : j.present r.source s := by
  obtain ⟨_,oe,side,_⟩ := r.fromSide
  have near := abs_lt.mp b.near
  have loc' := abs_le.mp (show |x-c| ≤ R-4*j.M.B by omega)
  refine calls_late z warm ?_ Ts l tE soon oe r.paid.2.2.1
  rw [← le_sub_iff_add_le,abs_le]
  cases k : r.dir <;> simp [k,Ten.nearSide] at side <;> omega

/-- A body which is lost has a loss read. -/
theorem lost (z : placid j c R T₀ E) (loc : |x-c| ≤ R) (Tu : T₀ ≤ u) (ut : u ≤ t) (tE : t ≤ E) (o : j.present x u)
    (no : ¬j.present x t) : ∃ v, u < v ∧ v ≤ t ∧ ∃ b : j.Loss x v, b.y = x ∧ Nonempty (Removal b) := by
  have reg : Regular j.M.L.vacancy j.M.B j.h := j.ground.regular
  obtain ⟨v,uv,vt,sw,gone,before⟩ := Seventeen.firstExit reg.right reg.finite (P := j.M.L.present) ut o no
  obtain ⟨q,m,e,last⟩ := prior reg.finite (zero_le.trans_lt uv) sw
  have old : j.present x q := by
    rcases le_total q u with k | k
    · have := throughout reg.right e k uv
      unfold present
      rw [← this]
      exact o
    · exact before q k e.1
  let b : j.Loss x v := ⟨x,q,by rw [sub_self,abs_zero]; exact_mod_cast j.M.width,m,e,old,gone⟩
  exact ⟨v,uv,vt,b,rfl,b.removal (b.observation (z x loc v (Tu.trans uv.le) (vt.trans tE)))⟩

/-- All bodies near `c` have one color in an interval. Bodies of two colors can stand side by side, and then one of them
may remove the other without being displaced. -/
def inked (j : Stage p d) (c R : ℤ) (T E : Time) : Prop :=
  ∀ y z, |y-c| ≤ R → |z-c| ≤ R → ∀ r ∈ Set.Icc T E, j.present y r → j.present z r →
    (j.data y r).core.val.color = (j.data z r).core.val.color

/-- **The two facts of `Yard` on the life of the upper bodies.** -/
theorem yard {T : Time} (z : placid j c (R+4*j.M.B) T₀ E) (warm : j.M.P.upper < T₀) (TT : T₀+2*j.M.P.upper ≤ T)
    (one : inked j c (R+2*j.M.B) T E)
    (touch : ∀ k s, |k-c| ≤ R → T+28*j.M.P.upper ≤ s → s ≤ E →
      ∃ z r, |z-k| < (j.M.B:ℤ) ∧ r ≤ s ∧ s < r+28*j.M.P.upper ∧ j.present z r) :
    Cordon.Yard (j.M.B:ℤ) j.M.P.upper (j.M.P.lower/8) T E c R j.present := by
  have dbl : j.M.P.upper ≤ 2*j.M.P.upper := le_mul_of_one_le_left zero_le (by norm_num)
  have TT' : T₀+j.M.P.upper ≤ T := (add_le_add_right dbl _).trans TT
  have B₀ : (0:ℤ) < j.M.B := by exact_mod_cast j.M.width
  have small : j.M.P.lower/8 ≤ j.M.P.upper := (div_le_self zero_le (by norm_num)).trans (limits j.s).2.2.2.1
  refine ⟨B₀,fun y w t oy ow ne => ?_,touch,fun q s u t loc Ts su ut soon tE no o =>
    cordon_stays z warm (by omega) (TT'.trans Ts) su ut soon tE no o,small,fun q u t loc Tu ut tE o no => ?_⟩
  · have a₁ : y < w → y+(j.M.B:ℤ) ≤ w := j.ground.regular.legal t _ _ oy ow
    have a₂ : w < y → w+(j.M.B:ℤ) ≤ y := j.ground.regular.legal t _ _ ow oy
    rw [le_abs]
    omega
  obtain ⟨v,uv,vt,b,eq,⟨r⟩⟩ := lost z (by omega) ((le_self_add.trans TT').trans (le_self_add.trans Tu)) ut tE o no
  obtain ⟨oy,oe,side,_⟩ := r.fromSide
  have s₁ : b.y < r.source → b.y+(j.M.B:ℤ) ≤ r.source := j.ground.regular.legal r.when _ _ oy oe
  have s₂ : r.source < b.y → r.source+(j.M.B:ℤ) ≤ b.y := j.ground.regular.legal r.when _ _ oe oy
  have gv : r.when ≤ v := le_self_add.trans r.time.2.1
  have vg := r.time.2.2
  have Tg : T ≤ r.when := by
    have : T+j.M.P.upper < r.when+j.M.P.upper := (Tu.trans_lt uv).trans vg
    exact (lt_of_add_lt_add_right this).le
  have far : |r.source-c| ≤ R+2*j.M.B := by
    have l := abs_le.mp loc
    rw [abs_le]
    cases k : r.dir <;> simp [k,Ten.nearSide] at side <;> omega
  have ink := one r.source b.y far (by rw [eq]; omega) r.when ⟨Tg,gv.trans (vt.trans tE)⟩ oe oy
  have miss : ¬r.source = Ten.shift b.y r.dir j.M.B := fun e => r.missed ⟨e,.inr ink⟩
  have here : ∀ i ∈ Set.Icc r.when (r.when+j.M.P.lower/8), j.present q i := by
    intro i hi
    have less : i < v := by
      refine hi.2.trans_lt (lt_of_lt_of_le (add_lt_add_right ?_ _) r.time.2.1)
      exact div_lt_div_of_pos_left j.M.P.pos (by norm_num) (by norm_num)
    have o := b.old
    have same := throughout j.ground.regular.right b.event (r.time.1.le.trans hi.1) less
    have o' : j.M.L.present (j.h b.y i) := by
      change j.h b.y i = j.h b.y b.prior at same
      rw [same]
      exact o
    rw [eq] at o'
    exact o'
  have gone : ¬j.present q v := by
    have o := b.gone
    rw [eq] at o
    exact o
  refine ⟨r.source,r.when,v,?_,?_,uv.le,vt,gv,vg.le,here,gone,fun s Ts lo hi sE => ?_⟩
  · rw [lt_abs]
    cases k : r.dir <;> simp [k,Ten.nearSide,Ten.shift] at side miss <;> omega
  · rw [abs_lt]
    cases k : r.dir <;> simp [k,Ten.nearSide] at side <;> omega
  rcases le_total s r.when with k | k
  · exact remover_before z warm (by omega) b r (TT'.trans Ts) k (gv.trans (vt.trans tE)) lo
  · exact remover z warm (by omega) b r (TT.trans Tg) k sE hi ink

#print axioms yard

end
end Gacs.Paper.Frontier.Stage
