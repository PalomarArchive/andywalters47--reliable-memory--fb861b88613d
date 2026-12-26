module

public import Chan.Weakland

/-! **A leftover arm cell settles.** A cell which stays an arm cell toward k for 300 periods beside a steady sender is linked
to it: its timer is full, for one charged call would let it run out, and so its calls read the sender as a sibling. Nothing is
assumed on how the cell came to be there. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Chan
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Control Gap15
open Ten (Input Rob)
open scoped Classical ENNReal
noncomputable section
set_option linter.unusedSectionVars false

section call
variable {s : Level} [Wide s] {i : Input (Control.S s)} {d : Control.D s} {k : Bool}

theorem arm_live (g : d.kind = .channel k) : d.kind.live := by
  rw [g]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩

/-- A charged call which leaves the cell alive takes one from its timer. -/
theorem _root_.Gacs.Paper.SteadyBirth.Obeys.wearC (o : Obeys i d) (g : i.center.2.kind = .channel k) (gd : d.kind = .channel k)
    (c : charged i) : Fourteen.left i.center.2.death = Fourteen.left d.death+1 := by
  have t := o.timerC (arm_live g) (arm_live gd)
  unfold timerOut at t
  rw [ite_eq_left c] at t
  exact Fourteen.drops _ (by decide : 0 < p₁) t

/-- An uncharged call which leaves the cell alive fills its timer. -/
theorem _root_.Gacs.Paper.SteadyBirth.Obeys.fillsC (o : Obeys i d) (g : i.center.2.kind = .channel k) (gd : d.kind = .channel k)
    (c : ¬charged i) : d.death = fresh p₁ := by
  have t := o.timerC (arm_live g) (arm_live gd)
  unfold timerOut at t
  rw [ite_eq_right c] at t
  exact (Option.some.inj t).symm

/-- **The latch.** An arm cell whose timer is not full is charged. -/
theorem latched (g : i.center.2.kind = .channel k) (c : Fourteen.left i.center.2.death < 264) : charged i :=
  .inr (.inr (.inr (.inr (.inr (.inl ⟨⟨k,g⟩,.inr c⟩)))))

/-- An uncharged arm cell reads a sibling behind it. -/
theorem pair_of_uncharged (g : i.center.2.kind = .channel k) (c : ¬charged i) : paired (cells i) (!k) := by
  by_contra np
  refine c (.inr (.inr (.inl ⟨!k,fun h => np h.1,.inl fun h => ?_,.inr (.inl (by rw [g]; exact fun h => Kind.noConfusion h))⟩)))
  have g' : (cells i).center.kind = .channel k := g
  rcases h with h|h|h|h
  · exact Kind.noConfusion (g'.symm.trans h.1)
  · have := h.1
    rw [g'] at this
    unfold Kind.extension at this
    cases k <;> simp at this
  · obtain ⟨⟨j,e⟩,_⟩ := h
    exact Kind.noConfusion (g'.symm.trans e)
  · exact Kind.noConfusion (g'.symm.trans h.1)

end call

section time
variable {s : Level} [Wide s] {S D : Type} {M : Rob S D} {z : Law s M} {h : History ℤ S} {x u y : ℤ} {q t a b e : Time} {k : Bool}

/-- With a timer which is not full an arm cell is gone within 264 periods. -/
theorem worn (pass : passed M h) (r : rightConstant h) (f : finiteSwitches h)
    (gx : ∀ τ, e ≤ τ → τ ≤ t → guard M h x τ true)
    (on : ∀ τ, e ≤ τ → τ ≤ t → (z.at' h x τ).kind = .channel k) (low : Fourteen.left (z.at' h x e).death < 264) :
    ¬e+264*M.P.upper ≤ t := by
  intro long
  have et : e ≤ t := le_self_add.trans long
  have pl : 0 < M.P.lower/4 := by have := M.P.pos; positivity
  have stay : ∀ τ, e ≤ τ → τ ≤ t → Fourteen.left (z.at' h x τ).death < 264 := by
    by_contra! bad
    obtain ⟨τ,l,g,n⟩ := bad
    obtain ⟨d,ed,dτ,sw,nd,bef⟩ := firstExit r f (x := x) (P := fun v => Fourteen.left (z.cell v).2.death < 264) l low (not_lt.mpr n)
    have dt := dτ.trans g
    have onp : ∀ τ, e ≤ τ → τ < d → M.L.present (h x τ) := fun τ l g => (z.present _).mpr (arm_live (on τ l (g.le.trans dt))).1
    obtain ⟨w,c,wc,cd,_,const,_,made⟩ := visit pass r f ed sw (gx d ed.le dt) onp
    have m := max_lt ed (wc.trans cd)
    have ew : h x (max e w) = h x w := const _ (le_max_right _ _) m
    have ec : h x c = h x w := const c wc.le cd
    have kc : (z.at' h x c).kind = .channel k := by
      change (z.cell (h x c)).2.kind = _
      rw [ec,←ew]; exact on _ (le_max_left _ _) (m.le.trans dt)
    have lc : Fourteen.left (z.at' h x c).death < 264 := by
      have := bef _ (le_max_left _ _) m
      rw [ew,←ec] at this; exact this
    have o := z.writes (h := h) (x := x) (b := c) ((z.present _).mpr (arm_live kc).1) made
    have := o.wearC kc (on d ed.le dt) (latched kc lc)
    have e' : Fourteen.left (z.look h x c).center.2.death < 264 := lc
    exact nd (by omega)
  let F : S → ℕ := fun v => if (z.cell v).2.kind = .channel k ∧ Fourteen.left (z.cell v).2.death < 264 then Fourteen.left (z.cell v).2.death else 0
  have run : IntervalChecks M h x e t := ⟨pass,r,f,fun τ l g => (z.present _).mpr (arm_live (on τ l g)).1,gx⟩
  have act : acts M h x e t F := by
    intro τ w l g made
    by_cases c : (z.cell w).2.kind = .channel k ∧ Fourteen.left (z.cell w).2.death < 264
    · right
      have o := z.writes (h := h) (x := x) (b := τ) (run.occupied τ l g) made
      have := o.wearC (on τ l g) c.1 (latched (on τ l g) (stay τ l g))
      have p : (z.cell (h x τ)).2.kind = .channel k ∧ Fourteen.left (z.cell (h x τ)).2.death < 264 := ⟨on τ l g,stay τ l g⟩
      have e' : Fourteen.left (z.look h x τ).center.2.death = Fourteen.left (z.cell (h x τ)).2.death := rfl
      change F w < F (h x τ)
      dsimp only [F]
      rw [ite_eq_left c,ite_eq_left p]
      omega
    · exact .inl (ite_eq_right c)
  have zero : F (h x t) = 0 := ready run (N := 263) (fun v => by dsimp only [F]; split_ifs <;> omega) act (by
    refine le_trans (le_of_eq ?_) long
    rw [tau]; push_cast; ring)
  have p : (z.cell (h x t)).2.kind = .channel k ∧ Fourteen.left (z.cell (h x t)).2.death < 264 := ⟨on t et le_rfl,stay t et le_rfl⟩
  dsimp only [F] at zero
  rw [ite_eq_left p] at zero
  have := (left_le (z.cell (h x t)).2).1
  omega

/-- **A cell which stays reads a sibling.** If the site shows an arm cell toward k over [b,t], then every call which reads
after two periods and switches 264 periods before the end is uncharged, with a full timer before it. -/
theorem settled_call (pass : passed M h) (r : rightConstant h) (f : finiteSwitches h)
    (gx : ∀ τ, b ≤ τ → τ ≤ t → guard M h x τ true)
    (on : ∀ τ, b ≤ τ → τ ≤ t → (z.at' h x τ).kind = .channel k) {c d : Time} (lo : b+2*M.P.upper ≤ c) (cd : c ≤ d)
    (hi : d+264*M.P.upper ≤ t) (made : Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B (atTime h c) x) (h x d)) :
    ¬charged (z.look h x c) ∧ Fourteen.left (z.at' h x c).death = 264 := by
  have dt : d ≤ t := le_self_add.trans hi
  have bc : b ≤ c := le_self_add.trans lo
  have ct := cd.trans dt
  have full : ∀ τ, b ≤ τ → τ ≤ d → 264 ≤ Fourteen.left (z.at' h x τ).death := by
    intro τ l g
    by_contra n
    exact worn pass r f (fun σ a c => gx σ (l.trans a) c) (fun σ a c => on σ (l.trans a) c) (not_le.mp n)
      ((add_le_add_left g _).trans hi)
  have pU : 0 < M.P.upper := M.P.pos.trans_le M.P.ordered
  have one : b+M.P.upper ≤ c := (add_le_add_right (by rw [two_mul]; exact le_self_add) _).trans lo
  have pr : ∀ τ, b ≤ τ → τ ≤ t → M.L.present (h x τ) := fun τ l g => (z.present _).mpr (arm_live (on τ l g)).1
  obtain ⟨v,v1,v2,mv⟩ := last_read pass r f (x := x) (t := c)
    (fun _ i f => pr _ (le_of_add_le_add_right (one.trans f)) (i.trans ct))
    (fun _ i f => gx _ (le_of_add_le_add_right (one.trans f.le)) (i.trans ct)) (le_add_self.trans one)
  have bv : b ≤ v := (lt_of_add_lt_add_right (lo.trans_lt v2)).le
  have vc : v ≤ c := le_self_add.trans v1
  have ov := z.writes (h := h) (x := x) (b := v) (pr v bv (vc.trans ct)) mv
  have le : Fourteen.left (z.at' h x c).death ≤ 264 := by
    by_cases ch : charged (z.look h x v)
    · have := ov.wearC (on v bv (vc.trans ct)) (on c bc ct) ch
      have := (left_le (z.look h x v).center.2).2
      change Fourteen.left (z.cell (h x c)).2.death ≤ 264
      omega
    · have := ov.fillsC (on v bv (vc.trans ct)) (on c bc ct) ch
      change Fourteen.left (z.cell (h x c)).2.death ≤ 264
      rw [this]; decide
  have eq := le_antisymm le (full c bc cd)
  refine ⟨fun ch => ?_,eq⟩
  have oc := z.writes (h := h) (x := x) (b := c) (pr c bc ct) made
  have := oc.wearC (on c bc ct) (on d (bc.trans cd) dt) ch
  have := full d (bc.trans cd) le_rfl
  have e' : Fourteen.left (z.look h x c).center.2.death = 264 := eq
  have e2 : 264 ≤ Fourteen.left (z.cell (h x d)).2.death := this
  omega

/-- A full count is the full timer, for a cell written by a call. -/
theorem full_of_left {d : Control.D s} (h : Fourteen.left d.death = 264) : d.death = fresh p₁ := by
  have lt := d.death.wait.isLt
  have pe : p₁ = 132 := rfl
  unfold Fourteen.left at h
  rcases hd : d.death with ⟨y,w⟩
  rw [hd] at h lt
  dsimp only at h lt
  have : y = false ∧ w.val = 132 := by
    cases y
    · refine ⟨rfl,?_⟩
      simp only [Bool.false_eq_true,ite_false] at h
      split_ifs at h <;> omega
    · simp only [ite_true] at h
      split_ifs at h <;> omega
  obtain ⟨rfl,w'⟩ := this
  unfold fresh loaded
  congr 1
  exact Fin.ext w'

end time
section sender
variable {s : Level} [Wide s] {S D : Type} {M : Rob S D} {z : Law s M} {h : History ℤ S} {x u y : ℤ} {q t a b e : Time} {k : Bool}

/-- A call at march count one loads the counter with 30 at least, before the last two ages. -/
theorem march_reset {i : Input (Control.S s)} (one : i.center.2.marchWait.val = 1) (young : i.center.2.core.val.age.val < s.U-2) :
    30 ≤ (marchClock i).val := by
  rw [march_early i young]
  have w : 30 ≤ (waitStep true i.center.2.marchWait).2.val := by
    have e : (waitStep true i.center.2.marchWait).2 = loaded p₁ := by simp [waitStep,one]
    rw [e]; decide
  split
  · exact w
  · change 30 ≤ (if 0 < i.center.2.marchWait.val ∧ i.center.2.marchWait.val ≤ Seventeen.pause ∧
        ¬mayMarch (cells i) then halfway else (waitStep true i.center.2.marchWait).2).val
    split
    · decide
    · exact w

/-- **A quiet stretch of the sender.** Within 14 periods there starts a stretch of 12 periods without a march count one. -/
theorem Post.pause (T : Post z h u k b t) (long : b+26*M.P.upper ≤ t) (ratio : 2*M.P.upper ≤ 3*M.P.lower) :
    ∃ θ, b ≤ θ ∧ θ ≤ b+14*M.P.upper ∧ ∀ τ, θ ≤ τ → τ ≤ θ+12*M.P.upper → (z.at' h u τ).marchWait.val ≠ 1 := by
  have pU : 0 < M.P.upper := M.P.pos.trans_le M.P.ordered
  by_cases none : ∀ τ, b ≤ τ → τ ≤ b+12*M.P.upper → (z.at' h u τ).marchWait.val ≠ 1
  · exact ⟨b,le_rfl,le_self_add,none⟩
  push Not at none
  obtain ⟨τ₀,l,g,one⟩ := none
  have e14 : b+14*M.P.upper = b+12*M.P.upper+2*M.P.upper := by ring
  have e26 : b+26*M.P.upper = b+14*M.P.upper+12*M.P.upper := by ring
  have mt : τ₀+2*M.P.upper ≤ t := by
    refine le_trans ?_ ((e26 ▸ le_self_add : b+14*M.P.upper ≤ b+26*M.P.upper).trans long)
    rw [e14]; exact add_le_add_left g _
  have pr : ∀ τ, b ≤ τ → τ ≤ t → M.L.present (h u τ) := fun τ l g => (z.present _).mpr (T.sender τ l g).live.1
  have bm : b+M.P.upper ≤ τ₀+2*M.P.upper := add_le_add l (by rw [two_mul]; exact le_self_add)
  obtain ⟨v,v1,v2,mv⟩ := last_read T.pass T.right T.finite (x := u) (t := τ₀+2*M.P.upper)
    (fun _ i f => pr _ (le_of_add_le_add_right (bm.trans f)) (i.trans mt))
    (fun _ i f => T.gu _ (le_of_add_le_add_right (bm.trans f.le)) (i.trans mt)) (le_add_self.trans bm)
  have τv : τ₀ ≤ v := (lt_of_add_lt_add_right v2).le
  have vm : v ≤ τ₀+2*M.P.upper := le_self_add.trans v1
  have reset : ∀ c d, b ≤ c → c ≤ t → b ≤ d → d ≤ t → (z.at' h u c).marchWait.val = 1 →
      Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B (atTime h c) u) (h u d) → 30 ≤ (z.at' h u d).marchWait.val := by
    intro c d bc ct bd dt one made
    have rc := T.sender c bc ct
    have rd := T.sender d bd dt
    have o := z.writes (h := h) (x := u) (b := c) (pr c bc ct) made
    obtain ⟨_,_,_,_,a5,_⟩ := o.live_stepC rc.live rd.live ((Nat.zero_le _).trans_lt rd.low)
    have win := window s rc.low rc.high
    have y : (z.look h u c).center.2.core.val.age.val < s.U-2 := by
      have : (z.cell (h u c)).2.core.val.age.val+105 < s.U := win.1
      change (z.cell (h u c)).2.core.val.age.val < s.U-2
      omega
    change 30 ≤ (z.cell (h u d)).2.marchWait.val
    rw [a5]
    exact march_reset one y
  -- the count one ends at a switch
  have ex : ∃ τ, τ₀ ≤ τ ∧ τ ≤ τ₀+2*M.P.upper ∧ (z.at' h u τ).marchWait.val ≠ 1 := by
    by_contra! all
    have := reset v _ (l.trans τv) (vm.trans mt) (l.trans le_self_add) mt (all v τv vm) mv
    have := all _ le_self_add le_rfl
    omega
  obtain ⟨τ₁,l1,g1,n1⟩ := ex
  obtain ⟨d,d0,d1,sd,_,bef⟩ := firstExit T.right T.finite (x := u) (P := fun v => (z.cell v).2.marchWait.val = 1) l1 one n1
  have dm := d1.trans g1
  have dt := dm.trans mt
  have bd := l.trans d0.le
  obtain ⟨w,c,wc,cd,_,const,_,made⟩ := visit T.pass T.right T.finite d0 sd (T.gu d bd dt)
    (fun τ l' g' => pr τ (l.trans l') (g'.le.trans dt))
  have m := max_lt d0 (wc.trans cd)
  have ec : h u c = h u (max τ₀ w) := (const c wc.le cd).trans (const _ (le_max_right _ _) m).symm
  have onec : (z.cell (h u c)).2.marchWait.val = 1 := by rw [ec]; exact bef _ (le_max_left _ _) m
  -- the read may be older than τ₀, but the letter is the one of a time after b
  have wd : 30 ≤ (z.at' h u d).marchWait.val := by
    have rc : Ready (z.cell (h u c)) k := by rw [ec]; exact T.sender _ (l.trans (le_max_left _ _)) (m.le.trans dt)
    have rd := T.sender d bd dt
    have o := z.writes (h := h) (x := u) (b := c) ((z.present _).mpr rc.live.1) made
    obtain ⟨_,_,_,_,a5,_⟩ := o.live_stepC rc.live rd.live ((Nat.zero_le _).trans_lt rd.low)
    have win := window s rc.low rc.high
    have y : (z.look h u c).center.2.core.val.age.val < s.U-2 := by
      have : (z.cell (h u c)).2.core.val.age.val+105 < s.U := win.1
      change (z.cell (h u c)).2.core.val.age.val < s.U-2
      omega
    change 30 ≤ (z.cell (h u d)).2.marchWait.val
    rw [a5]
    exact march_reset onec y
  have d14 : d ≤ b+14*M.P.upper := dm.trans (by rw [e14]; exact add_le_add_left g _)
  refine ⟨d,bd,d14,fun τ l2 g2 e1 => ?_⟩
  have τt : τ ≤ t := g2.trans ((add_le_add_left d14 _).trans (e26 ▸ long))
  have db : d+(((z.at' h u d).marchWait.val:ℕ):Time)*M.P.lower ≤ τ+(((z.at' h u τ).marchWait.val:ℕ):Time)*M.P.lower :=
    debt_bound T.pass T.right T.finite (fun b' a c => T.gu b' (bd.trans a.le) (c.trans τt)) l2 sd
      (fun b' a c => pr b' (bd.trans a) (c.trans τt)) (fun v => (z.cell v).2.marchWait.val) (by
        intro b' a c _ u' a' c' made
        have ru := T.sender u' (bd.trans a'.le) (c'.le.trans (c.trans τt))
        have rb := T.sender b' (bd.trans a.le) (c.trans τt)
        have o := z.writes (h := h) (x := u) (b := u') ((z.present _).mpr ru.live.1) made
        obtain ⟨_,_,_,_,a5,_⟩ := o.live_stepC ru.live rb.live ((Nat.zero_le _).trans_lt rb.low)
        change (z.cell (h u u')).2.marchWait.val ≤ (z.cell (h u b')).2.marchWait.val+1
        rw [a5]
        exact march_spent (z.look h u u'))
  rw [e1] at db
  have g3 : τ+((1:ℕ):Time)*M.P.lower ≤ d+12*M.P.upper+M.P.lower := by rw [Nat.cast_one,one_mul]; exact add_le_add_left g2 _
  have w66 : (30:Time) ≤ (((z.at' h u d).marchWait.val:ℕ):Time) := by exact_mod_cast wd
  have f1 : d+30*M.P.lower ≤ d+12*M.P.upper+M.P.lower := (add_le_add_right (mul_le_mul_of_nonneg_right w66 zero_le) _).trans (db.trans g3)
  have pL := M.P.pos
  simp only [← NNReal.coe_le_coe,← NNReal.coe_lt_coe,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_zero] at f1 ratio pL
  linarith

/-- The sender on a part of the time. -/
theorem Post.part (T : Post z h u k b t) {b' t' : Time} (l : b ≤ b') (g : t' ≤ t) : Post z h u k b' t' :=
  ⟨T.pass,T.right,T.finite,fun τ a c => T.gu τ (l.trans a) (c.trans g),fun τ a c => T.sender τ (l.trans a) (c.trans g),T.still.part l g⟩

/-- Without a march count one the age of the sender stays. -/
theorem Post.level (T : Post z h u k b t) (n : ∀ τ, b ≤ τ → τ ≤ t → (z.at' h u τ).marchWait.val ≠ 1) {τ : Time} (l : b ≤ τ) (g : τ ≤ t) :
    (z.at' h u τ).core.val.age.val = (z.at' h u b).core.val.age.val := by
  by_contra ne
  obtain ⟨d,d0,d1,sd,nd,bef⟩ := firstExit T.right T.finite (x := u) (P := fun v => (z.cell v).2.core.val.age.val = (z.at' h u b).core.val.age.val) l rfl ne
  obtain ⟨w,e,we,eb,_,const,_,_,_,_,_,ag⟩ := T.sender_visit d0 (d1.trans g) sd
  have m := max_lt d0 (we.trans eb)
  have ew : h u (max b w) = h u w := const _ (le_max_right _ _) m
  have p := bef _ (le_max_left _ _) m
  have n' := n _ (le_max_left _ _) (m.le.trans (d1.trans g))
  rw [ew] at p
  rw [show z.at' h u (max b w) = z.at' h u w from congrArg (fun v => (z.cell v).2) ew] at n'
  rcases ag with c|⟨one,_⟩
  · exact nd (c.trans p)
  · exact n' one

end sender

section tied
variable {s : Level} [Wide s] {S D : Type} {M : Rob S D} {z : Law s M} {h : History ℤ S} {x u y : ℤ} {q t a b e : Time} {k : Bool}

/-- **A cell which stays is linked.** An arm cell toward k which stands beside a steady sender over 300 periods, however it came
to be there, is tied to the sender from some switch in the first 22 periods on. -/
theorem Tie.settles (T : Tie z h x u k b t) (ratio : 2*M.P.upper ≤ 3*M.P.lower) (long : b+300*M.P.upper ≤ t)
    (on : ∀ τ, b ≤ τ → τ ≤ b+300*M.P.upper → (z.at' h x τ).kind = .channel k)
    (body : ∀ τ, b ≤ τ → τ ≤ t → (z.at' h u τ).kind ≠ .germ)
    (out : ∀ τ, b ≤ τ → τ ≤ t → if k then center s ≤ (z.at' h u τ).core.val.addr.val else (z.at' h u τ).core.val.addr.val ≤ center s)
    (old : ∀ τ, b ≤ τ → τ ≤ t → 2 ≤ (z.at' h u τ).core.val.age.val) :
    ∃ d, b < d ∧ d ≤ b+22*M.P.upper ∧ Knot z h x u k d := by
  have pU : 0 < M.P.upper := M.P.pos.trans_le M.P.ordered
  obtain ⟨θ,l0,g0,quiet⟩ := T.toPost.pause ((le_trans (show b+26*M.P.upper ≤ b+300*M.P.upper by gcongr; norm_num) long)) ratio
  -- the last switch before θ+6 periods
  have m22 : θ+6*M.P.upper ≤ b+20*M.P.upper := (add_le_add_left g0 _).trans (le_of_eq (by ring))
  have m300 : θ+6*M.P.upper ≤ b+300*M.P.upper := m22.trans (show b+20*M.P.upper ≤ b+300*M.P.upper by gcongr; norm_num)
  have pr : ∀ τ, b ≤ τ → τ ≤ b+300*M.P.upper → M.L.present (h x τ) := fun τ l g => (z.present _).mpr (arm_live (on τ l g)).1
  have b1 : b+M.P.upper ≤ θ+6*M.P.upper := add_le_add l0 (le_mul_of_one_le_left (by positivity) (by norm_num))
  obtain ⟨d,dle,dl,sd⟩ := last_switch T.pass (x := x) (t := θ+6*M.P.upper)
    (fun _ i f => pr _ (le_of_add_le_add_right (b1.trans f)) (i.trans m300))
    (fun _ i f => T.gx _ (le_of_add_le_add_right (b1.trans f.le)) ((i.trans m300).trans long)) (le_add_self.trans b1)
  have θ5 : θ+5*M.P.upper < d := lt_of_add_lt_add_right (a := M.P.upper) (lt_of_eq_of_lt (by ring) dl)
  have bd : b < d := l0.trans_lt (le_self_add.trans_lt θ5)
  have d3 := dle.trans m300
  have dt := d3.trans long
  obtain ⟨w,c,wc,cd,dc,const,mx,made⟩ := visit T.pass T.right T.finite bd sd (T.gx d bd.le dt)
    (fun τ l' g' => pr τ l' (g'.le.trans d3))
  have θ4 : θ+4*M.P.upper < c := lt_of_add_lt_add_right (a := M.P.upper) (lt_of_eq_of_lt (by ring) (θ5.trans dc))
  have θc : θ ≤ c := le_self_add.trans θ4.le
  have bc : b ≤ c := l0.trans θc
  have c3 := cd.le.trans d3
  have ct := cd.le.trans dt
  have hi : d+264*M.P.upper ≤ b+300*M.P.upper :=
    (add_le_add_left (dle.trans m22) _).trans (by
      rw [show b+20*M.P.upper+264*M.P.upper = b+284*M.P.upper by ring]
      gcongr; norm_num)
  have lo : b+2*M.P.upper ≤ c := (add_le_add l0 (by gcongr; norm_num)).trans θ4.le
  obtain ⟨un,full⟩ := settled_call T.pass T.right T.finite (fun τ l g => T.gx τ l (g.trans long)) on lo cd.le hi made
  have kc := on c bc c3
  have kd := on d bd.le d3
  obtain ⟨sd1,_⟩ := T.inner c bc ct (pr c bc c3)
  have pair := pair_of_uncharged (i := z.look h x c) kc un
  have e1 : ((z.look h x c).side (!k)).2.core.val = (z.at' h u c).core.val :=
    congrArg (fun v : Control.S s => v.2.core.val) sd1
  have sib : siblings (z.at' h x c).core.val (z.at' h u c).core.val (!k) := by
    have := pair.2
    change siblings (z.at' h x c).core.val ((z.look h x c).side (!k)).2.core.val (!k) at this
    rw [e1] at this; exact this
  have rc := T.sender c bc ct
  have rd := T.sender d bd.le dt
  have ka : Thirteen.along (z.at' h x c).core.val.kind := by
    rw [show (z.at' h x c).core.val.kind = .channel k from kc]; cases k <;> simp [Thirteen.along]
  have U3 := window s rc.low rc.high
  -- one work period: no cut stands between the two
  have work : sameWork (z.at' h x c).core.val (z.at' h u c).core.val (!k) := by
    rcases sib.2.2.1 with w|w
    · exact w
    · have := old c bc ct
      have a1 : (z.at' h u c).core.val.age.val+105 < s.U := U3.1
      rcases w.crossing with ⟨_,c'⟩|⟨_,c'⟩ <;> unfold cutPair at c' <;> omega
  have adr := work.2.1
  rw [Thirteen.reverse_sign] at adr
  have near : Thirteen.ahead (z.at' h u c).core.val (z.at' h x c).core.val := by
    have w := step_out k (z.at' h u c).core.val.addr.val (center s) (out c bc ct)
    unfold Thirteen.ahead centerDist
    rw [show (z.at' h x c).core.val.addr.val = (z.at' h u c).core.val.addr.val+sign k by omega]
    exact w
  have lay := layer_of near ((Nat.zero_le _).trans_lt rc.low) sib
  have two := old c bc ct
  have low : 0 < (z.at' h x c).core.val.age.val := by have := lay.2; omega
  have hiage : (z.at' h x c).core.val.age.val ≤ s.compute := lay.1.trans rc.high
  have ink := work.2.2.2.1.2 ka
  have o := z.writes (h := h) (x := x) (b := c) (pr c bc c3) made
  have pair' : paired (cells (z.look h x c)) (!k) := pair
  obtain ⟨c0,c1,c2,c3',c4,c5,_⟩ := o.link_stepC (z.cell (h x d)).1 kc low hiage pair' (T.calm c bc ct kc hiage)
    (T.far c bc ct kc hiage) (full_of_left full) (by rw [sd1]; exact rc.fit)
  have dom : (z.cell (h x d)).2.core.val.dominant = (z.cell (h x c)).2.core.val.dominant :=
    o.ink_stepC (arm_live kc) (arm_live kd) (by rw [c1]; cases k <;> simp [Thirteen.along])
  have F := (T.toPost.part bc le_rfl).fixed (τ := d) cd.le dt
  have θ12 : ∀ τ, c ≤ τ → τ ≤ d → (z.at' h u τ).marchWait.val ≠ 1 := fun τ l g =>
    quiet τ (θc.trans l) ((g.trans dle).trans (by gcongr; norm_num))
  have lev := (T.toPost.part bc dt).level θ12 (τ := d) cd.le le_rfl
  have ages : layer (z.at' h u d).core.val (z.at' h x d).core.val ∧ 0 < (z.at' h x d).core.val.age.val := by
    unfold layer
    rw [lev]
    rcases c5 with e|⟨may,e⟩
    · have e' : (z.at' h x d).core.val.age.val = (z.at' h x c).core.val.age.val := congrArg (fun a : Age s => a.val) e
      rw [e']; exact ⟨lay,low⟩
    · have pa : (plus (z.at' h x c).core.val).age.val = (z.at' h x c).core.val.age.val+1 := (plus_age (window s low hiage).2).1
      have e' : (z.at' h x d).core.val.age.val = (z.at' h x c).core.val.age.val+1 := (congrArg (fun a : Age s => a.val) e).trans pa
      rcases may.2.2 (!k) pair'.1 pair'.2 with n|n
      · have n' : siblings (plus (z.at' h x c).core.val) (z.at' h u c).core.val (!k) := by
          rw [←e1]; exact n
        have ly := layer_of (c := plus (z.at' h x c).core.val) near ((Nat.zero_le _).trans_lt rc.low) n'
        unfold layer at ly
        rw [pa] at ly
        rw [e']; exact ⟨ly,Nat.succ_pos _⟩
      · have km : (z.at' h x c).core.val.kind = .member := n.1
        exact Kind.noConfusion (kc.symm.trans km)
  refine ⟨d,bd,(dle.trans m22).trans (show b+20*M.P.upper ≤ b+22*M.P.upper by gcongr; norm_num),sd,
    ⟨kd,rd.live,body d bd.le dt,?_,?_,?_,?_,?_⟩,ages.1,ages.2,c0,.inr (θ12 d cd.le le_rfl)⟩
  · have a1 : (z.at' h x d).core.val.addr = (z.at' h x c).core.val.addr := c2
    rw [F.2.1,a1,Thirteen.reverse_sign]; omega
  · have a1 : (z.at' h x d).core.val.addr = (z.at' h x c).core.val.addr := c2
    unfold Thirteen.ahead centerDist at near ⊢
    rw [F.2.1,a1]; exact near
  · have a1 : (z.at' h x d).core.val.color = (z.at' h x c).core.val.color := c3'
    rw [F.2.2.1,a1]; exact sib.2.2.2.1
  · rw [show (z.at' h u d).core.val.kind = (z.at' h u c).kind from F.1]
    intro al
    have a1 : (z.at' h x d).core.val.dominant = (z.at' h x c).core.val.dominant := dom
    rw [F.2.2.2 al,a1]; exact (ink al).2
  · rw [show (z.at' h u d).core.val.kind = (z.at' h u c).kind from F.1]
    exact fun al => ((ink al).1.symm.trans kc)

end tied

end
end Gacs.Paper.SteadyBirth.Chan
