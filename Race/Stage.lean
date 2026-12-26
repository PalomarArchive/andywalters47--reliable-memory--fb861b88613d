module

public import Race.Edges

/-! §16.3, §21.11. One stage of a home: its season, the count of its cells, and the growth of its shorter arm. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
noncomputable section

namespace Pressure
open Control Trio
open Ten (Input)
variable {g : Goal} {e : Round g} {c : ℤ} {i k l m x y : Address e.j.s} {r D : Bool} {a b q s t u T : Time} {L : Life e} {S v w d : ℕ}

/-- The part of a stage before a date after the count. -/
theorem Life.season (seed : Seeded) (lo : (↑(L.b+1):Time) ≤ a) (ab : a ≤ b) (cap : b ≤ e.stop) (ok : L.sound b)
    (p : Phase e.j.s.plan.R (L.age b) (L.tag b) v) (late : (L.b:Time) + 4096*((L.tag b).width:Time)*e.j.s.high ≤ a)
    (inn : (L.tag b).start + (L.tag b).width < L.age a)
    (bit : (face e L.c L.m b).bit = true) : Season L (L.tag b).start v (L.tag b).width a b := by
  have loB := lo.trans ab
  obtain ⟨O,stB,f,_,book,tag,_,ph⟩ := L.view seed loB cap ok
  have at' (t : Time) (h : t ∈ Set.Icc a b) : stands L.round L.c L.m t ∧ L.age t ≤ L.age b ∧ (L.tag b).start < L.age t ∧
      L.tag t = Stamp.series e.j.s.plan.R f (L.age t) ∧ (L.tag t).start = (L.tag b).start ∧ (L.tag t).limit = (L.tag b).limit := by
    have st := L.core seed (lo.trans h.1) (h.2.trans cap) (ok.earlier h.2)
    have m1 := Run.agesTo seed L (lo.trans h.1) h.2 cap ok
    have m2 := Run.agesTo seed L lo h.1 (h.2.trans cap) (ok.earlier h.2)
    have tagT : L.tag t = Stamp.series e.j.s.plan.R f (L.age t) := book t h.2 L.m st
    have := Stamp.back (R:=e.j.s.plan.R) (f:=f) m1 (by rw [←tag]; omega)
    rw [←tag,←tagT] at this
    exact ⟨st,m1,by omega,tagT,this⟩
  refine ⟨lo,ab,cap,ok,late,inn,p.hi,fun t h => ?_,fun t h => (at' t h).2.2.2.2.1,fun t h => ?_,fun t h past => ?_,fun t h => ?_⟩
  · obtain ⟨_,m1,_,tagT,s1,s2⟩ := at' t h
    obtain ⟨u,q⟩ := ph _ m1
    rw [←tagT] at q
    have e1 := q.span
    have e2 := p.span
    rw [s1,s2] at e1
    have : u = v := Nat.eq_of_mul_eq_mul_left (lt_of_lt_of_le (by norm_num) (huge g) : 0 < e.j.s.plan.R) (by omega)
    exact this ▸ q
  · obtain ⟨st,_⟩ := at' t h
    have := centerMonotone (e:=L.round) seed cap ok book L.born.mid st h.2
    exact ((stampWidth _).trans_le this).trans_eq (stampWidth _).symm
  · obtain ⟨_,m1,_,tagT,s1,s2⟩ := at' t h
    have g1 : (L.tag t).gate = (L.tag b).gate := by unfold Stamp.gate; rw [s1,s2]
    have : L.tag b = L.tag t := by
      rw [tag,tagT]
      exact Stamp.persist m1 (by rw [←tagT,s2]; exact p.before) (by rw [←tagT,g1,p.span_gate]; exact past)
    rw [this]
  · obtain ⟨st,_,h3,_,s1,s2⟩ := at' t h
    refine Eq.trans ?_ bit
    exact (tally.bit (e:=L.round) O seed L.born.mid st h.2 (by change (L.tag t).start < L.age t; omega)
      (by change L.age b < (L.tag t).limit; rw [s2]; exact p.before)).symm

/-- §13.2. After the count the size is at least the number of the cells which stood in time. -/
theorem Life.counts (seed : Seeded) (lo : (↑(L.b+1):Time) ≤ t) (cap : t ≤ e.stop) (ok : L.sound t)
    (gate : (L.tag t).gate ≤ L.age t + 1) (sx : stands L.round L.c x s) (sy : stands L.round L.c y s)
    (hx : x.val ≤ center e.j.s) (hy : center e.j.s ≤ y.val) (dx : dist e.j x ≤ d) (dy : dist e.j y ≤ d)
    (span : s + (2*d:ℕ)*e.j.s.high ≤ q) (qt : q ≤ t) (early : L.age q + 2 ≤ (L.tag t).gate) (loq : (↑(L.b+1):Time) ≤ q)
    (inn : (L.tag t).start < L.age q) : y.val - x.val + 1 ≤ ((L.tag t).width:ℤ) := by
  obtain ⟨O,stT,_⟩ := L.view seed lo cap ok
  obtain ⟨f,h⟩ := common_proof seed g L.round L.c t O.cap O.clear
  have book := uniformRecord seed g L.round L.c t O.cap O.clear f h
  obtain ⟨_,_,f',v,_,tag',p,_⟩ := L.view seed lo cap ok
  rw [←tag'] at p
  have tag : L.tag t = Stamp.series e.j.s.plan.R f (L.age t) := book t le_rfl L.m stT
  have g0 := p.span_gate
  have before := p.before
  -- the date of the count
  obtain ⟨u,qu,ut,ageU⟩ : ∃ u, q ≤ u ∧ u ≤ t ∧ L.age u = (L.tag t).gate-2 := by
    obtain ⟨u,ut,on,age⟩ := witnessed (e:=L.round) seed cap ok (L.core seed lo cap ok) L.born.mid ((L.tag t).gate-2)
      (by change _ ≤ L.age t; omega)
    have age : L.age u = _ := age
    rcases le_total q u with h|h
    · exact ⟨u,h,ut,age⟩
    · have lou : (↑(L.b+1):Time) ≤ u := by
        have := bornBefore on
        exact (Nat.cast_le.mpr this).trans (Nat.floor_le zero_le)
      have := Run.agesTo seed L lou h (qt.trans cap) (ok.earlier qt)
      exact ⟨q,le_rfl,qt,by omega⟩
  have capU := ut.trans cap
  have okU := ok.earlier ut
  have stU := L.core seed (loq.trans qu) capU okU
  have tagU : L.tag u = Stamp.series e.j.s.plan.R f (L.age u) := book u ut L.m stU
  obtain ⟨s1,s2⟩ := Stamp.back (R:=e.j.s.plan.R) (f:=f) (d:=L.age u) (a:=L.age t) (by omega) (by rw [←tag]; omega)
  rw [←tag,←tagU] at s1 s2
  have gU : (L.tag u).gate = (L.tag t).gate := by unfold Stamp.gate; rw [s1,s2]
  have counted : censusAt L.round L.c L.m u := by
    refine ⟨stU,?_⟩
    have valid := stU.valid (e:=L.round) seed capU okU
    have pos := (stU.ready (e:=L.round) seed okU capU le_rfl).2.2.1
    apply (stampValid valid pos (huge g)).2.mp
    change L.age u + 2 = (L.tag u).gate
    omega
  have value : f (L.age u) = reading L.round L.c L.m u := h u ut L.m counted
  have width : (L.tag t).width = reading L.round L.c L.m u := by
    have next : Stamp.series e.j.s.plan.R f (L.age u+1) = (L.tag u).changed (f (L.age u)) := by
      rw [Stamp.series,←tagU,Stamp.later,ite_eq_left (by omega),Stamp.roll]
      exact ite_eq_right (by change ¬L.age u+1 = (L.tag u).limit; omega)
    have g1 : ((L.tag u).changed (f (L.age u))).gate = (L.tag u).gate := rfl
    have l1 : ((L.tag u).changed (f (L.age u))).limit = (L.tag u).limit := rfl
    rw [tag,Stamp.persist (a:=L.age u+1) (by omega) (by rw [next,l1]; omega) (by rw [next,g1]; omega),next]
    exact value
  have fx := L.spread (r:=false) (i:=L.m) (d:=dist e.j x) seed capU okU sx
    (by unfold onArm; rw [ite_eq_right Bool.false_ne_true]; exact hx) (by unfold onArm; rw [ite_eq_right Bool.false_ne_true]; exact L.born.mid.le)
    (by rw [L.zero,Nat.zero_add]) ((add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left 2 dx) zero_le) _).trans (span.trans qu))
  have fy := L.spread (r:=true) (i:=L.m) (d:=dist e.j y) seed capU okU sy
    (by unfold onArm; rw [ite_eq_left rfl]; exact hy) (by unfold onArm; rw [ite_eq_left rfl]; exact L.born.mid.ge)
    (by rw [L.zero,Nat.zero_add]) ((add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left 2 dy) zero_le) _).trans (span.trans qu))
  have count := (complete.mp (stU.ready (e:=L.round) seed okU capU le_rfl)).2.count
  rw [width]
  change _ ≤ (reading L.round L.c L.m u:ℤ)
  have : (reading L.round L.c L.m u : ℤ) = limitAt e L.c L.m u true - limitAt e L.c L.m u false + 1 := count
  unfold further at fx fy
  simp only [Bool.false_eq_true,ite_false,ite_true] at fx fy
  omega

/-- The number of steps which foes can take away, for each unit of the size. -/
def lostSteps : ℕ := 1000000*((4800*(91+4)+2)*(1*200000000+4))

/-- §16.3. In one stage with the bit 1 the shorter arm of a home grows by the whole size, or to its end, unless it is
challenged or a foe other than the turning ones stands near. -/
theorem Life.stretch (seed : Seeded) (lo : (↑(L.b+1):Time) ≤ T) (cap : T + 12288*(e.j.s.Q:Time)*e.j.s.high ≤ e.stop) (ok : L.sound T)
    (p : Phase e.j.s.plan.R (L.age T) (L.tag T) v) (hS : (L.tag T).start = S) (hw : (L.tag T).width = w)
    (long : 10*(S+e.j.s.plan.R*v) ≤ 10*L.age T + (e.j.s.plan.R+230)*w + 100) (fin : 10*L.age T + (e.j.s.plan.R+230)*w < 10*(S+e.j.s.plan.R*v))
    (bit : (face e L.c L.m T).bit = true)
    (mid : |L.c - e.x| ≤ 62*big (installed g).plan e.j.n)
    (safe : ∀ s, (↑(L.b+1):Time) ≤ s → s ≤ T → 20*S + 3*(e.j.s.plan.R*w) ≤ 20*L.age s →
      ∀ i : Address e.j.s, stands L.round L.c i s → ¬rival (atCol e.j L.c i.val s))
    (dyed : ∀ i : Address e.j.s, dist e.j i ≤ w → Dyed e (body e.j L.c i.val) T)
    (foe : ∀ s, (↑(L.b+1):Time) ≤ s → s ≤ T → 20*S + 3*(e.j.s.plan.R*w) ≤ 20*L.age s → ∀ x, |x - L.c| ≤ ((armOf e w+6:ℕ):ℤ)*e.j.s.B →
      Foe e L.c x s w → Turny e L.c 91 w s) :
    ∃ x y : Address e.j.s, stands L.round L.c x T ∧ stands L.round L.c y T ∧ x.val ≤ center e.j.s ∧ center e.j.s ≤ y.val ∧
      dist e.j x ≤ w ∧ dist e.j y ≤ w ∧ (w:ℤ) ≤ y.val - x.val + 1 ∧
      (3*(w:ℤ)+1 ≤ 2*(y.val-x.val+1) ∨ x.val = germEnd e.j.s false ∨ y.val = germEnd e.j.s true) ∧
      ∀ s r (i : Address e.j.s), i.val = germEnd e.j.s r → (↑(L.b+1):Time) ≤ s → s ≤ T → L.age s ≤ S + 100*w → stands L.round L.c i s →
        (3*(w:ℤ)+1 ≤ 2*(y.val-x.val+1) ∨ x.val = germEnd e.j.s false ∧ y.val = germEnd e.j.s true) := by
  have big : 10^30 ≤ e.j.s.plan.R := vast' g
  have capT : T ≤ e.stop := le_self_add.trans cap
  have v0 := p.pos
  have vw := p.lo
  have wv := p.hi
  rw [hw] at vw wv
  have wq : w ≤ 5*e.j.s.Q := by
    rw [←hw]
    exact (stampWidth _).trans_le (Nat.lt_succ_iff.mp (col e.j L.c L.m.val T).core.val.size.isLt)
  have b0 : 10^30*w ≤ e.j.s.plan.R*w := Nat.mul_le_mul_right w big
  have b1 : e.j.s.plan.R*v ≤ e.j.s.plan.R*w := Nat.mul_le_mul_left _ vw
  have b2 : e.j.s.plan.R*w ≤ 2*(e.j.s.plan.R*v) + e.j.s.plan.R := by
    calc _ ≤ e.j.s.plan.R*(2*v+1) := Nat.mul_le_mul_left _ wv
      _ = _ := by ring
  have b3 : e.j.s.plan.R*1 ≤ e.j.s.plan.R*v := Nat.mul_le_mul_left _ v0
  have expand : (e.j.s.plan.R+230)*w = e.j.s.plan.R*w + 230*w := by ring
  have low (N : ℕ) (h : L.b+1 ≤ N) : (↑(L.b+1):Time) ≤ N := Nat.cast_le.mpr h
  -- four dates
  obtain ⟨a,ba,aT,ageA,_⟩ := L.firstDate seed lo capT ok (A:=S+100*w) (by omega)
  obtain ⟨p',bp',p'T,ageP',_⟩ := L.firstDate seed lo capT ok (A:=S+e.j.s.plan.R*w/8) (by omega)
  obtain ⟨p₀,bp,pT,ageP,_⟩ := L.firstDate seed lo capT ok (A:=S+(3*(e.j.s.plan.R*w)+19)/20+w+1) (by omega)
  have stA := L.core seed (low a ba) (aT.trans capT) (ok.earlier aT)
  have march (t : Time) (at' : (a:Time) ≤ t) (tT : t ≤ T) (n : ℕ) (h : t ≤ a + (n:Time)*e.j.s.high) : L.age t ≤ S + 100*w + n := by
    have := spanMarch (e:=L.round) seed (tT.trans capT) (ok.earlier tT) stA at' n (h.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left zero_le (by norm_num)) zero_le) _))
    exact this.trans_eq (congrArg (·+n) ageA)
  have a₂T : a + (4*w+9:ℕ)*e.j.s.high ≤ T := by
    by_contra! no
    have := march T aT le_rfl _ no.le
    omega
  have calm := march _ le_self_add a₂T _ le_rfl
  have after (N : ℕ) (NT : (N:Time) ≤ T) (bN : L.b+1 ≤ N) (h : S+100*w+(4*w+9) < L.age N) : a + (4*w+9:ℕ)*e.j.s.high ≤ N := by
    by_contra! no
    have := Run.agesTo seed L (low N bN) no.le (a₂T.trans capT) (ok.earlier a₂T)
    omega
  have a₂p' := after p' p'T bp' (by omega)
  have a₂p := after p₀ pT bp (by omega)
  have p'p : (p':Time) ≤ p₀ := by
    by_contra! no
    have := Run.agesTo seed L (low p₀ bp) no.le (p'T.trans capT) (ok.earlier p'T)
    omega
  have F : Season L S v w a T := by
    have h := L.long seed (low a ba) (aT.trans capT) ⟨stA.1,stA.2.1⟩ (by omega)
    rw [←hS,←hw]
    refine L.season seed (low a ba) aT capT ok p ?_ (by omega) bit
    rw [hw]
    refine (add_le_add_right ?_ _).trans h
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 4096*w ≤ 65*L.age a)) zero_le
  obtain ⟨k,D,tips,dD,head⟩ := F.heads seed a₂T (by omega)
  have ap' : (a:Time) ≤ p' := le_self_add.trans a₂p'
  have a₃ : (a:Time)+3*e.j.s.high ≤ p' := (add_le_add_right (mul_le_mul_of_nonneg_right (by
    exact_mod_cast (by omega : 3 ≤ 4*w+9)) zero_le) _).trans a₂p'
  have wide : (L.tag p').width = w := F.width p' ⟨ap',p'T⟩ (by omega)
  -- the last cell of an arm before the growing time
  have inner (r : Bool) (z : Address e.j.s) (arm : onArm r z) (st : stands L.round L.c z p') : dist e.j z ≤ dist e.j (k r) := by
    by_contra! no
    obtain ⟨ak,_,last⟩ := tips r
    have pz := z.property
    have pk := (k r).property
    rw [Set.mem_Ico] at pz pk
    unfold dist at no
    unfold onArm at arm ak
    obtain ⟨l,armL,far⟩ : ∃ l : Address e.j.s, onArm r l ∧ dist e.j l = dist e.j (k r) + 1 := by
      cases r
      · simp only [Bool.false_eq_true,ite_false] at arm ak
        refine ⟨⟨(k false).val-1,Set.mem_Ico.mpr ⟨by omega,by omega⟩⟩,?_,?_⟩
        · unfold onArm; simp only [Bool.false_eq_true,ite_false]; omega
        · unfold dist; change ((k false).val-1-center e.j.s).natAbs = _; omega
      · simp only [ite_true] at arm ak
        refine ⟨⟨(k true).val+1,Set.mem_Ico.mpr ⟨by omega,by omega⟩⟩,?_,?_⟩
        · unfold onArm; simp only [ite_true]; omega
        · unfold dist; change ((k true).val+1-center e.j.s).natAbs = _; omega
    refine last p' a₂p' p'T (by omega) l armL far ?_
    exact filled (e:=L.round) (r:=r) seed (p'T.trans capT) (ok.earlier p'T) st arm armL (by
      change dist e.j l ≤ dist e.j z; unfold dist at far ⊢; omega)
  obtain ⟨x₀,y₀,hx,hy,size₀,all₀⟩ := L.block seed (low p' bp') (p'T.trans capT) (ok.earlier p'T)
  rw [wide] at size₀
  have ix := inner false x₀ (by unfold onArm; rw [ite_eq_right Bool.false_ne_true]; exact hx) (all₀ x₀ le_rfl (hx.trans hy))
  have iy := inner true y₀ (by unfold onArm; rw [ite_eq_left rfl]; exact hy) (all₀ y₀ (hx.trans hy) le_rfl)
  have stay (r : Bool) (t : Time) (h1 : (p':Time) ≤ t) (h2 : t ≤ T) : stands L.round L.c (k r) t :=
    (ok.earlier h2).stay (e:=L.round) seed (h2.trans capT) (tips r).2.1 (a₃.trans h1) le_rfl
  have stF := stay false T p'T le_rfl
  have stT := stay true T p'T le_rfl
  have dF := (F.cell seed ⟨aT,le_rfl⟩ stF).1
  have dT := (F.cell seed ⟨aT,le_rfl⟩ stT).1
  have aF := (tips false).1
  have aTr := (tips true).1
  -- the growth
  have ls : lostSteps = 91200401824008000000 := by unfold lostSteps; norm_num
  have str : 2+stride = 1429 := by unfold stride; rw [show p₁ = 132 by rfl]
  have span : (p₀:Time) + ((w+lostSteps*w:ℕ):Time)*((2+stride:ℕ)*e.j.s.high) ≤ T := by
    by_contra! no
    have stP := L.core seed (low p₀ bp) (pT.trans capT) (ok.earlier pT)
    have := spanMarch (e:=L.round) seed capT ok stP pT ((w+lostSteps*w)*(2+stride)) (no.le.trans (add_le_add_right (by
      calc _ = (((w+lostSteps*w)*(2+stride):ℕ):Time)*e.j.s.high := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left zero_le (by norm_num)) zero_le) _))
    change L.age T ≤ L.age p₀ + _ at this
    rw [str,ls] at this
    omega
  obtain ⟨l,armL,stL,grown⟩ := F.grows (D:=D) (k:=k D) (N:=lostSteps*w) (n:=w+lostSteps*w) seed
    (fun i s h st => head s (a₂p.trans h.1) h.2 i st) (ap'.trans p'p) span (tips D).1 (stay D p₀ p'p pT) (by omega) fin
    (fun s h i st => safe s ((low p₀ bp).trans h.1) h.2 (by
      have := Run.agesTo seed L (low p₀ bp) h.1 (h.2.trans capT) (ok.earlier h.2)
      omega) i st) dyed (by
      have H := fewTurns (e:=e) (c:=L.c) (w:=w) seed (X:=91) (T:=1) (n:=w+lostSteps*w) (p:=p₀)
        ((Finset.range (w+lostSteps*w)).filter fun j => ¬L.free D w p₀ j) (by omega) (span.trans capT) (by rw [str,ls]; omega) (fun j hj => ?_)
      · refine H.trans_eq ?_
        unfold lostSteps; ring
      · obtain ⟨jn,bad⟩ := Finset.mem_filter.mp hj
        have jn := Finset.mem_range.mp jn
        refine ⟨jn,?_⟩
        by_contra none
        have top : (p₀:Time)+(j+1:ℕ)*((2+stride:ℕ)*e.j.s.high) ≤ T :=
          (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr jn) zero_le) _).trans span
        refine bad (F.free seed (ap'.trans p'p) (by omega) wq top cap (by omega) mid fun s h x near' foe' => none ⟨s,h.1,h.2,?_⟩)
        have hs : (p₀:Time) ≤ s := le_self_add.trans h.1
        have hT := h.2.trans top
        refine foe s ((low p₀ bp).trans hs) hT ?_ x near' foe'
        have := Run.agesTo seed L (low p₀ bp) hs (hT.trans capT) (ok.earlier hT)
        omega) (by omega)
  have dL := (F.cell seed ⟨aT,le_rfl⟩ stL).1
  -- the ends which stood before
  have ends (s : Time) (r : Bool) (i : Address e.j.s) (at' : i.val = germEnd e.j.s r) (los : (↑(L.b+1):Time) ≤ s) (sT : s ≤ T)
      (as : L.age s ≤ S+100*w) (st : stands L.round L.c i s) : (k r).val = germEnd e.j.s r := by
    have sp : s ≤ p' := by
      by_contra! no
      have := Run.agesTo seed L (low p' bp') no.le (sT.trans capT) (ok.earlier sT)
      omega
    have arm : onArm r i := by
      have := i.property
      rw [Set.mem_Ico] at this
      unfold onArm; rw [at']; unfold germEnd center
      cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
    have far := inner r i arm ((ok.earlier p'T).stay (e:=L.round) seed (p'T.trans capT) st sp le_rfl)
    have ak := (tips r).1
    have pk := (k r).property
    rw [Set.mem_Ico] at pk
    unfold dist at far
    unfold onArm at arm ak
    rw [at'] at far arm
    unfold germEnd at far arm ⊢
    cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true] at arm ak far ⊢ <;> omega
  have pF := (k false).property
  have pT' := (k true).property
  have pL := l.property
  rw [Set.mem_Ico] at pF pT' pL
  unfold onArm at aF aTr armL
  simp only [Bool.false_eq_true,ite_false,ite_true] at aF aTr
  have total : (w:ℤ) ≤ (k true).val - (k false).val + 1 := by unfold dist at ix iy; omega
  cases D
  · simp only [Bool.false_eq_true,ite_false] at armL grown
    have no := of_decide_eq_false dD.symm
    push Not at no
    obtain ⟨n1,n2⟩ := no
    have main : (k true).val = germEnd e.j.s true ∨ dist e.j (k false) < dist e.j (k true) := by
      by_cases z : (k true).val = germEnd e.j.s true
      · exact .inl z
      · right
        have := n2 z
        rw [Int.abs_eq_natAbs,Int.abs_eq_natAbs] at this
        unfold dist; omega
    have en : ∀ z : ℤ, z = germEnd e.j.s true ↔ z = 3*(e.j.s.Q:ℤ)-1 := fun z => Iff.rfl
    have ef : ∀ z : ℤ, z = germEnd e.j.s false ↔ z = -2*(e.j.s.Q:ℤ) := fun z => Iff.rfl
    have fin' : 3*(w:ℤ)+1 ≤ 2*((k true).val-l.val+1) ∨ l.val = germEnd e.j.s false := by
      rcases grown with full|out
      · left
        rw [en] at main
        rw [ne_eq,ef] at n1
        unfold dist at main full ix iy
        have hc : center e.j.s = (e.j.s.Q:ℤ)/2 := rfl
        omega
      · right
        rw [ef]
        change l.val ≤ -2*(e.j.s.Q:ℤ) at out
        omega
    refine ⟨l,k true,stL,stT,armL,aTr,dL,dT,?_,fin'.imp_right .inl,fun s r i at' los sT as st => ?_⟩
    · rcases fin' with h|h
      · omega
      · rw [ef] at h; omega
    · have := ends s r i at' los sT as st
      cases r
      · exact (n1 this).elim
      · exact fin'.imp_right fun h => ⟨h,this⟩
  · simp only [ite_true] at armL grown
    have yes := of_decide_eq_true dD.symm
    have main : (k false).val = germEnd e.j.s false ∨ dist e.j (k true) ≤ dist e.j (k false) := by
      refine yes.imp_right fun h => ?_
      have := h.2
      rw [Int.abs_eq_natAbs,Int.abs_eq_natAbs] at this
      unfold dist; omega
    have en : ∀ z : ℤ, z = germEnd e.j.s true ↔ z = 3*(e.j.s.Q:ℤ)-1 := fun z => Iff.rfl
    have ef : ∀ z : ℤ, z = germEnd e.j.s false ↔ z = -2*(e.j.s.Q:ℤ) := fun z => Iff.rfl
    have fin' : 3*(w:ℤ)+1 ≤ 2*(l.val-(k false).val+1) ∨ l.val = germEnd e.j.s true := by
      rcases grown with full|out
      · left
        rw [ef] at main
        unfold dist at main full ix iy
        have hc : center e.j.s = (e.j.s.Q:ℤ)/2 := rfl
        omega
      · right
        rw [en]
        change 3*(e.j.s.Q:ℤ)-1 ≤ l.val at out
        omega
    refine ⟨k false,l,stF,stL,aF,armL,dF,dL,?_,fin'.imp_right .inr,fun s r i at' los sT as st => ?_⟩
    · rcases fin' with h|h
      · omega
      · rw [en] at h; omega
    · have h := ends s r i at' los sT as st
      cases r
      · exact fin'.imp_right fun z => ⟨h,z⟩
      · rcases yes with z|z
        · exact fin'.imp_right fun z' => ⟨z,z'⟩
        · exact (z.1 h).elim

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Life.stretch
