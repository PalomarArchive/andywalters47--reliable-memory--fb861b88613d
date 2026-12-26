module

public import Race.Arm
public import Race.Victim

/-! §21.11. A home which has counted all the places of a colony. All its cells stand and show the full size,
and no bidder can call against such a cell: the home stays whole. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g} {c : ℤ} {i k l m : Address e.j.s} {r : Bool} {a b t u v w T : Time} {L : Life e}

/-- The home is close to a boundary of its stage. -/
def Life.edge (L : Life e) (a : Time) : Prop :=
  (L.age a ≤ (L.tag a).start + 70000*(L.tag a).width ∨ (L.tag a).limit ≤ L.age a + 600000*(L.tag a).width) ∨
    (L.tag a).start ≤ L.age a ∧ (L.tag a).gate ≤ L.age a + 80000*(L.tag a).width ∧ L.age a ≤ (L.tag a).gate + 70000*(L.tag a).width

theorem Phase.span_gate {R a : ℕ} {z : Stamp} {d : ℕ} (p : Phase R a z d) : z.gate = z.start + R*d/10 := by
  unfold Stamp.gate; rw [p.span,Nat.add_sub_cancel_left]

/-- The time between two ages of a whole home. -/
theorem Life.slow (seed : Seeded) (lo : (↑(L.b+1):Time) ≤ a) (ab : a ≤ b) (cap : b ≤ e.stop) (ok : L.sound b) :
    b ≤ a + (132*(L.age b - L.age a + 2*(L.tag b).width+4):ℕ)*e.j.s.high := by
  obtain ⟨O,st,_⟩ := L.view seed (lo.trans ab) cap ok
  have lead := leadTime seed g L.round L.c b O L.m L.born.mid a ab (L.core seed lo (ab.trans cap) (ok.earlier ab))
  have w : sizeAt L.round L.c L.m b = (L.tag b).width := (stampWidth _).symm
  change b ≤ a + ageTime e.j.s (L.age b - L.age a) + ageTime e.j.s (2*sizeAt L.round L.c L.m b+4) at lead
  rw [w] at lead
  refine lead.trans ?_
  unfold ageTime
  rw [add_assoc,←mul_add,←Nat.cast_add,mul_assoc,←Nat.cast_mul,mul_comm e.j.s.high]
  refine add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) zero_le) _
  simp only [show p₁ = 132 by rfl]
  omega

/-- Where the size of a stamp comes from: from the count of this stage or of an earlier one. -/
theorem Stamp.counted {R : ℕ} {f : ℕ → ℕ} : ∀ a, (Stamp.series R f a).width = 1 ∨
    ∃ d < a, (Stamp.series R f a).width = f d ∧ d+2 = (Stamp.series R f d).gate ∧ (Stamp.series R f (d+1)).width = f d ∧
      (d+2 = (Stamp.series R f a).gate ∨ d+2 ≤ (Stamp.series R f a).start) := by
  intro a
  induction a with
  | zero => exact .inl rfl
  | succ a ih =>
    have s := (Stamp.opens (R:=R) (f:=f) a).1
    generalize hz : Stamp.series R f a = z at ih s
    have eq : Stamp.series R f (a+1) = (if a+2 = z.gate then z.changed (f a) else z).roll R (a+1) := by
      rw [Stamp.series,hz]; rfl
    by_cases count : a+2 = z.gate
    · rw [ite_eq_left count] at eq
      have no : a+1 ≠ (z.changed (f a)).limit := by
        intro h
        change a+1 = z.limit at h
        unfold Stamp.gate at count
        omega
      rw [Stamp.roll,ite_eq_right no] at eq
      refine .inr ⟨a,Nat.lt_succ_self a,by rw [eq]; rfl,by rw [hz]; exact count,by rw [eq]; rfl,.inl ?_⟩
      rw [eq]; exact count
    rw [ite_eq_right count] at eq
    by_cases turn : a+1 = z.limit
    · rw [Stamp.roll,ite_eq_left turn] at eq
      rcases ih with one|⟨d,da,x,y,x',p⟩
      · exact .inl (by rw [eq]; exact one)
      · refine .inr ⟨d,by omega,by rw [eq]; exact x,y,x',.inr ?_⟩
        rw [eq]
        change d+2 ≤ a+1
        unfold Stamp.gate at p
        omega
    · rw [Stamp.roll,ite_eq_right turn] at eq
      rw [eq]
      rcases ih with one|⟨d,da,x,y,x',p⟩
      · exact .inl one
      · exact .inr ⟨d,by omega,x,y,x',p⟩

/-- Both ends of the address range are reached when the count is full. -/
theorem fullEnds {s : Level} (x : Ends s) (h : (x true).val - (x false).val + 1 = 5*(s.Q:ℤ)) (r : Bool) : (x r).val = germEnd s r := by
  have a := (x true).property
  have b := (x false).property
  rw [Set.mem_Ico] at a b
  unfold germEnd
  cases r <;> simp <;> omega

/-- **The full count.** Clear of the turns, a home of the full size has all its cells, and has had them for some time. -/
theorem Life.brim (seed : Seeded) (lo : (↑(L.b+1):Time) ≤ a) (cap : a ≤ e.stop) (ok : L.sound a) (clear : ¬L.edge a)
    (full : (L.tag a).width = 5*e.j.s.Q) :
    ∃ u, (↑(L.b+1):Time) ≤ u ∧ u + 25*e.j.s.high ≤ a ∧ (∀ i, stands L.round L.c i u) ∧ (L.tag u).width = 5*e.j.s.Q ∧
      L.age u + 3*e.j.s.Q + 3 ≤ L.age a := by
  have q := (stages e.j.s).1
  obtain ⟨O,stT,_⟩ := L.view seed lo cap ok
  obtain ⟨f,h⟩ := common_proof seed g L.round L.c a O.cap O.clear
  have book := uniformRecord seed g L.round L.c a O.cap O.clear f h
  have tag : L.tag a = Stamp.series e.j.s.plan.R f (L.age a) := book a le_rfl L.m stT
  rcases Stamp.counted (R:=e.j.s.plan.R) (f:=f) (L.age a) with one|⟨d,da,w,gate,w',p⟩
  · rw [←tag] at one; omega
  rw [←tag] at w p
  have far : d + 1 + 3*e.j.s.Q + 3 ≤ L.age a := by
    unfold Life.edge at clear
    rw [full] at clear
    push Not at clear
    obtain ⟨⟨c1,_⟩,c2⟩ := clear
    rcases p with p|p
    · have := c2 (by omega) (by omega); omega
    · omega
  have date (x : ℕ) (hx : x ≤ L.age a) : ∃ u ≤ a, stands L.round L.c L.m u ∧ L.age u = x ∧ (↑(L.b+1):Time) ≤ u := by
    obtain ⟨u,ut,on,age⟩ := witnessed (e:=L.round) seed cap ok (L.core seed lo cap ok) L.born.mid x hx
    exact ⟨u,ut,on,age,(Nat.cast_le.mpr (bornBefore on)).trans (Nat.floor_le zero_le)⟩
  obtain ⟨u,ua,stU,ageU,lou⟩ := date d (by omega)
  obtain ⟨u',ua',stU',ageU',lou'⟩ := date (d+1) (by omega)
  have capU := ua.trans cap
  have okU := ok.earlier ua
  have tagU : L.tag u = Stamp.series e.j.s.plan.R f d := by rw [←ageU]; exact book u ua L.m stU
  have tagU' : L.tag u' = Stamp.series e.j.s.plan.R f (d+1) := by rw [←ageU']; exact book u' ua' L.m stU'
  have uu' : u ≤ u' := by
    by_contra! no
    have := Run.agesTo seed L lou' no.le capU okU
    omega
  have counted : censusAt L.round L.c L.m u := by
    refine ⟨stU,?_⟩
    have valid := stU.valid (e:=L.round) seed capU okU
    have pos := (stU.ready (e:=L.round) seed okU capU le_rfl).2.2.1
    apply (stampValid valid pos (huge g)).2.mp
    change L.age u + 2 = (L.tag u).gate
    rw [tagU,ageU]; exact gate
  have value : f (L.age u) = reading L.round L.c L.m u := h u ua L.m counted
  rw [ageU,←w,full] at value
  have count : (reading L.round L.c L.m u : ℤ) = limitAt e L.c L.m u true - limitAt e L.c L.m u false + 1 :=
    (complete.mp (stU.ready (e:=L.round) seed okU capU le_rfl)).2.count
  have ends : ∀ r, limitAt e L.c L.m u r = germEnd e.j.s r := fullEnds _ (by
    change limitAt e L.c L.m u true - limitAt e L.c L.m u false + 1 = _
    rw [←count,←value]; push_cast; ring)
  have all : ∀ i, stands L.round L.c i u := by
    intro i
    obtain ⟨r,arm⟩ := someArm i
    obtain ⟨k,stK,eq⟩ := endpointAt seed (e:=L.round) capU okU stU r
    have eq : k.val = germEnd e.j.s r := eq.trans (ends r)
    have ri : -2*(e.j.s.Q:ℤ) ≤ i.val ∧ i.val < 3*(e.j.s.Q:ℤ) := i.property
    have c0 : center e.j.s = (e.j.s.Q:ℤ)/2 := rfl
    have kr : k.val = if r then 3*(e.j.s.Q:ℤ)-1 else -2*(e.j.s.Q:ℤ) := eq
    have Q' : L.round.j.s.Q = e.j.s.Q := rfl
    have C' : center L.round.j.s = center e.j.s := rfl
    refine filled (e:=L.round) (i:=k) (r:=r) seed capU okU stK ?_ arm ?_
    · unfold onArm; rw [C']; cases r <;> simp at kr ⊢ <;> omega
    · unfold onArm at arm
      rw [C'] at arm
      change dist e.j i ≤ dist e.j k
      unfold dist
      cases r <;> simp at kr arm <;> omega
  refine ⟨u',lou',?_,fun i => ok.earlier ua' |>.stay (e:=L.round) seed (ua'.trans cap) (all i) uu' le_rfl,?_,by omega⟩
  · by_contra! no
    have := spanMarch (e:=L.round) seed cap ok stU' ua' 1 (by rw [Nat.cast_one,one_mul]; exact no.le)
    change L.age a ≤ L.age u' + 1 at this
    omega
  · rw [tagU',w',←w]; exact full

/-- After the full count every cell which is old enough shows the full size. -/
theorem Life.topped (seed : Seeded) (lo : (↑(L.b+1):Time) ≤ u) (ut : u ≤ t) (cap : t ≤ e.stop) (ok : L.sound t)
    (full : (L.tag u).width = 5*e.j.s.Q) (st : stands L.round L.c i t) (late : L.age u ≤ ageAt e L.c i t) :
    (face e L.c i t).size = 5*e.j.s.Q := by
  obtain ⟨O,stT,f,_,book,tag,_⟩ := L.view seed (lo.trans ut) cap ok
  obtain ⟨below,_,_⟩ := L.ages seed (lo.trans ut) cap ok st
  have mine : stamp (col e.j L.c i.val t).core.val = Stamp.series e.j.s.plan.R f (ageAt e L.c i t) := book t le_rfl i st
  have most : (face e L.c i t).size ≤ 5*e.j.s.Q := Nat.lt_succ_iff.mp (col e.j L.c i.val t).core.val.size.isLt
  have same : (Stamp.series e.j.s.plan.R f (ageAt e L.c i t)).width = (face e L.c i t).size := by rw [←mine]; exact stampWidth _
  have stU := L.core seed lo (ut.trans cap) (ok.earlier ut)
  have tagU : L.tag u = Stamp.series e.j.s.plan.R f (L.age u) := book u ut L.m stU
  obtain ⟨x,xt,on,age⟩ := witnessed (e:=L.round) seed cap ok stT L.born.mid (ageAt e L.c i t) below
  have age : L.age x = ageAt e L.c i t := age
  have lox : (↑(L.b+1):Time) ≤ x := (Nat.cast_le.mpr (bornBefore on)).trans (Nat.floor_le zero_le)
  have tagX : L.tag x = Stamp.series e.j.s.plan.R f (L.age x) := book x xt L.m on
  rcases le_total u x with h|h
  · have := centerMonotone (e:=L.round) seed cap ok book L.born.mid stU ut
    have capX := xt.trans cap
    have okX := ok.earlier xt
    obtain ⟨_,_,f',_,book',_⟩ := L.view seed lox capX okX
    have mono := centerMonotone (e:=L.round) seed capX okX book' L.born.mid stU h
    have e1 : sizeAt L.round L.c L.m u = (L.tag u).width := (stampWidth _).symm
    have e2 : sizeAt L.round L.c L.m x = (L.tag x).width := (stampWidth _).symm
    rw [e1,e2,full,tagX,age,same] at mono
    omega
  · have := Run.agesTo seed L lox h (ut.trans cap) (ok.earlier ut)
    have eq : ageAt e L.c i t = L.age u := by omega
    rw [←same,eq,←tagU]; exact full

/-- **A home which has counted all its places stays whole.** -/
theorem Life.crown (seed : Seeded) (lo : (↑(L.b+1):Time) ≤ a) (cap : a ≤ e.stop) (ok : L.sound a) (clear : ¬L.edge a)
    (full : (L.tag a).width = 5*e.j.s.Q) : ∀ t ≤ e.stop, L.sound t := by
  obtain ⟨u₁,lo₁,far,all,wide,early⟩ := L.brim seed lo cap ok clear full
  intro t capT
  by_contra no
  obtain ⟨i,n,u,r,le,whole,gone,un,nu,att⟩ := L.struck seed capT no
  have an : a < (↑(n+1):Time) := by
    by_contra! h
    exact gone (ok.earlier h)
  have H : (0:Time) < e.j.s.high := zero_lt_one.trans_le (high_one e)
  have late : u₁ ≤ u := by
    refine le_of_add_le_add_right (a:=25*e.j.s.high) ((far.trans an.le).trans (nu.trans ?_))
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) u
  have okU := whole u un
  have capU := un.le.trans (le.trans capT)
  have lou := lo₁.trans late
  have age : L.age a ≤ L.age u + 1 := by
    rcases le_total a u with h|h
    · exact (Run.agesTo seed L lo h capU okU).trans (Nat.le_succ _)
    · refine spanMarch (e:=L.round) seed cap ok (L.core seed lou capU okU) h 1 ?_
      rw [Nat.cast_one,one_mul]
      exact (an.le.trans nu).trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) u)
  obtain ⟨_,near',_⟩ := L.ages seed lou capU okU att.old
  have short : dist e.j i ≤ 3*e.j.s.Q := by
    have := i.property
    rw [Set.mem_Ico] at this
    have c0 : center e.j.s = (e.j.s.Q:ℤ)/2 := rfl
    unfold dist; omega
  have size := L.topped seed lo₁ late capU okU wide att.old (by omega)
  have call : challengedHere (sprouts (atCol e.j L.c i.val u)) r := att.call
  have small : (col e.j L.c i.val u).core.val.size.val < 5*e.j.s.Q := call.2.2.2.2.2.2.1.1.1
  exact small.ne size
#print axioms Life.crown

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
