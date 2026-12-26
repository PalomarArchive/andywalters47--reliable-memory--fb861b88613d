module

public import Cont.Channels
public import Cont.Rootless

/-! **No arm stands when the sender opens its window.** From the start of a period until the end cell of the row passes the age
`growAt`, no new arm cell above the gap is written (its writer is above `growAt`), the old ones above the gap are gone
(`Clean.low_date`), no arm cell crosses the gap (`gap_empty`), the ones between the windows wear off (`worn`), and the
ones in the first window would lag behind the row (`lagging`). So the pitches beyond the row hold no arm cell at all. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z x o : ℤ} {a N n m n₁ : ℕ} {lo : Time} {D : Bool}

/-- **Arm cells stay below the gap as long as the row is not above `growAt`.** -/
theorem arms_low (sites : ∀ k : ℕ, k ≤ j.s.Q+1 → Ext.Site j (Ext.spot j o D (k:ℤ)) a N)
    (late : j.s.Q*(266*highN j.s)+highN j.s ≤ n₁)
    (start : ∀ i, n₁ ≤ i+highN j.s → i ≤ n₁ → ∀ m, Ext.onAt j o D a m i → Ext.ageAt j o D a m i ≤ growAt j.s-j.s.Q)
    (nn : n₁ ≤ n) (nN : n ≤ N)
    (root : ∀ i, n₁ ≤ i+highN j.s → i ≤ n → Ext.rootAt j o D a i → Ext.ageAt j o D a 0 i ≤ growAt j.s) :
    ∀ i, n₁ ≤ i+highN j.s → i ≤ n → ∀ m, Ext.onAt j o D a m i → Ext.ageAt j o D a m i ≤ growAt j.s-j.s.Q := by
  have F := (sites 0 (Nat.zero_le _)).fund
  have r := Ext.room F
  have q := (stages j.s).1
  induction n, nn using Nat.le_induction with
  | base => exact start
  | succ n nn ih =>
    have ih' := ih (by omega) fun i x y => root i x (by omega)
    intro i li iN m on
    rcases Nat.lt_or_ge i (n+1) with lt|ge
    · exact ih' i li (by omega) m on
    obtain rfl : i = n+1 := by omega
    have rm := Ext.wing_far on.1
    have rm' := on.2
    have S := sites m (by omega)
    by_cases old : Ext.wing j (Ext.spot j o D (m:ℤ)) D (date a n)
    · have both : ∀ i, n ≤ i → i ≤ n+1 → arm j (Ext.spot j o D (m:ℤ)) (date a i) := fun i x y => by
        rcases (by omega : i = n ∨ i = n+1) with rfl|rfl
        · exact Ext.wing_arm old
        · exact Ext.wing_arm on.1
      have ad := (S.keeps (m := n) (n := n+1) (by omega) nN fun i x y => both i x y).1
      have on0 : Ext.onAt j o D a m n := ⟨old,by
        have ad' : ((j.data (Ext.spot j o D (m:ℤ)) (date a n)).repair.addr.val:ℤ) = (j.data (Ext.spot j o D (m:ℤ)) (date a (n+1))).repair.addr.val := ad
        rw [ad']; exact on.2⟩
      have a0 := ih' n (by omega) le_rfl m on0
      have a1 := Ext.gap_empty sites (by omega) (by omega) on0
      have a2 := S.single nN (Ext.wing_arm old) (Ext.wing_arm on.1)
      unfold Ext.ageAt at *
      omega
    · rcases S.born_window nN old on.1 with b|b
      · unfold Ext.ageAt; omega
      exfalso
      have m1 : 1 ≤ m := by omega
      obtain ⟨u,rd,g⟩ := S.source nN old on.1
      have split : date a (n+1) = date a (n+1-highN j.s)+((highN j.s:ℕ):Time) := by
        rw [← date_add]; congr 1; omega
      have low : date a (n+1-highN j.s) ≤ u := by
        have up : date a (n+1) ≤ u+((highN j.s:ℕ):Time) := rd.short.le
        rw [split] at up
        exact le_of_add_le_add_right up
      obtain ⟨i,il,_,ib,s⟩ := grid_of (j := j) low rd.before.le
      have i_n : i ≤ n := by
        have := date_lt.mp (ib.trans_lt rd.before)
        omega
      rw [Ext.spot_in m1] at g
      have e : j.data (Ext.spot j o D ((m-1:ℕ):ℤ)) u = j.data (Ext.spot j o D ((m-1:ℕ):ℤ)) (date a i) :=
        congrArg (fun z => (j.cell z).2) (s _)
      have l := g.live
      have b' := g.body
      have ad := g.addr
      have ag := g.age
      rw [e] at l b' ad ag
      have aw : away j.s D (j.data (Ext.spot j o D ((m-1:ℕ):ℤ)) (date a i)).repair.addr.val = (m:ℤ)-1 := by
        rw [ad,Ext.away_in,on.2]
      have kk := Ext.kin_at (D := D) l b' (by omega)
      have ag' : Ext.ageAt j o D a (m-1) i = Ext.ageOf j (Ext.spot j o D (m:ℤ)) (date a (n+1)) := ag
      rcases Nat.eq_or_lt_of_le m1 with e1|m2
      · subst e1
        have := root i (by omega) (by omega) (kk.2 (by omega))
        have ag0 : Ext.ageAt j o D a 0 i = Ext.ageOf j (Ext.spot j o D ((1:ℕ):ℤ)) (date a (n+1)) := ag'
        omega
      · have := ih' i (by omega) i_n (m-1) ⟨kk.1 (by omega),by omega⟩
        omega

namespace Ext
variable {r g : ℕ}
/-- **An arm is about as old as its root.** If the end cell of the row is above the age g from the date r on, then each arm cell at pitch k
is above g-k, k rounds of 801 upper dwells later. The proof of `unrooted` with a root. -/
theorem lagging (sites : ∀ k : ℕ, k ≤ j.s.Q+1 → Site j (spot j o D (k:ℤ)) a N) (high : ∀ n, r ≤ n → n ≤ N → rootAt j o D a n → g < ageAt j o D a 0 n)
    (gs : g ≤ stopAt j.s)
    (sU : stopAt j.s+1 < j.s.U) (k : ℕ) :
    ∀ n, n ≤ N → r+k*(801*highN j.s) ≤ n → onAt j o D a k n → g < ageAt j o D a k n+k := by
  have H1 : 1 ≤ highN j.s := by have := low_pos j.s; have := low_high j.s; omega
  induction k with
  | zero => intro n _ _ h; exact ((strip sites).zero n h).elim
  | succ k ih =>
    intro n nN late h
    rw [Nat.add_mul,Nat.one_mul] at late
    by_contra young
    have S : Site j (spot j o D ((k+1:ℕ):ℤ)) a N := sites (k+1) (by have := (wing_far h.1).2; have := h.2; omega)
    obtain ⟨f,fn,all,st⟩ := run_start (P := fun i => wing j (spot j o D ((k+1:ℕ):ℤ)) D (date a i)) h.1
    have held : ∀ i, f ≤ i → i ≤ n → onAt j o D a (k+1) i ∧ ageAt j o D a (k+1) i ≤ ageAt j o D a (k+1) n := by
      intro i x y
      have e := S.keeps y nN fun q u v => wing_arm (all q (by omega) v)
      have e' : (j.data (spot j o D ((k+1:ℕ):ℤ)) (date a i)).repair.addr.val =
        (j.data (spot j o D ((k+1:ℕ):ℤ)) (date a n)).repair.addr.val := e.1
      exact ⟨⟨all i x y,by rw [e']; exact h.2⟩,e.2⟩
    -- a window of 266 upper dwells shows an old cell at the inner pitch
    have view : ∀ m, f ≤ m → r+k*(801*highN j.s) ≤ m → m+266*highN j.s ≤ n →
        ∃ i, m ≤ i ∧ i ≤ m+266*highN j.s ∧ oldIn j o D a k i := by
      intro m fm rm mn
      obtain ⟨i,mi,iN,sib⟩ := S.inner_partner (m := m) (n := m+266*highN j.s) le_rfl (by omega)
        (fun i x y => all i (by omega) (by omega)) fun i x y => by
          have := (held i (by omega) (by omega)).2
          unfold ageAt at *
          omega
      obtain ⟨on,ag⟩ := held i (by omega) (by omega)
      refine ⟨i,mi,iN,?_⟩
      rw [spot_in (by omega),Nat.add_sub_cancel] at sib
      have sib' : siblings (j.data (spot j o D ((k+1:ℕ):ℤ)) (date a i)).repair.toCell
        (j.data (spot j o D (k:ℤ)) (date a i)).repair.toCell (!D) := sib
      have top : ageAt j o D a (k+1) i+1 < j.s.U := by omega
      obtain ⟨_,live,w,_,_⟩ := id sib'
      rcases w with ⟨l,z,e,_,_⟩|cut
      · exfalso
        have ng : (j.data (spot j o D (k:ℤ)) (date a i)).kind ≠ .germ := fun g => wing_ng (all i (by omega) (by omega)) (e.mpr g)
        have lay : ageAt j o D a k i ≤ ageAt j o D a (k+1) i+1 := by
          change (j.data (spot j o D (k:ℤ)) (date a i)).repair.age.val ≤
            (j.data (spot j o D ((k+1:ℕ):ℤ)) (date a i)).repair.age.val+1
          rcases l with ⟨_,l⟩|⟨_,l⟩ <;> unfold Thirteen.layer at l <;> omega
        have st' := away_step (s := j.s) D (!D) (j.data (spot j o D ((k+1:ℕ):ℤ)) (date a i)).repair.addr.val
        rw [←z,on.2,ite_eq_right (by cases D <;> simp)] at st'
        have kin := kin_at (D := D) live ng (by omega)
        rcases Nat.eq_zero_or_pos k with rfl|k1
        · have := high i (by omega) (by omega) (kin.2 (by omega))
          omega
        · have := ih i (by omega) (by omega) ⟨kin.1 (by omega),by omega⟩
          omega
      · have q1 : 1 ≤ j.s.Q := by have := two_le j; omega
        have c := cross_old (D := D) q1 on.1 (j.data _ _).core.property (j.data _ _).core.property top cut
        have kQ : k ≤ j.s.Q+1 := by have := (wing_far on.1).2; have := on.2; omega
        exact ⟨kQ,by unfold oldAt; exact ⟨⟨live,c.1⟩,c.2⟩⟩
    by_cases long : f+800*highN j.s ≤ n
    · -- it stood all along: two old cells too far apart
      obtain ⟨i1,a1,b1,o1⟩ := view (n-800*highN j.s) (by omega) (by omega) (by omega)
      obtain ⟨i2,a2,b2,o2⟩ := view (n-266*highN j.s) (by omega) (by omega) (by omega)
      exact (strip sites).short k i1 i2 o1 (by omega) (by omega) (by omega) o2
    · -- it was written in the window: the writer
      have f1 : 1 ≤ f := by
        by_contra f0
        omega
      have off := st.resolve_left (by omega)
      have b := (strip sites).born (k+1) (f-1) (by omega) (by omega) (by omega) (fun q => off q.1)
        (by rw [Nat.sub_add_cancel f1]; exact (held f le_rfl fn).1)
      rw [Nat.sub_add_cancel f1,Nat.add_sub_cancel] at b
      obtain ⟨_,i,i1,i2,who,same⟩ := b
      have ag := (held f le_rfl fn).2
      rcases who with on|⟨k0,rt⟩
      · have := ih i (by omega) (by omega) on
        omega
      · have := high i (by omega) (by omega) rt
        obtain rfl : k = 0 := by omega
        omega
end Ext

/-- **No arm cell stands beyond the row z** until its end cell passes `growAt`, late in a clean strip. -/
theorem Clean.armless (C : Clean j z a N) (A : armSites j z a N) (dry : j.rimClear z lo (date a N)) (l : lo+j.s.high < date a 0)
    (K : 4096 ≤ j.s.plan.K) (wide : 160000000000000000 ≤ j.s.Q) (late : bareN j ≤ n) (nN : n ≤ N)
    (root : ∀ i, i ≤ n → Ext.rootAt j (endOf j z D) D a i → Ext.ageAt j (endOf j z D) D a 0 i ≤ growAt j.s)
    (high : ∀ i, n ≤ i+j.s.Q*(801*highN j.s) → i ≤ n → Ext.rootAt j (endOf j z D) D a i →
      j.s.compute+269*j.s.Q < Ext.ageAt j (endOf j z D) D a 0 i) (m : ℕ) : ¬Ext.onAt j (endOf j z D) D a m n := by
  intro on
  have q := (stages j.s).1
  have r := Ext.room C.fund
  have cut := C.fund.fit.2
  have cs : shrinkAges = 10200000000 := rfl
  rw [cs] at cut
  have rm := Ext.wing_far on.1
  have rm' := on.2
  obtain ⟨n₁,l1,l2,low⟩ := C.low_date A dry l K wide (late.trans nN) D
  have sites := fun k kQ => A D k kQ
  have hi := arms_low sites l1 low (l2.trans late) nN (fun i _ y => root i y) n (by omega) le_rfl m on
  have hq := Nat.mul_le_mul_right (highN j.s) wide
  have bN : bareN j = calmN j+2*spanN j := rfl
  have sp : spanN j = 1800000000000*(j.s.Q*highN j.s) := rfl
  have e1 : j.s.Q*(801*highN j.s) = 801*(j.s.Q*highN j.s) := by ring
  have mq := Nat.mul_le_mul_right (801*highN j.s) (show m ≤ j.s.Q by omega)
  have gs : growAt j.s ≤ stopAt j.s := Nat.sub_le _ _
  have lo' := Ext.lagging (fun k kQ => site_trunc (A D k kQ) nN) (r := n-j.s.Q*(801*highN j.s)) (g := j.s.compute+269*j.s.Q)
    (fun i x y => high i (by omega) y) (by omega) (by omega) m n le_rfl (by omega) on
  have := Ext.worn sites (by omega) j.s.Q m n nN (by omega) on (by omega) (by omega)
  omega

end
end Gacs.Paper.SteadyBirth
