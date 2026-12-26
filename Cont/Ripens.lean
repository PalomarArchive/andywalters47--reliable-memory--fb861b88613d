module

public import Cont.Pacedrow
public import Cont.Phantom
public import Cont.Retired3

/-! **A low row reaches its high band.** `Ripens` was a hypothesis of `Phantom`. Here it is proved for a row on a clean strip: while the
middle clock is below, all Q members stand unfrozen below the last age, and their ages climb (`row_climbs`). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open Stage.Pending Stage.Ballot WorkBand WorkBand.Cycle
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a N r m m₀ m₁ T : ℕ} {t c lo hi : Time}

/-- The sites of the row and of its two arms are clean. -/
def armSites (j : Stage p d) (z : ℤ) (a N : ℕ) : Prop :=
  ∀ b, ∀ k : ℕ, k ≤ j.s.Q+1 → Ext.Site j (Ext.spot j (endOf j z b) b (k:ℤ)) a N

theorem armSites.shift (S : armSites j z a N) (rN : r ≤ N) : armSites j z (a+r) (N-r) := fun b k kQ => (S b k kQ).shift rN

/-- **A row which stays whole is a window**, whatever stands beside it. -/
theorem window_of_rows (C : Clean j z a N) (r1 : highN j.s ≤ r) (rN : r ≤ N)
    (rows : ∀ i, r ≤ i+highN j.s → i ≤ N → whole j z a i) : Window j z (a+r) (N-r) := by
  have P : Clean j z (a+r) (N-r) := C.part (by omega)
  have e0 : date (a+r) 0 = date a r := by rw [SteadyBirth.date_shift]; rfl
  have e1 : date (a+r) (N-r) = date a N := by rw [SteadyBirth.date_shift]; congr 1; omega
  refine ⟨P.fund,P.warm,P.tests,fun k k0 kQ u w l h rd old _ => ?_,fun k dir t l h ck inner _ => ?_⟩
  · exfalso
    rw [e0] at l
    rw [e1] at h
    have lo : date a (r-highN j.s) ≤ u := by
      have up : date a r ≤ u+((highN j.s:ℕ):Time) := l.trans (by rw [high_cast]; exact rd.short.le)
      rw [show date a r = date a (r-highN j.s)+((highN j.s:ℕ):Time) by rw [← date_add]; congr 1; omega] at up
      exact le_of_add_le_add_right up
    obtain ⟨i,il,iN,_,s⟩ := grid_of (j := j) lo (rd.before.le.trans h)
    have := ((rows i (by omega) iN).claims k0 kQ).1
    unfold member at this old
    rw [← s] at this
    exact old this
  · rw [e0] at l
    rw [e1] at h
    obtain ⟨i,il,iN,_,s⟩ := grid_of (j := j) l h
    have rg := claim_range ck
    have side : SteadyBirth.inner j k dir := by_contra fun q => inner ((end_iff ck rg.1 rg.2).mpr q)
    have w := rows i (by omega) iN
    have key : ∀ k', 0 ≤ k' → k' < (j.s.Q:ℤ) → member j.A (pt j z k') t := fun k' h0 hQ => by
      have := (w.claims h0 hQ).1
      unfold member at this ⊢
      rwa [s]
    cases dir
    · change 0 < k at side
      rw [near_left]
      exact key _ (by omega) (by omega)
    · change k < (j.s.Q:ℤ)-1 at side
      rw [near_right]
      exact key _ (by omega) (by omega)

/-- **The rows of a stretch are lined**, from 2818 upper dwells after its start on. -/
theorem lined_of_strip (S : j.RimStrip z lo hi (j.s.Q/2)) (e0 : lo+2818*j.s.high ≤ date a r) (e1 : date a N ≤ hi) :
    Lined j z a r N ∧ ∀ i, r ≤ i → i ≤ N → ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k i+1 < j.s.U := by
  have H1 : (1:Time) ≤ j.s.high := by
    rw [← high_cast]
    exact_mod_cast (low_pos j.s).trans_le (low_high j.s)
  have key : ∀ i, r ≤ i → i ≤ N → ∀ k : ℤ, 0 ≤ k → k < j.s.Q → claim j z k (date a i) ∧
      (j.A.F (j.A.h (pt j z k) (date a i))).frozen.val = 0 ∧ rowAge j z a k i+1 < j.s.U := by
    intro i ri iN k k0 kQ
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le k0
    have on : n < j.s.Q := by omega
    have late : lo+2817*j.s.high < date a i := by
      refine lt_of_lt_of_le ?_ (e0.trans (date_le.mpr ri))
      rw [show lo+2818*j.s.high = lo+2817*j.s.high+j.s.high by ring]
      exact lt_add_of_pos_right _ (lt_of_lt_of_le one_pos H1)
    have ih : date a i ≤ hi := (date_le.mpr iN).trans e1
    have loi : lo ≤ date a i := le_self_add.trans late.le
    have row := S.rows _ ⟨loi,ih⟩
    have own := Doom.own row on
    have cold := j.thawed_rim S.dry S.safe (fun _ h => (S.rows _ h).cohort) late ih (j.rim_self on) (j.row_resident row on)
    refine ⟨⟨own.2,Doom.raw own⟩,cold,?_⟩
    have age := (S.before_cut on (v := date a i) ((add_le_add le_rfl (le_mul_of_one_le_left zero_le (by norm_num))).trans late.le) ih).2
    have a' : rowAge j z a (n:ℤ) i < j.s.U-1 := age
    omega
  exact ⟨⟨fun i x y k k0 kQ => ⟨(key i x y k k0 kQ).1,(key i x y k k0 kQ).2.1,.inr (by
    have := (key i x y k k0 kQ).2.2
    unfold rowAge at this
    omega)⟩,fun i x y => .inr fun k k0 kQ => (key i x y k k0 kQ).2.2⟩,fun i x y k k0 kQ => (key i x y k k0 kQ).2.2⟩

theorem rows_of_strip (S : j.RimStrip z lo hi (j.s.Q/2)) {i : ℕ} (e0 : lo ≤ date a i) (e1 : date a i ≤ hi) : whole j z a i :=
  whole_of_cohort (S.rows _ ⟨e0,e1⟩).cohort

/-- The dates which a row needs from its start to its high band. -/
def ripeN (j : Stage p d) : ℕ := 2819*highN j.s+(132*(j.s.U-j.s.Q)+1550*j.s.Q+1300)*highN j.s

/-- **The middle clock of a row reaches the high band.** The row is a full row of members for two upper dwells from the date m on,
its surroundings are clean. No later than `ripeN` dates after m the middle pitch is within the last Q ages of its period. -/
theorem ripens (C : Clean j z a N) (A : armSites j z a N) (warm : j.warmRow z (date a m) (date a N))
    (dry : j.rimClear z (date a m) (date a N)) (safe : j.pitchGuard z (date a m) (date a N)) (long : m+ripeN j ≤ N) :
    ∃ t ∈ Set.Icc (date a m) (date a N), ¬j.belowAt z (j.s.Q/2) t := by
  by_contra no
  push Not at no
  have Q3 : 210 ≤ j.s.Q := (stages j.s).1
  have age4 : 4*j.s.Q ≤ j.s.U := le_add_self
  have S : j.RimStrip z (date a m) (date a N) (j.s.Q/2) :=
    ⟨C.fund,⟨by omega,by omega⟩,dry,safe,warm,fun u hu => no u ⟨hu.1,hu.2.le⟩⟩
  unfold ripeN at long
  have W := window_of_rows C (r := m+2817*highN j.s) (by omega) (by omega) fun i x y =>
    rows_of_strip S (date_le.mpr (by omega)) (date_le.mpr y)
  have hc : date a m+2818*j.s.high = date a (m+2818*highN j.s) := by
    rw [date_add]; push_cast; rw [high_cast]
  have L := (lined_of_strip (a := a+(m+2817*highN j.s)) (r := highN j.s) (N := N-(m+2817*highN j.s)) S
    (by rw [hc,SteadyBirth.date_shift]; exact date_le.mpr (by omega)) (by rw [SteadyBirth.date_shift]; exact date_le.mpr (by omega)))
  have fin := W.row_climbs L.1 le_rfl (A.shift (by omega)) (A := j.s.U-j.s.Q-1) (k := j.s.Q/2) (n := N-(m+2817*highN j.s))
    (by omega) (by omega) (by
      have : 132*(j.s.U-j.s.Q-1)+1550*j.s.Q+1300 ≤ 132*(j.s.U-j.s.Q)+1550*j.s.Q+1300 := by omega
      have := Nat.mul_le_mul_right (highN j.s) this
      omega) le_rfl
  have b := no (date a N) ⟨date_le.mpr (by omega),le_rfl⟩
  have b' : rowAge j z (a+(m+2817*highN j.s)) ((j.s.Q/2:ℕ):ℤ) (N-(m+2817*highN j.s))+j.s.Q < j.s.U := by
    unfold rowAge
    rw [SteadyBirth.date_shift,show m+2817*highN j.s+(N-(m+2817*highN j.s)) = N by omega]
    exact b
  omega

/-- `Ripens` for a settled low row at the date c, in a clean band. -/
theorem ripens_low (C : Clean j z a N) (A : armSites j z a N) (start : 3*j.s.high ≤ c) (low : settled j.r j.h z c)
    (e : seedAt j.s c = date a m) (clear : j.clearBand z (leadIn j.s c) (date a N)) (long : m+ripeN j ≤ N) :
    Ripens j z c (date a N) := by
  have st : seedAt j.s c+2*j.s.high = c := seed_date start
  have rim := rim_of_clear start low (by rw [e]; exact date_le.mpr (by omega)) clear
  have warm : j.warmRow z (date a m) (date a N) := fun t ht early =>
    (low t (early.le.trans (by rw [← e]; exact st.le)) (st.ge.trans (by rw [e]; exact add_le_add_left ht.1 _))).1
  rw [e] at rim
  obtain ⟨t,ht,no⟩ := ripens C A warm rim.1 rim.2 long
  exact ⟨t,by rw [e]; exact ht,no⟩

end
end Gacs.Paper.SteadyBirth
