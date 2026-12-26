module

public import Cont.Bandrow
public import Cont.Seedword

/-! **The bases near the sender before the letter which bids.** A stray germ of the period before may still stand near x when the window begins.
Its row was converted a lower period before the capture of that letter, so it is near its turn (`Dryzone.banded`). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Gacs.Paper.Frontier.Stage.Pending Gacs.Paper.Frontier.Stage.Ballot
open Gacs.Paper.Frontier.WorkBand Gacs.Paper.Frontier.WorkBand.Cycle Gap15 Control
open scoped Classical ENNReal
noncomputable section
variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {x z o : ℤ} {A lo : Time} {a N M m n B D h r₀ : ℕ}

/-- **After the last conversion h** each claim on a base which does not stand is young or near the turn. -/
theorem Clean.band_hot (C : Clean j z a N) (A : armSites j z a N) (K : 4096 ≤ j.s.plan.K) (LO : openLoose j) (wide : 160000000000000000 ≤ j.s.Q)
    (big : 200000000000000*j.s.Q ≤ j.s.U) (clear : j.clearBand z lo (splitEnd j.s (date a N))) (l : lo+56000001*j.s.high ≤ date a 0)
    (rh : ripeN j ≤ highN j.s.next) (on : hot j z a h) (no : ∀ i, h < i → i ≤ N → ¬hot j z a i) (h5 : 5000*(j.s.Q*highN j.s) ≤ h)
    (hM : h+shortN j+3*highN j.s ≤ M)
    (vis : ∀ t, date a M ≤ t → t ≤ splitEnd j.s (date a N) → Visible g j z t)
    (un : ∀ t, date a M ≤ t → t ≤ splitEnd j.s (date a N) → ¬standing j.r j.h z t)
    (Mn : M ≤ n) (nN : n+warmup j ≤ N) (B8 : 8000000000000*j.s.Q ≤ B) (DU : 1+D < j.s.U) (UD : j.s.U ≤ 1+D+B)
    (late : h+shortN j+2819*highN j.s+(132*D+1550*j.s.Q+1300)*highN j.s ≤ n) {k : ℤ} (c : claim j z k (date a n)) :
    rowAge j z a k n ≤ 8000000000000*j.s.Q ∨ j.s.U ≤ rowAge j z a k n+B := by
  have H := highN_pos j
  have two := (stages j.s).1
  have HX : 210*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ two
  have wu : warmup j = 50*highN j.s := rfl
  obtain ⟨M',hM'⟩ : ∃ M', M = h+1+M' := ⟨M-(h+1),by omega⟩
  obtain ⟨N',hN'⟩ : ∃ N', N = h+1+N' := ⟨N-(h+1),by omega⟩
  obtain ⟨n',hn⟩ : ∃ n', n = h+1+n' := ⟨n-(h+1),by omega⟩
  have e (i : ℕ) : date (a+(h+1)) i = date a (h+1+i) := date_shift ..
  have C2 : Clean j z (a+(h+1)) N' := C.part (by omega)
  have A2 : armSites j z (a+(h+1)) N' := by
    have := A.shift (r := h+1) (by omega)
    exact fun b k kQ => site_trunc (this b k kQ) (by omega)
  have no' : ∀ i ≤ N', ¬hot j z (a+(h+1)) i := fun i iN x => no (h+1+i) (by omega) (by omega) (by
    unfold hot at x ⊢
    rwa [e] at x)
  have cl' : j.clearBand z lo (splitEnd j.s (date (a+(h+1)) N')) := by rw [e,← hN']; exact clear
  have l' : lo+56000001*j.s.high ≤ date (a+(h+1)) 0 := by rw [e]; exact l.trans (date_le.mpr (by omega))
  -- one burst before the conversion the base is bare
  obtain ⟨r,hr⟩ : ∃ r, h = r+4000*(j.s.Q*highN j.s) := ⟨h-4000*(j.s.Q*highN j.s),by omega⟩
  have er (i : ℕ) : date (a+r) i = date a (r+i) := date_shift ..
  have P : Clean j z (a+r) (4000*(j.s.Q*highN j.s)) := C.part (by omega)
  have on1 : hot j z (a+r) (4000*(j.s.Q*highN j.s)) := by
    unfold hot at on ⊢
    rwa [er,← hr]
  have none := P.rowsites.before (m := 3000*(j.s.Q*highN j.s)) (by unfold reachN; omega) le_rfl on1 (by unfold burst; omega)
  rw [er] at none
  have start : ∀ k, claim j z k (date (a+(h+1)) (2*highN j.s)) →
      nearly j.s.U (33000000000000*j.s.Q) (rowAge j z (a+(h+1)) k (2*highN j.s)) 0 := fun k c => by
    obtain ⟨s,hs⟩ : ∃ s, h+1+2*highN j.s = r+3000*(j.s.Q*highN j.s)+s := ⟨1000*(j.s.Q*highN j.s)+1+2*highN j.s,by omega⟩
    obtain ⟨r₁,hr₁⟩ : ∃ r₁, r+3000*(j.s.Q*highN j.s) = r₁+2*highN j.s := ⟨r+3000*(j.s.Q*highN j.s)-2*highN j.s,by omega⟩
    have er (i : ℕ) : date (a+r₁) i = date a (r₁+i) := date_shift ..
    have P : Clean j z (a+r₁) (2*highN j.s+s) := C.part (by omega)
    have ix : r₁+(2*highN j.s+s) = h+1+2*highN j.s := by omega
    have c' : claim j z k (date (a+r₁) (2*highN j.s+s)) := by rw [er,ix,← e]; exact c
    obtain ⟨x,hx,nx⟩ := P.loose.age_from (s := 2*highN j.s) le_rfl _ (by omega) le_rfl k c'
    rcases hx with rfl|⟨k',on',_⟩
    · have same : rowAge j z (a+r₁) k (2*highN j.s+s) = rowAge j z (a+(h+1)) k (2*highN j.s) := by
        unfold rowAge
        rw [er,e,ix]
      rw [same] at nx
      refine nx.mono ?_
      unfold driftN
      have := lag_count j (n := 2*highN j.s+s-2*highN j.s) (q := 5005*j.s.Q) (by
        have : 5005*j.s.Q*highN j.s = 5005*(j.s.Q*highN j.s) := by ring
        omega)
      omega
    · rw [er,← hr₁] at on'
      exact (none k' on').elim
  have h0 : 0 < j.s.high := by rw [← high_cast]; exact_mod_cast H
  have H1 : lo+j.s.high < date (a+(h+1)) 0 := by
    refine lt_of_lt_of_le ?_ l'
    exact add_lt_add_right (by simpa using (mul_lt_mul_of_pos_right (by norm_num : (1:Time) < 56000001) h0)) lo
  have dry : j.rimClear z lo (date (a+(h+1)) N') := j.outer_rim (clearBand_mono cl' le_rfl (FinishSpan.end_later j.s _))
  have c' : claim j z k (date (a+(h+1)) n') := by rw [e,← hn]; exact c
  have same : rowAge j z (a+(h+1)) k n' = rowAge j z a k n := by unfold rowAge; rw [e,← hn]
  have eM : date (a+(h+1)) M' = date a M := by rw [e,← hM']
  have eN : date (a+(h+1)) N' = date a N := by rw [e,← hN']
  rw [← same]
  rcases C2.opening_short A2 dry H1 K wide (by omega) no' start with br|⟨m,m3,mo,low⟩|⟨m,m3,mo,wh,age⟩
  · exact (br n' (by omega) (by omega) k c').elim
  · have s3 : 3*j.s.high ≤ date (a+(h+1)) (m+2*highN j.s) := by
      rw [← high_cast]
      unfold date
      exact_mod_cast (by omega : 3*highN j.s ≤ a+(h+1)+(m+2*highN j.s))
    have e2 : date (a+(h+1)) (m+2*highN j.s) = date (a+(h+1)) m+2*j.s.high := by rw [date_add]; push_cast; rw [high_cast]
    exact C2.band_open g A2 wide big cl' l' rh (fun h _ => no' h) m3 (fun t t1 t2 => (low t t1 t2).1)
      (lowRow.opening (low _ (date_le.mpr (by omega)) e2.le).2) (M := M') (by omega) (by rw [eM,eN]; exact vis) (by rw [eM,eN]; exact un)
      (by omega) (by omega) B8 DU UD (by omega) c'
  · exact C2.band_open g A2 wide big cl' l' rh (fun h _ => no' h) m3 (members_of_whole wh) (LO _ _ age) (M := M') (by omega)
      (by rw [eM,eN]; exact vis) (by rw [eM,eN]; exact un) (by omega) (by omega) B8 DU UD (by omega) c'

/-- The band of ages before the turn: one part in 400 of the period. -/
def bandB {p : Design} {d : ℝ} (j : Stage p d) : ℕ := j.s.U/400

theorem band_sizes {p : Design} {d : ℝ} {j : Stage p d} (F : funded j.s) (K : 4096 ≤ j.s.plan.K) (R : 10000000000000000 ≤ j.s.plan.R)
    (wide : 160000000000000000 ≤ j.s.Q) : 8000000000000*j.s.Q ≤ bandB j ∧ 100*(bandB j+30000000000000*j.s.Q) ≤ j.s.U ∧
      ∃ D, 1+D < j.s.U ∧ j.s.U ≤ 1+D+bandB j ∧
        shortN j+2819*highN j.s+(132*D+1550*j.s.Q+1300)*highN j.s+4000*(j.s.Q*highN j.s) ≤ lowN j.s.next := by
  have two := (stages j.s).1
  have H := highN_pos j
  have pl := period_long F K
  have RQ := Nat.mul_le_mul_right j.s.Q R
  have b1 : 400*bandB j ≤ j.s.U := Nat.mul_div_le _ _
  have b2 : j.s.U < 400*(bandB j+1) := by unfold bandB; omega
  refine ⟨by omega,by omega,j.s.U-bandB j-1,by omega,by omega,?_⟩
  have ra := ratio j.s.next
  have hn := high_next j
  have st := short_time F wide
  have one : 160000000000000000*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ wide
  have key : 403*(132*(j.s.U-bandB j-1)+1550*j.s.Q+1300)+403*4800000000000000*j.s.Q ≤ 402*(132*j.s.U+j.s.plan.R*j.s.Q) := by omega
  have key := Nat.mul_le_mul_right (highN j.s) key
  have e1 : (403*(132*(j.s.U-bandB j-1)+1550*j.s.Q+1300)+403*4800000000000000*j.s.Q)*highN j.s =
      403*((132*(j.s.U-bandB j-1)+1550*j.s.Q+1300)*highN j.s)+403*4800000000000000*(j.s.Q*highN j.s) := by ring
  have e2 : 402*(132*j.s.U+j.s.plan.R*j.s.Q)*highN j.s = 402*(highN j.s*(132*j.s.U+j.s.plan.R*j.s.Q)) := by ring
  rw [e1,e2,← hn] at key
  omega

/-- **Every untouched base near the sender is near its turn at the date M**, if it is not bare: from `fallN` dates after two periods and from the
capture e of the letter which bids on. -/
theorem Dryzone.banded (D : Dryzone j x a N lo) (R4 : ordered j) (R5 : lateSafe j) (LO : openLoose j) (K : 4096 ≤ j.s.plan.K)
    (R : 10000000000000000 ≤ j.s.plan.R) (wide : 160000000000000000 ≤ j.s.Q) (rh : ripeN j ≤ highN j.s.next)
    (back : lo+2*j.s.high+attribSpan j.s+400*j.s.high ≤ date a r₀) (MN : M ≤ N)
    (vis : ∀ t, date a M ≤ t → t ≤ splitEnd j.s (date a N) → Visible g j z t)
    (un : ∀ t, date a M ≤ t → t ≤ splitEnd j.s (date a N) → ¬standing j.r j.h z t) {e : ℕ}
    (first : (captures j.r j.h o (date a e) ∧ fromRow j.r j.h o (date a e) ∉ j.U.L.latent) ∨ e+swiftN j+10000*(j.s.Q*highN j.s) ≤ M)
    (sup : ∀ n, e ≤ n → n ≤ N → Doom.supportedAt j o (date a n)) (near : |o-z| < 2*(j.s.next.B:ℤ)) (ne : o ≠ z)
    (l : x-(j.s.next.B:ℤ) ≤ z) (u : z ≤ x+(j.s.next.B:ℤ)) (ol : x-(j.s.next.B:ℤ) ≤ o) (ou : o ≤ x+(j.s.next.B:ℤ))
    (eM : e+10000*(j.s.Q*highN j.s) ≤ M) (late : r₀+convN j+swiftN j+10000*(j.s.Q*highN j.s) ≤ M)
    (alt : openN j+ripeN j+5000*(j.s.Q*highN j.s)+1 ≤ M ∨ (∀ i ≤ 3*highN j.s, bare j z (date a i)) ∨ ∃ B, Banking j z a B ∧ bankN j B ≤ M) :
    ∀ n, M+fallN j ≤ n → n+warmup j+600*(j.s.Q*highN j.s) ≤ N → ∀ k, claim j z k (date a n) →
      rowAge j z a k n ≤ 8000000000000*j.s.Q ∨ j.s.U ≤ rowAge j z a k n+bandB j := by
  intro n n1 n2 k c
  have B := wide_body j
  have big := (period_size D.fund K).1
  have H := highN_pos j
  have HX : 210*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ (stages j.s).1
  have C := D.clean (z := z) (by linarith [B.1]) (by linarith [B.1])
  have A₀ := D.arms (z := z) (by linarith [B.1]) (by linarith [B.1])
  have cl : j.clearBand z lo (splitEnd j.s (date a N)) := D.band (by linarith [B.1]) (by linarith [B.1])
  have l' : lo+56000001*j.s.high ≤ date a 0 := by
    refine le_trans ?_ D.start
    gcongr
    norm_num
  have cv : convN j = bareN j+1000*(j.s.Q*highN j.s) := rfl
  obtain ⟨b1,b2,D₁,d1,d2,d3⟩ := band_sizes D.fund K R wide
  have sp : splitEnd j.s (date a (n+warmup j)) ≤ splitEnd j.s (date a N) := splitEnd_mono j.s (date_le.mpr (by omega))
  rcases C.gone_or g (S := fun h => h+lowN j.s.next ≤ e+3300*(j.s.Q*highN j.s)) (M := M) A₀ K LO wide big cl l' rh
      (fun h k k0 kQ rp h1 h2 h3 => D.strays (g := g) R4 R5 K (Assembly.receiver.room g) wide back sup near ne l u ol ou
        (first.imp id fun q => by omega) (by omega) k0 kQ rp (by omega) h3 |>.imp id (Or.imp_left fun ⟨r,r1,r2,r3⟩ => ⟨r,by omega,r2,r3⟩))
      (by omega) alt MN vis un n n1 n2 with br|⟨h,far,on,h1,_,no⟩
  · exact (br k c).elim
  · have C1 : Clean j z a (n+warmup j) := by have := C.part (m := 0) (n := n+warmup j) (by omega); rwa [Nat.add_zero] at this
    exact C1.band_hot g (fun b k kQ => site_trunc (A₀ b k kQ) (by omega)) K LO wide big (clearBand_mono cl le_rfl sp) l' rh on no (by omega)
      (M := M) (by omega) (fun t t1 t2 => vis t t1 (t2.trans sp)) (fun t t1 t2 => un t t1 (t2.trans sp)) (by omega) le_rfl b1 d1 d2 (by omega) c

end
end Gacs.Paper.SteadyBirth
