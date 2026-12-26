module

public import Cont.Keptrow
public import Cont.Gonesoon

/-! **A late row is full, or it retires.** At each late date of a clean strip one of these holds for the base z: every pitch is occupied for
the next two dwells (the row is converting or fresh); the row is whole; or each claim stands under the order to retire. Only the
conversions shortly before the date need a full arm (`turning`). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

section any
variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a n h r : ℕ}

/-- A conversion at h with a full arm: the row is fresh from a date q on, and full from h on. -/
def turning (j : Stage p d) (z : ℤ) (a h : ℕ) : Prop := ∃ D q, h < q+533*(j.s.Q*highN j.s) ∧ q ≤ h+534*(j.s.Q*highN j.s) ∧
  (∀ m, q ≤ m → m ≤ q+2000000000000*highN j.s → fresh j z a m) ∧
  ∀ l : ℤ, 0 ≤ l → l < j.s.Q → ∀ m, h ≤ m+1000*(j.s.Q*highN j.s) → m ≤ q+2000000000000*highN j.s → mixedAt j z D l (date a m)

/-- Every pitch is occupied for the next two dwells, by an arm cell past the growth ages or by a claim. -/
def fullFor (j : Stage p d) (z : ℤ) (a n : ℕ) : Prop :=
  ∃ D, ∀ m, n ≤ m → m ≤ n+2*highN j.s → ∀ l : ℤ, 0 ≤ l → l < j.s.Q → mixedAt j z D l (date a m)

theorem claim_liveAt {k : ℤ} {t : Time} (c : claim j z k t) : liveAt j z k t := by
  unfold liveAt
  rw [show (j.A.F (j.A.h (pt j z k) t)).kind = .member from c.1]
  exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩

theorem mixed_live {k : ℤ} {t : Time} {D : Bool} (c : mixedAt j z D k t) : liveAt j z k t := c.elim (fun x => x.live) claim_liveAt

theorem kept_shift : keptAt j z (a+r) n ↔ keptAt j z a (r+n) := by
  unfold keptAt
  rw [whole_shift,date_shift]

theorem kept_bare (b : bare j z (date a n)) : keptAt j z a n := .inr fun k c => (b k c).elim

end any

variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {z : ℤ} {lo : Time} {a N n : ℕ}

/-- **A late row is full, or it retires.** -/
theorem Clean.tidy (C : Clean j z a N) (A : armSites j z a N) (K : 4096 ≤ j.s.plan.K) (LO : openLoose j) (wide : 160000000000000000 ≤ j.s.Q)
    (clear : j.clearBand z lo (splitEnd j.s (date a N))) (l : lo+56000001*j.s.high ≤ date a 0)
    (conv : ∀ (h : ℕ) (k : ℤ), 0 ≤ k → k < j.s.Q → ripeAt j z k (date a h) → convN j ≤ h → h ≤ n → n ≤ h+shortN j+4*highN j.s → turning j z a h)
    (long : convN j+shortN j+4*highN j.s ≤ n) (long' : openN j+5002*(j.s.Q*highN j.s) ≤ n ∨ ∀ i ≤ 3*highN j.s, bare j z (date a i))
    (room : n ≤ N) : fullFor j z a n ∨ keptAt j z a n := by
  have H := highN_pos j
  have two := (stages j.s).1
  have HX : 210*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ two
  have h0 : 0 < j.s.high := by rw [← high_cast]; exact_mod_cast H
  have H1 : lo+j.s.high < date a 0 := by
    refine lt_of_lt_of_le ?_ l
    exact add_lt_add_right (by simpa using (mul_lt_mul_of_pos_right (by norm_num : (1:Time) < 56000001) h0)) lo
  have dry : j.rimClear z lo (date a N) := j.outer_rim (clearBand_mono clear le_rfl (FinishSpan.end_later j.s (date a N)))
  have Cn : Clean j z a n := by have := C.part (m := 0) (n := n) (by omega); rwa [Nat.add_zero] at this
  have An : armSites j z a n := fun b k kQ => site_trunc (A b k kQ) (by omega)
  rcases last_hot g (j := j) (z := z) (a := a) n with no|⟨h,hn,on,no⟩
  · right
    rcases long' with long'|none
    · rcases Cn.opening An (fun x r v l h => dry x r v l (h.trans (date_le.mpr (by omega)))) H1 wide (by omega) no with br|⟨i,i1,i2,low⟩
      · exact kept_bare (br n (by omega) le_rfl)
      · exact kept_on g C A LO clear l room n i (by omega) (by omega) i1 (onset_of_settled low) fun h _ => no h
    · exact kept_bare (Cn.rowsites.bare_ripe (fun i iN k k0 kQ rp => no i iN ⟨k,k0,kQ,rp.1,rp.2.1⟩) (fun i iH => none i (by omega)) n le_rfl)
  rcases Nat.le_total n (h+shortN j+4*highN j.s) with close|far
  · have five : 5000*(j.s.Q*highN j.s) ≤ h := by unfold convN bareN spanN at long; omega
    by_cases rp : ∃ k : ℤ, 0 ≤ k ∧ k < j.s.Q ∧ ripeAt j z k (date a h)
    swap
    · exact .inr (kept_bare (Cn.bare_off g hn on no (fun k k0 kQ x => rp ⟨k,k0,kQ,x⟩) five n (by omega) le_rfl))
    obtain ⟨k,k0,kQ,rp⟩ := rp
    obtain ⟨D,q,q1,q2,fr,mix⟩ := conv h k k0 kQ rp (by omega) hn close
    have wide' : 210*highN j.s ≤ 2000000000000*highN j.s := Nat.mul_le_mul_right _ (by norm_num)
    rcases Nat.le_total (n+2*highN j.s) (q+2000000000000*highN j.s) with soon|late
    · exact .inl ⟨D,fun m m1 m2 l l0 lQ => mix l l0 lQ m (by omega) (by omega)⟩
    right
    have on₀ : onset j z a q := by
      refine onset_of_whole (fun i i1 i2 => ?_) ?_
      · have f := fr i i1 (by omega)
        exact ⟨f.row,f.young⟩
      · have f := (fr q le_rfl (by omega)).low
        have mid : center j.s = ((j.s.Q/2:ℕ):ℤ) := by unfold center; omega
        rw [← mid] at f
        change 4*rowAge j z a (center j.s) q ≤ 3*j.s.Q at f
        have e : turnN j = 34000000000000*j.s.Q := rfl
        omega
    have rows := onset_rows g C A LO clear l (m := q) (by omega) on₀
    refine kept_on g C A LO clear l room n q (by omega) (by omega) (by omega) on₀ fun h' x y on' => ?_
    rcases Nat.lt_or_ge h h' with c|c
    · exact no h' c y on'
    · exact whole_cold (rows h' x.le (by omega) (by omega)) on'
  · -- the last conversion is far before n
    obtain ⟨n',hn'⟩ : ∃ n', n = h+1+n' := ⟨n-(h+1),by omega⟩
    obtain ⟨N',hN'⟩ : ∃ N', N = h+1+N' := ⟨N-(h+1),by omega⟩
    have e (i : ℕ) : date (a+(h+1)) i = date a (h+1+i) := date_shift ..
    have C2 : Clean j z (a+(h+1)) N' := C.part (by omega)
    have C3 : Clean j z (a+(h+1)) n' := C.part (by omega)
    have A2 : armSites j z (a+(h+1)) N' := by
      have := A.shift (r := h+1) (by omega)
      exact fun b k kQ => site_trunc (this b k kQ) (by omega)
    have A3 : armSites j z (a+(h+1)) n' := fun b k kQ => site_trunc (A2 b k kQ) (by omega)
    have no' : ∀ i ≤ n', ¬hot j z (a+(h+1)) i := fun i iN x => no (h+1+i) (by omega) (by omega) (by
      unfold hot at x ⊢
      rwa [e] at x)
    have cl' : j.clearBand z lo (splitEnd j.s (date (a+(h+1)) N')) := by rw [e,← hN']; exact clear
    have l' : lo+56000001*j.s.high ≤ date (a+(h+1)) 0 := by rw [e]; exact l.trans (date_le.mpr (by omega))
    have H2 : lo+j.s.high < date (a+(h+1)) 0 := by rw [e]; exact H1.trans_le (date_le.mpr (by omega))
    have dry' : j.rimClear z lo (date (a+(h+1)) n') := fun x r v l h => dry x r v l (h.trans (by rw [e]; exact date_le.mpr (by omega)))
    have back : keptAt j z (a+(h+1)) n' → keptAt j z a n := fun x => by rw [hn']; exact kept_shift.mp x
    right
    have finish (start : ∀ k, claim j z k (date (a+(h+1)) (2*highN j.s)) →
        nearly j.s.U (33000000000000*j.s.Q) (rowAge j z (a+(h+1)) k (2*highN j.s)) 0) : keptAt j z a n := by
      refine back ?_
      rcases C3.opening_short A3 dry' H2 K wide (by omega) no' start with br|⟨i,i1,i2,low⟩|⟨i,i1,i2,wh,age⟩
      · exact kept_bare (br n' (by omega) le_rfl)
      · exact kept_on g C2 A2 LO cl' l' (by omega) n' i (by omega) (by omega) i1 (onset_of_settled low) fun h _ => no' h
      · exact kept_on g C2 A2 LO cl' l' (by omega) n' i (by omega) (by omega) i1 (onset_of_whole wh age) fun h _ => no' h
    -- if the base is bare at a date shortly before, every claim is young
    have young {s r : ℕ} (sr : h+1+2*highN j.s = r+s) (none : bare j z (date a r)) (near : s ≤ 5005*(j.s.Q*highN j.s))
        {r₀ : ℕ} (rr : r = r₀+2*highN j.s) : ∀ k, claim j z k (date (a+(h+1)) (2*highN j.s)) →
        nearly j.s.U (33000000000000*j.s.Q) (rowAge j z (a+(h+1)) k (2*highN j.s)) 0 := fun k c => by
      have er (i : ℕ) : date (a+r₀) i = date a (r₀+i) := date_shift ..
      have P : Clean j z (a+r₀) (2*highN j.s+s) := C.part (by omega)
      have ix : r₀+(2*highN j.s+s) = h+1+2*highN j.s := by omega
      have c' : claim j z k (date (a+r₀) (2*highN j.s+s)) := by rw [er,ix,← e]; exact c
      obtain ⟨x,hx,nx⟩ := P.loose.age_from (s := 2*highN j.s) le_rfl _ (by omega) le_rfl k c'
      rcases hx with rfl|⟨k',on',_⟩
      · have same : rowAge j z (a+r₀) k (2*highN j.s+s) = rowAge j z (a+(h+1)) k (2*highN j.s) := by
          unfold rowAge
          rw [er,e,ix]
        rw [same] at nx
        refine nx.mono ?_
        unfold driftN
        have := lag_count j (n := 2*highN j.s+s-2*highN j.s) (q := 5005*j.s.Q) (by
          have : 5005*j.s.Q*highN j.s = 5005*(j.s.Q*highN j.s) := by ring
          omega)
        omega
      · rw [er,← rr] at on'
        exact (none k' on').elim
    rcases Nat.lt_or_ge h (5000*(j.s.Q*highN j.s)) with early|later
    · rcases long' with long'|none
      · refine back ?_
        rcases C3.opening A3 dry' H2 wide (by omega) no' with br|⟨i,i1,i2,low⟩
        · exact kept_bare (br n' (by omega) le_rfl)
        · exact kept_on g C2 A2 LO cl' l' (by omega) n' i (by omega) (by omega) i1 (onset_of_settled low) fun h _ => no' h
      · exact finish (young (s := h+1) (r := 2*highN j.s) (r₀ := 0) (by omega) (none _ (by omega)) (by omega) (by omega))
    obtain ⟨r,hr⟩ : ∃ r, h = r+4000*(j.s.Q*highN j.s) := ⟨h-4000*(j.s.Q*highN j.s),by omega⟩
    have er (i : ℕ) : date (a+r) i = date a (r+i) := date_shift ..
    have P : Clean j z (a+r) (4000*(j.s.Q*highN j.s)) := C.part (by omega)
    have on1 : hot j z (a+r) (4000*(j.s.Q*highN j.s)) := by
      unfold hot at on ⊢
      rwa [er,← hr]
    have none := P.rowsites.before (m := 3000*(j.s.Q*highN j.s)) (by unfold reachN; omega) le_rfl on1 (by unfold burst; omega)
    rw [er] at none
    exact finish (young (s := 1000*(j.s.Q*highN j.s)+1+2*highN j.s) (r := r+3000*(j.s.Q*highN j.s))
      (r₀ := r+3000*(j.s.Q*highN j.s)-2*highN j.s) (by omega) none (by omega) (by omega))

end
end Gacs.Paper.SteadyBirth
