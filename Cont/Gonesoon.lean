module

public import Cont.Turnopen

/-! **An untouched base is bare soon: only the late conversions need a word.** After a conversion the claims are young. So the base is
bare or whole within `shortN`, and the new row goes through one stretch. If that ends before M, the row has the order to retire: a
captured successor with a present word would stand at M. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Gacs.Paper.Frontier.Stage.Pending Gacs.Paper.Frontier.Stage.Ballot
open Gacs.Paper.Frontier.Stage.Doom Gacs.Paper.Frontier.WorkBand Gacs.Paper.Frontier.WorkBand.Cycle Gap15 Control
open scoped Classical ENNReal
noncomputable section

/-- **A row near the turn**: at the date 2H all claims are young, or at most B ages short of the turn. -/
structure Banking {p : Design} {d : ℝ} (j : Stage p d) (z : ℤ) (a B : ℕ) : Prop where
  ratio : 10000000000000000 ≤ j.s.plan.R
  old : 4*(B+30000*j.s.Q) ≤ j.s.U
  ages : nearTurn j z a (32000000000000*j.s.Q) B (2*highN j.s)

/-- The time from a row near the turn to the end of the period after the turn. -/
def bankN {p : Design} {d : ℝ} (j : Stage p d) (B : ℕ) : ℕ := swiftB j (B+30000*j.s.Q)+5001*(j.s.Q*highN j.s)

/-- The ages near the turn, r dates later. -/
theorem Banking.later {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a B N r : ℕ} (b : Banking j z a B) (C : Clean j z a N)
    (big : 200000000000000*j.s.Q ≤ j.s.U) (r5 : r ≤ 5001*(j.s.Q*highN j.s)) (rN : r+2*highN j.s ≤ N) :
    nearTurn j z (a+r) (33000000000000*j.s.Q) (B+30000*j.s.Q) (2*highN j.s) := fun k c => by
  have two := (stages j.s).1
  rw [date_shift] at c
  have eq : rowAge j z (a+r) k (2*highN j.s) = rowAge j z a k (r+2*highN j.s) := by unfold rowAge; rw [date_shift]
  rw [eq]
  obtain ⟨x,hx,nx⟩ := C.loose.age_from (s := 2*highN j.s) le_rfl (r+2*highN j.s) (by omega) (by omega) k c
  have dr : driftN j (2*highN j.s) (r+2*highN j.s) ≤ 26000*j.s.Q := by
    unfold driftN
    have := lag_count j (n := r+2*highN j.s-2*highN j.s) (q := 5001*j.s.Q) (by
      have : 5001*j.s.Q*highN j.s = 5001*(j.s.Q*highN j.s) := by ring
      omega)
    omega
  have lt := age_top j z a k (r+2*highN j.s)
  have old := b.old
  rcases hx with rfl|⟨k',on',rfl⟩
  · obtain h|h := turn_out (r := 0) (B := 0) (s := driftN j (2*highN j.s) (r+2*highN j.s)) (by omega)
      ((nx.trans (turn_mid (x := 0) (r := 0) (B := 0) (by omega) (.inl le_rfl) (by omega))).mono (by omega)) lt <;> omega
  · have x1 := age_top j z a k' (2*highN j.s)
    obtain h|h := turn_out (r := 32000000000000*j.s.Q) (B := B) (s := driftN j (2*highN j.s) (r+2*highN j.s)) (by omega)
      ((nx.trans (turn_mid (by omega) (b.ages k' on') x1)).mono (by omega)) lt <;> omega

variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {z : ℤ} {lo : Time} {a N M : ℕ}

/-- **An untouched base is bare from `fallN` dates after M on, or its last conversion is a stray one** (S). As `gone_conv`, but only the conversions less than `swiftN` dates
before M need a word, or a later date r at which the base is bare for one dwell with no conversion from r on. -/
theorem Clean.gone_or {S : ℕ → Prop} (C : Clean j z a N) (A : armSites j z a N) (K : 4096 ≤ j.s.plan.K) (LO : openLoose j) (wide : 160000000000000000 ≤ j.s.Q) (big : 200000000000000*j.s.Q ≤ j.s.U)
    (clear : j.clearBand z lo (splitEnd j.s (date a N))) (l : lo+56000001*j.s.high ≤ date a 0)
    (rh : ripeN j ≤ highN j.s.next)
    (conv : ∀ (h : ℕ) (k : ℤ), 0 ≤ k → k < j.s.Q → ripeAt j z k (date a h) → convN j ≤ h →
      M ≤ h+swiftN j+1 → h+600*(j.s.Q*highN j.s) ≤ N →
      wordAt g j z a h ∨ (∃ r, r+highN j.s ≤ M ∧ (∀ i, r ≤ i → i ≤ r+highN j.s → bare j z (date a i)) ∧
        ∀ N₂ ≤ N, (∀ i, h < i → i+600*(j.s.Q*highN j.s) ≤ N₂ → ¬hot j z a i) → (∀ i, r ≤ i → i+600*(j.s.Q*highN j.s) ≤ N₂ → ¬hot j z a i)) ∨ S h)
    (long : convN j+swiftN j+1 ≤ M) (long' : openN j+ripeN j+5000*(j.s.Q*highN j.s)+1 ≤ M ∨ (∀ i ≤ 3*highN j.s, bare j z (date a i)) ∨
      ∃ B, Banking j z a B ∧ bankN j B ≤ M) (MN : M ≤ N)
    (vis : ∀ t, date a M ≤ t → t ≤ splitEnd j.s (date a N) → Visible g j z t)
    (un : ∀ t, date a M ≤ t → t ≤ splitEnd j.s (date a N) → ¬standing j.r j.h z t) :
    ∀ n, M+fallN j ≤ n → n+warmup j+600*(j.s.Q*highN j.s) ≤ N → bare j z (date a n) ∨
      ∃ h, S h ∧ hot j z a h ∧ convN j ≤ h ∧ M ≤ h+swiftN j+1 ∧ ∀ i, h < i → i ≤ n+warmup j → ¬hot j z a i := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro n n1 n2
  by_cases ex : ∃ h, S h ∧ hot j z a h ∧ convN j ≤ h ∧ M ≤ h+swiftN j+1 ∧ ∀ i, h < i → i ≤ n+warmup j → ¬hot j z a i
  · exact .inr ex
  left
  have H := highN_pos j
  have two := (stages j.s).1
  have HX : highN j.s ≤ j.s.Q*highN j.s := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨N',hN'⟩ : ∃ N', N = N'+600*(j.s.Q*highN j.s) := ⟨N-600*(j.s.Q*highN j.s),by omega⟩
  have MN' : M ≤ N' := by omega
  have sp {b c : ℕ} (bc : b ≤ c) : splitEnd j.s (date a b) ≤ splitEnd j.s (date a c) := splitEnd_mono j.s (date_le.mpr bc)
  have C' : Clean j z a N' := by have := C.part (m := 0) (n := N') (by omega); rwa [Nat.add_zero] at this
  have A' : armSites j z a N' := fun b k kQ => site_trunc (A b k kQ) (by omega)
  have clear' : j.clearBand z lo (splitEnd j.s (date a N')) := clearBand_mono clear le_rfl (sp (by omega))
  have visM : ∀ t, date a M ≤ t → t ≤ splitEnd j.s (date a M) → Visible g j z t := fun t t1 t2 => vis t t1 (t2.trans (sp MN))
  have unM : ∀ t, date a M ≤ t → t ≤ splitEnd j.s (date a M) → ¬standing j.r j.h z t := fun t t1 t2 => un t t1 (t2.trans (sp MN))
  rcases last_hot g (j := j) (z := z) (a := a) N' with no|⟨h,hN,on,no⟩
  · rcases long' with long'|none|⟨B,b,bM⟩
    · exact C'.gone_from g A' wide big clear' l rh no (by omega) MN' visM unM n n1 (by omega)
    · exact C'.rowsites.bare_ripe (fun i iN k k0 kQ rp => no i iN ⟨k,k0,kQ,rp.1,rp.2.1⟩) (fun i iH => none i (by omega)) n (by omega)
    · unfold bankN at bM
      exact C'.gone_turn g (B := B+30000*j.s.Q) A' K wide big LO b.ratio b.old clear' l rh no (by omega) MN'
        (by have := b.later C' big (r := 0) (Nat.zero_le _) (by unfold convN bareN spanN at long; omega); rwa [Nat.add_zero] at this) visM unM n n1 (by omega)
  rcases Nat.lt_or_ge M (h+1+swiftN j) with close|far
  · -- the last conversion is close to M
    have five : 5000*(j.s.Q*highN j.s) ≤ h := by unfold convN bareN spanN at long; omega
    by_cases rp : ∃ k : ℤ, 0 ≤ k ∧ k < j.s.Q ∧ ripeAt j z k (date a h)
    swap
    · -- a germ off the centre
      have off : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → ¬ripeAt j z k (date a h) := fun k k0 kQ x => rp ⟨k,k0,kQ,x⟩
      rcases Nat.lt_or_ge (n+2000*(j.s.Q*highN j.s)) h with q|q
      · obtain ⟨N₂,hN₂⟩ : ∃ N₂, N₂ = n+warmup j+600*(j.s.Q*highN j.s) := ⟨_,rfl⟩
        have wu : warmup j = 50*highN j.s := rfl
        have lt : N₂ < N := by omega
        have C2 : Clean j z a N₂ := by have := C.part (m := 0) (n := N₂) (by omega); rwa [Nat.add_zero] at this
        refine (ih N₂ lt C2 (fun b k kQ => site_trunc (A b k kQ) lt.le) (clearBand_mono clear le_rfl (sp lt.le))
          (fun h' k k0 kQ x y v w => (conv h' k k0 kQ x y v (by omega)).imp id (Or.imp_left fun ⟨r,r1,r2,r3⟩ => ⟨r,r1,r2,fun N₃ h3 => r3 N₃ (by omega)⟩)) (by omega) (fun t t1 t2 => vis t t1 (t2.trans (sp lt.le)))
          (fun t t1 t2 => un t t1 (t2.trans (sp lt.le))) n n1 (by omega)).resolve_right ex
      · exact C'.bare_off g hN on no off five n q (by omega)
    obtain ⟨k,k0,kQ,rp⟩ := rp
    rcases conv h k k0 kQ rp (by omega) (by omega) (by omega) with w|⟨r,rM,none,cold⟩|sh
    rotate_left
    · -- the base was bare again after the conversion
      have er (i : ℕ) : date (a+r) i = date a (r+i) := date_shift ..
      have P : Clean j z (a+r) (N'-r) := C'.part (by omega)
      have := P.rowsites.bare_ripe (fun i iN k k0 kQ rp => cold N le_rfl (fun i i1 i2 => no i i1 (by omega)) (r+i) (by omega) (by omega)
        ⟨k,k0,kQ,by rw [← er]; exact rp.1,by rw [← er]; exact rp.2.1⟩) (fun i iH => by rw [er]; exact none _ (by omega) (by omega)) (n-r) (by omega)
      rwa [er,show r+(n-r) = n by omega] at this
    · exact (ex ⟨h,sh,on,by omega,by omega,fun i i1 i2 => no i i1 (by omega)⟩).elim
    obtain ⟨c,c1,c2,cap,pres,_⟩ := w
    rcases le_or_gt (date a M) c with after|before
    · have cN : c ≤ splitEnd j.s (date a N) := (c2.trans (date_le.mpr (by omega))).trans (FinishSpan.end_later j.s (date a N))
      exact (un c after cN (stands g cap pres (vis c after cN))).elim
    obtain ⟨r,hr⟩ := grid_candidate j.r j.h z j.gridline cap.1
    have hl : h ≤ (r-a)+533*(j.s.Q*highN j.s) := by
      rw [hr] at c1
      unfold date at c1
      have : a+h ≤ r+533*(j.s.Q*highN j.s) := by exact_mod_cast c1
      omega
    have cx : 1000*(j.s.Q*highN j.s) ≤ h := by unfold convN at long; omega
    obtain ⟨m,hm⟩ : ∃ m, r = a+(m+2*highN j.s) := ⟨r-a-2*highN j.s,by omega⟩
    obtain rfl : c = date a (m+2*highN j.s) := by rw [hr,hm]; rfl
    have mM : m+2*highN j.s < M := date_lt.mp before
    obtain ⟨m',i,mm,m3',iM,low',s,paid,gone⟩ := chain_ends g C' A' clear' l MN' rh visM unM M m (by omega) (by omega) mM.le cap.2.1
      (.inr ⟨cap,pres⟩)
    have far : m'+1344*(j.s.Q*highN j.s) ≤ i := by
      have : date a (m'+(2822+1344*j.s.Q)*highN j.s) ≤ date a i := by
        rw [date_add]
        push_cast
        rw [high_cast]
        have := paid
        unfold lead at this
        push_cast at this
        exact this
      have := date_le.mp this
      have e3 : (2822+1344*j.s.Q)*highN j.s = 2822*highN j.s+1344*(j.s.Q*highN j.s) := by ring
      omega
    exact C'.gone_after g A' wide big clear' l (fun q q1 q2 => no q (by omega) q2) m3' iM low' s paid gone n n1 (by omega)
  · -- the last conversion is far before M
    obtain ⟨M',hM⟩ : ∃ M', M = h+1+M' := ⟨M-(h+1),by omega⟩
    obtain ⟨N'',hN2⟩ : ∃ N'', N' = h+1+N'' := ⟨N'-(h+1),by omega⟩
    obtain ⟨n',hn⟩ : ∃ n', n = h+1+n' := ⟨n-(h+1),by omega⟩
    have e (i : ℕ) : date (a+(h+1)) i = date a (h+1+i) := date_shift ..
    have C2 : Clean j z (a+(h+1)) N'' := C'.part (by omega)
    have A2 : armSites j z (a+(h+1)) N'' := by
      have := A'.shift (r := h+1) (by omega)
      exact fun b k kQ => site_trunc (this b k kQ) (by omega)
    have no' : ∀ i ≤ N'', ¬hot j z (a+(h+1)) i := fun i iN x => no (h+1+i) (by omega) (by omega) (by
      unfold hot at x ⊢
      rwa [e] at x)
    have cl' : j.clearBand z lo (splitEnd j.s (date (a+(h+1)) N'')) := by rw [e,← hN2]; exact clear'
    have l' : lo+56000001*j.s.high ≤ date (a+(h+1)) 0 := by rw [e]; exact l.trans (date_le.mpr (by omega))
    have wu : warmup j = 50*highN j.s := rfl
    have finish (start : ∀ k, claim j z k (date (a+(h+1)) (2*highN j.s)) →
        nearly j.s.U (33000000000000*j.s.Q) (rowAge j z (a+(h+1)) k (2*highN j.s)) 0) : bare j z (date a n) := by
      have := C2.gone_short g (lo := lo) (M := M') A2 K wide big LO cl' l' rh no' (by omega) (by omega) start (by rw [e,← hM]; exact visM)
        (by rw [e,← hM]; exact unM) n' (by omega) (by omega)
      rwa [e,← hn] at this
    -- if the base is bare at a date shortly before, every claim is young
    have young {s r : ℕ} (sr : h+1+2*highN j.s = r+s) (none : bare j z (date a r)) (near : s ≤ 5005*(j.s.Q*highN j.s))
        {r₀ : ℕ} (rr : r = r₀+2*highN j.s) : ∀ k, claim j z k (date (a+(h+1)) (2*highN j.s)) →
        nearly j.s.U (33000000000000*j.s.Q) (rowAge j z (a+(h+1)) k (2*highN j.s)) 0 := fun k c => by
      have er (i : ℕ) : date (a+r₀) i = date a (r₀+i) := date_shift ..
      have P : Clean j z (a+r₀) (2*highN j.s+s) := C'.part (by omega)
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
    · rcases long' with long'|none|⟨B,b,bM⟩
      · have := C2.gone_from g (lo := lo) (M := M') A2 wide big cl' l' rh no' (by omega) (by omega) (by rw [e,← hM]; exact visM)
          (by rw [e,← hM]; exact unM) n' (by omega) (by omega)
        rwa [e,← hn] at this
      · exact finish (young (s := h+1) (r := 2*highN j.s) (r₀ := 0) (by omega) (none _ (by omega)) (by omega) (by omega))
      · unfold bankN at bM
        have := C2.gone_turn g (B := B+30000*j.s.Q) (lo := lo) (M := M') A2 K wide big LO b.ratio b.old cl' l' rh no' (by omega) (by omega)
          (b.later C' big (by omega) (by omega)) (by rw [e,← hM]; exact visM) (by rw [e,← hM]; exact unM) n' (by omega) (by omega)
        rwa [e,← hn] at this
    -- one burst before the last conversion the base is bare
    obtain ⟨r,hr⟩ : ∃ r, h = r+4000*(j.s.Q*highN j.s) := ⟨h-4000*(j.s.Q*highN j.s),by omega⟩
    have er (i : ℕ) : date (a+r) i = date a (r+i) := date_shift ..
    have P : Clean j z (a+r) (4000*(j.s.Q*highN j.s)) := C'.part (by omega)
    have on1 : hot j z (a+r) (4000*(j.s.Q*highN j.s)) := by
      unfold hot at on ⊢
      rwa [er,← hr]
    have none := P.rowsites.before (m := 3000*(j.s.Q*highN j.s)) (by unfold reachN; omega) le_rfl on1 (by unfold burst; omega)
    rw [er] at none
    exact finish (young (s := 1000*(j.s.Q*highN j.s)+1+2*highN j.s) (r := r+3000*(j.s.Q*highN j.s))
      (r₀ := r+3000*(j.s.Q*highN j.s)-2*highN j.s) (by omega) none (by omega) (by omega))

/-- **An untouched base is bare from `fallN` dates after M on.** As `gone_conv`, but only the conversions less than `swiftN` dates
before M need a word, or a later date r at which the base is bare for one dwell with no conversion from r on. -/
theorem Clean.gone_soon (C : Clean j z a N) (A : armSites j z a N) (K : 4096 ≤ j.s.plan.K) (LO : openLoose j) (wide : 160000000000000000 ≤ j.s.Q) (big : 200000000000000*j.s.Q ≤ j.s.U)
    (clear : j.clearBand z lo (splitEnd j.s (date a N))) (l : lo+56000001*j.s.high ≤ date a 0)
    (rh : ripeN j ≤ highN j.s.next)
    (conv : ∀ (h : ℕ) (k : ℤ), 0 ≤ k → k < j.s.Q → ripeAt j z k (date a h) → convN j ≤ h →
      M ≤ h+swiftN j+1 → h+600*(j.s.Q*highN j.s) ≤ N →
      wordAt g j z a h ∨ ∃ r, r+highN j.s ≤ M ∧ (∀ i, r ≤ i → i ≤ r+highN j.s → bare j z (date a i)) ∧
        ∀ N₂ ≤ N, (∀ i, h < i → i+600*(j.s.Q*highN j.s) ≤ N₂ → ¬hot j z a i) → ∀ i, r ≤ i → i+600*(j.s.Q*highN j.s) ≤ N₂ → ¬hot j z a i)
    (long : convN j+swiftN j+1 ≤ M) (long' : openN j+ripeN j+5000*(j.s.Q*highN j.s)+1 ≤ M ∨ (∀ i ≤ 3*highN j.s, bare j z (date a i)) ∨
      ∃ B, Banking j z a B ∧ bankN j B ≤ M) (MN : M ≤ N)
    (vis : ∀ t, date a M ≤ t → t ≤ splitEnd j.s (date a N) → Visible g j z t)
    (un : ∀ t, date a M ≤ t → t ≤ splitEnd j.s (date a N) → ¬standing j.r j.h z t) :
    ∀ n, M+fallN j ≤ n → n+warmup j+600*(j.s.Q*highN j.s) ≤ N → bare j z (date a n) := fun n n1 n2 =>
  (C.gone_or g (S := fun _ => False) A K LO wide big clear l rh (fun h k k0 kQ rp h1 h2 h3 => (conv h k k0 kQ rp h1 h2 h3).imp id .inl) long long' MN vis un n n1 n2).resolve_right
    fun ⟨_,h,_⟩ => h

end
end Gacs.Paper.SteadyBirth
