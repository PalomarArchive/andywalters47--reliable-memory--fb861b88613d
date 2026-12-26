module

public import Cont.Goneloose
public import Cont.Scarturn

/-! **The ages of a base whose last conversion is long ago.** The row after a conversion climbs. As long as its stretch lasts, each age is
known from the time since its start (`strip_climbs`). At the end of the stretch all ages are near the turn, and they stay there until the
base is bare (`row_ending`). So on a base which does not stand, each claim is young or near the turn (`Clean.band_open`, `Clean.band_hot`). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Gacs.Paper.Frontier.Stage.Pending Gacs.Paper.Frontier.Stage.Ballot
open Gacs.Paper.Frontier.Stage.Doom Gacs.Paper.Frontier.WorkBand Gacs.Paper.Frontier.WorkBand.Cycle Gap15 Control
open scoped Classical ENNReal
noncomputable section
section any
variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a N m n D : ℕ}

/-- **The ages in a stretch**, from the time since its start. -/
theorem strip_climbs (C : Clean j z a N) (A : armSites j z a N) (nN : n ≤ N)
    (S : j.RimStrip z (date a m) (date a n) (j.s.Q/2)) (DU : 1+D < j.s.U)
    (late : m+2818*highN j.s+(132*D+1550*j.s.Q+1300)*highN j.s ≤ n) {k : ℕ} (kQ : k < j.s.Q) : 1+D ≤ rowAge j z a k n := by
  have H := highN_pos j
  have C1 : Clean j z a n := by have := C.part (m := 0) (n := n) (by omega); rwa [Nat.add_zero] at this
  have A1 : armSites j z a n := fun b k kQ => site_trunc (A b k kQ) nN
  have W := window_of_rows C1 (r := m+2817*highN j.s) (by omega) (by omega) fun i x y =>
    rows_of_strip S (date_le.mpr (by omega)) (date_le.mpr y)
  have hc : date a m+2818*j.s.high = date a (m+2818*highN j.s) := by
    rw [date_add]; push_cast; rw [high_cast]
  have L := (lined_of_strip (a := a+(m+2817*highN j.s)) (r := highN j.s) (N := n-(m+2817*highN j.s)) S
    (by rw [hc,SteadyBirth.date_shift]; exact date_le.mpr (by omega)) (by rw [SteadyBirth.date_shift]; exact date_le.mpr (by omega)))
  have fin := W.row_climbs L.1 le_rfl (A1.shift (by omega)) (A := D) (k := k) (n := n-(m+2817*highN j.s))
    DU kQ (by omega) le_rfl
  unfold rowAge at fin ⊢
  rwa [SteadyBirth.date_shift,show m+2817*highN j.s+(n-(m+2817*highN j.s)) = n by omega] at fin

/-- **After the end of a stretch the claims stay near the turn.** -/
theorem row_ending {i : ℕ} (C : Clean j z a N) (wide : 160000000000000000 ≤ j.s.Q) (big : 200000000000000*j.s.Q ≤ j.s.U) (i2 : 2*highN j.s ≤ i)
    (s : Stretch j z (date a m) (date a i) (j.s.Q/2)) (mi : m ≤ i) (iN : i ≤ n) (nN : n ≤ N) (near : n ≤ i+fallN j) {k : ℤ}
    (c : claim j z k (date a n)) : rowAge j z a k n ≤ 8000000000000*j.s.Q ∨ j.s.U ≤ rowAge j z a k n+8000000000000*j.s.Q := by
  have two := (stages j.s).1
  obtain ⟨x,hx,nx⟩ := C.loose.age_from i2 n iN nN k c
  have lt := age_top j z a k n
  have dr : driftN j i n ≤ 7500000000000*j.s.Q := by
    unfold driftN
    have QH : 160000000000000000*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ wide
    have := lag_count j (n := n-i) (q := 1444400002001*j.s.Q) (by
      have e : 1444400002001*j.s.Q*highN j.s = 1444400002001*(j.s.Q*highN j.s) := by ring
      have f : fallN j = 1346400002000*(j.s.Q*highN j.s)+3*highN j.s+98000000000*(j.s.Q*highN j.s) := by unfold fallN endN Window.seekN; ring
      omega)
    omega
  rcases hx with rfl|⟨k',on',rfl⟩
  · obtain h|h := turn_out (r := 0) (B := 0) (s := driftN j i n) (by omega)
      ((nx.trans (turn_mid (x := 0) (r := 0) (B := 0) (by omega) (.inl le_rfl) (by omega))).mono (by omega)) lt <;> omega
  · have r' := claim_range on'
    obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le r'.1
    have top : stopAt j.s < rowAge j z a (q:ℤ) i := Stretch.top s (date_le.mpr mi) (k := q) (by omega)
    have eS : stopAt j.s = j.s.U-10200000000*j.s.Q := rfl
    have x1 := age_top j z a (q:ℤ) i
    obtain h|h := turn_out (r := 0) (B := 10200000000*j.s.Q) (s := driftN j i n) (by omega)
      ((nx.trans (turn_mid (by omega) (.inr (by omega)) x1)).mono (by omega)) lt <;> omega

/-- **The stretch of a row with a loose start which gets ripe.** `open_stretch` with the ripe date in place of the length. -/
theorem open_ripe (room : 400000000 ≤ j.s.plan.R) (C : Clean j z a N) (m3 : highN j.s ≤ m)
    (mem : ∀ t, t ≤ date a (m+2*highN j.s) → date a (m+2*highN j.s) ≤ t+2*j.s.high → members j.r j.h z t)
    (start : openingAge j.r j.h z (date a m))
    (clear : j.clearBand z (leadIn j.s (date a (m+2*highN j.s))) (date a N)) (mN : m+2*highN j.s ≤ N)
    (ripe : ∃ t ∈ Set.Icc (date a m) (date a N), ¬j.belowAt z (j.s.Q/2) t) :
    ∃ hi, Stretch j z (date a m) hi (j.s.Q/2) ∧ date a (m+2*highN j.s) ≤ hi ∧ date a m+(lead j.s:Time)*j.s.high ≤ hi ∧
      hi ≤ date a N := by
  have H := highN_pos j
  have e2 : date a (m+2*highN j.s) = date a m+2*j.s.high := by rw [date_add]; push_cast; rw [high_cast]
  have s3 : 3*j.s.high ≤ date a (m+2*highN j.s) := by
    rw [← high_cast]
    unfold date
    exact_mod_cast (by omega : 3*highN j.s ≤ a+(m+2*highN j.s))
  have e : Stage.Pending.seedAt j.s (date a (m+2*highN j.s)) = date a m := by
    have := seed_date s3
    rw [e2] at this ⊢
    exact add_right_cancel this
  have young (w : Time) (d : w ∈ Set.Icc (date a m) (date a (m+2*highN j.s))) : members j.r j.h z w :=
    mem w d.2 (e2.le.trans (add_le_add_left d.1 _))
  have rim := rim_of_members s3 mem (by rw [e]; exact date_le.mpr (by omega)) clear
  rw [e] at rim
  have Q3 := (stages j.s).1
  have rate := opening_rate start
  have rp := rate_process j.s
  have mg := Ballot.margin j.s room
  have ages := two_dwells C mN young (B := j.s.plan.R*j.s.Q/264) (by omega) (by omega)
  have first (w : Time) (d : w ∈ Set.Icc (date a m) (date a (m+2*highN j.s))) : j.openAge z (j.s.Q/2) w := by
    have := ages w d (j.s.Q/2) (by omega)
    unfold openAge
    omega
  have before : date a m ≤ date a (m+2*highN j.s) := date_le.mpr (by omega)
  have one : date a m+j.s.high ≤ date a (m+2*highN j.s) := by
    rw [e2,two_mul,← add_assoc]
    exact le_self_add
  obtain ⟨t,l,r,old,cold⟩ := j.find_high (first _ ⟨le_rfl,before⟩) ripe
  have dt : date a (m+2*highN j.s) ≤ t := le_of_not_gt fun h => old (first t ⟨l.le,h.le⟩).early
  have path : j.RimStrip z (date a m) t (j.s.Q/2) :=
    ⟨Gap15.affordable room,⟨by omega,by omega⟩,fun y loc v lo hi => rim.1 y loc v lo (hi.trans r),
      fun i on v pos => rim.2 i on v ⟨pos.1,pos.2.trans r⟩,
      fun v hit early => young v ⟨hit.1,early.le.trans e2.ge⟩,cold⟩
  have paid := path.reached (one.trans dt) (first _ ⟨le_self_add,one⟩) old
  exact ⟨t,⟨path,room,start,one.trans dt,old⟩,dt,paid,r⟩

/-- Whole rows without a cell at its last age, for two dwells, are member rows. -/
theorem members_of_whole (wh : ∀ i, m ≤ i → i ≤ m+2*highN j.s → whole j z a i ∧ ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k i+1 < j.s.U) :
    ∀ t, t ≤ date a (m+2*highN j.s) → date a (m+2*highN j.s) ≤ t+2*j.s.high → members j.r j.h z t := fun t t1 t2 => by
  have t0 : date a m ≤ t := by
    rw [date_add,Nat.cast_mul,high_cast] at t2
    push_cast at t2
    exact le_of_add_le_add_right t2
  obtain ⟨i,i0,i1,_,e⟩ := grid_of (j := j) t0 t1
  have c := (wh i i0 i1).1.cohort
  have f : members j.r j.h z (date a i) := ⟨c.1,⟨c.1.1,fun q l => by
    have l' : q+1 < j.s.Q := l
    exact common_of (c.1.1.2 q l) ((wh i i0 i1).2 q (by omega) (by omega)) ((wh i i0 i1).2 ((q+1:ℕ):ℤ) (by omega) (by omega))⟩,c.2⟩
  have key : ∀ x, j.h x t = j.h x (date a i) := e
  have row : stateRow j.r j.h z t = stateRow j.r j.h z (date a i) := funext fun k => congrArg j.r.state (key _)
  unfold Nineteen.members at f ⊢
  rw [row]
  exact ⟨f.1,f.2.1,fun k l => by rw [key]; exact f.2.2 k l⟩

end any

variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {z : ℤ} {lo : Time} {a N M m n B D h : ℕ}

/-- **The ages of a base which does not stand**, from a row with a loose start on. -/
theorem Clean.band_open (C : Clean j z a N) (A : armSites j z a N) (wide : 160000000000000000 ≤ j.s.Q) (big : 200000000000000*j.s.Q ≤ j.s.U)
    (clear : j.clearBand z lo (splitEnd j.s (date a N))) (l : lo+56000001*j.s.high ≤ date a 0)
    (rh : ripeN j ≤ highN j.s.next) (no : ∀ h, m ≤ h → h ≤ N → ¬hot j z a h) (m3 : highN j.s ≤ m)
    (mem : ∀ t, t ≤ date a (m+2*highN j.s) → date a (m+2*highN j.s) ≤ t+2*j.s.high → members j.r j.h z t)
    (start : openingAge j.r j.h z (date a m)) (mM : m+2*highN j.s ≤ M)
    (vis : ∀ t, date a M ≤ t → t ≤ splitEnd j.s (date a N) → Visible g j z t)
    (un : ∀ t, date a M ≤ t → t ≤ splitEnd j.s (date a N) → ¬standing j.r j.h z t)
    (Mn : M ≤ n) (nN : n+warmup j ≤ N) (B8 : 8000000000000*j.s.Q ≤ B) (DU : 1+D < j.s.U) (UD : j.s.U ≤ 1+D+B)
    (late : m+2818*highN j.s+(132*D+1550*j.s.Q+1300)*highN j.s ≤ n) {k : ℤ} (c : claim j z k (date a n)) :
    rowAge j z a k n ≤ 8000000000000*j.s.Q ∨ j.s.U ≤ rowAge j z a k n+B := by
  have H := highN_pos j
  have l0 : lo ≤ date a 0 := le_self_add.trans l
  have nN' : n ≤ N := by omega
  have room := Assembly.receiver.room g
  have sp {b c : ℕ} (bc : b ≤ c) : splitEnd j.s (date a b) ≤ splitEnd j.s (date a c) := splitEnd_mono j.s (date_le.mpr bc)
  have C1 : Clean j z a n := by have := C.part (m := 0) (n := n) (by omega); rwa [Nat.add_zero] at this
  have clear1 : j.clearBand z (leadIn j.s (date a (m+2*highN j.s))) (date a n) :=
    clearBand_mono clear (l0.trans (lead_date g m3)) ((date_le.mpr nN').trans (FinishSpan.end_later j.s _))
  have r := claim_range c
  obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le r.1
  -- the end of a stretch with the order to retire
  have fin {m' i : ℕ} (m2 : highN j.s ≤ m') (mi : m'+2*highN j.s ≤ i) (iN : i ≤ n) (s : Stretch j z (date a m') (date a i) (j.s.Q/2))
      (far : i+fallN j ≤ n → bare j z (date a n)) : rowAge j z a (q:ℤ) n ≤ 8000000000000*j.s.Q ∨ j.s.U ≤ rowAge j z a (q:ℤ) n+B := by
    rcases Nat.lt_or_ge n (i+fallN j) with x|x
    · exact (row_ending C wide big (by omega) s (by omega) iN nN' x.le c).imp id fun h => by omega
    · exact (far x _ c).elim
  by_cases ripe : ∃ t ∈ Set.Icc (date a m) (date a n), ¬j.belowAt z (j.s.Q/2) t
  swap
  · right
    push Not at ripe
    have s3 : 3*j.s.high ≤ date a (m+2*highN j.s) := by
      rw [← high_cast]
      unfold date
      exact_mod_cast (by omega : 3*highN j.s ≤ a+(m+2*highN j.s))
    have e2 : date a (m+2*highN j.s) = date a m+2*j.s.high := by rw [date_add]; push_cast; rw [high_cast]
    have e : Stage.Pending.seedAt j.s (date a (m+2*highN j.s)) = date a m := by
      have := seed_date s3
      rw [e2] at this ⊢
      exact add_right_cancel this
    have rim := rim_of_members s3 mem (T := date a n) (by rw [e]; exact date_le.mpr (by omega)) clear1
    rw [e] at rim
    have two := (stages j.s).1
    have S : j.RimStrip z (date a m) (date a n) (j.s.Q/2) :=
      ⟨C.fund,⟨by omega,by omega⟩,rim.1,rim.2,fun t ht early =>
        mem t (early.le.trans e2.ge) (e2.le.trans (add_le_add_left ht.1 _)),fun u hu => ripe u ⟨hu.1,hu.2.le⟩⟩
    have := strip_climbs C A nN' S DU late (k := q) (by omega)
    omega
  obtain ⟨hi,s,after,paid,hit⟩ := open_ripe (room_of_width j.s room) C1 m3 mem start clear1 (by omega) ripe
  obtain ⟨n₁,hn⟩ := stretch_date s
  obtain ⟨i,rfl⟩ : ∃ i, n₁ = a+i := by
    refine ⟨n₁-a,?_⟩
    have : a+(m+2*highN j.s) ≤ n₁ := by rw [hn] at after; unfold date at after; exact_mod_cast after
    omega
  obtain rfl : hi = date a i := hn
  have iN : i ≤ n := date_le.mp hit
  have mi : m+2*highN j.s ≤ i := date_le.mp after
  rcases retire_or_keep j s with gone|kept
  · exact fin m3 mi iN s fun x => C.gone_open g A wide big clear l (fun h y => no h (by omega)) m3 le_rfl mem s paid gone n x nN
  have band : j.clearBand z (date a m) (splitEnd j.s (date a i)) :=
    clearBand_mono clear (l0.trans (date_le.mpr (Nat.zero_le _))) (sp (by omega))
  obtain ⟨v,v1,v2,cap⟩ := postCut s room paid band kept
  have band' : j.clearBand z (date a m) v := clearBand_mono band le_rfl v2
  have clip : Caller.Clip j z (date a m) (date a i) v (j.s.Q/2) :=
    ⟨room,s.strip,paid,s.late,kept,v1.le,.inl v2,j.outer_rim band',untilEnd s band'⟩
  have on := speaks j s clip cap
  have vN := v2.trans (sp (iN.trans nN'))
  rcases le_or_gt (date a M) v with q|soon
  · exact (un v q vN (stands g cap on (vis v q vN))).elim
  obtain ⟨n',hn'⟩ := grid_candidate j.r j.h z j.gridline cap.1
  have cv : date a (m+2*highN j.s) < v := after.trans_lt v1
  obtain ⟨m',rfl⟩ : ∃ m', n' = a+(m'+2*highN j.s) := by
    refine ⟨n'-a-2*highN j.s,?_⟩
    rw [hn'] at cv
    unfold date at cv
    have : a+(m+2*highN j.s) < n' := by exact_mod_cast cv
    omega
  obtain rfl : v = date a (m'+2*highN j.s) := hn'
  have mm : m+2*highN j.s < m'+2*highN j.s := date_lt.mp cv
  obtain ⟨m₂,i₂,x,m3₂,iM,low',s',paid',gone⟩ := chain_ends g C A clear l (Mn.trans nN') rh (fun t t1 t2 => vis t t1 (t2.trans (sp (Mn.trans nN'))))
    (fun t t1 t2 => un t t1 (t2.trans (sp (Mn.trans nN')))) M m' (by omega) (by omega) (date_le.mp soon.le) cap.2.1 (.inr ⟨cap,on⟩)
  have mi₂ : m₂+2*highN j.s ≤ i₂ := by
    have : date a (m₂+2*highN j.s) ≤ date a i₂ := by
      refine le_trans ?_ paid'
      rw [date_add]; push_cast; rw [high_cast]
      gcongr
      unfold lead; push_cast
      exact le_add_right (by norm_num)
    exact date_le.mp this
  exact fin m3₂ mi₂ (by omega) s' fun y => C.gone_after g A wide big clear l (fun h x => no h (by omega)) m3₂ le_rfl low' s' paid' gone n y nN

end
end Gacs.Paper.SteadyBirth
