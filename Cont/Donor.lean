module

public import Cont.Born

/-! A donor with a positive load is marked within two upper dwells after its child is written. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m u w : ℕ} {t v : Time} {dir : Bool}

theorem claim_range (c : claim j z k t) : 0 ≤ k ∧ k < j.s.Q := by
  have := (j.registered c.1).2
  rw [show (j.markAt (pt j z k) t).toCell.addr.val = k from c.2] at this
  exact this

namespace Window
variable (W : Window j z a N)
include W

theorem donor_lives (late : highN j.s ≤ u) (B : Birth j z a N k u w dir) {n : ℕ} (l : u ≤ n) (h : n ≤ u+41*highN j.s) (e : n ≤ N) :
    claim j z (mate k dir) (date a n) := by
  refine W.lives B.low B.high late l h e B.donor ?_ <|
    W.quiet_of (wide j.s) (giver_order B.gives) (by omega) e
  have : (j.fields.repair (j.A.h (pt j z (mate k dir)) (date a u))).dying.self = false := B.gives.2.2.2.2.2.2.1
  rw [←j.fields.actor]
  exact this

theorem donor_load (late : 50*highN j.s ≤ u) (wN : w ≤ N) (c : Call j z a k u w) (B : Birth j z a N k u w dir) :
    ∀ n, u ≤ n → n ≤ w+2*highN j.s → n ≤ N → load j z a n (mate k dir) = load j z a u (mate k dir) := by
  have s := c.spread
  intro n l
  induction n, l using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ n l ih =>
    intro h e
    have prev := ih (by omega) (by omega)
    by_cases st : j.A.h (pt j z (mate k dir)) (date a (n+1)) = j.A.h (pt j z (mate k dir)) (date a n)
    · rw [←prev]; unfold load loadAt; rw [st]
    have on0 := W.donor_lives (by omega) B l (by omega) (by omega)
    have on1 := W.donor_lives (by omega) B (n := n+1) (by omega) (by omega) e
    have low := B.low
    have high := B.high
    obtain ⟨r,C⟩ := W.call_of (k := mate k dir) (by omega) (by omega) (n := n) (by omega) e (next_date st) (.inl on0.1)
    have S := C.spread
    have rn := C.lt
    have same : j.A.h (pt j z (mate k dir)) (date a n) = j.A.h (pt j z (mate k dir)) (date a r) :=
      S.2.2.1 n (by omega) (by omega)
    have onr : claim j z (mate k dir) (date a r) := by
      have := on0
      unfold claim member Stage.markAt at this ⊢
      rwa [←same]
    have eqr : load j z a r (mate k dir) = load j z a u (mate k dir) := by
      rw [←prev]; unfold load loadAt; rw [same]
    by_contra ne
    obtain ⟨_,_,clean,_⟩ := C.release onr on1 (by rw [eqr]; exact ne)
    have i : SteadyBirth.inner j (mate k dir) (!dir) := by
      have K := claim_range (B.child w le_rfl (by omega) (by omega))
      cases dir
      · simp only [SteadyBirth.inner,mate,Bool.not_false,ite_true,Bool.false_eq_true,ite_false]; omega
      · simp only [SteadyBirth.inner,mate,Bool.not_true,ite_true,Bool.false_eq_true,ite_false]; omega
    obtain ⟨hit,le⟩ := W.settled low high (by omega) onr i clean.1 clean.2
    have kid := (partner_of hit).2.1
    rw [mate_back] at kid le
    have rw' : w ≤ r := le_of_not_gt fun q => B.empty r (by omega) q kid
    rw [B.count r rw' (by omega) (by omega),eqr] at le
    omega

/-- The quick mark. It needs the donor's rear. -/
theorem donor_mark (late : 50*highN j.s ≤ u) (c : Call j z a k u w) (B : Birth j z a N k u w dir)
    (pos : 0 < load j z a u (mate k dir)) (e : w+2*highN j.s ≤ N) : stamp j z a (w+2*highN j.s) (mate k dir) ∨
      (∃ r q, u ≤ q+2*highN j.s ∧ q ≤ w+2*highN j.s ∧ Call j z a (mate (mate k dir) dir) r q ∧
        ¬member j.A (pt j z (mate (mate k dir) dir)) (date a q) ∧ retires j z (mate (mate k dir) dir) (date a r)) := by
  have s := c.spread
  have uw := c.lt
  have low := B.low
  have high := B.high
  have K := claim_range (B.child w le_rfl (by omega) (by omega))
  have G := lag_pos j.s
  have GH := lag_high j.s
  have onE := W.donor_lives (by omega) B (n := w+2*highN j.s) (by omega) (by omega) e
  obtain ⟨r,q,C,qe,eq,stay⟩ := W.last_call (k := mate k dir) (by omega) (by omega) (n := w+2*highN j.s) (by omega) e onE.1
  have S := C.spread
  have wr : w < r := by omega
  have donor := W.donor_lives (by omega) B (n := r) (by omega) (by omega) (by omega)
  have now := W.donor_lives (by omega) B (n := q) (by omega) (by omega) (by omega)
  rcases (W.rear_span low high late (by omega) B.donor B.gives B.sign r (by omega) (by omega) (by omega)).2 with rear|⟨r',q',a1,a2,a3⟩
  swap
  · exact .inr ⟨r',q',a1,by omega,a3⟩
  left
  have eK : 0 ≤ edge k dir ∧ edge k dir+1 < j.s.Q ∧ ∀ n, claim j z k (date a n) → claim j z (mate k dir) (date a n) →
      claim j z (edge k dir) (date a n) ∧ claim j z (edge k dir+1) (date a n) := by
    cases dir
    · simp only [edge,mate,Bool.false_eq_true,ite_false] at low ⊢
      exact ⟨low,by omega,fun n x y => ⟨y,by rwa [show k-1+1 = k by ring]⟩⟩
    · simp only [edge,mate,ite_true] at high ⊢
      exact ⟨K.1,high,fun n x y => ⟨x,y⟩⟩
  have pair (n : ℕ) (x : w ≤ n) (y : n ≤ r) := eK.2.2 n (B.child n x (by omega) (by omega))
    (W.donor_lives (by omega) B (n := n) (by omega) (by omega) (by omega))
  have link : touch j z a r (edge k dir) := ⟨(pair r wr.le le_rfl).1,(pair r wr.le le_rfl).2,
    W.contact_lasts eK.1 eK.2.1 (n := w) (by omega) wr.le (by omega) (fun n x y => (pair n x y).1)
      (fun n x y => (pair n x y).2) B.meet.2.2⟩
  have cov : ¬anyExposed (ear j z a r (mate k dir)) := by
    refine W.covered low high (by omega) donor fun side _ => ?_
    by_cases x : side = dir
    · rwa [x]
    · rw [show side = !dir by cases side <;> cases dir <;> simp_all,edge_back]
      exact link
  have link' : touch j z a r (edge (mate k dir) (!dir)) := by rwa [edge_back]
  obtain ⟨_,b,hit⟩ := partner_of link'
  have adj := raw_contact donor.1 (by rw [near_mate]; exact b.1)
    (W.guards (by omega) (by omega) (date_le.mpr (Nat.zero_le _)) (date_le.mpr (by omega))) hit
  have site : (Gap15.Fields.nearby (A := j.A) (pt j z (mate k dir)) (date a r)).side (!dir) =
      j.A.h (pt j z k) (date a r) := by
    have := Gap15.contactSite (A := j.A) adj.1
    rwa [near_mate,mate_back] at this
  have quick : quickMark (ear j z a r (mate k dir)) (j.fields.delay (j.A.h (pt j z (mate k dir)) (date a r))) := by
    have L := W.donor_load late (by omega) c B r (by omega) (by omega) (by omega)
    have L' := B.count r wr.le (by omega) (by omega)
    refine ⟨⟨!dir,?_,?_,?_⟩,.inl ?_⟩
    · intro h
      have h := h.2
      change endCell (!dir) (j.fields.repair (j.A.h (pt j z (mate k dir)) (date a r))).toActor.toHead at h
      rw [j.fields.actor] at h
      refine (end_iff donor low high).mp h ?_
      cases dir
      · simp only [SteadyBirth.inner,mate,Bool.not_false,ite_true,Bool.false_eq_true,ite_false]; omega
      · simp only [SteadyBirth.inner,mate,Bool.not_true,ite_true,Bool.false_eq_true,ite_false]; omega
    · change load j z a r (mate k dir) < (j.fields.repair ((Gap15.Fields.nearby (A := j.A) _ _).side (!dir))).healing.val
      rw [site]
      change _ < load j z a r k
      omega
    · change (j.fields.repair ((Gap15.Fields.nearby (A := j.A) _ _).side (!dir))).toActor.dying.self = false
      rw [site,j.fields.actor]
      exact B.calm r wr.le (by omega) (by omega)
    · change 0 < load j z a r (mate k dir)
      omega
  have st := congrArg (fun x => x.2.1) (C.step donor now)
  change (Gap15.repairControl _ _).2.1 = markAt j.fields (pt j z (mate k dir)) (date a q) at st
  rw [Gap15.fast_mark _ _ cov quick] at st
  unfold stamp markAt
  rw [stay _ qe le_rfl]
  exact st.symm

end Window
end
end Gacs.Paper.SteadyBirth
