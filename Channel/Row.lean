module

public import Cont.Keptrow
public import Cont.Machinery

/-! §20.6. **The row below an upper body is complete at every date between two readings**, on clean ground. From a
capture on the row is whole or each of its claims is under the order to retire (`kept_on`). In both cases no new claim is
born: a donor under the order gives nothing. So the row, which is whole at the next reading, was complete before it. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

section any
variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a N s n e h m : ℕ}

/-- **No claim is born in a kept row.** -/
theorem Window.no_birth (W : Window j z a N) (kp : ∀ i, s ≤ i → i ≤ n → keptAt j z a i) (sn : s+highN j.s ≤ n+1)
    (nN : n+1 ≤ N) {k : ℤ} (k0 : 0 ≤ k) (kQ : k < j.s.Q) (old : ¬member j.A (pt j z k) (date a n)) :
    ¬claim j z k (date a (n+1)) := by
  intro new
  have sw := next_date (j := j) (z := z) (k := k) (a := a) (n := n) (fun e => old (by
    unfold member; rw [←e]; exact new.1))
  obtain ⟨u,C⟩ := W.call_of (k := k) (n := n) (by omega) (by omega) (by omega) nN sw (.inr new.1)
  have S := C.spread
  obtain ⟨t,r,e⟩ := C.read
  obtain ⟨dir,G⟩ := W.grant_at k0 kQ nN old new r
  obtain ⟨_,mem,free,addr⟩ := donor_of W.fund G.born new.1
  have same (x : ℤ) : j.A.h x t = j.A.h x (date a u) := congrFun e x
  unfold lateOrder member at free
  unfold member at mem
  rw [near_mate,same] at mem free addr
  have ck : (j.A.F (j.A.h (pt j z k) (date a (n+1)))).addr.val = k := new.2
  have on : claim j z (mate k dir) (date a u) := ⟨mem,addr.trans (by
    rw [ck]
    cases dir <;> simp only [mate,sign,Bool.false_eq_true,ite_false,ite_true]
    ring)⟩
  have H := highN_pos j
  have un : u ≤ n := by
    have : 0 < lagN j.s := by
      have := low_pos j.s
      unfold lagN
      omega
    omega
  rcases kp u (by omega) un with w|o
  · apply old
    have c := (w.claims k0 kQ).1
    unfold member at c ⊢
    rwa [S.2.2.1 n un (by omega)]
  · have x := o _ on
    exact free x

/-- **A kept row which is whole at the end is complete before.** -/
theorem Window.complete (W : Window j z a N) (kp : ∀ i, s ≤ i → i ≤ e → keptAt j z a i) (sn : s+highN j.s ≤ n)
    (eN : e ≤ N) (w : whole j z a e) {k : ℤ} (k0 : 0 ≤ k) (kQ : k < j.s.Q) :
    ∀ i, n ≤ i → i ≤ e → claim j z k (date a i) := by
  obtain ⟨m,me,all,b⟩ := W.life (by omega) (by omega) eN (w.claims k0 kQ)
  have mn : m ≤ n := by
    by_contra! c
    rcases b with rfl|⟨m',rfl,old⟩
    · omega
    · exact W.no_birth (s := s) (fun i x y => kp i x (by omega)) (by omega) (by omega) k0 kQ old (all _ le_rfl me)
  exact fun i x y => all i (by omega) y

/-- Between two dates of a row there is no conversion. -/
theorem Clean.not_hot (C : Clean j z a N) (hN : h ≤ N) (c : whole j z a m) (l : m+burst j ≤ h)
    (u : h ≤ m+reachN j) : ¬hot j z a h := by
  intro on
  have two := two_le j
  have P : Clean j z (a+m) (h-m) := C.part (by omega)
  have on' : hot j z (a+m) (h-m) := by rw [hot_shift,show m+(h-m) = h by omega]; exact on
  refine P.rowsites.before (m := 0) (by omega) le_rfl on' (by omega) 0 ?_
  rw [SteadyBirth.date_shift]
  exact c.claims le_rfl (by omega)

end any

variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {z : ℤ} {lo : Time} {a N n e m : ℕ}

/-- **From a capture on**, while readings follow each other, the row is kept and nothing converts. -/
theorem Clean.kept_since (C : Clean j z a N) (A : armSites j z a N)
    (clear : j.clearBand z lo (splitEnd j.s (date a N))) (l : lo+56000001*j.s.high ≤ date a 0)
    (m3 : highN j.s ≤ m) (cap : Nineteen.settled j.r j.h z (date a (m+2*highN j.s))) (nN : n ≤ N)
    (reads : ∀ i, m+2*highN j.s ≤ i → i ≤ n → ∃ v, m+2*highN j.s ≤ v ∧ v ≤ i ∧ i < v+2*(j.s.Q*highN j.s) ∧ whole j z a v) :
    (∀ i, m < i → i ≤ n → ¬hot j z a i) ∧ ∀ i, m ≤ i → i ≤ n → keptAt j z a i := by
  have on := onset_of_settled cap
  have H := highN_pos j
  have HX : 210*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ (stages j.s).1
  have no : ∀ i, m < i → i ≤ n → ¬hot j z a i := by
    intro i mi iN
    rcases Nat.le_total i (m+1344*(j.s.Q*highN j.s)) with c|c
    · exact whole_cold (onset_rows g C A (open_loose j) clear l m3 on i mi.le (by omega) c)
    · have b : burst j = 533*(j.s.Q*highN j.s)+267*highN j.s := rfl
      have r : reachN j = 1300000000000*(j.s.Q*highN j.s) := rfl
      obtain ⟨v,v0,v1,v2,w⟩ := reads (i-burst j) (by omega) (by omega)
      exact C.not_hot (m := v) (by omega) w (by omega) (by omega)
  exact ⟨no,fun i mi iN => kept_on g C A (open_loose j) clear l (by omega) i m (by omega) mi m3 on
    fun h x y => no h x (by omega)⟩

/-- **The row is complete between two readings.** -/
theorem Clean.row (C : Clean j z a N) (A : armSites j z a N)
    (clear : j.clearBand z lo (splitEnd j.s (date a N))) (l : lo+56000001*j.s.high ≤ date a 0)
    (m3 : highN j.s ≤ m) (cap : Nineteen.settled j.r j.h z (date a (m+2*highN j.s))) (eN : e ≤ N)
    (reads : ∀ i, m+2*highN j.s ≤ i → i ≤ e → ∃ v, m+2*highN j.s ≤ v ∧ v ≤ i ∧ i < v+2*(j.s.Q*highN j.s) ∧ whole j z a v)
    (last : whole j z a e) (mn : m+2*highN j.s < n) (ne : n ≤ e) {k : ℤ} (k0 : 0 ≤ k) (kQ : k < j.s.Q) :
    ∀ i, n ≤ i → i ≤ e → claim j z k (date a i) := by
  obtain ⟨no,kp⟩ := C.kept_since g A clear l m3 cap eN reads
  have H := highN_pos j
  have sh (i : ℕ) : date (a+(m+highN j.s+1)) i = date a (m+highN j.s+1+i) := SteadyBirth.date_shift ..
  have D := C.dry (m := m+highN j.s+1) (n := e-(m+highN j.s+1)) (by omega) (by omega) fun i x y => no i (by omega) (by omega)
  have W := D.window
  intro i ni ie
  have x := W.complete (s := 0) (n := n-(m+highN j.s+1)) (e := e-(m+highN j.s+1)) (fun i x y => by
      have := kp (m+highN j.s+1+i) (by omega) (by omega)
      unfold keptAt at this ⊢
      rwa [whole_shift,sh]) ?_ le_rfl (by rw [whole_shift]; rwa [show m+highN j.s+1+(e-(m+highN j.s+1)) = e by omega])
      k0 kQ (i-(m+highN j.s+1)) (by omega) (by omega)
  · rwa [sh,show m+highN j.s+1+(i-(m+highN j.s+1)) = i by omega] at x
  · omega

#print axioms Clean.row

end
end Gacs.Paper.SteadyBirth
