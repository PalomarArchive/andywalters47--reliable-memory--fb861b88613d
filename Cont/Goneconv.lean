module

public import Cont.Firstword
public import Cont.Gonefrom
public import Cont.Offgerm

/-! **An untouched base is bare soon after the first date of the test, conversions included.** The last conversion of the strip is
either far before the date M, and then the argument without conversions starts after it, or it is close to M. In the second case
it gives a captured row with a present word (hypothesis `conv`). After M that word would touch the test. Before M it starts the chain
of captures, and the stretch with the order to retire ends after the conversion. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open Gacs.Paper.Frontier.Stage.Pending Gacs.Paper.Frontier.Stage.Ballot Gacs.Paper.Frontier.WorkBand Gacs.Paper.Frontier.WorkBand.Cycle
open scoped Classical ENNReal
noncomputable section

variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {z : ℤ} {lo : Time} {a N M : ℕ}

/-- From this date on a conversion has the free ground that its proof asks for. -/
def convN {p : Design} {d : ℝ} (j : Stage p d) : ℕ := bareN j+1000*(j.s.Q*highN j.s)

/-- The word of a conversion at h: a captured row with a newborn letter at most 533X before and 600X after h. -/
def wordAt (j : Stage (Assembly.receiver.design g) g.val) (z : ℤ) (a h : ℕ) : Prop :=
  ∃ c, date a h ≤ c+((533*(j.s.Q*highN j.s):ℕ):Time) ∧ c ≤ date a (h+600*(j.s.Q*highN j.s)) ∧
    captures j.r j.h z c ∧ firstWord j z c

theorem last_hot (n : ℕ) : (∀ h ≤ n, ¬hot j z a h) ∨ ∃ h ≤ n, hot j z a h ∧ ∀ i, h < i → i ≤ n → ¬hot j z a i := by
  induction n with
  | zero =>
    by_cases c : hot j z a 0
    · exact .inr ⟨0,le_rfl,c,fun i i1 i2 => by omega⟩
    · refine .inl fun h hn => ?_
      obtain rfl : h = 0 := by omega
      exact c
  | succ n ih =>
    by_cases c : hot j z a (n+1)
    · exact .inr ⟨n+1,le_rfl,c,fun i i1 i2 => by omega⟩
    rcases ih with x|⟨h,hn,on,x⟩
    · refine .inl fun h hn => ?_
      rcases Nat.lt_or_ge n h with q|q
      · obtain rfl : h = n+1 := by omega
        exact c
      · exact x h q
    · refine .inr ⟨h,by omega,on,fun i i1 i2 => ?_⟩
      rcases Nat.lt_or_ge n i with q|q
      · obtain rfl : i = n+1 := by omega
        exact c
      · exact x i i1 q

/-- **Around a last hot date of cells which are not ripe the base is bare.** -/
theorem Clean.bare_off (C : Clean j z a N) {h : ℕ} (hN : h ≤ N) (on : hot j z a h) (last : ∀ i, h < i → i ≤ N → ¬hot j z a i)
    (off : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → ¬ripeAt j z k (date a h)) (late : 5000*(j.s.Q*highN j.s) ≤ h) :
    ∀ n, h ≤ n+2000*(j.s.Q*highN j.s) → n ≤ N → bare j z (date a n) := by
  have H := highN_pos j
  have two := (stages j.s).1
  have HX : highN j.s ≤ j.s.Q*highN j.s := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨r,hr⟩ : ∃ r, h = r+4000*(j.s.Q*highN j.s) := ⟨h-4000*(j.s.Q*highN j.s),by omega⟩
  have e (i : ℕ) : date (a+r) i = date a (r+i) := date_shift ..
  have P : Clean j z (a+r) (4000*(j.s.Q*highN j.s)) := C.part (by omega)
  have on1 : hot j z (a+r) (4000*(j.s.Q*highN j.s)) := by
    unfold hot at on ⊢
    rwa [e,← hr]
  obtain ⟨k,k0,kQ,o1,o2⟩ := on1
  have o1' : aimed j z k (date a h) := by rwa [e,← hr] at o1
  have o2' : ageOf j (pt j z k) (date a h) = j.s.U-1 := by rwa [e,← hr] at o2
  have sd : ¬(seedAt j (pt j z k) (date a h) → 0 ≤ rawAt j (pt j z k) (date a h) ∧ rawAt j (pt j z k) (date a h) < j.s.Q) :=
    fun g => off k k0 kQ ⟨o1',o2',g⟩
  obtain ⟨sd,ra⟩ := Classical.not_imp.mp sd
  obtain ⟨b,hb⟩ : ∃ b, b = r+1000*(j.s.Q*highN j.s) := ⟨_,rfl⟩
  have eb (i : ℕ) : date (a+b) i = date a (b+i) := date_shift ..
  have P2 : Clean j z (a+b) (N-b) := C.part (by omega)
  have all := P2.rowsites.bare_ripe (fun i iN l l0 lQ rp => ?_) (fun i iH => ?_)
  · intro n n1 nN
    have := all (n-b) (by omega)
    rwa [eb,show b+(n-b) = n by omega] at this
  · rw [eb] at rp
    rcases Nat.lt_or_ge h (b+i) with q|q
    · exact last (b+i) q (by omega) ⟨l,l0,lQ,rp.1,rp.2.1⟩
    · refine P.rowsites.off_all (n := b+i-r) (by omega) le_rfl (by omega) o1 o2 k0 kQ (by rw [e,← hr]; exact sd)
        (by rw [e,← hr]; exact ra) (by omega) (by omega) l0 lQ ?_
      rwa [e,show r+(b+i-r) = b+i by omega]
  · rw [eb]
    intro l
    have := P.rowsites.before (m := b+i-r) (by unfold reachN; omega) le_rfl ⟨k,k0,kQ,o1,o2⟩ (by unfold burst; omega) l
    rwa [e,show r+(b+i-r) = b+i by omega] at this

end
end Gacs.Paper.SteadyBirth
