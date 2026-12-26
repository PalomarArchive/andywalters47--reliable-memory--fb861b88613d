module

public import Gacs.Paper.Frontier.HueWake
public import Gacs.Paper.Frontier.ReachFace

/-! §§14.6, 21.3, 21.12. The first launch of a newborn cell. As long as its reads show nothing on side j, it asks for a neighbor there
from 17 upper dwells on. Only the reads are tested, so a dormant cell on that side does not matter. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open SelfOrg Control FirstHue
open scoped Control
variable {p : Design} {δ : ℝ} (r : Stage p δ) {x : ℤ} {a b t T : Time} {j : Bool}

/-- The last call before t, with its read. The state does not change between the read and the call. -/
theorem last_call (late : r.M.P.upper < a) (time : a+r.M.P.upper ≤ t)
    (guard : ∀ q ≤ t, Fourteen.guard r.M r.h x q true) (on : r.present x t) (old : ¬Control.firstRead (r.data x t)) :
    ∃ v q, a < v ∧ v ≤ t ∧ q < v ∧ v < q+r.M.P.upper ∧ r.present x q ∧ Follows (r.inputAt x q) (r.data x t) ∧
      ∀ s, q ≤ s → s < v → r.data x s = r.data x q := by
  obtain ⟨v,av,vt,_,sw,eq⟩ := Traverse.stamp (j:=r) time (fun q h => guard q h.2) on
  have reg : Regular r.M.L.vacancy r.M.B r.h := r.ground.regular
  obtain ⟨w,stamp0,seq,_⟩ := Thirteen.prior reg.finite (zero_le.trans_lt av) sw
  have start : r.present x w := by
    by_contra empty
    have born : Ten.birth r.M.L r.h x v :=
      ⟨(show r.M.L.present (r.h x v) from eq ▸ on),r.h x w,
         ⟨w,seq.1,fun _ b c => Fourteen.throughout reg.right seq b.le c⟩,empty⟩
    apply old
    unfold Stage.data
    rw [eq]
    exact Stage.initialized (Stage.late_valid (late.trans av) (guard v vt) born) born
  obtain ⟨q,wq,early,last,seen,act⟩ := Fourteen.observation r.ok.2 reg.right reg.finite stamp0 seq start (guard v vt)
  have pos := r.M.P.pos
  have qv : q < v := (lt_add_of_pos_right _ (by positivity : 0 < r.M.P.lower/4)).trans_le early
  have same : r.data x t = r.data x v := congrArg (fun s => (r.cell s).2) eq
  refine ⟨v,q,av,vt,qv,last,?_,same ▸ r.physical _ _ _ act,fun s qs sv => ?_⟩
  · change r.M.L.present (r.h x q)
    rw [show r.h x q = r.h x w from seen]
    exact start
  exact congrArg (fun s => (r.cell s).2) ((Fourteen.throughout reg.right seq (wq.le.trans qs) sv).trans seen.symm)

/-- Every read of x after its birth b shows nothing on side j, up to T. -/
def Dark (r : Stage p δ) (x : ℤ) (j : Bool) (b T : Time) : Prop :=
  ∀ q t, b ≤ q → q < t → t ≤ T → Follows (r.inputAt x q) (r.data x t) → ((r.inputAt x q).side j).2.kind = .vac

theorem dark_near {q : Time} (dark : ((r.inputAt x q).side j).2.kind = .vac) : (r.inputAt x q).adjacent j = false := by
  refine Bool.eq_false_iff.mpr fun ad => ?_
  obtain ⟨on,eq⟩ := Stage.nearby ad
  rw [eq] at dark
  exact (p.present _ _).mp on dark

/-- One dark call pays one unit of the launch timer. -/
theorem dark_call {q t : Time} (step : Follows (r.inputAt x q) (r.data x t)) (here : r.present x q) (on : r.present x t)
    (dark : ((r.inputAt x q).side j).2.kind = .vac) :
    openDebt ((r.data x t).req j) = 0 ∨ openDebt ((r.data x t).req j) < openDebt ((r.data x q).req j) := by
  rw [step.request ((p.present _ _).mp here) ((p.present _ _).mp on) j,dark_near r dark]
  rw [guarded_free _ _ (.inr (by simp [dark]))]
  rw [show decide (((r.inputAt x q).side j).2.kind ≠ .vac) = false by simp [dark]]
  exact (open_charge _).2

variable {r}

theorem launch_debt (late : 2*r.M.P.upper < b) (short : T ≤ b+29*r.M.P.upper)
    (guard : ∀ z, |z-x| ≤ 3*(r.M.B:ℤ) → ∀ q ≤ T, Fourteen.guard r.M r.h z q true)
    (born : Ten.birth r.M.L r.h x b) (on : ∀ q, b ≤ q → q ≤ T → r.present x q) (dark : Dark r x j b T) :
    ∀ k ≤ 16, ∀ t, b+(k+1:ℕ)*r.M.P.upper ≤ t → t ≤ T → openDebt ((r.data x t).req j)+k ≤ 16 := by
  have H0 : (0:ℝ) ≤ (r.M.P.upper:ℝ) := NNReal.coe_nonneg _
  have one : r.M.P.upper ≤ 2*r.M.P.upper := le_mul_of_one_le_left zero_le (by norm_num)
  have own (q : Time) (qT : q ≤ T) := guard x (by simp) q qT
  have sw : switch r.h x b := by
    obtain ⟨on,w,left,off⟩ := born
    exact .inr ⟨w,left,fun e => off (e ▸ on)⟩
  have base (t : Time) (bt : b ≤ t) (tT : t ≤ T) : openDebt ((r.data x t).req j) ≤ 16 := by
    have first : openDebt ((r.data x b).req j) ≤ 16 := by
      obtain ⟨u,e,q⟩ := Stage.late_valid (one.trans_lt late) (own b (bt.trans tT)) born
      obtain ⟨v,d,o⟩ := born.2
      have cool : cooldown r.issuer (r.h x b) j = creatingDelay :=
        (r.fills.start u _ (by rwa [left_unique e d]) born.1 q).2.2 j
      unfold cooldown creatingDelay at cool
      split at cool
      · contradiction
      rename_i n
      change (((r.data x b).req j).wait.val = 610) at cool
      change ¬((r.data x b).req j).on = true at n
      simp [openDebt,rearmDebt,n,cool]
    obtain ⟨_,_,k,_⟩ := Stage.pay_calls (fun _ (y : Control.D r.s) => y.kind ≠ .vac ∧ openDebt (y.req j) ≤ 16) bt
      (fun q _ h => own q (h.trans tT)) ⟨(p.present _ _).mp born.1,first⟩ (fun _ _ h => h.1) (by
        intro v bv vt _ u uv _ new step _ _ old
        have here : r.present x v := on v bv.le (vt.trans tT)
        have c := dark_call r step ((p.present _ _).mpr old.1) here (dark u v (new sw).le uv (vt.trans tT) step)
        refine ⟨(p.present _ _).mp here,?_⟩
        have := old.2
        omega)
    exact k.2
  intro k
  induction k with
  | zero =>
    intro _ t lo hi
    exact base t (le_self_add.trans lo) hi
  | succ k ih =>
    intro few t lo hi
    let a := b+(k+1:ℕ)*r.M.P.upper
    have time : a+r.M.P.upper ≤ t := by
      refine le_trans (le_of_eq ?_) lo
      unfold a
      push_cast
      ring
    have ba : b ≤ a := le_self_add
    have bt : b ≤ t := ba.trans (le_self_add.trans time)
    have germ := newborn_germ r late (fun z hz q qt => guard z hz q (qt.trans hi)) born
      ((add_le_add_left ba _).trans time) (hi.trans short)
    obtain ⟨v,q,av,vt,qv,lag,here,step,flat⟩ := last_call r ((one.trans_lt late).trans_le ba) time
      (fun q qt => own q (qt.trans hi)) (on t bt hi) (fun f => Kind.noConfusion (germ.symm.trans f.1))
    have bq : b ≤ q := by
      have h : a < q+r.M.P.upper := av.trans lag
      unfold a at h
      rw [←NNReal.coe_lt_coe] at h
      rw [←NNReal.coe_le_coe]
      push_cast at h ⊢
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) H0]
    have before : openDebt ((r.data x q).req j)+k ≤ 16 := by
      rcases le_total a q with l|l
      · exact ih (by omega) q l ((qv.le.trans vt).trans hi)
      rw [←flat a l av]
      exact ih (by omega) a le_rfl ((av.le.trans vt).trans hi)
    have c := dark_call r step here (on t bt hi) (dark q t bq (qv.trans_le vt) hi step)
    omega

/-- From 17 upper dwells after its birth on, a cell whose reads are dark asks for a neighbor. -/
theorem launched (late : 2*r.M.P.upper < b) (short : T ≤ b+29*r.M.P.upper)
    (guard : ∀ z, |z-x| ≤ 3*(r.M.B:ℤ) → ∀ q ≤ T, Fourteen.guard r.M r.h z q true)
    (born : Ten.birth r.M.L r.h x b) (on : ∀ q, b ≤ q → q ≤ T → r.present x q) (dark : Dark r x j b T)
    (lo : b+17*r.M.P.upper ≤ t) (hi : t ≤ T) : ((r.data x t).req j).on = true := by
  have h := launch_debt late short guard born on dark 16 le_rfl t (by norm_num; exact lo) hi
  exact ((open_charge _).1.mp (by omega)).1

#print axioms last_call
#print axioms launched
end
end Gacs.Paper.Frontier.Cradle.Splice
