module

public import Mine.TracesWorn
public import Mine.TracesThree
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! After two slots without a loss the row is full, so the next loss is that of a worn member: one with a
nearly spent mark timer. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g s t u v w : Time}
  {e : j.RecoveryWindow} {r : Rims j.s}

/-- 57,200 dwells without a loss fill the row for as long as no loss follows. -/
theorem Urgent.full_after (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Lane r) (last : t ≤ v+60000000*j.s.high)
    (out : e.planted r a t) (long : slot j v (m+1)+57200*j.s.high ≤ t)
    (none : ∀ k, r.L ≤ k → k < r.R → ¬fell j e.y k (slot j v (m+1)) t) :
    ∀ w ∈ Set.Icc (slot j v (m+1)+57200*j.s.high) t, ∀ k < j.s.Q,
      member j.A (Seventeen.baseAt j.A e.y k) w := by
  have l : 0 < r.L := by have := lane.l; omega
  have h : r.R < j.s.Q := by have := lane.h; omega
  have first : beat j v m 0 = slot j v (m+1) := by simp [beat]
  have low (n : ℕ) : slot j v (m+1) ≤ beat j v m n := first ▸ beat_mono j v m (Nat.zero_le n)
  have fin₂ : beat j v m 22 = slot j v (m+1)+57200*j.s.high := by
    unfold beat; push_cast; ring
  have fin (n : ℕ) (hn : n ≤ 22) : beat j v m n ≤ t := (beat_mono j v m hn).trans (fin₂ ▸ long)
  obtain ⟨c,hc,same⟩ := still_among (e:=e) (r:=r) l h (s:=beat j v m) (beat_mono j v m)
    (fun k lk kr bad => none k lk kr (fell_mono (low 0) (fin 22 le_rfl) bad))
  have seen : e.planted r a (beat j v m (c+1)) := fun k o z y =>
    out k o z ⟨y.1,y.2.trans (fin (c+1) (by omega))⟩
  have base : v+45490*j.s.high ≤ slot j v m+48775*j.s.high+(c:Time)*(2600*j.s.high) :=
    le_self_add.trans (le_self_add.trans le_self_add)
  have ord : beat j v m c ≤ beat j v m (c+1) := beat_mono j v m (Nat.le_succ c)
  have fixed : Support.Fixed j e.y r (beat j v m c) (beat j v m (c+1)) := by
    have := q.fixedSpan (u:=slot j v m+48775*j.s.high+(c:Time)*(2600*j.s.high))
      (t:=beat j v m (c+1)) f init big lane base (by rw [beat_purged]; exact ord)
      ((fin (c+1) (by omega)).trans last) seen
      (fun k lk kr bad => none k lk kr (fell_mono (by rw [beat_purged]; exact low c)
        (fin (c+1) (by omega)) bad)) (by rw [beat_purged]; exact same)
    rwa [beat_purged] at this
  have date : v+5654*j.s.high ≤ beat j v m c := by
    refine le_trans ?_ (low c)
    refine le_trans ?_ (show v+45490*j.s.high ≤ slot j v (m+1) from le_self_add)
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have full := q.no_hole f lane fixed date (beat_next j v m c).le
    ((fin (c+1) (by omega)).trans last) seen
  have start : beat j v m c ≤ slot j v (m+1)+57200*j.s.high :=
    fin₂ ▸ beat_mono j v m (by omega : c ≤ 22)
  intro w hw k on
  by_cases band : r.L ≤ k ∧ k < r.R
  · exact stays_member (none k band.1 band.2) (low c) (start.trans hw.1) hw.2 (full k on)
  exact (out k ⟨on,by omega⟩ w ⟨le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
    ((le_self_add.trans date).trans (start.trans hw.1)))),hw.2⟩).1

/-- What is known of a member lost from a quiet row. -/
structure Worn (e : j.RecoveryWindow) (r : Rims j.s) (s g c b w : Time) (k : ℕ) : Prop where
  lo : r.L ≤ k
  hi : k < r.R
  fixed : Support.Fixed j e.y r c b
  after : s ≤ c
  long : c+1400*j.s.high = b
  mark : g+266*j.s.high = b
  read : b < w
  short : w < b+j.s.high
  live : member j.A (Seventeen.baseAt j.A e.y k) b
  gone : ¬member j.A (Seventeen.baseAt j.A e.y k) w
  spent : (j.fields.delay (j.h (Seventeen.baseAt j.A e.y k) g)).val < 100000

/-- A member under an old order to retire that the outside, at most U-4Q old, cannot have given, and that can go. -/
def forged (e : j.RecoveryWindow) (k : ℕ) (t : Time) : Prop :=
  member j.A (Seventeen.baseAt j.A e.y k) t ∧
    ((j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) t)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) t)).age.val) ∧
    Support.frayed j e.y k t

/-- The first loss after two free slots, if it comes in the next slot. -/
theorem Urgent.quiet_loss (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Lane r) (room : m+4 ≤ 1100)
    (out : e.planted r a (slot j v (m+4)))
    (dry : ∀ t ∈ Set.Icc (slot j v (m+1)) (slot j v (m+4)), ∀ k, r.L ≤ k → k < r.R →
      ¬e.forged k t)
    (one : ¬e.hit r v (m+1)) (two : ¬e.hit r v (m+2)) (bad : e.hit r v (m+3)) :
    ∃ k g c b' w, slot j v (m+3) < w ∧ w ≤ slot j v (m+4) ∧
      e.Worn r (slot j v (m+1)) g c b' w k := by
  let L : Set Time := {w | w ∈ Set.Ioc (slot j v (m+3)) (slot j v (m+4)) ∧ ∃ k, r.L ≤ k ∧ k < r.R ∧
    switch j.A.h (Seventeen.baseAt j.A e.y k) w ∧ ¬member j.A (Seventeen.baseAt j.A e.y k) w ∧
    ∃ c, slot j v (m+1) ≤ c ∧ c < w ∧ ∀ u ∈ Set.Ico c w, member j.A (Seventeen.baseAt j.A e.y k) u}
  have fin : L.Finite := by
    refine ((Finset.Ico r.L r.R).finite_toSet.biUnion (fun k _ =>
      j.ground.regular.finite (Seventeen.baseAt j.A e.y k) (slot j v (m+4)))).subset ?_
    rintro w ⟨hw,k,lk,kr,sw,_⟩
    exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨lk,kr⟩)) ⟨hw.2,sw⟩
  have some' : L.Nonempty := by
    obtain ⟨k,lk,kr,w,date,sw,gone,c,sc,cw,old⟩ := bad
    exact ⟨w,date,k,lk,kr,sw,gone,c,(slot_mono j v (by omega)).trans sc,cw,old⟩
  obtain ⟨w,⟨hw,k,lk,kr,sw,gone,c₀,sc₀,cw₀,old⟩,least⟩ := Set.exists_min_image L id fin some'
  have none (T : Time) (Tw : T < w) (n) (ln : r.L ≤ n) (nr : n < r.R) :
      ¬fell j e.y n (slot j v (m+1)) T := by
    intro hurt
    obtain ⟨z,hz,sz,gz,c,sc,cz,was⟩ := id hurt
    rcases le_or_gt z (slot j v (m+3)) with pre|post
    · refine unhit (N:=2) (m:=m+1) (fun i hi => ?_) ln nr
        (⟨z,⟨hz.1,pre⟩,sz,gz,c,sc,cz,was⟩ : fell j e.y n (slot j v (m+1)) (slot j v (m+1+2)))
      interval_cases i
      · exact one
      exact two
    exact absurd (least z ⟨⟨post,(hz.2.trans Tw.le).trans hw.2⟩,n,ln,nr,sz,gz,c,sc,cz,was⟩)
      (not_le.mpr (hz.2.trans_lt Tw))
  have low₁ : v+45490*j.s.high ≤ slot j v (m+1) := le_self_add
  have budget : slot j v (m+4) ≤ v+60000000*j.s.high := by
    refine (slot_mono j v room).trans ?_
    unfold slot
    rw [show v+45490*j.s.high+((1100:ℕ):Time)*(54475*j.s.high) = v+59967990*j.s.high by
      push_cast; ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have rows := span_rows (u:=v+45490*j.s.high) q.hit q.room le_self_add budget
  have ps : purged j.A (v+45490*j.s.high) = v+51190*j.s.high := by
    change v+45490*j.s.high+5700*j.s.high = _; ring
  have three : slot j v (m+3) = slot j v (m+1)+108950*j.s.high := by
    rw [show m+3 = m+1+1+1 by omega,slot_step,slot_step]; ring
  have on : k < j.s.Q := by have := lane.h; omega
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have safe := rows k on
  rw [ps] at safe
  have edge : v+51190*j.s.high ≤ slot j v (m+3) := by
    rw [three,show v+51190*j.s.high = v+45490*j.s.high+5700*j.s.high by ring]
    exact add_le_add low₁ (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  obtain ⟨b',act,mem⟩ := outgoing cw₀ (safe.check (.inl rfl) (edge.trans hw.1.le) hw.2) sw old
  have late : slot j v (m+1)+108949*j.s.high ≤ b' := by
    have h : slot j v (m+1)+108949*j.s.high+j.s.high < b'+j.s.high := by
      refine lt_of_le_of_lt ?_ (hw.1.trans act.short)
      rw [three,add_assoc]
      refine add_le_add_right (le_of_eq ?_) _
      ring
    exact (lt_of_add_lt_add_right h).le
  obtain ⟨D,hD⟩ := exists_add_of_le late
  have bt : b' ≤ slot j v (m+4) := act.before.le.trans hw.2
  let u₀ : Time := slot j v (m+1)+101849*j.s.high+D
  have cu : purged j.A u₀ = slot j v (m+1)+107549*j.s.high+D := by
    change slot j v (m+1)+101849*j.s.high+D+5700*j.s.high = _; ring
  have cb : purged j.A u₀+1400*j.s.high = b' := by rw [cu,hD]; ring
  have sc : slot j v (m+1) ≤ purged j.A u₀ := by rw [cu,add_assoc]; exact le_self_add
  have full₀ : slot j v (m+1)+57200*j.s.high ≤ purged j.A u₀ := by
    rw [cu,add_assoc]
    exact add_le_add_right ((mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans le_self_add) _
  have cbl : purged j.A u₀ ≤ b' := cb ▸ le_self_add
  have seen : e.planted r a b' := fun n o z y => out n o z ⟨y.1,y.2.trans bt⟩
  have whole := q.full_after f init big lane (bt.trans budget) seen (full₀.trans cbl)
    (none b' act.before)
  have fixed := q.fixedSpan (u:=u₀) f init big lane (low₁.trans (by
      change _ ≤ slot j v (m+1)+101849*j.s.high+D
      rw [add_assoc]; exact le_self_add)) cbl (bt.trans budget) seen
    (fun n ln nr hurt => none b' act.before n ln nr (fell_mono sc le_rfl hurt))
    (fun ⟨n,_,nr,gone',_⟩ => gone' (whole _ ⟨full₀,cbl⟩ n (by have := lane.h; omega)))
  let z : Time := purged j.A u₀+1133*j.s.high
  have zb : z+267*j.s.high = b' := by
    rw [←cb]; change purged j.A u₀+1133*j.s.high+267*j.s.high = _; ring
  have g₀ : z+j.s.high+266*j.s.high = b' := by rw [←zb]; ring
  have ac : a ≤ purged j.A u₀ := le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
    ((le_self_add.trans low₁).trans sc)))
  obtain ⟨spent,_⟩ := fixed.loss f lane.l lane.h lk kr
    (fun t ht fray bad => dry t ⟨sc.trans ht.1,ht.2.trans bt⟩ k lk kr ⟨fixed.run on ⟨cbl,le_rfl⟩ mem |>.live t ht,
      bad,fray⟩) (u:=z)
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) zb mem act gone
    (q.tied f lane.cover ac (bt.trans budget) seen)
  exact ⟨k,z+j.s.high,purged j.A u₀,b',w,hw.1,hw.2,lk,kr,fixed,sc,cb,g₀,act.before,act.short,mem,
    gone,spent⟩
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.full_after
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.quiet_loss
