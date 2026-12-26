module

public import Harbor23.Pin
public import Harbor23.ExitRoot
public import Estuary23.WindowPocket23
public import Harbor23.WingPay23
public import Harbor23.ReadTone
public import Survey23.Result

/-! §20.3. A dry birth has a real bid, of the decoded color, strictly
before the birth, and the very same site shows a letter at the birth. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15 Seventeen.Locus
open Stage WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3100000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}
  {d : Bool} {y : ℤ} {T : Time}

/-- The entire allowance fits before the right edge of the actual guard,
including the three high units billed by clearBand itself. -/
theorem sender_paid (init : j.startBirth) (survey : Survey j e)
    (dry : j.clearBand (Ten.shift e.x (!d) j.s.next.B) e.a (e.a+3*j.s.next.high-3*j.s.high))
    (prior : T < e.v) (soon : e.v ≤ T+4000000000000*halfRead j.s)
    (home : belonging j.A (Ten.shift e.x (!d) j.s.next.B) y T)
    (late : j.s.process < (j.data y T).core.val.age.val)
    (flag : (j.data y T).core.val.growing d = true)
    (badge : (j.data y T).core.val.color = e.read.2.1.core.val.color) :
    Newborn.originAt j e := by
  let o := Ten.shift e.x (!d) j.s.next.B
  have fee := passage_room j.s (Assembly.receiver.room g)
  have wide := Blank.room j
  have pos := Damage.positive j.s
  have gap : e.a+j.s.next.high < e.v := e.late
  have right : e.v ≤ e.a+2*j.s.next.high := e.soon
  have thru : e.v ≤ e.a+3*j.s.next.high-3*j.s.high := by
    apply le_tsub_of_add_le_right
    rify at fee wide pos right ⊢
    linarith only [fee,wide,pos,right]
  have before : j.clearBand o e.a T :=
    fun z hz t l u => dry z hz t l (u.trans (add_le_add_left (prior.le.trans thru) _))
  have start : e.a+10*j.s.high+12000000000*halfRead j.s ≤ T := by
    rify at fee wide pos gap soon ⊢
    linarith only [fee,wide,pos,gap,soon]
  have lead : e.a+j.s.next.high ≤ T+10000000000000000000000*halfRead j.s := by
    rify at wide pos gap soon ⊢
    linarith only [wide,pos,gap,soon]
  obtain ⟨X,b,owner⟩ := FirstInk.latest (g:=g) (j:=j) home
  have time : 11000000000*halfRead j.s ≤ T := by
    rify at start pos wide ⊢
    linarith only [start,pos,wide,show (0:ℝ) ≤ (e.a:ℝ) by positivity]
  obtain ⟨E,eq⟩ := exists_add_of_le time
  rw [add_comm] at eq
  obtain ⟨c,at₀,past,next,stamp,_⟩ :=
    (survey d y X b e.a T prior.le home flag before start owner).2.2 lead E eq.symm
  have margin : c+3*j.s.high ≤ e.v := by
    rify at past eq prior wide pos ⊢
    linarith only [past,eq,prior,wide,pos]
  have limit : c+j.s.next.high ≤ e.a+3*j.s.next.high-3*j.s.high := by
    apply le_tsub_of_add_le_right
    rify at margin right ⊢
    linarith only [margin,right]
  have clear : j.clearBand o (Stage.Pending.leadIn j.s c) (max (c+j.s.next.high) e.v) := by
    intro z hz t l u
    exact dry z hz t ((le_tsub_of_add_le_right at₀).trans_lt l)
      (u.trans (add_le_add_left (max_le limit thru) _))
  have upper : e.v ≤ T+10000000000000000000000*halfRead j.s :=
    soon.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have ct := past.le.trans (le_self_add.trans eq.ge)
  obtain ⟨⟨z,arm⟩,alive⟩ := Wings.reachBirth (g:=g) (j:=j) init e (!d) rfl
    stamp (le_add_self.trans at₀) clear T ct next home late
    (by simpa only [Bool.not_not] using flag) upper prior badge
  exact .inl ⟨(!d,z),arm,alive⟩

theorem dry_case : DryCase := by
  intro g j init seen e _ other short survey dry
  obtain ⟨x,b,owner,young⟩ := short
  have there : j.U.L.present e.read := by
    obtain ⟨_,_,_,_,_,_,v,w,row,two,ink,read⟩ :=
      readTone init seen e owner young dry.1 (Launch.synced j)
    exact read (emitsTone j e.x v w _ _ row two ink)
  obtain ⟨i,site,_,safe⟩ := Tide.wideQuarter j e
  have fee := passage_room j.s (Assembly.receiver.room g)
  have wide := Blank.room j
  have pos := Damage.positive j.s
  have gap : e.a+j.s.next.high < e.v := e.late
  have ready (a : Time) (p : e.v ≤ a+reachSpan j.s) : e.a+10*j.s.high ≤ a := by
    rw [show reachSpan j.s = 10000000*halfRead j.s by unfold reachSpan halfRead;ring] at p
    rify at p fee gap wide pos ⊢;linarith only [p,fee,gap,wide,pos]
  obtain ⟨P,u,k,price,eq,old,soon,on,_,qt,high,base,role,hue⟩ :=
    rootPocket init (e:=e) there owner young site
      (fun y h _ _ after => (safe y (by unfold Tide.pocketAt;omega)).inside
        (ready _ after) le_rfl)
  let y := Nineteen.place j.s e.x k
  have uv : u < e.v := by
    have charge : 0 < halfRead j.s := lt_of_lt_of_le (mul_pos (by norm_num) pos) wide
    exact (lt_add_of_pos_right _ (mul_pos (by norm_num) charge)).trans_le (old.le.trans owner.2.1)
  rcases role with germ|⟨d,arm⟩
  · exfalso; apply other
    refine ⟨P,u,k,price,eq,uv.le,soon,on,qt.inside le_rfl uv.le,high,germ.1,?_⟩
    have addr : Twelve.index (atCell j.A ⟨y,u⟩).toHead = (atCell j.A ⟨y,u⟩).addr.val :=
      Int.emod_eq_of_lt germ.2.1 germ.2.2
    have bal : e.x + (k:ℤ)*j.s.B - (atCell j.A ⟨y,u⟩).addr.val*j.s.B = e.x := by
      rw [←addr]; exact base
    have bpos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
    apply mul_right_cancel₀ bpos.ne'
    change (atCell j.A ⟨y,u⟩).addr.val*j.s.B = (k:ℤ)*j.s.B
    omega
  have through : e.v ≤ e.a+3*j.s.next.high-3*j.s.high := by
    apply le_tsub_of_add_le_right
    have right : e.v ≤ e.a+2*j.s.next.high := e.soon
    rify at fee wide pos right ⊢
    linarith only [fee,wide,pos,right]
  obtain ⟨T,z,prior,close,home,late,flag,same⟩ :=
    exitRoot (g:=g) (j:=j) (e:=e) (WingLine.tied j) y price eq uv soon qt high base arm
      (fun z hz t l h => dry.2 (!d) z hz t l (h.trans (add_le_add_left (uv.le.trans through) _)))
  exact sender_paid (g:=g) (j:=j) init survey (dry.2 (!d)) prior close home late flag
    (same.trans hue)

theorem origin_of_wet_rest (rest : WetRest) :
    ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
      ∀ e : j.New, Newborn.originAt j e :=
  origin_of_survey_rest (restore_dry_birth dry_case rest)

end
end Gacs.Paper.Frontier.Cradle.Glass
