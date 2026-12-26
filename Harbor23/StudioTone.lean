module

public import Gacs.Paper.Frontier.CradleTwin
public import Harbor23.ArmTone
public import Gacs.Paper.Frontier.CradleMoment
public import Gacs.Paper.S17.Stay

/-! §14.8. All addresses of the full label follow from a single late pitch. The selected addresses are inside the actual print interval. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {s : Level} {S D : Type} {A : Scene s S D}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {j : Bool}

open Nineteen
variable {p : Design} {δ : ℝ} {r : Stage p δ}

theorem shade :
  ∀ {p : Design} {δ : ℝ} (r : Stage p δ) {o x : ℤ} {a t u : Time}
    {m : ℕ}, Stage.Launch.Sync r → funded r.s → Survey r o a t →
    Twelve.colony x (atCell r.A ⟨x,t⟩).toHead = o →
    Mature (atCell r.A ⟨x,t⟩) m → m ≤ 1000000*r.s.Q →
    a+r.s.high < u → u+oldLag r.s r.s.Q ≤ t →
    ∀ k < r.s.Q, Stage.Launch.Paint r (Nineteen.place r.s o k) o a u (Stage.Launch.tone (atCell r.A ⟨x,t⟩)) := by
  intro p δ r o x a t u m sync funds cover base stock loss past wait k dest
  let f := Locus.residue r.A x t
  have here : innerAddr r.s f := (located x _).1
  obtain ⟨i,j,e⟩ := signed_reach f k
  have path : Locus.Approach r.A o x (Nineteen.place r.s o k) t j i := by
    refine ⟨base,?_,?_⟩
    · have init : x-f*r.s.B = o := base
      unfold Nineteen.place
      rw [← e,←init]
      ring
    change innerAddr r.s (f+(i:ℤ)*sign j)
    rw [e]
    unfold innerAddr
    omega
  have size : i ≤ r.s.Q := by
    unfold innerAddr at here
    cases j <;> simp [sign] at e <;> omega
  have inspected : Sight r.A (Nineteen.place r.s o k) j i a t := by
    intro n low
    have inside : innerAddr r.s ((k:ℤ)-(n:ℤ)*sign j) := by
      unfold innerAddr at here ⊢
      cases j <;> simp [sign] at e ⊢ <;> omega
    have z := cover.site inside
    rw [sub_mul,←add_sub_assoc] at z
    exact z
  have room : m+1203*i+15000000*r.s.Q ≤ lossJ r.s := by
    unfold lossJ budgetJ
    rw [show attribUnits = 846302829 by decide]
    omega
  have charge : oldLag r.s i ≤ oldLag r.s r.s.Q :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) zero_le
  exact Stage.Launch.across r sync (r.table funds) r.orders (realClock r) (actualPurge r) inspected
    (cover k dest).span path stock room past ((add_le_add_right charge _).trans wait) le_rfl

end
end Gacs.Paper.Frontier.Cradle.Splice


namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Splice Gap15 Seventeen.Locus Stage.Launch
open scoped Classical ENNReal Control
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1600000
variable {p : Design} {δ : ℝ} {j : Stage p δ} {o : ℤ} {v w h : Time}
  {i : ℕ} {dye : Bool}

abbrev inkAt (r : Stage p δ) (o : ℤ) (w : Time) :=
  tone (atCell r.A ⟨pitch r o 0,w⟩)

/-- A live nonmember on a clear column retains its carried color. -/
theorem columnTone {x : ℤ} (bound : w ≤ h)
    (visible : ∀ r ∈ Set.Icc w h, (atCell j.A ⟨x,r⟩).kind.live ∧
      (atCell j.A ⟨x,r⟩).kind ≠ .member)
    (seen : ∀ r ∈ Set.Ioc w h, viewed j.A x r) :
    tone (atCell j.A ⟨x,w⟩) = tone (atCell j.A ⟨x,h⟩) := by
  let I := fun z : j.L.S => tone (j.cell z).2.core.val = tone (atCell j.A ⟨x,w⟩)
  have init : I (j.h x w) := rfl
  have live : ∀ r ∈ Set.Icc w h, (atCell j.A ⟨x,r⟩).kind.live :=
    fun r hr => (visible r hr).1
  symm
  change I (j.h x h)
  by_contra lost
  obtain ⟨t,after,finish,fired,fail,good⟩ := Seventeen.firstExit
    (x:=x) (P:=I) j.ground.regular.right j.ground.regular.finite bound init lost
  obtain ⟨u,act⟩ := Splice.capture (a:=w) j x (fun v l => live v ⟨l.1,l.2.trans finish⟩)
    (seen _ ⟨after,finish⟩) after fired
  have late := max_lt after act.before
  have eq : j.h x (max w u) = j.h x u := act.held _ (le_max_right _ _) late
  have old : I (j.h x u) := eq ▸ good _ (le_max_left _ _) late
  have used : (j.data x u).kind.live := by
    have prior := live _ ⟨le_max_left _ _,late.le.trans finish⟩
    change (j.cell (j.h x _)).2.kind.live at prior
    rwa [eq] at prior
  have now := visible t ⟨after.le,finish⟩
  obtain ⟨_,_,call⟩ := j.side (x:=j.h x u) (y:=j.h x t) ⟨_,rfl,act.called⟩
  exact fail ((Stage.Launch.stays call used now.1 now.2).2.symm.trans old)

/-- All the reads back to the beginning of the possibly very long Studio. -/
theorem studioTone (row : Studio j o v h dye) (on : i < j.s.Q)
    (span : w ∈ Set.Icc v h) :
    tone (atCell j.A ⟨pitch j o i,w⟩) = tone (atCell j.A ⟨pitch j o i,h⟩) := by
  refine columnTone span.2 ?_ ?_
  · intro r hr
    have m := (row.live r ⟨span.1.trans hr.1,hr.2⟩ i on).1
    exact ⟨m.live,m.former⟩
  exact fun r hr => row.clear i on r ⟨span.1.trans hr.1.le,hr.2⟩

/-- The terminal hue is shared on a high band even when the pitches
are observed asynchronously. We do not postulate any synchronized gap. -/
theorem watched_tone {u : Time} (funds : Gap15.funded j.s)
    (cover : ∀ i < j.s.Q, Cradle.Splice.Watched j (pitch j o i) o v u)
    (warm : v+267*j.s.high < u) (i : ℕ) (on : i < j.s.Q) :
    tone (atCell j.A ⟨pitch j o i,u⟩) = tone (atCell j.A ⟨pitch j o 0,u⟩) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have lo := Nat.lt_of_succ_lt on
    have left := cover i lo
    have right := cover (i+1) on
    rw [show v+267*j.s.high = v+j.s.high+266*j.s.high by ring] at warm
    obtain ⟨q,eq⟩ := exists_add_of_le (le_add_self.trans warm.le : 266*j.s.high ≤ u)
    rw [add_comm] at eq
    have start : v+j.s.high < q := lt_of_add_lt_add_right (warm.trans_le eq.le)
    obtain ⟨h,range,pair⟩ := left.forward funds on start eq.symm le_rfl
    have early := start.trans_le range.1
    obtain ⟨l,_,⟨l₁⟩⟩ := left.run h early range.2
    obtain ⟨r,_,⟨r₁⟩⟩ := right.run h early range.2
    have same := Stage.Launch.together j (synced j) l r pair le_rfl le_rfl funds
    have lp := Stage.Launch.held l₁ (left.run u (early.trans_le range.2) le_rfl).1.former
    have rp := Stage.Launch.held r₁ (right.run u (early.trans_le range.2) le_rfl).1.former
    exact rp.symm.trans (same.symm.trans (lp.trans (ih lo)))

/-- A single undamaged column compares the two logical source bits. -/
theorem crossTone {a b u r : Time} (funds : Gap15.funded j.s)
    (earlier : ∀ k < j.s.Q, Cradle.Splice.Watched j (pitch j o k) o a u)
    (later : ∀ k < j.s.Q, Cradle.Splice.Watched j (pitch j o k) o b r)
    (pre : a+267*j.s.high < u) (post : b+267*j.s.high < r)
    (site : i < j.s.Q) (link : Holding j.A (pitch j o i) u r) :
    inkAt j o u = inkAt j o r := by
  have start : b+j.s.high < r := (add_le_add_right
    (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 267)) _).trans_lt post
  have across := Stage.Launch.held link ((later i site).run r start le_rfl).1.former
  exact (watched_tone funds earlier pre i site).symm.trans
    (across.trans (watched_tone funds later post i site))

end
end Gacs.Paper.Frontier.Cradle.Glass
