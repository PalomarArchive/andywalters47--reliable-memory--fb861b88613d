module

public import Gacs.Paper.Frontier.HueLock

/-! §§14.6, 21.3, 21.12. Sight. A live cell on a side is what the read of that side shows. So a newborn germ of the other color
beside a standing germ leaves its mark there within four upper dwells. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open SelfOrg Control FirstHue
open scoped Control
variable {p : Design} {δ : ℝ} (r : Stage p δ) {x y : ℤ} {b q t v : Time} {j : Bool}

/-- A live cell on a side is what the read of that side shows. -/
theorem eye (guard : Fourteen.guard r.M r.h x q true) (here : r.present x q) (live : (r.data y q).kind.live)
    (side : Ten.nearSide r.M.B x j y) : ((r.inputAt x q).side j).2 = r.data y q := by
  let w := atTime r.h q
  have seen : seenLetter r.M.L (r.h y q) := r.ground.letters _ live
  have there : Ten.neighbor r.M.L r.M.B w x j y := by
    refine ⟨here,seen.1,side,?_⟩
    intro z s e
    have pos := r.M.P.pos.trans_le r.M.P.ordered
    apply guard q le_rfl le_self_add q ⟨lt_add_of_pos_right _ (by positivity),le_self_add⟩
    refine ⟨z,Ten.in_I.mpr ?_,e⟩
    cases j <;> simp only [Ten.straddles,Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at s side ⊢ <;> omega
  have pe := Ten.port_of_neighbor _ (r.ground.regular.legal q) there
  have raw : (Ten.neighborhood r.M.L r.M.B w x).side j = r.h y q := congrArg Prod.fst pe
  have shown : (ports r.M.L (Ten.neighborhood r.M.L r.M.B w x)).side j = r.h y q := by
    change (if seenLetter r.M.L ((Ten.neighborhood r.M.L r.M.B w x).side j) then _ else _) = _
    rw [raw,ite_eq_left seen]
  exact congrArg (fun s => (r.cell s).2) shown

/-- A newborn cell is a germ from one to 29 upper dwells after its birth. -/
theorem newborn_germ (late : 2*r.M.P.upper < b)
    (guard : ∀ z, |z-y| ≤ 3*(r.M.B:ℤ) → ∀ a ≤ t, Fourteen.guard r.M r.h z a true)
    (born : Ten.birth r.M.L r.h y b) (lo : b+r.M.P.upper ≤ t) (hi : t ≤ b+29*r.M.P.upper) :
    (r.data y t).kind = .germ := by
  have bt : b ≤ t := le_self_add.trans lo
  have sw : switch r.h y b := by
    obtain ⟨on,w,left,off⟩ := born
    exact .inr ⟨w,left,fun e => off (e ▸ on)⟩
  have one : r.M.P.upper ≤ 2*r.M.P.upper := le_mul_of_one_le_left zero_le (by norm_num)
  have fresh : Control.firstRead (r.data y b) :=
    Stage.initialized (Stage.late_valid (one.trans_lt late) (guard y (by simp) b bt) born) born
  have split : b-r.M.P.upper+r.M.P.upper = b := tsub_add_cancel_of_le (one.trans late.le)
  have low : r.M.P.upper < b-r.M.P.upper := by
    rw [lt_tsub_iff_right,←two_mul]; exact late
  have paid : Traverse.paid r y (b-r.M.P.upper) t := fun z hz a ha => guard z hz a ha.2
  have run := Traverse.service (j:=r) sw low split.le paid fresh hi
  obtain ⟨_,_,o,z⟩ := Traverse.reserve (j:=r) sw low split.le paid fresh bt hi
  rcases o with ⟨e,_⟩|⟨_,g⟩
  · obtain ⟨v,bv,vt,s,_⟩ := next_read run sw le_rfl lo
    exact (z e _ bv (vt.trans lo) s).elim
  exact g

theorem trusts_there {s : Level} {d : Control.D s} (h : Trusts d) : d.kind ≠ .vac := by
  rcases h with h|⟨h,_⟩ <;> rw [h] <;> decide

theorem trusts_old {s : Level} {d : Control.D s} (h : Trusts d) : ¬Control.firstRead d := by
  intro f
  rcases h with h|⟨_,h⟩
  · exact Kind.noConfusion (h.symm.trans f.1)
  exact Bool.noConfusion (h.symm.trans f.2.1)

/-- A germ of the other color beside x through three upper dwells leaves its mark on x. -/
theorem marked_by (init : r.startBirth) (late : r.M.P.upper < b)
    (guard : ∀ z, |z-x| ≤ 2*(r.M.B:ℤ) → ∀ a ≤ b+3*r.M.P.upper, Fourteen.guard r.M r.h z a true)
    (side : Ten.nearSide r.M.B x j y)
    (there : ∀ q, b ≤ q → q ≤ b+3*r.M.P.upper → (r.data y q).kind = .germ)
    (trust : ∀ q, b ≤ q → q ≤ b+3*r.M.P.upper → Trusts (r.data x q))
    (hue : ∀ q, b ≤ q → q ≤ b+3*r.M.P.upper → (r.data x q).core.val.color ≠ (r.data y q).core.val.color) :
    hueHeld (r.data x (b+3*r.M.P.upper)) j := by
  have here (q : Time) (lo : b ≤ q) (hi : q ≤ b+3*r.M.P.upper) : r.present x q :=
    (p.present _ _).mpr (trusts_there (trust q lo hi))
  obtain ⟨q,near,lag,step⟩ := Traverse.priorEffect (j:=r) (a:=b) (t:=b+3*r.M.P.upper) late
    (add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num)) _)
    (fun v hv => guard x (by simp) v hv.2) (here _ le_self_add le_rfl) (trusts_old (trust _ le_self_add le_rfl))
  have qt : q ≤ b+3*r.M.P.upper := le_self_add.trans near
  have bq : b ≤ q := by
    rw [←NNReal.coe_lt_coe] at lag
    rw [←NNReal.coe_le_coe]
    push_cast at lag ⊢
    linarith [NNReal.coe_nonneg r.M.P.upper]
  have dist : |y-x| ≤ 2*(r.M.B:ℤ) := by
    rw [abs_le]
    cases j <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at side <;> omega
  have germ := there q bq qt
  have see := eye r (guard x (by simp) q qt) (here q bq qt) (by rw [germ]; simp [Kind.live]) side
  have mark : hueMark (r.inputAt x q) j := by
    refine .inl ⟨by rw [see]; exact germ,fun like => hue q bq qt ?_⟩
    unfold alike at like
    rw [see,(germ_face init (fun a aq => guard y dist a (aq.trans qt)) germ).1] at like
    exact like
  have end₀ := trust _ (le_self_add : b ≤ b+3*r.M.P.upper) le_rfl
  refine (mark_call step (trust q bq qt) (trusts_there end₀) (fun h => ?_) mark).2
  rcases end₀ with g|⟨l,_⟩
  · exact h.2 g
  exact h.1.2 l

#print axioms eye
#print axioms newborn_germ
#print axioms marked_by
end
end Gacs.Paper.Frontier.Cradle.Splice
