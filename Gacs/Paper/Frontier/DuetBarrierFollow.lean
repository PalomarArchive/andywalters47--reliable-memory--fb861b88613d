module

public import Gacs.Paper.Frontier.DuetBarrierAbsent

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}
open Fifteen Seventeen
namespace Ridge
variable {x X O Y : ℤ} {D : Bool} {p q : Time}

namespace Barrier
variable {n m : ℕ} {l r : Time}

variable {ρ : Time → ℕ}

/-- Begin with the last interval of holes before a bad date. A site which has never been
vacant since the poll has kept the color of the row. -/
theorem fault (old : (j.data x w).kind.live) (tone : (atCell j.A ⟨x,w⟩).color = dye)
    (see : ∀ u ∈ Set.Icc w q, viewed j.A x u) (date : w ≤ q) (hole : Bad (g:=g) j dye x q) :
    ∃ v, w < v ∧ v ≤ q ∧ ∃ loss : j.Loss x v, loss.y = x ∧
      ∀ z ∈ Set.Icc v q, Bad (g:=g) j dye x z := by
  by_cases vac : (j.data x q).kind = .vac
  · obtain ⟨v,wv,vq,loss,loc,empty⟩ := absent old date vac
    exact ⟨v,wv,vq,loss,loc,fun z l => .inl (empty z l)⟩
  obtain ⟨up,other⟩ := hole.resolve_left vac
  let p := Assembly.receiver.design g
  have on : j.present x q := (p.present _ _).mpr vac
  have test (u) (h : u ∈ Set.Icc w q) : Fourteen.guard j.M j.h x u true :=
    (see u h u le_rfl (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))).2
  have same (z) (wz : w ≤ z) (zq : z ≤ q) (all : ∀ u ∈ Set.Icc z q, j.present x u) :
      (atCell j.A ⟨x,q⟩).color = (atCell j.A ⟨x,z⟩).color :=
    Gacs.Paper.Frontier.Stage.keep_hue up zq (fun u l r => test u ⟨wz.trans l.le,r⟩) (fun u l r => all u ⟨l,r⟩)
  obtain ⟨u,hu,off⟩ : ∃ u ∈ Set.Icc w q, ¬j.present x u := by
    by_contra! all
    exact other ((same w le_rfl date all).trans tone)
  have reg : Regular j.M.L.vacancy j.M.B j.h := j.ground.regular
  let A := {v | (v ≤ q ∧ switch j.h x v) ∧ ∀ z ∈ Set.Icc v q, j.present x z}
  have fin : A.Finite := (reg.finite x q).subset (fun _ h => h.1)
  obtain ⟨s,sq,sw,eq,last⟩ := latest reg.right reg.finite x q
  have nonempty : fin.toFinset.Nonempty := by
    refine ⟨s,fin.mem_toFinset.mpr ⟨⟨sq,sw⟩,?_⟩⟩
    intro z r
    have same : j.h x z = j.h x s := by
      by_contra diff
      obtain ⟨m,l,h,k⟩ := change_between reg.right r.1 diff
      exact l.not_ge (last m (h.trans r.2) k)
    unfold Stage.present at *
    rwa [same,←eq]
  let r := fin.toFinset.min' nonempty
  have e : r ∈ A := fin.mem_toFinset.mp (Finset.min'_mem _ _)
  have ur : u < r := lt_of_not_ge (fun z => off (e.2 u ⟨z,hu.2⟩))
  obtain ⟨b,stamp,event,_⟩ := Thirteen.prior reg.finite (zero_le.trans_lt ur) e.1.2
  have pre : ¬j.present x b := by
    intro here
    have hit : b ∈ A := by
      refine ⟨⟨event.1.le.trans e.1.1,stamp⟩,?_⟩
      intro z l
      rcases lt_or_ge z r with h|h
      · unfold Stage.present at *
        rwa [Fourteen.throughout reg.right event l.1 h]
      exact e.2 z ⟨h,l.2⟩
    exact event.1.not_ge (Finset.min'_le _ _ (fin.mem_toFinset.mpr hit))
  have gone (z) (h : b ≤ z) (l : z < r) : (j.data x z).kind = .vac := by
    by_contra k
    apply pre
    have here : j.present x z := (p.present _ _).mpr k
    unfold Stage.present at *
    rwa [←Fourteen.throughout reg.right event h l]
  have cut : max b u < r := max_lt event.1 ur
  obtain ⟨v,wv,vb,loss,loc,empty⟩ := absent old (hu.1.trans (le_max_right b u)) (gone _ (le_max_left _ _) cut)
  refine ⟨v,wv,(vb.trans cut.le).trans e.1.1,loss,loc,?_⟩
  intro z l
  rcases le_or_gt z (max b u) with h|h
  · exact .inl (empty z ⟨l.1,h⟩)
  rcases lt_or_ge z r with g|g
  · exact .inl (gone z ((le_max_left _ _).trans h.le) g)
  exact .inr ⟨up,fun k => other ((same z (wv.le.trans l.1) l.2 (fun u k => e.2 u ⟨g.trans k.1,k.2⟩)).trans k)⟩

/-- An unattached sender excludes the aligned pitch one cell towards
that sender. An aligned sender does not have the color of the target. -/
theorem neighborHole {loss : j.Loss x v} (r : Stage.Removal loss)
    (tone : j.s.n = 0 ∨ (atCell j.A ⟨loss.y,r.when⟩).color = dye) :
    Bad (g:=g) j dye (Gap15.near j.A loss.y r.dir) r.when := by
  have e := r.fromSide
  have apart : Gacs.Paper.separated j.M.L.vacancy j.M.B (atTime j.h r.when) :=
    j.ground.regular.legal r.when
  have loc := e.2.2.1
  have miss := r.missed
  by_cases at₀ : r.source = Ten.shift loss.y r.dir j.M.B
  · right
    have up : j.s.n ≠ 0 := fun z => miss ⟨at₀,.inl z⟩
    refine ⟨up,fun k => miss ⟨at₀,.inr ?_⟩⟩
    have same := tone.resolve_left up
    rw [at₀]
    exact k.trans same.symm
  left
  by_contra gone
  have on : j.present (Ten.shift loss.y r.dir j.M.B) r.when :=
    ((Assembly.receiver.design g).present _ _).mpr gone
  cases h : r.dir
  · simp only [h,Ten.nearSide,Ten.shift,Bool.false_eq_true,ite_false] at loc at₀ on
    have bound := apart r.source loss.y e.2.1 e.1 loc.2
    have k := apart r.source (loss.y-j.M.B) e.2.1 on (by omega)
    omega
  · simp only [h,Ten.nearSide,Ten.shift,ite_true] at loc at₀ on
    have bound := apart loss.y r.source e.1 e.2.1 loc.1
    have k := apart (loss.y+j.M.B) r.source on e.2.1 (by omega)
    omega

theorem follow (c : Seventeen.Locus.Column j.A x a t) (see : ∀ u ∈ Set.Icc a t, viewed j.A x u)
    (early : a+j.s.high < w) (old : (j.data x w).kind.live) (tone : (atCell j.A ⟨x,w⟩).color = dye)
    (date : q ∈ Set.Icc w t) (hole : Bad (g:=g) j dye x q) :
    ∃ u d, w < u ∧ u+j.s.low/4 ≤ q ∧
      Bad (g:=g) j dye (Gap15.near j.A x d) u ∧
      ∀ z ∈ Set.Icc u q, Blocked (g:=g) j dye x z := by
  have pos : 0 < j.s.low/4 := div_pos (limits j.s).2.2.1 (by norm_num)
  obtain ⟨n,limit⟩ := exists_nat_gt (q/(j.s.low/4))
  rw [div_lt_iff₀ pos] at limit
  induction n generalizing q with
  | zero => simp at limit
  | succ n ih =>
    obtain ⟨v,wv,vq,loss,loc,empty⟩ := fault old tone
      (fun u l => see u ⟨(le_self_add.trans early.le).trans l.1,l.2.trans date.2⟩) date.1 hole
    have test := (c.check v ⟨le_self_add.trans_lt (early.trans wv),vq.trans date.2⟩
      (by rw [←loc]; exact loss.event.2.1)).2
    obtain ⟨r⟩ := loss.removal (loss.observation (by rw [loc];exact test))
    have read (s : Time) (l : r.when ≤ s) (e : s < v) :
        (j.data x s).kind = .latent := by
      rw [←loc]
      have eq : j.h loss.y s = j.h loss.y r.when :=
        (Fourteen.throughout j.ground.regular.right loss.event
          (r.time.1.le.trans l) e).trans (Fourteen.throughout
            j.ground.regular.right loss.event r.time.1.le (l.trans_lt e)).symm
      unfold Stage.data
      rw [eq]
      exact r.latent
    have wu := lt_of_not_ge fun m => old.2 (read w m wv)
    have block (z) (l : z ∈ Set.Icc r.when q) : Blocked (g:=g) j dye x z := by
      rcases le_or_gt v z with e|e
      · exact ⟨z,le_rfl,empty _ ⟨e,l.2⟩,fun _ h => (h.2.not_ge h.1).elim⟩
      exact ⟨v,e.le,empty _ ⟨le_rfl,vq⟩,fun k h => read _ (l.1.trans h.1) h.2⟩
    have lag := r.time.2.1.trans vq
    by_cases ink : j.s.n = 0 ∨ (atCell j.A ⟨x,r.when⟩).color = dye
    · exact ⟨r.when,r.dir,wu,lag,by
        have h := neighborHole r (dye:=dye) (by rwa [loc])
        rwa [loc] at h,block⟩
    push Not at ink
    have less : r.when < n*(j.s.low/4) := by
      rw [Nat.cast_succ,add_mul,one_mul] at limit
      exact lt_of_add_lt_add_right (lag.trans_lt limit)
    have back : r.when ≤ q := le_self_add.trans lag
    obtain ⟨u,d,wu,ug,bad,first⟩ := ih ⟨wu.le,back.trans date.2⟩ (.inr ink) less
    refine ⟨u,d,wu,ug.trans back,bad,?_⟩
    intro z l
    rcases le_total z r.when with h|h
    · exact first z ⟨l.1,h⟩
    exact block z ⟨h,l.2⟩

end Barrier

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

