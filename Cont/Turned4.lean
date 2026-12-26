module

public import Cont.Lateprompt
public import Cont.Fate

/-! **The record of a converting row on a real stage**, fourth part: a cell is lost only after it was seen without a sibling.

`Row.die`: the clause `die` of the record (`Ties.die`), from `Site.fate`. A row cell which is charged at a calm read has a side
which is not supported and not covered; both ends of the row are covered (an old arm cell and a member at an end address), so the
side is inside the row; if the neighbour there were a sibling, the read would see it (`sees`) and it would support the cell. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m i : ℕ} {t u w : Time} {D : Bool}

theorem inner_out (h : SteadyBirth.inner j (spot j D i) D) : i+1 < j.s.Q := by
  cases D <;> simp only [spot,SteadyBirth.inner,Bool.false_eq_true,ite_false,ite_true] at h <;> omega

theorem inner_in (h : SteadyBirth.inner j (spot j D i) (!D)) : 0 < i := by
  cases D <;> simp only [spot,SteadyBirth.inner,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] at h <;> omega

namespace Row
variable (R : Row j z a N D) (V : Sight j z a N D) (Qt : Hush j z a N D)
include R V Qt

/-- **A charged read of a row cell.** In a full row a charged cell has a neighbour in the row which is not its sibling,
or it waits at the last age for the arm cell outside it. -/
theorem lone {q : ℕ} (iQ : i < j.s.Q) (qN : q ≤ N) (full : ∀ k, k < j.s.Q → tArm j z a N D k q ∨ tMem j z a N D k q)
    (ch : charged (j.readControl (pt j z (spot j D i)) (date a q))) :
    (i+1 < j.s.Q ∧ ¬tSib j z a D i q) ∨ (∃ k, k+1 = i ∧ ¬tSib j z a D k q) ∨
      (i+1 < j.s.Q ∧ tArm j z a N D i q ∧ tAge j z a D i q+1 = j.s.U ∧ tArm j z a N D (i+1) q ∧ tAge j z a D (i+1) q+1 ≠ j.s.U) := by
  by_cases wt : armWait (j.readControl (pt j z (spot j D i)) (date a q))
  · obtain ⟨E,g⟩ := armWait_arm _ wt
    have x : tArm j z a N D i q := (full i iQ).resolve_right fun y =>
      Kind.noConfusion ((show (cellAt j z a D i q).kind = .member from y.2.2.1).symm.trans g)
    obtain ⟨iq,top,y,ne⟩ := wait_out x full wt
    exact .inr (.inr ⟨iq,x,top,y,ne⟩)
  obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) iQ
  have lv : liveAt j z (spot j D i) (date a q) := (full i iQ).elim (fun x => x.2.2.live) (fun x => x.2.2.live)
  obtain ⟨c1,c2,c3,c4⟩ := Qt.calm i q iQ qN lv
  have hc : (cells (j.readControl (pt j z (spot j D i)) (date a q))).center = cellAt j z a D i q := rfl
  -- the open side
  have side : ∃ dir, ¬supportsAt (cells (j.readControl (pt j z (spot j D i)) (date a q))) dir ∧
      ¬covered (cellAt j z a D i q) dir := by
    rcases ch with h|h|⟨dir,ns,nc,_⟩|⟨_,dir,_,np,nc⟩|h|⟨⟨r,h⟩,_⟩|h
    · exact ((pressure_cases h).elim c1 wt).elim
    · exact (c2 h).elim
    · refine ⟨dir,ns,nc.resolve_right fun s => ?_⟩
      have g : (cellAt j z a D i q).kind = .germ := s.1
      rcases full i iQ with x|x
      · exact Kind.noConfusion (g.symm.trans x.2.2.1)
      · exact Kind.noConfusion (g.symm.trans x.2.2.1)
    · exact ⟨dir,fun s => np s.1,nc⟩
    · exact (c3 h).elim
    · rcases full i iQ with x|x
      · exact Kind.noConfusion ((show (cellAt j z a D i q).kind = .channel r from h).symm.trans x.2.2.1)
      · exact Kind.noConfusion ((show (cellAt j z a D i q).kind = .channel r from h).symm.trans x.2.2.1)
    · exact (c4 h).elim
  obtain ⟨dir,ns,nc⟩ := side
  -- it is inside the row
  have ix : index (cellAt j z a D i q).toHead = spot j D i := by
    change ((cellAt j z a D i q).addr.val:ℤ)%(j.s.Q:ℤ) = _
    rcases full i iQ with x|x
    · rw [show ((cellAt j z a D i q).addr.val:ℤ) = spot j D i+sign D*j.s.Q from x.2.2.2.1,Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt k0 kQ
    · rw [show ((cellAt j z a D i q).addr.val:ℤ) = spot j D i from x.2.2.2]
      exact Int.emod_eq_of_lt k0 kQ
  have inn : SteadyBirth.inner j (spot j D i) dir := by
    by_contra no
    have e : endCell dir (cellAt j z a D i q).toHead := by
      change index (cellAt j z a D i q).toHead = endAddr j.s dir
      rw [ix]
      cases dir <;> simp only [endAddr,SteadyBirth.inner,Bool.false_eq_true,ite_false,ite_true] at no ⊢ <;> omega
    rcases full i iQ with x|x
    · exact nc (.inr (.inr (.inl ⟨⟨D,x.2.2.1⟩,x.2.2.2.2,e⟩)))
    · exact nc (.inl ⟨x.2.2.1,e⟩)
  -- a sibling there would support the cell
  have young (k : ℕ) (kq : k < j.s.Q) (c : cutPair (cellAt j z a D k q) (cellAt j z a D i q)) :
      (cellAt j z a D k q).kind = .member := by
    rcases full k kq with y|y
    · have h1 : stopAt j.s < (cellAt j z a D k q).age.val := y.2.2.2.2
      have h2 : (cellAt j z a D k q).age.val = 0 := c.1
      omega
    · exact y.2.2.1
  by_cases e : D = dir
  · subst e
    have iq := inner_out inn
    refine .inl ⟨iq,fun sib => ns ?_⟩
    have pc : j.contact (pt j z (spot j D i)) D (date a q) := by
      change siblings (atCell j.A ⟨pt j z (spot j D i),date a q⟩)
        (atCell j.A ⟨Gap15.near j.A (pt j z (spot j D i)) D,date a q⟩) D
      rw [near_mate,spot_mate]
      exact sib
    obtain ⟨adj,sd⟩ := sees pc (V.clear i q iq qN).1
    have sd' : (cells (j.readControl (pt j z (spot j D i)) (date a q))).side D = cellAt j z a D (i+1) q := by
      rw [sd,near_mate,spot_mate]
      rfl
    exact ⟨⟨adj,by rw [sd',hc]; exact sib⟩,by rw [sd',hc]; exact young (i+1) iq⟩
  · obtain rfl : dir = !D := by cases dir <;> cases D <;> simp_all
    have i0 := inner_in inn
    obtain ⟨k,rfl⟩ : ∃ k, i = k+1 := ⟨i-1,by omega⟩
    refine .inr (.inl ⟨k,rfl,fun sib => ns ?_⟩)
    have link := Thirteen.swap _ _ D sib
    have pc : j.contact (pt j z (spot j D (k+1))) (!D) (date a q) := by
      change siblings (atCell j.A ⟨pt j z (spot j D (k+1)),date a q⟩)
        (atCell j.A ⟨Gap15.near j.A (pt j z (spot j D (k+1))) (!D),date a q⟩) (!D)
      rw [near_mate,spot_back]
      exact link
    obtain ⟨adj,sd⟩ := sees pc (V.clear k q iQ qN).2
    have sd' : (cells (j.readControl (pt j z (spot j D (k+1))) (date a q))).side (!D) = cellAt j z a D k q := by
      rw [sd,near_mate,spot_back]
      rfl
    exact ⟨⟨adj,by rw [sd',hc]; exact link⟩,by rw [sd',hc]; exact young k (by omega)⟩

/-- **A cell of a full row is lost only after fifteen dwells in which it was seen again and again beside a neighbour which was
not its sibling, or waited at the last age.** -/
theorem die (sites : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → Site j (pt j z k) a N) (iQ : i < j.s.Q) (late : 15*highN j.s ≤ n)
    (nN : n+1 ≤ N) (full : ∀ k, k < j.s.Q → ∀ q ≤ n, tArm j z a N D k q ∨ tMem j z a N D k q)
    (lost : ¬(tArm j z a N D i (n+1) ∨ tMem j z a N D i (n+1))) :
    ∃ m, m+15*highN j.s ≤ n ∧ ∀ q, m ≤ q → q+2*highN j.s ≤ n →
      ∃ u, q ≤ u ∧ u ≤ q+2*highN j.s ∧ ((i+1 < j.s.Q ∧ ¬tSib j z a D i u) ∨ (∃ k, k+1 = i ∧ ¬tSib j z a D k u) ∨
        (i+1 < j.s.Q ∧ tArm j z a N D i u ∧ tAge j z a D i u+1 = j.s.U ∧ tArm j z a N D (i+1) u ∧ tAge j z a D (i+1) u+1 ≠ j.s.U)) := by
  obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) iQ
  have S := sites _ k0 kQ
  have lv (q : ℕ) (qn : q ≤ n) : liveAt j z (spot j D i) (date a q) :=
    (full i iQ q qn).elim (fun x => x.2.2.live) (fun x => x.2.2.live)
  have gone : ¬aliveAt j (pt j z (spot j D i)) (date a (n+1)) := fun al => by
    have mx : mixedAt j z D (spot j D i) (date a n) := (full i iQ n le_rfl).elim (fun x => .inl x.2.2) (fun x => .inr x.2.2)
    rcases (R.watched.mixed_step nN k0 kQ mx al).1 with x|x
    · exact lost (.inl ⟨iQ,nN,x⟩)
    · exact lost (.inr ⟨iQ,nN,x⟩)
  have off : ∀ u, j.A.h (pt j z (spot j D i)) u = j.A.h (pt j z (spot j D i)) (date a n) →
      ¬Gap15.terminal (Control.actor (j.readControl (pt j z (spot j D i)) u).center) := by
    intro u e t
    have t' : Gap15.terminal (j.cell (j.A.h (pt j z (spot j D i)) u)).2.repair.toActor := t
    rw [e] at t'
    rcases t'.2 with dm|⟨g,_⟩
    · exact Bool.noConfusion ((Qt.plain i n iQ (by omega)).symm.trans dm)
    · rcases full i iQ n le_rfl with x|x
      · exact Kind.noConfusion ((show (cellAt j z a D i n).kind = .germ from g).symm.trans x.2.2.1)
      · exact Kind.noConfusion ((show (cellAt j z a D i n).kind = .germ from g).symm.trans x.2.2.1)
  have rt := ratio j.s
  have lp := low_pos j.s
  refine ⟨n-15*highN j.s,by omega,fun q mq qn => ?_⟩
  obtain ⟨u,qu,uq,ch⟩ := S.fate nN (m := n-15*highN j.s) (fun r _ y => lv r y) gone off mq qn (by omega)
  obtain ⟨r,qr,rq,_,st⟩ := grid_of (j := j) qu uq
  rw [read_same st] at ch
  exact ⟨r,qr,rq,R.lone V Qt iQ (by omega) (fun k kq => full k kq r (by omega)) ch⟩

end Row
end
end Gacs.Paper.SteadyBirth
