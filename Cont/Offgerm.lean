module

public import Cont.Germline
public import Cont.Afterhit

/-! **A germ cell off the centre makes no claim.** At the last age it dies. So a bare base stays bare although such cells stand on it. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k l : ℤ} {a N n m h : ℕ} {u w t : Time}

/-- An aimed cell at the last age which becomes a claim: no germ cell off the centre. -/
def ripeAt (j : Stage p d) (z k : ℤ) (t : Time) : Prop :=
  aimed j z k t ∧ ageOf j (pt j z k) t = j.s.U-1 ∧
    (seedAt j (pt j z k) t → 0 ≤ rawAt j (pt j z k) t ∧ rawAt j (pt j z k) t < j.s.Q)

/-- A cell which is not ripe does not become a claim. -/
theorem no_finish_ripe (r : PhysicalRead j.A (pt j z k) u w) (c : ¬ripeAt j z k u) (old : ¬member j.A (pt j z k) u)
    (new : claim j z k w) : (j.A.F (j.A.h (pt j z k) u)).kind = .latent := by
  by_cases q : seedAt j (pt j z k) u ∧ ¬(0 ≤ rawAt j (pt j z k) u ∧ rawAt j (pt j z k) u < j.s.Q)
  · exfalso
    have f := j.physical (atTime j.A.h u) (pt j z k) _ r.called
    have kd : (j.A.F (j.A.h (pt j z k) u)).kind = .germ := q.1
    have live : (j.A.F (j.A.h (pt j z k) u)).kind.live := by
      rw [kd]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
    have nl : (j.A.F (j.A.h (pt j z k) w)).kind.live := by
      rw [show (j.A.F (j.A.h (pt j z k) w)).kind = .member from new.1]; trivial
    rcases (f.survivor live nl).2 with ⟨no,eq⟩|⟨e,te,eq⟩
    · have head := congrArg Head.kind (f.head nl.1)
      rw [eq] at head
      exact old (head.symm.trans new.1)
    · refine te (.inr ⟨kd,?_⟩)
      exact q.2
  · refine no_finish r (fun on => ?_) old new
    have lt : (j.A.F (j.A.h (pt j z k) u)).age.val < j.s.U := (j.data (pt j z k) u).repair.age.isLt
    have ne : (j.A.F (j.A.h (pt j z k) u)).age.val ≠ j.s.U-1 := fun e => c ⟨on,e,fun s => by_contra fun g => q ⟨s,g⟩⟩
    omega

/-- As `Site.newborn`. A cell at the last age is allowed when it is a germ cell off the centre. -/
theorem Site.newborn_ripe (S : Site j (pt j z k) a N) (cd : ¬ripeAt j z k (date a n))
    (nN : n+1 ≤ N) (old : ¬claim j z k (date a n)) (new : claim j z k (date a (n+1))) (warm : highN j.s ≤ n+1) :
    ∃ u dir, u+lagN j.s ≤ n+1 ∧ claim j z (mate k dir) (date a u) := by
  have ch : j.A.h (pt j z k) (date a (n+1)) ≠ j.A.h (pt j z k) (date a n) := fun e => old (by
    unfold claim member Stage.markAt at new ⊢; rw [← e]; exact new)
  have nl : (j.A.F (j.A.h (pt j z k) (date a (n+1)))).kind.live := by
    rw [show (j.A.F (j.A.h (pt j z k) (date a (n+1)))).kind = .member from new.1]; trivial
  obtain ⟨u,r,same,lag⟩ := S.follows_lag nN ch nl
  obtain ⟨_,fl,fh,_,_⟩ := PhysicalRead.floor (c := a+(n+1)) r lag
  have row : ∀ y, j.A.h y u = j.A.h y ((⌊u⌋₊:ℕ):Time) := fun y => floor_state y u
  obtain ⟨q,hq⟩ : ∃ q, ⌊u⌋₊ = a+q := ⟨⌊u⌋₊-a,by omega⟩
  have f := j.physical (atTime j.A.h u) (pt j z k) _ r.called
  have dark : ¬member j.A (pt j z k) u := by
    intro mem
    apply old
    have live : (j.A.F (j.A.h (pt j z k) u)).kind.live := by
      rw [show (j.A.F (j.A.h (pt j z k) u)).kind = .member from mem]; trivial
    have cl : claim j z k u := by
      refine ⟨mem,?_⟩
      have hd := f.head nl.1
      rcases (f.survivor live nl).2 with ⟨no,eq⟩|⟨e,_,eq⟩
      · rw [eq] at hd
        have := congrArg (fun q : Head _ => (q.addr:ℤ)) hd
        exact this.symm.trans new.2
      · rw [eq] at hd
        have fin : rawAt j (pt j z k) u%(j.s.Q:ℤ) = k := by
          have := congrArg (fun q : Head _ => (q.addr:ℤ)) hd
          exact this.symm.trans new.2
        obtain ⟨r0,rQ⟩ := member_range mem
        change rawAt j (pt j z k) u = k
        rwa [Int.emod_eq_of_lt r0 rQ] at fin
    unfold claim member Stage.markAt at cl ⊢
    rwa [same] at cl
  have latent := no_finish_ripe r (fun h => cd (by
    have e : j.data (pt j z k) u = j.data (pt j z k) (date a n) := congrArg (fun x => (j.cell x).2) same
    unfold ripeAt aimed arm rawAt ageOf seedAt atCell at h ⊢
    dsimp only at h ⊢
    rwa [same,e] at h)) dark new
  have inactive : ¬(atCell j.A ⟨pt j z k,u⟩).kind.live := by
    change ¬(j.A.F (j.A.h (pt j z k) u)).kind.live
    rw [latent]; decide
  have held : Gap15.holdsUntil j.A (pt j z k) u (date a (n+1)) := fun _ h => r.held _ h.1 h.2
  have m₀ : (atCell j.A ⟨pt j z k,date a (n+1)⟩).kind = .member := new.1
  obtain ⟨dir,g⟩ := ((j.table S.fund).inward r.called held inactive nl (Or.inr m₀)).resolve_left (by simp [m₀])
  obtain ⟨_,mem,_,addr⟩ := donor_of S.fund g new.1
  unfold member at mem
  rw [near_mate,row,hq] at mem addr
  refine ⟨q,dir,by omega,mem,addr.trans ?_⟩
  have ck : (j.A.F (j.A.h (pt j z k) (date a (n+1)))).addr.val = k := new.2
  rw [ck]
  cases dir <;> simp only [mate,sign,Bool.false_eq_true,ite_false,ite_true]
  ring

/-- **A bare base stays bare** up to the first ripe cell. -/
theorem Rowsites.bare_ripe (R : Rowsites j z a N) (no : ∀ i ≤ N, ∀ k : ℤ, 0 ≤ k → k < j.s.Q → ¬ripeAt j z k (date a i))
    (start : ∀ i ≤ highN j.s, bare j z (date a i)) : ∀ n ≤ N, bare j z (date a n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro nN k c
    have r := claim_range c
    rcases Nat.lt_or_ge (highN j.s) n with q|q
    swap
    · exact start n q k c
    obtain ⟨n',rfl⟩ : ∃ n', n = n'+1 := ⟨n-1,by omega⟩
    obtain ⟨u,dir,lag,don⟩ := (R k r.1 r.2).newborn_ripe (no n' (by omega) k r.1 r.2) nN
      (ih n' (by omega) (by omega) k) c (by omega)
    have pos := lag_pos j.s
    exact ih u (by omega) (by omega) _ don

/-- **All cells at the last age are of one sort.** Two hot dates of one strip: if one cell is a germ cell off the centre, no cell is ripe. -/
theorem Rowsites.off_all (R : Rowsites j z a N) (short : N ≤ 1300000000000*(j.s.Q*highN j.s)) (hN : h ≤ N) (nN : n ≤ N)
    (on : aimed j z k (date a h)) (last : ageOf j (pt j z k) (date a h) = j.s.U-1) (k0 : 0 ≤ k) (kQ : k < j.s.Q)
    (sd : seedAt j (pt j z k) (date a h)) (off : ¬(0 ≤ rawAt j (pt j z k) (date a h) ∧ rawAt j (pt j z k) (date a h) < j.s.Q))
    (lh : 533*(j.s.Q*highN j.s) ≤ h) (ln : 533*(j.s.Q*highN j.s) ≤ n) (l0 : 0 ≤ l) (lQ : l < j.s.Q) : ¬ripeAt j z l (date a n) := by
  rintro ⟨on',last',good⟩
  obtain ⟨_,ra,kd,_⟩ := R.line short hN on (by omega) k0 kQ l0 lQ (m := 0) (by omega)
  obtain ⟨_,ra',kd',_⟩ := R.line short nN on' (by omega) l0 lQ l0 lQ (m := 0) (by omega)
  have g := good (kd'.mpr (kd.mp sd))
  have e1 := on.2
  have e2 := on'.2
  rw [Int.emod_eq_of_lt g.1 g.2] at e2
  apply off
  constructor <;> omega

end
end Gacs.Paper.SteadyBirth
