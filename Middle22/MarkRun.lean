module

public import Gacs.Paper.S17.DepthTrace
public import Gacs.Paper.S17.ClockContact
public import Gacs.Paper.Gap15.ActualGlue
public import Gacs.Paper.Control.Motion
public import Gacs.Paper.S17.DoomStone
public import Gacs.Paper.Frontier.Count

/-! The stored length of a run of marks, traced outward. Near the last age a mark is only inherited, so a cell whose
counter is n+1 in the outward direction was next to a marked member of the same row with counter n, at most one age
younger, less than two dwells before. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen Control
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {e : ℝ} {j : Stage p e} {x : ℤ} {a b t : Time} {dir : Bool} {n m : ℕ}

theorem put_doomDepth {s : Level} (d : Control.D s) (x : Decision) : (put d x).doomDepth = d.doomDepth := by
  unfold put; split <;> rfl

/-- A marked output at one of the last ages came from the same marked member, at most one age younger. -/
theorem mark_kept {i : Ten.Input (Control.S j.s)} {z : Control.D j.s} (f : Control.Follows i z)
    (mem : z.kind = .member) (flag : z.core.val.doomed = true) (close : j.s.U < z.core.val.age.val+400) :
    i.center.2.kind = .member ∧ i.center.2.core.val.addr = z.core.val.addr ∧
      i.center.2.core.val.doomed = true ∧ z.core.val.age.val ≤ i.center.2.core.val.age.val+1 := by
  have q := (stages j.s).1
  have big : j.s.stop + 4*j.s.Q = j.s.U := rfl
  have bottom : j.s.process ≤ j.s.stop := by unfold Level.stop Level.growing;omega
  have occ : z.kind.live := by rw [mem]; trivial
  by_cases blank : i.center.2.kind = .vac
  · exact False.elim (Kind.noConfusion ((f.fresh blank occ.1).1.symm.trans mem))
  by_cases asleep : i.center.2.kind = .latent
  · exfalso
    have h := f.head occ.1
    have live : (change i).kind = .member := f.kind.symm.trans mem
    have each {w : Edit j.s} (l : Control.Wake i w) (m : w.kind = .member)
        (head : z.repair.toHead = w.core.val.toHead) :
        False := by
      cases l with
      | hold => exact False.elim (Kind.noConfusion (asleep.symm.trans m))
      | member d q' _ _ =>
        have age := congrArg Head.age head
        change z.core.val.age = (i.side d).2.core.val.age at age
        have fate := congrArg Head.doomed head
        exact q'.1.2.2.2.2.2.1 ⟨animate_marked _ _ (fate.symm.trans flag),by
          have far : j.s.U-2*j.s.Q < (i.side d).2.core.val.age.val := by rw [age] at close; omega
          exact far⟩
      | expand d k addr _ v _ _ _ =>
        change k = .member at m
        rcases v with ⟨z,_⟩|⟨g,z,_⟩
        · exact False.elim (Kind.noConfusion (z.symm.trans m))
        cases g <;> exact False.elim (Kind.noConfusion (z.symm.trans m))
      | _ => cases m
    exact each (Control.change_latent i f.clean asleep) live h
  have life : i.center.2.kind.live := ⟨blank,asleep⟩
  have hd := f.head occ.1
  have fate := congrArg Head.doomed hd
  have mode := f.kind
  rcases (f.survivor life occ).2 with ⟨_,d⟩ | ⟨_,safe,d⟩
  · rw [d] at mode fate hd
    have orig : i.center.2.kind = .member := mode.symm.trans mem
    have age := ordinary_upper (j.unit_on f orig mem)
    change z.core.val.age.val ≤ (cells i).center.age.val+1 ∨
      Fifteen.reverseCut (cells i).center.age z.core.val.age at age
    change z.core.val.doomed = if Control.decision i then i.center.2.result.doomed else headDoom i at fate
    rcases age with age|⟨zero,_⟩
    · have notNow : ¬Control.decision i := by
        rintro ⟨eq,_⟩
        omega
      have stopped : ¬doomPhase j.s (cells i).center.age.val := by
        unfold doomPhase
        omega
      rw [ite_eq_right notNow] at fate
      exact ⟨orig,(congrArg Head.addr hd).symm,
        (Control.retained i stopped).symm.trans (headDoom_true i (fate.symm.trans flag)),age⟩
    have pos := (Seventeen.decision_room j.s).1
    have notNow : ¬Control.decision i := by
      rintro ⟨eq,_⟩
      omega
    have stopped : ¬doomPhase j.s (cells i).center.age.val := by
      unfold doomPhase
      omega
    rw [ite_eq_right notNow] at fate
    have clear : headDoom i = false := by
      unfold headDoom
      rw [ite_eq_right stopped,ite_eq_left (show i.center.2.kind = .member ∧
        ((cells i).center.age.val = 0 ∨ relief i ∨ cleared i) from ⟨orig,.inl zero⟩)]
    exact (Bool.false_ne_true (clear.symm.trans (fate.symm.trans flag))).elim
  rw [d] at fate
  exact (safe (.inl (fate.symm.trans flag))).elim

/-- One step outward along a stored run of marks. -/
theorem run_call {i : Ten.Input (Control.S j.s)} {z : Control.D j.s} (f : Control.Follows i z)
    (mem : z.kind = .member) (flag : z.core.val.doomed = true) (close : j.s.U < z.core.val.age.val+400)
    (out : if dir then center j.s ≤ z.core.val.addr.val else z.core.val.addr.val ≤ center j.s)
    (long : n+1 < (z.doomDepth dir).val) :
    i.adjacent dir = true ∧ (i.side dir).2.kind = .member ∧ (i.side dir).2.core.val.doomed = true ∧
      z.core.val.age.val ≤ (i.side dir).2.core.val.age.val+2 ∧
      (i.side dir).2.core.val.addr.val = z.core.val.addr.val + sign dir ∧
      n < ((i.side dir).2.doomDepth dir).val := by
  obtain ⟨here,site,_,age⟩ := mark_kept f mem flag close
  obtain ⟨x,eq⟩ := f.on (by rw [mem]; decide)
  have count' : z.doomDepth dir = Control.fieldCount i Control.doomTrack dir := by
    rw [eq,put_doomDepth]; rfl
  rw [count'] at long
  unfold Control.fieldCount at long
  dsimp only at long
  split at long
  case isFalse => exact absurd long (by unfold Thirteen.count healSpan delta; simp)
  rename_i ok
  obtain ⟨⟨⟨⟨adj,sib⟩,inside⟩,_,peer⟩,same⟩ := ok
  have mark : (i.side dir).2.core.val.doomed = true := by
    obtain ⟨_,_,on,_⟩ := mark_kept f mem flag close
    exact same.symm.trans on
  let c : Cell j.s := (Control.cells i).center
  let y : Cell j.s := (Control.cells i).side dir
  have link : siblings c y dir := sib
  have mc : c.kind = .member := here
  have my : y.kind = .member := peer
  have lc : Twelve.legal c.toHead := Control.legal_actor i.center
  have ly : Twelve.legal y.toHead := Control.legal_actor (i.side dir)
  have ic : innerAddr j.s c.addr.val := by simpa only [Twelve.legal,mc] using lc
  have iy : innerAddr j.s y.addr.val := by simpa only [Twelve.legal,my] using ly
  have next : y.addr.val = c.addr.val + sign dir := by
    rcases link.2.2.1 with work|cross
    · exact work.2.1
    have eq := cross.address
    have i₁ : index c.toHead = c.addr.val := Int.emod_eq_of_lt ic.1 ic.2
    have i₂ : index y.toHead = y.addr.val := Int.emod_eq_of_lt iy.1 iy.2
    rwa [i₁,i₂] at eq
  have place : c.addr.val = z.core.val.addr.val := congrArg (fun a => a.val) site
  have q := (stages j.s).1
  have big : j.s.stop + 4*j.s.Q = j.s.U := rfl
  have older : z.core.val.age.val ≤ c.age.val+1 := age
  have times : common c y ∨ straddle c y :=
    link.2.2.1.elim (fun h => .inl h.1) (fun h => .inr h.crossing)
  have closer : ¬Thirteen.ahead y c := by
    unfold Thirteen.ahead centerDist
    rw [next,place]
    cases dir
    · simp only [Bool.false_eq_true,ite_false] at out
      simp only [sign,Bool.false_eq_true,ite_false]
      rw [abs_of_nonpos (by omega),abs_of_nonpos (by omega)]
      omega
    simp only [ite_true] at out
    simp only [sign,ite_true]
    rw [abs_of_nonneg (by omega),abs_of_nonneg (by omega)]
    omega
  refine ⟨adj,peer,mark,?_,by change y.addr.val = _; rw [next,place],?_⟩
  · change z.core.val.age.val ≤ y.age.val+2
    rcases times with (⟨_,l⟩|⟨bad,_⟩)|(⟨_,l⟩|⟨bad,_⟩)
    · have := l.2; omega
    · exact (closer bad).elim
    · have := l.1; omega
    exact (closer bad).elim
  change n+1 < min healSpan (max 1 ((i.side dir).2.doomDepth dir).val.succ) at long
  omega

/-- The same step on the history. -/
theorem run_step (seen : viewed j.A x t) (warm : j.A.M.P.upper ≤ t) (mem : member j.A x t)
    (flag : (j.data x t).core.val.doomed = true) (close : j.s.U < (j.data x t).core.val.age.val+400)
    (out : if dir then center j.s ≤ (j.data x t).core.val.addr.val else (j.data x t).core.val.addr.val ≤ center j.s)
    (long : n+1 < ((j.data x t).doomDepth dir).val) :
    ∃ u, u < t ∧ t < u+2*j.A.M.P.upper ∧ member j.A (Gap15.near j.A x dir) u ∧
      (j.data (Gap15.near j.A x dir) u).core.val.doomed = true ∧
      (j.data x t).core.val.age.val ≤ (j.data (Gap15.near j.A x dir) u).core.val.age.val+2 ∧
      (j.data (Gap15.near j.A x dir) u).core.val.addr.val = (j.data x t).core.val.addr.val + sign dir ∧
      n < ((j.data (Gap15.near j.A x dir) u).doomDepth dir).val := by
  have live : (atCell j.A ⟨x,t⟩).kind.live := by
    change (j.A.F (j.A.h x t)).kind.live
    rw [show (j.A.F (j.A.h x t)).kind = .member from mem]; trivial
  obtain ⟨u,ut,tu,made,_⟩ := reads_back j.ground seen live warm
  have f : Control.Follows (j.readControl x u) (j.data x t) := j.physical (atTime j.h u) x _ made
  obtain ⟨adj,peer,mark,age,site,deep⟩ := run_call f mem flag close out long
  have near₀ : (j.readControl x u).side dir = j.cell (j.A.h (Gap15.near j.A x dir) u) := by
    change (j.take (ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.A.h u) x))).side dir = _
    change (ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.A.h u) x)).adjacent dir = true at adj
    refine congrArg j.cell ?_
    simp only [ports] at adj ⊢
    split at adj
    · rename_i h
      split
      · exact Gap15.contactSite (A:=j.A) (x:=x) (t:=u) (j:=dir) adj
      rename_i no
      exact absurd h.2 no
    contradiction
  rw [near₀] at peer mark age site deep
  exact ⟨u,ut,tu,peer,mark,age,site,deep⟩

/-- Along n steps outward the run reaches a marked member at one of the last ages. -/
theorem run_far (n : ℕ) {x : ℤ} {t : Time} (room : n ≤ 42)
    (seen : ∀ m < n, ∀ u, t ≤ u+m*(2*j.A.M.P.upper) → u ≤ t → viewed j.A (x+(m:ℤ)*(sign dir*j.A.M.B)) u)
    (warm : (n+1)*(2*j.A.M.P.upper) ≤ t) (mem : member j.A x t)
    (flag : (j.data x t).core.val.doomed = true) (close : j.s.U+2*n < (j.data x t).core.val.age.val+400)
    (out : if dir then center j.s ≤ (j.data x t).core.val.addr.val else (j.data x t).core.val.addr.val ≤ center j.s)
    (long : n < ((j.data x t).doomDepth dir).val) :
    ∃ u, u ≤ t ∧ t ≤ u+n*(2*j.A.M.P.upper) ∧ member j.A (x+(n:ℤ)*(sign dir*j.A.M.B)) u ∧
      (j.data x t).core.val.age.val ≤ (j.data (x+(n:ℤ)*(sign dir*j.A.M.B)) u).core.val.age.val+2*n ∧
      (j.data (x+(n:ℤ)*(sign dir*j.A.M.B)) u).core.val.addr.val = (j.data x t).core.val.addr.val+n*sign dir ∧
      (j.data (x+(n:ℤ)*(sign dir*j.A.M.B)) u).core.val.doomed = true := by
  induction n generalizing x t with
  | zero => exact ⟨t,le_rfl,by simp,by simpa using mem,by simp,by simp,by simpa using flag⟩
  | succ n ih =>
    have pos : (0:Time) ≤ 2*j.A.M.P.upper := zero_le
    have w₀ : j.A.M.P.upper ≤ t := by
      refine le_trans ?_ warm
      calc j.A.M.P.upper ≤ 1*(2*j.A.M.P.upper) := by rw [one_mul,two_mul]; exact le_self_add
        _ ≤ _ := mul_le_mul_of_nonneg_right le_add_self pos
    have s₀ : viewed j.A x t := by
      have := seen 0 (Nat.succ_pos n) t (by simp) le_rfl
      simpa using this
    obtain ⟨u,ut,tu,m₁,f₁,a₁,p₁,l₁⟩ := run_step s₀ w₀ mem flag (by omega) out long
    have site : Gap15.near j.A x dir = x+sign dir*j.A.M.B := by
      cases dir <;> simp [Gap15.near,Ten.shift,sign] <;> ring
    have eq (m : ℕ) : Gap15.near j.A x dir+(m:ℤ)*(sign dir*j.A.M.B) =
        x+((m+1:ℕ):ℤ)*(sign dir*j.A.M.B) := by
      rw [site]; push_cast; ring
    obtain ⟨w,wu,uw,mw,aw,sw,dw⟩ := ih (x:=Gap15.near j.A x dir) (t:=u) (by omega)
      (fun m hm y uy yu => by
        rw [eq m]
        refine seen (m+1) (by omega) y ?_ (yu.trans ut.le)
        rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
        exact tu.le.trans (add_le_add_left uy _))
      (by
        have h := warm.trans tu.le
        rw [Nat.cast_succ,add_mul (a:=((n:Time)+1)),one_mul] at h
        exact le_of_add_le_add_right h)
      m₁ f₁ (by omega)
      (by
        rw [p₁]
        cases dir
        · simp only [Bool.false_eq_true,ite_false,sign] at out ⊢; omega
        simp only [ite_true,sign] at out ⊢; omega) l₁
    rw [eq n] at mw aw sw dw
    refine ⟨w,wu.trans ut.le,?_,mw,by omega,by rw [sw,p₁]; push_cast; ring,dw⟩
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
    exact tu.le.trans (add_le_add_left uw _)

end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.run_far
