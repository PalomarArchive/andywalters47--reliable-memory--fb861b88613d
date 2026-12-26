module

public import Gacs.Paper.S17.FenceFront
public import Gacs.Paper.S17.ScarAge
public import Gacs.Paper.S17.Ridge
public import Gacs.Paper.S17.LaneDrift
public import Gacs.Paper.Gap15.ClockBodyDrift
public import Middle22.MarkRun
public import Finish.RowOn

/-! A recipient in a staying row never waits for the member on its far side. Such a member would stand in front of a
full run of marks near the last age, and the run would reach a lip of the opening. The lips are young. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i k n : ℕ} {a b t v w T : Time} {r : Rims j.s} {dir : Bool}

/-- The port on one side shows the letter one body away. -/
theorem side_letter (h : (localView j.portal j.h x t).adjacent dir = true) :
    (localView j.portal j.h x t).side dir = j.portal.repair (j.h (Gap15.near j.A x dir) t) := by
  change j.portal.repair ((ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.h t) x)).side dir) = _
  change (ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.A.h t) x)).adjacent dir = true at h
  refine congrArg j.portal.repair ?_
  simp only [ports] at h ⊢
  split at h
  · rename_i ok
    split
    · exact Gap15.contactSite (A:=j.A) (x:=x) (t:=t) (j:=dir) h
    rename_i no
    exact absurd ok.2 no
  contradiction

theorem near_shift (x : ℤ) (dir : Bool) : Gap15.near j.A x dir = x+sign dir*j.A.M.B := by
  cases dir
  · simp [Gap15.near,Ten.shift,sign,sub_eq_add_neg]
  simp [Gap15.near,Ten.shift,sign]

/-- What a waiting recipient sees on its far side. -/
theorem barred_far (h : barred (localView j.portal j.h x t) (!dir)) :
    member j.A (x+sign dir*j.A.M.B) t ∧ (j.data (x+sign dir*j.A.M.B) t).core.val.doomed = true ∧
      j.s.U < (j.data (x+sign dir*j.A.M.B) t).core.val.age.val+50 ∧
      (if dir then center j.s ≤ (j.data (x+sign dir*j.A.M.B) t).core.val.addr.val
        else (j.data (x+sign dir*j.A.M.B) t).core.val.addr.val ≤ center j.s) ∧
      innerAddr j.s ((j.data (x+sign dir*j.A.M.B) t).core.val.addr.val-2*sign dir) ∧
      ((j.data (x+sign dir*j.A.M.B) t).doomDepth dir).val = healSpan := by
  unfold barred at h
  rw [Bool.not_not] at h
  obtain ⟨_,adj,donor,mem,mark,late,way,place,run⟩ := h
  have legal : innerAddr j.s ((localView j.portal j.h x t).side (!dir)).addr.val := by
    have := Control.legal_actor (j.cell ((ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.h t) x)).side (!dir)))
    unfold Twelve.legal at this
    change ((j.cell ((ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.h t) x)).side (!dir))).2.kind) = .member at donor
    simp only [show ((Control.actor (j.cell ((ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.h t) x)).side
      (!dir)))).toHead).kind = .member from donor] at this
    exact this
  rw [place] at legal
  rw [side_letter adj,near_shift] at mem mark late way run legal
  refine ⟨mem,mark,late,?_,?_,run⟩
  · cases dir <;> exact way
  have turn : 2*sign (!dir) = -(2*sign dir) := by cases dir <;> rfl
  rw [turn,←sub_eq_add_neg] at legal
  exact legal

/-- The run of marks behind that member, traced outward. -/
theorem barred_run (h : barred (localView j.portal j.h x t) (!dir)) (room : n ≤ 42)
    (seen : ∀ m < n, ∀ u, t ≤ u+m*(2*j.A.M.P.upper) → u ≤ t →
      viewed j.A (x+((m+1:ℕ):ℤ)*(sign dir*j.A.M.B)) u)
    (warm : (n+1)*(2*j.A.M.P.upper) ≤ t) :
    ∃ u, u ≤ t ∧ t ≤ u+n*(2*j.A.M.P.upper) ∧ member j.A (x+((n+1:ℕ):ℤ)*(sign dir*j.A.M.B)) u ∧
      j.s.U < (j.data (x+((n+1:ℕ):ℤ)*(sign dir*j.A.M.B)) u).core.val.age.val+50+2*n ∧
      (j.data (x+((n+1:ℕ):ℤ)*(sign dir*j.A.M.B)) u).core.val.addr.val =
        (j.data (x+sign dir*j.A.M.B) t).core.val.addr.val+n*sign dir ∧
      (j.data (x+((n+1:ℕ):ℤ)*(sign dir*j.A.M.B)) u).core.val.doomed = true := by
  obtain ⟨mem,mark,late,way,_,run⟩ := barred_far h
  have eq (m : ℕ) : x+sign dir*j.A.M.B+(m:ℤ)*(sign dir*j.A.M.B) = x+((m+1:ℕ):ℤ)*(sign dir*j.A.M.B) := by
    push_cast; ring
  obtain ⟨u,ut,tu,live,age,site,hot⟩ := run_far (j:=j) (dir:=dir) n room (x:=x+sign dir*j.A.M.B) (t:=t)
    (fun m hm u hu uv => by rw [eq m]; exact seen m hm u hu uv) warm mem mark (by omega) way
    (by rw [run]; unfold healSpan delta; omega)
  rw [eq n] at live age site hot
  exact ⟨u,ut,tu,live,by omega,site,hot⟩

namespace RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
variable {e : j.RecoveryWindow}

/-- Over the whole budget an exterior clock stays 4Q short of the last tick of the window. -/
theorem Urgent.lip_young (q : e.Urgent i v a b) (cover : e.contained r) (ext : flank (j:=j) r k)
    (date : w ∈ Set.Icc a e.v) (short : w ≤ v+60000000*j.s.high) (seen : e.planted r a w) :
    (stateRow j.r j.h e.y w k).age.on + 4*j.s.Q < j.s.U := by
  rcases le_total w b with pre|late
  · have age := q.initial_age ⟨date.1,pre⟩ ext.1
    omega
  let y := Nineteen.place j.s e.y k
  have ab := (q.live ext.1 (cover _ ext.1 ext.2).2.1).first
  have all := q.standing cover ext date seen
  have run : MemberRun j.A y b w :=
    ⟨j.ground,late,fun _ h => all.live _ ⟨ab.trans h.1,h.2⟩,
      fun _ h => all.tests _ ⟨ab.trans h.1,h.2⟩⟩
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite y y run.first
  have room : w ≤ b+((60000020:ℕ):Time)*j.s.high := by
    refine short.trans ((add_le_add_left q.land.room _).trans (le_of_eq ?_))
    push_cast
    ring
  have ticks : g.n ≤ 2*60000020+2 := j.grid_span run g room
  let age (i : ℕ) := (j.A.F (j.h y (g.date i))).age
  have up (i : ℕ) (l : i ≤ g.n) : (age i).on ≤ (age 0).on+i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have prev := ih (Nat.le_of_succ_le l)
      have m : |offset (age i) (age (i+1))| ≤ 1 := j.pin_step run g l
      have lt : (age (i+1)).on < j.s.U-1 :=
        (seen _ ext _ ⟨ab.trans (g.point l).1,(g.point l).2.1⟩).2
      have h := (on_upper m).resolve_right (fun q => lt.ne q.2)
      omega
  have fin : (stateRow j.r j.h e.y w k).age.on ≤ (stateRow j.r j.h e.y b k).age.on+g.n := by
    have := up g.n le_rfl
    dsimp only [age] at this
    rw [g.last,g.first] at this
    exact this
  have start := q.initial_age ⟨le_self_add.trans q.land.near.le,le_rfl⟩ ext.1
  have size := q.core.size
  omega

/-- Between two lips no recipient waits for its far side. -/
theorem Urgent.lip_free (q : e.Urgent i v a b) (cover : e.contained r) (l : 0 < r.L) (rr : r.R < j.s.Q)
    (lk : r.L ≤ k) (kr : k < r.R) (seen : e.planted r a T) (start : v+200*j.s.high ≤ t) (tT : t ≤ T)
    (last : T ≤ v+60000000*j.s.high) :
    ¬barred (localView j.portal j.h (Seventeen.baseAt j.A e.y k) t) (!dir) := by
  intro h
  have thin := r.middle l rr
  unfold delta at thin
  have size := q.core.size
  have pos : (0:Time) ≤ j.s.high := zero_le
  obtain ⟨n,small,m,on,out,site⟩ : ∃ n, n ≤ 21 ∧ ∃ m, m < j.s.Q ∧ (m < r.L ∨ r.R ≤ m) ∧
      ∀ l ≤ n, ∃ o, o < j.s.Q ∧ Seventeen.baseAt j.A e.y k+((l+1:ℕ):ℤ)*(sign dir*j.A.M.B) =
        Seventeen.baseAt j.A e.y o ∧ (l = n → o = m) := by
    cases dir
    · refine ⟨k-r.L,by omega,r.L-1,by omega,.inl (by omega),fun l hl => ⟨k-(l+1),by omega,?_,by omega⟩⟩
      simp only [Seventeen.baseAt,sign,Bool.false_eq_true,ite_false]
      rw [Nat.cast_sub (by omega)]; ring
    refine ⟨r.R-(k+1),by omega,r.R,rr,.inr le_rfl,fun l hl => ⟨k+(l+1),by omega,?_,by omega⟩⟩
    simp only [Seventeen.baseAt,sign,ite_true]
    push_cast; ring
  have span : (n:Time)*(2*j.A.M.P.upper) ≤ 42*j.s.high := by
    have : (n:Time) ≤ 21 := by exact_mod_cast small
    calc (n:Time)*(2*j.A.M.P.upper) ≤ 21*(2*j.A.M.P.upper) := mul_le_mul_of_nonneg_right this zero_le
      _ = 42*j.s.high := by change 21*(2*j.s.high) = _; ring
  have early (u : Time) (tu : t ≤ u+42*j.s.high) : v+20*j.s.high ≤ u := by
    refine le_of_add_le_add_right (a:=42*j.s.high) (le_trans ?_ tu)
    refine le_trans ?_ start
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) pos) _
  have after : 2*j.A.M.P.upper ≤ v+20*j.s.high :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 20) zero_le) le_add_self
  obtain ⟨u,ut,tu,_,age,_,hot⟩ := barred_run (n:=n) h (by omega) (fun l hl u hu ut => by
      obtain ⟨o,oQ,eq,-⟩ := site l hl.le
      rw [eq]
      have near₀ : t ≤ u+42*j.s.high := by
        refine hu.trans (add_le_add_right (le_trans (mul_le_mul_of_nonneg_right ?_ zero_le) span) _)
        exact_mod_cast hl.le
      refine (e.healing_area q.hit q.room).viewAt after ?_ ⟨early u near₀,(ut.trans tT).trans last⟩
      have unit : (0:ℤ) ≤ j.M.B := by positivity
      have low : 0 ≤ (o:ℤ)*j.M.B := by positivity
      have high : (o:ℤ)*j.M.B ≤ (j.s.Q:ℤ)*j.M.B := mul_le_mul_of_nonneg_right (by exact_mod_cast oQ.le) unit
      change e.y-2*(j.M.B:ℤ) ≤ e.y+(o:ℤ)*j.M.B ∧ e.y+(o:ℤ)*j.M.B ≤ e.y+((j.s.Q:ℤ)+2)*j.M.B
      rw [add_mul]
      omega)
    (by
      have : ((n:Time)+1)*(2*j.A.M.P.upper) ≤ 200*j.s.high := by
        rw [add_mul,one_mul]
        refine (add_le_add_left span _).trans (le_trans (le_of_eq (?_ : _ = 44*j.s.high))
          (mul_le_mul_of_nonneg_right (by norm_num) pos))
        change 42*j.s.high+2*j.s.high = _
        ring
      exact this.trans (le_add_self.trans start))
  obtain ⟨o,-,eq,om⟩ := site n le_rfl
  rw [eq,om rfl] at age hot
  have near₀ : t ≤ u+42*j.s.high := tu.trans (add_le_add_right span _)
  have cu : a ≤ u := (le_self_add.trans (q.land.near.le.trans q.land.drySide.le)).trans
    (le_self_add.trans (early u near₀))
  have stop : u ≤ v+60000000*j.s.high := (ut.trans tT).trans last
  have young := q.lip_young cover ⟨on,out⟩ ⟨cu,stop.trans q.room.le⟩ stop
    (fun k' o' x h => seen k' o' x ⟨h.1,h.2.trans (ut.trans tT)⟩)
  rcases q.quiet m on (cover m on out).2.1 u ⟨cu,stop.trans q.room.le⟩
    (q.standing cover ⟨on,out⟩ ⟨cu,stop.trans q.room.le⟩
      (fun k' o' x h => seen k' o' x ⟨h.1,h.2.trans (ut.trans tT)⟩)) with still|⟨_,pale⟩
  swap
  · exact Bool.false_ne_true (pale.symm.trans hot)
  rw [on_still still] at young
  change (j.data (Seventeen.baseAt j.A e.y m) u).core.val.age.val+4*j.s.Q < j.s.U at young
  omega

/-- The crossing of an inner opening never waits. -/
theorem Urgent.unbarred_front {u : Time} (q : e.Urgent i v a b) (cover : e.contained r) (l : 0 < r.L)
    (rr : r.R < j.s.Q) (later : v ≤ u) (last : j.warmEnd u r ≤ v+60000000*j.s.high)
    (seen : e.planted r a (j.warmEnd u r)) : e.unbarred r u := by
  intro k h _ x t lo hi _
  obtain ⟨start,paid⟩ := service_time (u:=u) h
  have ok := r.motion h
  refine q.lip_free cover l rr ok.1 ok.2.1 seen ?_ (hi.trans paid) last
  refine le_trans ?_ (start.trans lo)
  change v+200*j.s.high ≤ u+5700*j.s.high
  exact add_le_add later (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
end RecoveryWindow

end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.unbarred_front
