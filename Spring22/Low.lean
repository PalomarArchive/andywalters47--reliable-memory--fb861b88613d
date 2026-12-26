module

public import Spring22.Pin

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Spring
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.FinishSpan Gap15 Splice
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {o : ℤ} {a b u v : Time} {i k : ℕ}


theorem low (strip : j.Intact o a b)
    (stop : b = clockDate j.s a (sweepCost j.s+8))
    (on : k < j.s.Q) (small : 4*Phase.phase j (pitch j o k) a+48 ≤ j.s.Q) :
    ∃ u, a ≤ u ∧ u+4*j.s.high ≤ b ∧
      ∀ w ∈ Set.Icc u (u+4*j.s.high), members j.r j.h o w ∧ lowRow j.r j.h o w := by
  let A := (stateRow j.r j.h o a k).age
  have young : 4*min A.val (j.s.U-A.val)+48 ≤ j.s.Q := small
  have room := Assembly.receiver.room g
  have hi := split_room j.s room
  have q := (stages j.s).1
  have middle : j.s.Q/2 < j.s.Q := by omega
  let last := clockDate j.s a (sweepCost j.s+4)
  have last₀ : a ≤ last := le_self_add
  have last₁ : last+4*j.s.high = b := by
    unfold last
    rw [stop]; unfold clockDate; push_cast; ring
  have ab := last₀.trans (le_self_add.trans last₁.le)
  have row := (strip.held a ⟨le_rfl,ab⟩).1
  have edge (i : ℕ) (fi : i < j.s.Q) :
      Stage.edgeAge (5002*j.s.Q) (stateRow j.r j.h o a i).age := by
    let c := stateRow j.r j.h o a
    have left (d n : ℕ) (fd : d < j.s.Q) (h : Stage.edgeAge n (c d).age) :
        Stage.edgeAge (n+d) (c 0).age := by
      induction d generalizing n with
      | zero => exact h
      | succ d ih =>
        rw [show n+d.succ = (n+1)+d by omega]
        exact ih (n+1) (by omega) (edge_next (Thirteen.swap _ _ _ (row.1.2 _ fd)) h)
    have right : Stage.edgeAge (5000*j.s.Q+k+i) (c i).age := by
      induction i with
      | zero =>
        apply left k _ on
        change A.val ≤ 5000*j.s.Q ∨ j.s.U ≤ A.val+5000*j.s.Q
        omega
      | succ i ih => exact edge_next (row.1.2 _ fi) (ih (by omega))
    change Stage.edgeAge _ (c i).age
    unfold Stage.edgeAge at *
    omega
  have run (n) (site : n < j.s.Q) {s t : Time}
      (l : a ≤ s) (h : s ≤ t) (endAt : t ≤ b) : MemberRun j.A (Nineteen.place j.s o n) s t :=
    ⟨j.ground,h,fun _ d => ((strip.held _ ⟨l.trans d.1,d.2.trans endAt⟩).2 n site).2,
      fun _ d => strip.safe n site _ ⟨l.trans d.1,d.2.trans endAt⟩⟩
  let P (t : Time) := ∀ w ∈ Set.Icc t b, ∀ i < j.s.Q, FinishSpan.youngAt j o w i
  have late : P last := by
    intro t ht i site
    have lt : clockDate j.s a (sweepCost j.s) < last := by
      unfold last
      rw [← clockDate_add]
      have pos := Damage.positive j.s
      exact lt_add_of_pos_right _ (by positivity)
    exact j.swept (Damage.funds j) strip edge ht.2 (lt.trans_le ht.1) (ht.2.trans stop.le) site
  have pick : ∃ u, a ≤ u ∧ u ≤ last ∧ P u ∧
      ∃ i < j.s.Q, 4*(stateRow j.r j.h o u i).age.val+48 ≤ j.s.Q := by
    by_cases early : P a
    · refine ⟨a,le_rfl,last₀,early,k,on,?_⟩
      have current : A.val < newRange j.s := early a ⟨le_rfl,ab⟩ k on
      change 4*A.val+48 ≤ j.s.Q
      omega
    have stable : ∀ u v, a ≤ u → u ≤ v → v ≤ last → ⌊u⌋₊ = ⌊v⌋₊ → P v → P u := by
      intro u v _ _ endAt eq next w h i f
      rcases le_total v w with l|l
      · exact next w ⟨l,h.2⟩ i f
      have e : ⌊w⌋₊ = ⌊v⌋₊ := le_antisymm (Nat.floor_mono l)
        (eq.ge.trans (Nat.floor_mono h.1))
      exact (young_grid e).mpr (next v ⟨le_rfl,endAt.trans (le_self_add.trans last₁.le)⟩ i f)
    obtain ⟨u,v,au,d,vt,p,wait⟩ := FinishSpan.entry early late last₀ stable
    have vb := vt.trans (le_self_add.trans last₁.le)
    have no : ¬P u := wait u ⟨au,d.1⟩
    unfold P at no
    push Not at no
    obtain ⟨w,hw,i,site,f⟩ := no
    have lt : w < v := lt_of_not_ge (fun z => f (p w ⟨z,hw.2⟩ i site))
    have old := mt (young_grid (j:=j) (o:=o) (n:=i) (d.2 w ⟨hw.1,lt⟩)).mpr f
    have new := p v ⟨le_rfl,vb⟩ i site
    let x := Nineteen.place j.s o i
    have jump : j.h x v ≠ j.h x u := by
      intro eq
      apply old
      unfold FinishSpan.youngAt stateRow at *
      rw [← show j.h (Nineteen.place j.s o i) v = _ from eq]
      exact new
    have sw := d.changed (j:=j) jump
    obtain ⟨z,read,live⟩ := Stage.outgoing (j:=j) (x:=x) d.1 (strip.safe i site _ ⟨au.trans d.1.le,vb⟩) sw
      (fun w h => ((strip.held w ⟨au.trans h.1,h.2.le.trans vb⟩).2 i site).2)
    have eq : j.h x z = j.h x u := by
      rcases le_total u z with h|h
      · exact d.held h read.before x
      exact (read.held u h d.1).symm
    have move := j.unit_on (j.physical _ _ _ read.called) live
      ((strip.held v ⟨au.trans d.1.le,vb⟩).2 i site).2
    change |offset (j.A.F (j.h x z)).age (j.A.F (j.h x v)).age| ≤ 1 at move
    rw [eq] at move
    have bound := j.edge_drift (run i site le_rfl au (d.1.le.trans vb))
      (n:=sweepCost j.s+8) ((d.1.le.trans vb).trans stop.le) (k:=5002*j.s.Q) (edge i site)
    have cut : Stage.edgeAge (newRange j.s-2) (stateRow j.r j.h o u i).age := by
      change Stage.edgeAge _ (stateRow j.r j.h o u i).age at bound
      unfold Stage.edgeAge newRange sweepCost splitSpan at *
      omega
    have zero := (must_cross cut old new move hi).2
    exact ⟨v,au.trans d.1.le,vt,p,i,site,by omega⟩
  obtain ⟨u,au,ul,all,i,site,small⟩ := pick
  have limit := (add_le_add_left ul (4*j.s.high)).trans last₁.le
  have mem (w : Time) (l : u ≤ w) (h : w ≤ b) :=
    one_band hi (strip.held w ⟨au.trans l,h⟩) (.inr (all w ⟨l,h⟩))
  have m := mem u le_rfl (le_self_add.trans limit)
  have near := pitch_distance (n:=j.s.Q/2) m.2.1 site _ middle (by omega) (by omega)
  refine ⟨u,au,limit,?_⟩
  intro w date
  have h := date.2.trans limit
  refine ⟨mem w date.1 h,?_⟩
  have age := j.body_drift (run _ middle au date.1 h) (n:=4)
    (by simpa only [Nat.cast_ofNat] using date.2) (by
      intro t ht
      have f := all t ⟨ht.1,ht.2.trans h⟩ _ middle
      change (stateRow j.r j.h o t (j.s.Q/2)).age.val < newRange j.s at f
      change (stateRow j.r j.h o t (j.s.Q/2)).age.val < j.s.U-1
      unfold newRange at hi f
      omega)
  change (stateRow j.r j.h o w (j.s.Q/2)).age.val ≤
    (stateRow j.r j.h o u (j.s.Q/2)).age.val + _ + _ at age
  change 4*(stateRow j.r j.h o w (j.s.Q/2)).age.val ≤ 3*j.s.Q
  omega


open WorkBand.Cycle.Shelter.Duet.FirstInk

/-- The witnesses may arrive later. The departure test uses the same sweep cutoff. -/
def PatientGoal : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o : ℤ} {a b : Time} {k : ℕ},
  j.Intact o a b → b = clockDate j.s a (sweepCost j.s+8) →
  k < j.s.Q → 4*Phase.phase j (pitch j o k) a+8000000000048 ≤ j.s.Q →
  j.pitchGuard o a (b+900000000001*j.s.high) →
  (∀ v ∈ Set.Icc a (b+900000000001*j.s.high), Nineteen.reserve j.s j.L j.h o v) →
  ∃ y, a ≤ y ∧ y < b+900000000001*j.s.high ∧ candidate j.r j.h o y ∧
    ∀ t, t ≤ y → y ≤ t+900000000000*j.s.high → members j.r j.h o t ∧ lowRow j.r j.h o t

theorem lowLong (strip : j.Intact o a b)
    (stop : b = clockDate j.s a (sweepCost j.s+8))
    (on : k < j.s.Q) (small : 4*Phase.phase j (pitch j o k) a+8000000000048 ≤ j.s.Q) :
    ∃ u, a ≤ u ∧ u+4*j.s.high ≤ b ∧
      4*(stateRow j.r j.h o u (j.s.Q/2)).age.val+8000000000048 ≤ 3*j.s.Q ∧
      ∀ w ∈ Set.Icc u (u+4*j.s.high), members j.r j.h o w ∧ lowRow j.r j.h o w := by
  have W := stockWidth j
  let A := (stateRow j.r j.h o a k).age
  have young : 4*min A.val (j.s.U-A.val)+8000000000048 ≤ j.s.Q := small
  have room := Assembly.receiver.room g
  have hi := split_room j.s room
  have q := (stages j.s).1
  have middle : j.s.Q/2 < j.s.Q := by omega
  let last := clockDate j.s a (sweepCost j.s+4)
  have last₀ : a ≤ last := le_self_add
  have last₁ : last+4*j.s.high = b := by
    unfold last
    rw [stop]; unfold clockDate; push_cast; ring
  have ab := last₀.trans (le_self_add.trans last₁.le)
  have row := (strip.held a ⟨le_rfl,ab⟩).1
  have edge (i : ℕ) (fi : i < j.s.Q) :
      Stage.edgeAge (5002*j.s.Q) (stateRow j.r j.h o a i).age := by
    let c := stateRow j.r j.h o a
    have left (d n : ℕ) (fd : d < j.s.Q) (h : Stage.edgeAge n (c d).age) :
        Stage.edgeAge (n+d) (c 0).age := by
      induction d generalizing n with
      | zero => exact h
      | succ d ih =>
        rw [show n+d.succ = (n+1)+d by omega]
        exact ih (n+1) (by omega) (edge_next (Thirteen.swap _ _ _ (row.1.2 _ fd)) h)
    have right : Stage.edgeAge (5000*j.s.Q+k+i) (c i).age := by
      induction i with
      | zero =>
        apply left k _ on
        change A.val ≤ 5000*j.s.Q ∨ j.s.U ≤ A.val+5000*j.s.Q
        omega
      | succ i ih => exact edge_next (row.1.2 _ fi) (ih (by omega))
    change Stage.edgeAge _ (c i).age
    unfold Stage.edgeAge at *
    omega
  have run (n) (site : n < j.s.Q) {s t : Time}
      (l : a ≤ s) (h : s ≤ t) (endAt : t ≤ b) : MemberRun j.A (Nineteen.place j.s o n) s t :=
    ⟨j.ground,h,fun _ d => ((strip.held _ ⟨l.trans d.1,d.2.trans endAt⟩).2 n site).2,
      fun _ d => strip.safe n site _ ⟨l.trans d.1,d.2.trans endAt⟩⟩
  let P (t : Time) := ∀ w ∈ Set.Icc t b, ∀ i < j.s.Q, FinishSpan.youngAt j o w i
  have late : P last := by
    intro t ht i site
    have lt : clockDate j.s a (sweepCost j.s) < last := by
      unfold last
      rw [← clockDate_add]
      have pos := Damage.positive j.s
      exact lt_add_of_pos_right _ (by positivity)
    exact j.swept (Damage.funds j) strip edge ht.2 (lt.trans_le ht.1) (ht.2.trans stop.le) site
  have pick : ∃ u, a ≤ u ∧ u ≤ last ∧ P u ∧
      ∃ i < j.s.Q, 4*(stateRow j.r j.h o u i).age.val+8000000000048 ≤ j.s.Q := by
    by_cases early : P a
    · refine ⟨a,le_rfl,last₀,early,k,on,?_⟩
      have current : A.val < newRange j.s := early a ⟨le_rfl,ab⟩ k on
      change 4*A.val+8000000000048 ≤ j.s.Q
      omega
    have stable : ∀ u v, a ≤ u → u ≤ v → v ≤ last → ⌊u⌋₊ = ⌊v⌋₊ → P v → P u := by
      intro u v _ _ endAt eq next w h i f
      rcases le_total v w with l|l
      · exact next w ⟨l,h.2⟩ i f
      have e : ⌊w⌋₊ = ⌊v⌋₊ := le_antisymm (Nat.floor_mono l)
        (eq.ge.trans (Nat.floor_mono h.1))
      exact (young_grid e).mpr (next v ⟨le_rfl,endAt.trans (le_self_add.trans last₁.le)⟩ i f)
    obtain ⟨u,v,au,d,vt,p,wait⟩ := FinishSpan.entry early late last₀ stable
    have vb := vt.trans (le_self_add.trans last₁.le)
    have no : ¬P u := wait u ⟨au,d.1⟩
    unfold P at no
    push Not at no
    obtain ⟨w,hw,i,site,f⟩ := no
    have lt : w < v := lt_of_not_ge (fun z => f (p w ⟨z,hw.2⟩ i site))
    have old := mt (young_grid (j:=j) (o:=o) (n:=i) (d.2 w ⟨hw.1,lt⟩)).mpr f
    have new := p v ⟨le_rfl,vb⟩ i site
    let x := Nineteen.place j.s o i
    have jump : j.h x v ≠ j.h x u := by
      intro eq
      apply old
      unfold FinishSpan.youngAt stateRow at *
      rw [← show j.h (Nineteen.place j.s o i) v = _ from eq]
      exact new
    have sw := d.changed (j:=j) jump
    obtain ⟨z,read,live⟩ := Stage.outgoing (j:=j) (x:=x) d.1 (strip.safe i site _ ⟨au.trans d.1.le,vb⟩) sw
      (fun w h => ((strip.held w ⟨au.trans h.1,h.2.le.trans vb⟩).2 i site).2)
    have eq : j.h x z = j.h x u := by
      rcases le_total u z with h|h
      · exact d.held h read.before x
      exact (read.held u h d.1).symm
    have move := j.unit_on (j.physical _ _ _ read.called) live
      ((strip.held v ⟨au.trans d.1.le,vb⟩).2 i site).2
    change |offset (j.A.F (j.h x z)).age (j.A.F (j.h x v)).age| ≤ 1 at move
    rw [eq] at move
    have bound := j.edge_drift (run i site le_rfl au (d.1.le.trans vb))
      (n:=sweepCost j.s+8) ((d.1.le.trans vb).trans stop.le) (k:=5002*j.s.Q) (edge i site)
    have cut : Stage.edgeAge (newRange j.s-2) (stateRow j.r j.h o u i).age := by
      change Stage.edgeAge _ (stateRow j.r j.h o u i).age at bound
      unfold Stage.edgeAge newRange sweepCost splitSpan at *
      omega
    have zero := (must_cross cut old new move hi).2
    exact ⟨v,au.trans d.1.le,vt,p,i,site,by omega⟩
  obtain ⟨u,au,ul,all,i,site,small⟩ := pick
  have limit := (add_le_add_left ul (4*j.s.high)).trans last₁.le
  have mem (w : Time) (l : u ≤ w) (h : w ≤ b) :=
    one_band hi (strip.held w ⟨au.trans l,h⟩) (.inr (all w ⟨l,h⟩))
  have m := mem u le_rfl (le_self_add.trans limit)
  have near := pitch_distance (n:=j.s.Q/2) m.2.1 site _ middle (by omega) (by omega)
  refine ⟨u,au,limit,by omega,?_⟩
  intro w date
  have h := date.2.trans limit
  refine ⟨mem w date.1 h,?_⟩
  have age := j.body_drift (run _ middle au date.1 h) (n:=4)
    (by simpa only [Nat.cast_ofNat] using date.2) (by
      intro t ht
      have f := all t ⟨ht.1,ht.2.trans h⟩ _ middle
      change (stateRow j.r j.h o t (j.s.Q/2)).age.val < newRange j.s at f
      change (stateRow j.r j.h o t (j.s.Q/2)).age.val < j.s.U-1
      unfold newRange at hi f
      omega)
  change (stateRow j.r j.h o w (j.s.Q/2)).age.val ≤
    (stateRow j.r j.h o u (j.s.Q/2)).age.val + _ + _ at age
  change 4*(stateRow j.r j.h o w (j.s.Q/2)).age.val ≤ 3*j.s.Q
  omega

theorem extendSpring : PatientGoal := by
  intro g j o a b k strip stop on small dry reserve
  obtain ⟨u,au,limit,margin,seed⟩ := lowLong strip stop on small
  let v := u+900000000001*j.s.high
  let c := j.s.Q/2
  have width := stockWidth j
  have room := split_room j.s (Assembly.receiver.room g)
  unfold newRange at room
  have middle : c < j.s.Q := by unfold c; omega
  have z : Stage.inside j.s c 6000000000000 := by
    unfold Stage.inside c
    omega
  have before : u+4*j.s.high ≤ v :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have fit : v < b+900000000001*j.s.high := by
    have pos := Damage.positive j.s
    exact add_lt_add_left ((lt_add_of_pos_right _ (by positivity : 0 < 4*j.s.high)).trans_le limit) _
  have guards : j.pitchGuard o u v :=
    fun i hi t ht => dry i hi t ⟨au.trans ht.1,ht.2.trans fit.le⟩
  have paid : v ≤ u+4*j.s.high+(↑(6000000000000:ℕ):Time)*(j.s.low/4) := by
    have ratio := (limits j.s).2.2.2.2
    unfold v
    simp only [← NNReal.coe_le_coe,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_div,NNReal.coe_ofNat,
      NNReal.coe_natCast] at ratio ⊢
    norm_num
    linarith only [ratio,NNReal.coe_nonneg j.s.low]
  have start (t) (date : t ∈ Set.Icc u (u+4*j.s.high)) :
      members j.r j.h o t ∧ ∀ i, Stage.around c 6000000000000 i →
        (stateRow j.r j.h o t i).age.val+6000000000000 < j.s.U-1 := by
    obtain ⟨row,low⟩ := seed t date
    refine ⟨row,fun i hi => ?_⟩
    have reach := pitch_distance (n:=6000000000000) row.2.1 middle i
      (Nat.lt_of_succ_lt (Stage.around.inner z hi).2) hi.1 hi.2
    change 4*(stateRow j.r j.h o t c).age.val ≤ 3*j.s.Q at low
    omega
  have length : u+2*j.s.high ≤ u+4*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have col := j.reserve_column (Damage.funds j) z length start
    (fun i hi => guards _ (Nat.lt_of_succ_lt (Stage.around.inner z hi).2)) before paid
  have self : Stage.around c 0 c := ⟨le_rfl,le_rfl⟩
  have young (w : Time) (date : w ∈ Set.Icc u v) : lowRow j.r j.h o w := by
    have step (t : Time) (dt : t ∈ Set.Icc u w) : t ∈ Set.Icc u v :=
      ⟨dt.1,dt.2.trans date.2⟩
    have run : MemberRun j.A (Nineteen.place j.s o c) u w :=
      ⟨j.ground,date.1,fun t h => (col t (step t h)).1.life c self,
        fun t h => guards c middle t (step t h)⟩
    have drift := j.body_drift run (n:=900000000001)
      (by rw [Nat.cast_ofNat]; exact date.2) (fun t h => (col t (step t h)).2 c self)
    change (stateRow j.r j.h o w c).age.val ≤ (stateRow j.r j.h o u c).age.val+_+_ at drift
    change 4*(stateRow j.r j.h o w c).age.val ≤ 3*j.s.Q
    change 4*(stateRow j.r j.h o u c).age.val+8000000000048 ≤ 3*j.s.Q at margin
    omega
  have rows (t : Time) (ht : t ∈ Set.Icc u v) : members j.r j.h o t := by
    refine j.whole_until (Damage.funds j) (i:=c) (x:=o)
      (by unfold c; omega) (fun w hw l => (seed w ⟨hw.1,l.le.trans length⟩).1) guards ?_ ht
    intro w hw
    have age := young w ⟨hw.1,hw.2.le⟩
    unfold belowAt
    change 4*(stateRow j.r j.h o w c).age.val ≤ 3*j.s.Q at age
    omega
  have uv : u ≤ v := le_self_add
  obtain ⟨y,early,late,cand,_⟩ := Stage.WindowCost.LiveWindow.stamp
    (j:=j) (reserve _ ⟨au.trans uv,fit.le⟩) (rows _ ⟨uv,le_rfl⟩)
  have hd : u+900000000000*j.s.high ≤ y := by
    apply le_of_add_le_add_right
    apply le_trans _ late.le
    unfold v
    rw [add_assoc,←add_one_mul]
    norm_num
  refine ⟨y,au.trans (le_self_add.trans hd),early.trans_lt fit,cand,?_⟩
  intro t ty lower
  have h : t ∈ Set.Icc u v := ⟨le_of_add_le_add_right (hd.trans lower),ty.trans early⟩
  exact ⟨rows t h,young t h⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Spring
