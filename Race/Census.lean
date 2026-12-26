module

public import Race.Origin
public import Race.Order

/-! §21.11. The census: what any old enough cell shows, whether its home stands or is lost. Up to a date a, not long
before t, its home was whole. Either the home was then near a turn of its stage, or the cell shows this stage and its bit. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g} {c : ℤ} {i k l m : Address e.j.s} {r : Bool} {a b t u v w T : Time} {L : Life e}

/-- What a cell k of the home L shows at the date t, by the state of the home at a. -/
structure Traced (L : Life e) (k : Address e.j.s) (t a : Time) (v : ℕ) : Prop where
  lo : (↑(L.b+1):Time) ≤ a
  before : a ≤ t
  sound : L.sound a
  phase : Phase e.j.s.plan.R (L.age a) (L.tag a) v
  soon : t ≤ a + (7500*(L.tag a).width:ℕ)*e.j.s.high
  size : (face e L.c k t).size ≤ 50*(L.tag a).width
  span : dist e.j k ≤ 21*(L.tag a).width
  aged : 10000000*(L.tag a).width ≤ L.age a
  shows : (L.age a ≤ (L.tag a).start + 70000*(L.tag a).width ∨ (L.tag a).limit ≤ L.age a + 70000*(L.tag a).width) ∨
    ((L.tag a).start ≤ L.age a ∧ (L.tag a).gate ≤ L.age a + 70000*(L.tag a).width ∧ L.age a ≤ (L.tag a).gate + 70000*(L.tag a).width) ∨
    (face e L.c k t).start = (L.tag a).start ∧ (face e L.c k t).stop = (L.tag a).limit ∧
      (face e L.c k t).bit = (face e L.c L.m a).bit ∧ (face e L.c k t).size = (if (L.tag a).gate ≤ L.age a then (L.tag a).width else v) ∧
      L.age a ≤ (face e L.c k t).age + 3*(L.tag a).width ∧ (face e L.c k t).age ≤ L.age a + 70000*(L.tag a).width

/-- Where a cell has its extents from: from itself, or from the next cell. -/
theorem endsCall (step : Follows (atCol e.j c i.val u) (col e.j c i.val t)) (on : here e c i t) (r : Bool)
    (nm : (col e.j c i.val u).kind = .germ ∨ (col e.j c i.val u).kind = .latent) :
    ((col e.j c i.val t).ends r).val = i.val ∨ (here e c i u ∧ (col e.j c i.val t).ends r = (col e.j c i.val u).ends r) ∨
      ∃ l : Address e.j.s, l.val = i.val + sign r ∧ here e c l u ∧ (col e.j c i.val t).ends r = (col e.j c l.val u).ends r := by
  rcases nm with was|was
  · obtain ⟨addr,_,_⟩ := captured step was on.1
    have was' : here e c i u := ⟨was,(congrArg Subtype.val addr).symm.trans on.2⟩
    rw [(readout step was on.1).1]
    by_cases seen : alignedGerm (atCol e.j c i.val u) r
    · obtain ⟨l,pos,there,side⟩ := seenBeside was' seen
      refine .inr (.inr ⟨l,pos,there,?_⟩)
      rw [←side]
      exact ite_eq_left ⟨was,seen.1,seen.2.1,seen.2.2⟩
    · exact .inr (.inl ⟨was',ite_eq_right fun h => seen ⟨h.2.1,h.2.2.1,h.2.2.2⟩⟩)
  have no : ¬continuing (atCol e.j c i.val u) (change (atCol e.j c i.val u)) := fun g => g.1.2 was
  have live : (col e.j c i.val t).kind.live := by
    rw [show (col e.j c i.val t).kind = .germ from on.1]; decide
  obtain ⟨x,eq⟩ := step.on live.1
  have eq' : (col e.j c i.val t).ends r = birthEnds (atCol e.j c i.val u) (change (atCol e.j c i.val u)) r := by
    have same (d : D e.j.s) : (put d x).ends = d.ends := by unfold put; split <;> rfl
    rw [eq,same]
    change (if Control.continuing (atCol e.j c i.val u) (change (atCol e.j c i.val u)) then
      endsStep (atCol e.j c i.val u) else birthEnds (atCol e.j c i.val u) (change (atCol e.j c i.val u))) r = _
    rw [ite_eq_right no]
  have addr : (change (atCol e.j c i.val u)).core.val.addr.val = i.val := by
    refine Eq.trans ?_ on.2
    change _ = (col e.j c i.val t).core.val.addr.val
    rw [eq,put_core]
    change _ = (writeCore (atCol e.j c i.val u) (change (atCol e.j c i.val u)).core).val.addr.val
    have nm : (atCol e.j c i.val u).center.2.kind ≠ .member := fun h => Kind.noConfusion (h.symm.trans was)
    have nl : ¬(atCol e.j c i.val u).center.2.kind.live := fun g => g.2 was
    simp [writeCore,nm,nl]
  rw [eq']
  by_cases h : heir (atCol e.j c i.val u) (change (atCol e.j c i.val u)) r
  · have place := h.2.2.2.2.1.trans (congrArg (·+sign r) addr)
    have side := sameRootSide (i:=i) (j:=e.j) (c:=c) (r:=r) (q:=u) h.2.1 place
    refine .inr (.inr ⟨((atCol e.j c i.val u).side r).2.core.val.addr,place,⟨?_,?_⟩,?_⟩)
    · change (col e.j c _ u).kind = .germ
      rw [side]; exact h.2.2.1
    · change (col e.j c _ u).core.val.addr.val = _
      rw [side]
    · rw [side]; exact ite_eq_left h
  · rw [birthEnds_own _ _ _ h]
    exact .inl addr

/-- The extents of a cell of a lost home are not much larger than the home was. -/
theorem lostEnds (seed : Seeded) (home : housed e c) (cap : b ≤ e.stop) {D : ℕ} (span : a + 4*e.j.s.high ≤ T)
    (base : ∀ s, a ≤ s → s < T → ∀ i, dist e.j i ≤ D → here e c i s → ∀ r, |((col e.j c i.val s).ends r).val - center e.j.s| ≤ D)
    (none : ∀ s ∈ Set.Icc a b, ∀ i, dist e.j i = D+1 → ¬here e c i s) :
    ∀ s ∈ Set.Icc a b, ∀ i, dist e.j i ≤ D → here e c i s → ∀ r, |((col e.j c i.val s).ends r).val - center e.j.s| ≤ D := by
  suffices ∀ n : ℕ, ∀ s : Time, ⌊s⌋₊ = n → s ∈ Set.Icc a b → ∀ i, dist e.j i ≤ D → here e c i s → ∀ r,
      |((col e.j c i.val s).ends r).val - center e.j.s| ≤ D from fun s hs => this _ s rfl hs
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s date hs i di on r
    by_cases early : s < T
    · exact base s hs.1 early i di on r
    push Not at early
    have H : 0 < e.j.s.high := zero_lt_one.trans_le (high_one e)
    obtain ⟨u,v,older,lag,vs,up,_,_,step,near'⟩ := lastCall (seed g e.j) (home i).inside (hs.2.trans cap) on.1
    have uv : u ≤ v := le_self_add.trans lag
    have au : a ≤ u := by
      have h : a + 4*e.j.s.high ≤ u + 2*e.j.s.high := by
        refine (span.trans early).trans (near'.trans ?_)
        calc v + e.j.s.high ≤ u + e.j.s.high + e.j.s.high := add_le_add_left up.le _
          _ = _ := by ring
      refine le_of_add_le_add_right (a:=2*e.j.s.high) (le_trans (add_le_add_right ?_ a) h)
      exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
    have hu : u ∈ Set.Icc a b := ⟨au,(uv.trans vs).trans hs.2⟩
    have less : ⌊u⌋₊ < n := (older.trans_le (Nat.floor_mono vs)).trans_eq date
    have nm : (col e.j c i.val u).kind = .germ ∨ (col e.j c i.val u).kind = .latent := by
      by_cases vac : (col e.j c i.val u).kind = .vac
      · exact (step.vacant vac (by rw [show (e.j.data (body e.j c i.val) s).kind = .germ from on.1]; decide)).elim
      by_cases lat : (col e.j c i.val u).kind = .latent
      · exact .inr lat
      · exact .inl (noMembers seed g e _ (home.roomy i) u ((hu.2.trans cap)) ⟨vac,lat⟩)
    rcases endsCall step on r nm with own|⟨was,same⟩|⟨l,pos,there,same⟩
    · rw [own]
      have := Int.natCast_natAbs (i.val-center e.j.s)
      unfold dist at di
      omega
    · rw [same]; exact ih _ less u rfl hu i di was r
    · rw [same]
      refine ih _ less u rfl hu l ?_ there r
      by_contra! big
      have : dist e.j l = D+1 := by
        unfold dist at di big ⊢
        cases r <;> simp [sign] at pos <;> omega
      exact none u hu l this there

theorem report_le {s : Level} (x : Ends s) {D : ℕ} (h : ∀ r, |(x r).val - center s| ≤ D) : (report x).val ≤ 2*D+1 := by
  have h0 := h false
  have h1 := h true
  rw [abs_le] at h0 h1
  unfold report
  split_ifs
  · change (population x).toNat ≤ _
    unfold population measureSize
    omega
  · exact Nat.zero_le _

theorem seedSize {s : Level} {i : Input (Control.S s)} {d : D s} (step : Follows i d) (l : i.center.2.kind = .latent) (on : d.kind = .germ) :
    d.core.val.size.val = 1 ∨ Fifteen.expands (front i) d.repair.toCell := by
  have eq := step.activation (by simp [l,Kind.live]) (by simp [on])
  have w := change_latent i step.clean l
  have k : (change i).kind = .germ := step.kind.symm.trans on
  change d.repair.toCell.size.val = 1 ∨ _
  rw [eq]
  have done := w.germ_read l k
  generalize change i = x at w k done ⊢
  cases w with
  | start => exact .inl rfl
  | hold => exact Kind.noConfusion (l.symm.trans k)
  | gone => exact Kind.noConfusion (show Kind.vac = .germ from k)
  | member => exact Kind.noConfusion (show Kind.member = .germ from k)
  | expand j k' x b v a _ _ =>
    change k' = .germ at k
    rcases v with ⟨_,m,y,t⟩|⟨g,f,_⟩
    · subst k
      refine .inr ⟨j,x,⟨⟨rfl,l,y⟩,(animate_iff _ _).mpr ⟨t.1,l,a⟩⟩,m,?_,rfl⟩
      rw [b]
      exact (sub_add_cancel _ _).symm
    cases g <;> exact Kind.noConfusion (f.symm.trans k)

theorem madeSize (step : Follows (atCol e.j c i.val u) (col e.j c i.val t)) (on : here e c i t) (lat : (col e.j c i.val u).kind = .latent) :
    (face e c i t).size = 1 ∨ ∃ (l : Address e.j.s) (r : Bool), l.val = i.val + sign r ∧ here e c l u ∧ (face e c i t).size = (face e c l u).size := by
  rcases seedSize step lat on.1 with fresh|⟨r,z,a,germ,near,copy⟩
  · exact .inl fresh
  right
  have same : (col e.j c i.val t).core.val =
      animate (atCol e.j c i.val u).center.2.core.val ((atCol e.j c i.val u).side r).2.core.val .germ z := copy
  have spot : z.val = i.val := by
    have := on.2
    change (col e.j c i.val t).core.val.addr.val = i.val at this
    rw [same] at this; exact this
  have near : ((atCol e.j c i.val u).side r).2.core.val.addr.val = z.val + sign r := near
  rw [spot] at near
  have side := sameRootSide (i:=i) (j:=e.j) (c:=c) (r:=r) (q:=u) ((animate_iff _ _).mp a.2).2.2 near
  refine ⟨((atCol e.j c i.val u).side r).2.core.val.addr,r,near,⟨?_,?_⟩,?_⟩
  · change (col e.j c _ u).kind = .germ
    rw [side]; exact germ
  · change (col e.j c _ u).core.val.addr.val = _
    rw [side]
  · change (col e.j c i.val t).core.val.size.val = (col e.j c _ u).core.val.size.val
    rw [same,side]; rfl

/-- The size a cell of a lost home shows is not much larger than the home was. -/
theorem lostSize (seed : Seeded) (home : housed e c) (cap : b ≤ e.stop) {D M : ℕ} (span : a + 4*e.j.s.high ≤ T)
    (base : ∀ s, a ≤ s → s < T → ∀ i, dist e.j i ≤ D → here e c i s → (face e c i s).size ≤ M)
    (none : ∀ s ∈ Set.Icc a b, ∀ i, dist e.j i = D+1 → ¬here e c i s)
    (ends : ∀ s ∈ Set.Icc a b, ∀ i, dist e.j i ≤ D → here e c i s → ∀ r, |((col e.j c i.val s).ends r).val - center e.j.s| ≤ D) :
    ∀ s ∈ Set.Icc a b, ∀ i, dist e.j i ≤ D → here e c i s → (face e c i s).size ≤ max M (2*D+1) := by
  suffices ∀ n : ℕ, ∀ s : Time, ⌊s⌋₊ = n → s ∈ Set.Icc a b → ∀ i, dist e.j i ≤ D → here e c i s →
      (face e c i s).size ≤ max M (2*D+1) from fun s hs => this _ s rfl hs
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s date hs i di on
    by_cases early : s < T
    · exact (base s hs.1 early i di on).trans (le_max_left _ _)
    push Not at early
    obtain ⟨u,v,older,lag,vs,up,_,_,step,near'⟩ := lastCall (seed g e.j) (home i).inside (hs.2.trans cap) on.1
    have uv : u ≤ v := le_self_add.trans lag
    have au : a ≤ u := by
      have h : a + 4*e.j.s.high ≤ u + 2*e.j.s.high := by
        refine (span.trans early).trans (near'.trans ?_)
        calc v + e.j.s.high ≤ u + e.j.s.high + e.j.s.high := add_le_add_left up.le _
          _ = _ := by ring
      refine le_of_add_le_add_right (a:=2*e.j.s.high) (le_trans (add_le_add_right ?_ a) h)
      exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
    have hu : u ∈ Set.Icc a b := ⟨au,(uv.trans vs).trans hs.2⟩
    have less : ⌊u⌋₊ < n := (older.trans_le (Nat.floor_mono vs)).trans_eq date
    by_cases was : (col e.j c i.val u).kind = .germ
    · obtain ⟨addr,_,_⟩ := captured step was on.1
      have was' : here e c i u := ⟨was,(congrArg Subtype.val addr).symm.trans on.2⟩
      have size : (face e c i s).size = (sizeStep (atCol e.j c i.val u) (ageOut (atCol e.j c i.val u))).val :=
        congrArg Fin.val (readout step was on.1).2.2.1
      rw [size]
      unfold sizeStep
      dsimp only
      split_ifs
      · exact (report_le _ (ends u hu i di was')).trans (le_max_right _ _)
      · exact ih _ less u rfl hu i di was'
    · have lat : (col e.j c i.val u).kind = .latent := by
        by_contra lat
        by_cases vac : (col e.j c i.val u).kind = .vac
        · exact step.vacant vac (by rw [show (e.j.data (body e.j c i.val) s).kind = .germ from on.1]; decide)
        · exact was (noMembers seed g e _ (home.roomy i) u (hu.2.trans cap) ⟨vac,lat⟩)
      rcases madeSize step on lat with one|⟨l,r,pos,there,same⟩
      · rw [one]
        exact (by omega : 1 ≤ 2*D+1).trans (le_max_right _ _)
      · rw [same]
        refine ih _ less u rfl hu l ?_ there
        by_contra! big
        have : dist e.j l = D+1 := by
          unfold dist at di big ⊢
          cases r <;> simp [sign] at pos <;> omega
        exact none u hu l this there

/-- While the home stands its cells show no more than twice its size. -/
theorem Life.sizes (seed : Seeded) (lo : (↑(L.b+1):Time) ≤ t) (cap : t ≤ e.stop) (ok : L.sound t) (st : stands L.round L.c i t)
    (old : dist e.j i < L.age t) :
    (face e L.c i t).size ≤ (L.tag t).width := by
  obtain ⟨_,_,f,v,_,tag,p,_⟩ := L.view seed lo cap ok
  rw [←tag] at p
  obtain ⟨below,above,near'⟩ := L.ages seed lo cap ok st
  rcases lt_or_ge (L.tag t).start (ageAt e L.c i t) with h|h
  · obtain ⟨_,_,young,old⟩ := L.entered seed lo cap ok st p h
    rcases Nat.lt_or_ge (ageAt e L.c i t + 1) (L.tag t).gate with g|g
    · exact (young g).trans_le p.lo
    · exact (old g).le
  · have := p.after
    have hi := p.hi
    have pos := p.pos
    have := (L.behind seed lo cap ok st p h (by omega) (by omega)).1
    exact this.trans_le p.lo

theorem Life.extents (seed : Seeded) (lo : (↑(L.b+1):Time) ≤ t) (cap : t ≤ e.stop) (ok : L.sound t) (st : stands L.round L.c i t)
    (r : Bool) : |((col e.j L.c i.val t).ends r).val - center e.j.s| ≤ (L.tag t).width := by
  obtain ⟨k,stk,eq⟩ := endpointAt seed (e:=L.round) cap ok st r
  have := (L.ages seed lo cap ok stk).2.2
  have eq : ((col e.j L.c i.val t).ends r).val = k.val := eq.symm
  rw [eq]
  have h := Int.natCast_natAbs (k.val-center e.j.s)
  have h' := Int.toNat_of_nonneg (abs_nonneg (k.val-center e.j.s))
  unfold dist at this
  omega

theorem Frame.size {n v : ℕ} {L : Life e} (F : Frame L n a v) (seed : Seeded) (cap : t ≤ e.stop) (at' : a ≤ t)
    (none : ∀ s ∈ Set.Icc a t, ∀ i, dist e.j i = 7*Frame.S L a+1 → ¬here e L.c i s) (near' : dist e.j k ≤ 7*Frame.S L a)
    (on : here e L.c k t) : (face e L.c k t).size ≤ 50*(L.tag a).width := by
  have w1 := F.widths
  have hS : Frame.S L a = 3*(L.tag a).width := rfl
  have big := F.big
  have ends := lostEnds (D:=7*Frame.S L a) seed L.home cap F.span (fun s h1 h2 i h3 h4 r => by
    obtain ⟨lo,cap',ok,wide,all⟩ := F.view seed h1 h2
    have := L.extents seed lo cap' ok (all i (by omega) h4).1 r
    omega) none
  have := lostSize (D:=7*Frame.S L a) (M:=2*(L.tag a).width+1) seed L.home cap F.span (fun s h1 h2 i h3 h4 => by
    obtain ⟨lo,cap',ok,wide,all⟩ := F.view seed h1 h2
    obtain ⟨st,_,_,_⟩ := all i (by omega) h4
    have up := Run.agesTo seed L F.lo h1 cap' ok
    exact (L.sizes seed lo cap' ok st (by omega)).trans wide) none ends t ⟨at',le_rfl⟩ k near' on
  omega

/-- §21.11. Any old enough cell of a home which is lost. -/
theorem Life.tracedLost (seed : Seeded) (cap : t ≤ e.stop) (no : ¬L.sound t) (old : 60000000 ≤ (face e L.c k t).age)
    (floor : 3*(e.j.s.plan.R*dist e.j k) ≤ 20*(face e L.c k t).age)
    {q : ℕ → Time} {z : ℕ → Address e.j.s} (line : Line₀ e L.c r (dist e.j k) q z) (last : q (dist e.j k) = t)
    (zk : z (dist e.j k) = k)
    (lo : (↑(L.b+1):Time) ≤ q 0) (core : ∀ s : Time, (↑(L.b+1):Time) ≤ s → s ≤ q 0 → here e L.c L.m s) :
    ∃ a v, Traced L k t a v := by
  have H := high_one e
  have large : 400000000 ≤ e.j.s.plan.R := huge g
  have ratio : 2*e.j.s.high ≤ 3*e.j.s.low := (limits e.j.s).2.2.2.2
  have slk : slack e.j.s = 269*e.j.s.high := by
    unfold slack drain; rw [show p₁ = 132 by rfl]; push_cast; ring
  have mids (i : Address e.j.s) (h : dist e.j i = 0) : i = L.m :=
    Subtype.ext (by have := L.zero; have := L.born.mid; unfold dist at *; omega)
  obtain ⟨x0,xd,xa⟩ := line.span (Nat.zero_le _) le_rfl
  rw [last,Nat.sub_zero] at xd
  rw [last] at x0
  rw [last,zk,Nat.sub_zero,mids (z 0) (line.far 0 (Nat.zero_le _))] at xa
  change (face e L.c k t).age ≤ _ at xa
  have wideX : 400000000*dist e.j k ≤ e.j.s.plan.R*dist e.j k := Nat.mul_le_mul_right _ large
  have capW := x0.trans cap
  obtain ⟨n,D,Tt,F⟩ := L.falls seed cap no capW core
  obtain ⟨a,v,aT,Fr,first,near'⟩ := L.framed seed F (Tt.trans cap) capW lo core (by omega)
  obtain ⟨w1,w2,w3⟩ := Fr.widths
  have big := Fr.big
  have hS : Frame.S L a = 3*(L.tag a).width := rfl
  have wide : 400000000*v ≤ e.j.s.plan.R*v := Nat.mul_le_mul_right v large
  have aT' : a ≤ (↑(n+1):Time) := le_self_add.trans aT.le
  have at' : a ≤ t := aT'.trans Tt
  have aTs : a < (↑(n+1):Time) := (lt_add_of_pos_right a (by have := zero_lt_one.trans_le H; positivity)).trans_eq aT
  have okA := F.whole a aTs
  have capA := at'.trans cap
  generalize hN : 20000*Frame.S L a = N at *
  -- the center stands up to w
  have coreW : ∀ s, a ≤ s → s ≤ max (q 0) a → ∀ i, dist e.j i = 0 → here e L.c i s := by
    intro s lo' hi i zero
    rw [mids i zero]
    rcases le_max_iff.mp hi with h|h
    · exact core s (Fr.lo.trans lo') h
    · obtain rfl := le_antisymm h lo'
      exact (L.core seed Fr.lo capA okA).mark
  -- earlier there is no cell far out
  have before : ∀ s, q 0 ≤ s → s < a → ∀ i, dist e.j i = 7*Frame.S L a+1 → ¬here e L.c i s := by
    intro s qs sa i out on
    have los := lo.trans qs
    have oks := okA.earlier sa.le
    have sts := L.core seed los (sa.le.trans capA) oks
    have okq := okA.earlier (qs.trans sa.le)
    have grown := spanMarch (e:=L.round) seed capA okA (L.core seed lo capW okq) (qs.trans sa.le) (11*dist e.j k) (by
      change a ≤ q 0 + _*(25*e.j.s.high)
      refine at'.trans (xd.trans (add_le_add_right ?_ _))
      rw [slk]; push_cast
      have : (0:Time) ≤ dist e.j k := zero_le
      rify at this H ⊢; nlinarith [mul_nonneg this (by linarith : (0:ℝ) ≤ (e.j.s.high:ℝ))])
    change L.age a ≤ ageAt e L.c L.m (q 0) + _ at grown
    have lng := L.long seed lo capW (core _ lo le_rfl) (by change 68 ≤ ageAt e L.c L.m (q 0); omega)
    change (L.b:Time) + (65*ageAt e L.c L.m (q 0):ℕ)*e.j.s.high ≤ q 0 at lng
    have st := L.stand i on (le_trans (le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (by
      exact_mod_cast (by omega : 4096*dist e.j i ≤ 65*ageAt e L.c L.m (q 0))) zero_le) _) lng) qs)
    have := (L.ages seed los (sa.le.trans capA) oks st).2.2
    obtain ⟨_,_,f,_,book,_⟩ := L.view seed Fr.lo capA okA
    have mono := centerMonotone (e:=L.round) seed capA okA book L.born.mid sts sa.le
    have e1 : sizeAt L.round L.c L.m s = (L.tag s).width := (stampWidth _).symm
    have e2 : sizeAt L.round L.c L.m a = (L.tag a).width := (stampWidth _).symm
    rw [e1,e2] at mono
    omega
  -- a cell as old as k does not come from a center born later
  have young (l : Address e.j.s) (m : ℕ) (hm : max (q 0) a + (m:Time)*(e.j.s.low/4) ≤ t) (h : ageAt e L.c l t ≤ m)
      (age : ageAt e L.c k t ≤ ageAt e L.c l t) : False := by
    have : m ≤ 1614*dist e.j k := by
      rw [←Nat.cast_le (α:=Time)]
      have h1 : (m:Time)*(e.j.s.low/4) ≤ (dist e.j k:Time)*slack e.j.s := by
        have := (add_le_add_left (le_max_left (q 0) a) _).trans (hm.trans xd)
        exact le_of_add_le_add_left this
      rw [slk] at h1
      push_cast
      rify at h1 H ratio ⊢
      have : (0:ℝ) < e.j.s.low := by linarith
      have : (0:ℝ) ≤ dist e.j k := Nat.cast_nonneg _
      refine le_of_mul_le_mul_right ?_ (by positivity : (0:ℝ) < (e.j.s.low:ℝ)/4)
      nlinarith
    change (face e L.c k t).age ≤ _ at age
    change ageAt e L.c l t ≤ m at h
    omega
  have onk : here e L.c k t := by
    have := line.on _ le_rfl
    rwa [last,zk] at this
  have pspan := Fr.phase.span
  have pbefore := Fr.phase.before
  have pafter := Fr.phase.after
  by_cases zone : L.age a ≤ (L.tag a).start + Frame.S L a + 1 ∨ (L.tag a).limit ≤ L.age a + 1 + N
  · -- near the turn of a stage
    obtain ⟨ω,o1,o2,o3,base⟩ := Fr.turning seed hN.symm zone
    have wideω : 400000000*ω ≤ e.j.s.plan.R*ω := Nat.mul_le_mul_right ω large
    have more : e.j.s.plan.R*(7*Frame.S L a+1) = 7*(e.j.s.plan.R*Frame.S L a) + e.j.s.plan.R := by ring
    have wideS : 400000000*Frame.S L a ≤ e.j.s.plan.R*Frame.S L a := Nat.mul_le_mul_right _ large
    subst hN
    obtain ⟨seven,upto,none,all⟩ := aftermath seed L.home cap Fr.span Fr.tight (by omega)
      (J:=fun m x => Turning ω (20000*Frame.S L a) (20000*Frame.S L a+2*Frame.S L a+20) m x ∧ m ≤ 20000*Frame.S L a)
      (fun s h1 h2 i h3 h4 => (base s h1 h2 i h3 h4).imp id fun h => ⟨h,Nat.zero_le _⟩)
      (fun m x h => h.1.2.1)
      (fun m x y lt h step => ⟨h.1.next lt (by omega) step,lt⟩)
      (fun m x h h1 h2 => by
        obtain ⟨⟨_,_,_,_,h3⟩,h4⟩ := h
        rw [more] at h1 h2
        omega)
      line first last at' (le_max_right _ _) coreW before
    refine ⟨a,v,Fr.lo,at',okA,Fr.phase,upto.trans_eq (by rw [hS,show 2500*(3*(L.tag a).width) = 7500*(L.tag a).width by ring]),
      Fr.size seed cap at' none seven onk,by omega,big,.inl (zone.imp (fun h => by omega) fun h => by omega)⟩
  push Not at zone
  obtain ⟨open',closed⟩ := zone
  -- in the middle of the stage
  let J : ℕ → Face → Prop := fun m x => Staged (L.tag a).start (L.tag a).limit v (face e L.c L.m a).bit N (L.age a - Frame.S L a)
    (L.age a + 1) m x ∧ ((L.tag a).gate ≤ L.age a - Frame.S L a + 1 → x.size = (L.tag a).width)
  have wideS : e.j.s.plan.R*(7*Frame.S L a+1) = 21*(e.j.s.plan.R*(L.tag a).width) + e.j.s.plan.R := by rw [hS]; ring
  have down : e.j.s.plan.R*v ≤ e.j.s.plan.R*(L.tag a).width := Nat.mul_le_mul_left _ w2
  subst hN
  obtain ⟨seven,upto,none,all⟩ := aftermath seed L.home cap Fr.span Fr.tight (by omega) (J:=J)
    (fun s h1 h2 i h3 h4 => by
      obtain ⟨p,q,o⟩ := Fr.staged seed open' closed h1 h2 i h3 h4
      exact ⟨p,q,o⟩)
    (fun m x h => by have := h.1.1.2.2.2.1; omega)
    (fun m x y lt h step => by
      refine ⟨h.1.next (by omega) (by omega) lt (step.mono fun z ⟨m,hm,p⟩ => ⟨m,hm,p.1⟩),fun gate => ?_⟩
      obtain ⟨⟨⟨h1,h2,_,h3,_⟩,_⟩,h4⟩ := h
      rcases step.size with ⟨_,due⟩|same
      · rw [h1,h2] at due
        unfold Stamp.gate at gate
        omega
      · exact same.trans (h4 gate))
    (fun m x h h1 h2 => by
      obtain ⟨⟨⟨h3,h4,_,h5,h6,h7⟩,_⟩,_⟩ := h
      rw [wideS] at h1
      omega)
    line first last at' (le_max_right _ _) coreW before
  rcases all k le_rfl onk with ⟨m,mN,⟨⟨⟨h1,h2,_,h3,h4,_⟩,h5⟩,h6⟩⟩|⟨m,hm,h⟩
  swap
  · exact (young k m hm h le_rfl).elim
  refine ⟨a,v,Fr.lo,at',okA,Fr.phase,upto.trans_eq (by rw [hS,show 2500*(3*(L.tag a).width) = 7500*(L.tag a).width by ring]),
    Fr.size seed cap at' none seven onk,by omega,big,.inr ?_⟩
  by_cases mid : (L.tag a).gate ≤ L.age a + 70000*(L.tag a).width ∧ L.age a ≤ (L.tag a).gate + 70000*(L.tag a).width
  · exact .inl ⟨pafter,mid⟩
  refine .inr ⟨h1,h2,by assumption,?_,by omega,by omega⟩
  rcases Nat.lt_or_ge (L.age a) (L.tag a).gate with g|g
  · rw [ite_eq_right (not_le.mpr g)]
    refine h5.resolve_right fun h => ?_
    change (L.tag a).gate ≤ _ at h
    omega
  · rw [ite_eq_left g]
    exact h6 (by omega)

/-- §21.11. A cell of a home which stands. -/
theorem Life.traced (seed : Seeded) (lo : (↑(L.b+1):Time) ≤ t) (cap : t ≤ e.stop) (ok : L.sound t) (st : stands L.round L.c k t)
    (old : dist e.j k < L.age t) (aged : 60000000 ≤ L.age t) : ∃ v, Traced L k t t v := by
  obtain ⟨_,_,f,v,_,tag,p,_⟩ := L.view seed lo cap ok
  rw [←tag] at p
  obtain ⟨below,above,near'⟩ := L.ages seed lo cap ok st
  have same : (face e L.c k t).age = ageAt e L.c k t := rfl
  have pos := p.pos
  have wide := p.lo
  have after := p.after
  have large : 400000000*v ≤ e.j.s.plan.R*v := Nat.mul_le_mul_right v (huge g)
  have most := p.hi
  have grown : 10000000*(L.tag t).width ≤ L.age t := by
    rcases p.past with zero|past
    · have := L.firstStage seed lo cap ok p zero
      omega
    · omega
  refine ⟨v,lo,le_rfl,ok,p,le_self_add,(L.sizes seed lo cap ok st old).trans (by omega),by omega,grown,?_⟩
  by_cases first : L.age t ≤ (L.tag t).start + 70000*(L.tag t).width
  · exact .inl (.inl first)
  by_cases final : (L.tag t).limit ≤ L.age t + 70000*(L.tag t).width
  · exact .inl (.inr final)
  by_cases mid : (L.tag t).gate ≤ L.age t + 70000*(L.tag t).width ∧ L.age t ≤ (L.tag t).gate + 70000*(L.tag t).width
  · exact .inr (.inl ⟨after,mid⟩)
  obtain ⟨h1,h2,h3,h4⟩ := L.entered seed lo cap ok st p (by omega)
  refine .inr (.inr ⟨h1,h2,L.bit seed lo cap ok st (by omega),?_,by omega,by omega⟩)
  rcases Nat.lt_or_ge (L.age t) (L.tag t).gate with g|g
  · rw [ite_eq_right (not_le.mpr g)]
    exact h3 (by omega)
  · rw [ite_eq_left g]
    exact h4 (by omega)

/-- §21.11, the census. Any old enough cell shows a stage of a home which was whole not long before. -/
theorem census (seed : Seeded) (home : housed e c) (cap : t + 12288*(e.j.s.Q:Time)*e.j.s.high ≤ e.stop) (on : here e c k t)
    (old : 60000000 ≤ (face e c k t).age) : ∃ (L : Life e) (a : Time) (v : ℕ), L.c = c ∧ Traced L k t a v := by
  have capT : t ≤ e.stop := le_self_add.trans cap
  have large : 400000000 ≤ e.j.s.plan.R := huge g
  have floor : 3*(e.j.s.plan.R*dist e.j k) ≤ 20*(face e c k t).age := by
    have wide : 23*(e.j.M.B:ℤ) ≤ big (installed g).plan e.j.n := by
      exact_mod_cast (Eleven.step (installed g).plan.large e.j.n).bigW
    have h := ageFloor seed (y:=body e.j c k.val) (fun z hz => by
      have space := home k
      unfold near at space
      rw [abs_le] at hz
      rw [coreGuard,abs_le]
      omega) capT on.1
    have m := center_eq on
    change (centerDist (e.j.data (body e.j c k.val) t).sprout.toCell).toNat = _ at m
    rw [m] at h
    exact h
  have wideX : 400000000*dist e.j k ≤ e.j.s.plan.R*dist e.j k := Nat.mul_le_mul_right _ large
  obtain ⟨r,arm⟩ := someArm k
  obtain ⟨q,z,line,last,zk⟩ := trail seed home arm capT on
  obtain ⟨x0,_,xa⟩ := line.span (Nat.zero_le _) le_rfl
  rw [last] at x0
  rw [last,zk,Nat.sub_zero] at xa
  change (face e c k t).age ≤ _ at xa
  have mid : (z 0).val = center e.j.s := by
    have := line.far 0 (Nat.zero_le _)
    unfold dist at this; omega
  have on0 := line.on 0 (Nat.zero_le _)
  have cap0 := x0.trans capT
  obtain ⟨B,born,gap,core⟩ := bornAt seed home mid cap0 on0 (by omega) ((add_le_add_left x0 _).trans cap)
  have lo : (↑(B+1):Time) ≤ q 0 := by
    refine le_trans ?_ gap
    push_cast
    refine add_le_add_right ?_ _
    have H := high_one e
    rify at H ⊢; linarith
  let L : Life e := ⟨c,z 0,B,born,home,fun pos => born.clean seed home pos⟩
  by_cases ok : L.sound t
  · have lng := L.long seed lo cap0 on0 (by change 68 ≤ ageAt e c (z 0) (q 0); omega)
    change (B:Time) + (65*ageAt e c (z 0) (q 0):ℕ)*e.j.s.high ≤ q 0 at lng
    have st := L.stand k on (le_trans (le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (by
      exact_mod_cast (by omega : 4096*dist e.j k ≤ 65*ageAt e c (z 0) (q 0))) zero_le) _) lng) x0)
    obtain ⟨below,_,_⟩ := L.ages seed (lo.trans x0) capT ok st
    change (face e c k t).age ≤ _ at below
    obtain ⟨v,h⟩ := L.traced seed (lo.trans x0) capT ok st (by omega) (by omega)
    exact ⟨L,t,v,rfl,h⟩
  · obtain ⟨a,v,h⟩ := L.tracedLost seed capT ok old floor line last zk lo core
    exact ⟨L,a,v,rfl,h⟩

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.census
