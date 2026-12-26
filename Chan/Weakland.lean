module

public import Chan.Calmly

/-! **The arm over a land with weaker conditions.** `Land'` and `Ground'` ask `hush` and `quiet` only of cells in sight,
and all fields only on the sites which the steps read: the first body beside the root is dropped. The whole arm
(`Land'.along`, `Land'.arm`, `Land'.march`) follows as before; the proofs of `Flank.reach`, `Land.flank`, `Land.step`,
`Land.heir`, `Land.along`, `Land.arm` are repeated with the two changed uses. `Land'.of_kinds` and `Ground'.of_kinds`
give both records from the kinds of the cells on a longer interval, with the results of `Calmly`. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Chan
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Control Gap15
open Ten (Input Rob)
open scoped Classical ENNReal
noncomputable section
set_option linter.unusedSectionVars false

section time
variable {s : Level} [Wide s] {S D : Type} {M : Rob S D} {z : Law s M} {h : History ℤ S} {x u y : ℤ} {a b t : Time} {k : Bool}

/-- **The conversion date and its read.** Beside the conditions of `Flank` on [b,t]: the site is watched from an earlier date
a on, births there give dormant cells, it shows no growth cell toward k in the first upper period after a, and the cell
behind it shows no growth wish toward k before b. Then the first date d at which x shows a growth cell toward k is after b,
within the time of one step, and it is an installation by the sender: `Landed`. -/
theorem Flank.reach' (f : Flank z h x k b t) (ab : a ≤ b)
    (gx : ∀ τ, a ≤ τ → τ ≤ t → guard M h x τ true)
    (new : ∀ τ, a < τ → τ ≤ t → Ten.birth M.L h x τ → (z.at' h x τ).kind = .latent)
    (bare : ∀ τ, a ≤ τ → τ ≤ a+M.P.upper → (z.at' h x τ).kind ≠ .channel k)
    (early : ∀ τ, a ≤ τ → τ < b → seenLetter M.L (h (giver M x k) τ) →
      (Control.actor (z.cell (h (giver M x k) τ))).wish k ≠ .channel k)
    (still : mellow z h (giver M x k) b t)
    (body : ∀ τ, b ≤ τ → τ ≤ t → (z.at' h (giver M x k) τ).kind ≠ .germ)
    (out : ∀ τ, b ≤ τ → τ ≤ t → if k then center s ≤ (z.at' h (giver M x k) τ).core.val.addr.val
      else (z.at' h (giver M x k) τ).core.val.addr.val ≤ center s)
    {b' : Time} (bb : b ≤ b')
    (os : ∀ y, (y = x ∨ Seventeen.strip x M.B k y) → ∀ q, b' ≤ q → q ≤ b'+((3*growDelay+1440:ℕ):Time)*M.P.upper → yields k (z.at' h y q))
    (long : b'+((3*growDelay+1440:ℕ):Time)*M.P.upper ≤ t) :
    ∃ d, b < d ∧ d ≤ b'+((3*growDelay+1440:ℕ):Time)*M.P.upper ∧ Landed z h x k a d t := by
  obtain ⟨p,q₁,bp,pq,qe,g,_⟩ := (f.shrink bb long).step os le_rfl
  have q₁t := qe.trans long
  have aq : a ≤ q₁ := (ab.trans bb).trans (bp.trans pq)
  obtain ⟨d,u,au,ud,lt,dq,sw,gd,before,onu,made⟩ := z.convertedC f.pass f.legal (fun τ l g => gx τ l (g.trans q₁t))
    (fun τ l g => new τ l (g.trans q₁t)) bare aq g
  have dt := dq.trans q₁t
  have ut := ud.le.trans dt
  have nu := before u au.le ud
  have o := z.writes (h := h) (x := x) (b := u) onu made
  obtain ⟨lat,due,adj⟩ := o.grownC nu gd
  obtain ⟨see,sees⟩ := z.adjacent_sideC h x u (!k) adj
  have sees' : (z.look h x u).side (!k) = z.cell (h (giver M x k) u) := sees
  have w : (Control.actor ((z.look h x u).side (!k))).wish k = .channel k := by
    have e := due.1.2.2.2.1
    rw [Bool.not_not] at e
    exact e
  have bu : b ≤ u := by
    by_contra c
    refine early u au.le (not_le.mp c) see ?_
    rw [←sees']; exact w
  have seated := f.seated bu ut (fun w c => by
    have c' : (z.at' h x u).kind = .growth false := c.1
    exact Kind.noConfusion ((show (z.at' h x u).kind = .latent from lat).symm.trans c')) onu nu adj
  have P : Post z h (giver M x k) k u d := ⟨f.pass,f.legal.right,f.legal.finite,
    fun τ l g => f.clear _ (.inl rfl) τ (bu.trans l) (g.trans dt),fun τ l g => f.sender τ (bu.trans l) (g.trans dt),
    still.part bu dt⟩
  have kn := P.knot f.ratio ud.le lt sw onu made lat seated due sees' (body u bu ut) (out u bu ut)
  have bd := bu.trans_lt ud
  have calm : ∀ τ, d ≤ τ → τ ≤ t → ∀ j, ¬Seventeen.offer (read (z.look h x τ)) j := by
    intro τ l g j of
    have bτ := bd.le.trans l
    have m : ((z.look h x τ).side j).2.kind = .member := of.1.1
    have wm : (Control.actor ((z.look h x τ).side j)).wish (!j) = .member := of.2.1
    by_cases on : M.L.present (h x τ)
    · by_cases jk : j = k
      · rw [jk] at m wm
        rcases f.far (.inl rfl) bτ g with v|v
        · exact Kind.noConfusion (m.symm.trans v)
        · rw [wm] at v
          exact not_mild_member _ v
      · have E : j = !k := by cases j <;> cases k <;> simp_all
        rw [E] at wm
        have r := f.sender τ bτ g
        have e := (z.sender_at f.legal (.inl rfl) (gx τ (ab.trans bτ) g) on ((z.live_iff _).mp r.live)).1
        rw [e,Bool.not_not,r.wish] at wm
        exact Kind.noConfusion wm
    · rw [z.blindC h x τ j on] at m
      exact Kind.noConfusion (show Kind.vac = .member from m)
  have weak : ∀ τ, d ≤ τ → τ ≤ t → mild k ((Control.actor ((z.look h x τ).side k)).wish (!k)) := by
    intro τ l g
    rcases f.far (.inl rfl) (bd.le.trans l) g with v|v
    · have nl : ¬((z.look h x τ).side k).2.kind.live := fun c => c.1 v
      have e := z.look_pureC h x τ k nl
      have e' : (Control.actor ((z.look h x τ).side k)).wish (!k) = .latent := by
        change (if _ then Kind.latent else ((z.look h x τ).side k).2.wish (!k)) = _
        split
        · rfl
        · rw [e]; rfl
      rw [e']; unfold mild; cases k <;> decide
    · exact v
  have far : ∀ τ, d ≤ τ → τ ≤ t → (z.at' h x τ).kind = .channel k → fair (z.look h x τ) k := by
    intro τ l g kx
    have v := weak τ l g
    refine ⟨?_,fun e => ?_,fun e => ?_⟩
    · by_cases kt : k = true
      · exact .inl kt
      right
      intro e
      rw [e] at v
      have kf : k = false := by cases k <;> simp_all
      rw [kf] at v
      exact absurd v (by unfold mild; decide)
    · rw [e] at v
      exact absurd v (by unfold mild; cases k <;> decide)
    · have on : M.L.present (h x τ) := (z.present _).mpr fun c => Kind.noConfusion (kx.symm.trans c)
      have rd := f.sender τ (bd.le.trans l) g
      have e2 := (z.sender_at f.legal (.inl rfl) (gx τ ((ab.trans bd.le).trans l) g) on ((z.live_iff _).mp rd.live)).1
      rw [e2,rd.wish] at e
      exact Kind.noConfusion e
  have T := z.tieC (x := x) (k := k) (q := d) (t := t) f.pass f.legal (fun τ l g => gx τ ((ab.trans bd.le).trans l) g)
    (fun τ l g => f.clear _ (.inl rfl) τ (bd.le.trans l) g) (fun τ l g => f.sender τ (bd.le.trans l) g)
    (still.part bd.le le_rfl) (fun τ l g _ _ => calm τ l g)
    (fun τ l g kx _ => far τ l g kx)
  refine ⟨d,bd,dq.trans qe,kn,T,before,fun e => ?_⟩
  have nv : (z.cell (h x d)).2.kind ≠ .vac := fun e' => Kind.noConfusion (gd.symm.trans e')
  have e' : wishStep (z.look h x u) k = .channel k := by rw [←congrFun (o.wish nv) k]; exact e
  rcases grower e' with (c|c)|c <;> exact Kind.noConfusion (lat.symm.trans c)

end time

section arm
variable {s : Level} [Wide s] {S D : Type} {M : Rob S D} {z : Law s M} {h : History ℤ S} {o x y : ℤ} {a a₀ b t : Time} {k : Bool}
  {c N m R : ℕ} {A : ℤ} {s₁ W : Time}

/-- The sites from pitch 1 on, before pitch N+3. -/
def zone1 (B : ℕ) (o : ℤ) (k : Bool) (N : ℕ) (y : ℤ) : Prop :=
  if k then o+B ≤ y ∧ y < o+(N+3)*B else o-(N+3)*B < y ∧ y ≤ o-B

/-- The sites from pitch 1 on, before pitch N+1. -/
def inner1 (B : ℕ) (o : ℤ) (k : Bool) (N : ℕ) (y : ℤ) : Prop :=
  if k then o+B ≤ y ∧ y < o+(N+1)*B else o-(N+1)*B < y ∧ y ≤ o-B

/-- **The land, as the steps of the arm read it.** Against `Land`: nothing is asked of the first body beside the root;
births are traced off the grid of the arm only; and the claim of a right arm is excluded only on cells in sight. -/
structure Land' (z : Law s M) (h : History ℤ S) (o : ℤ) (k : Bool) (N : ℕ) (a t : Time) : Prop where
  pass : passed M h
  legal : Regular M.L.vacancy M.B h
  ratio : 2*M.P.upper ≤ 3*M.P.lower
  vacancy : ∀ v, ¬M.L.present v → v ∉ M.L.bad → M.L.vacancy.vac ∉ M.L.bad
  rule : vacantRule (fun v => Control.raw (z.cell v)) M
  clear : ∀ y, (y = o ∨ zone1 M.B o k N y) → ∀ q, a ≤ q → q ≤ t → guard M h y q true
  /-- The root body itself and the body behind it. -/
  back : ∀ y, |y-o| ≤ (M.B:ℤ) → ∀ q, a ≤ q → q ≤ t → guard M h y q true
  arms : ∀ y, inner1 M.B o k N y → ∀ q, a < q → q ≤ t → Ten.birth M.L h y q →
    (∃ i, issuedBy z h y q i) ∨ Ten.isolatedBefore M.L M.B h y q
  new : ∀ y, zone1 M.B o k N y → ∀ q, a ≤ q → q ≤ t → Ten.birth M.L h y q →
    firstRead (z.at' h y q) ∧ (z.at' h y q).req (!k) = unloaded
  wishes : ∀ y, zone1 M.B o k N y → ∀ q, a ≤ q → q ≤ t → M.L.present (h y q) → sighted M h (pitchAt M o k N) k y q →
    mild k ((z.at' h y q).wish (!k))
  kinds : ∀ y, inner1 M.B o k N y → ∀ q, a ≤ q → q ≤ t → M.L.present (h y q) →
    mild k (z.at' h y q).kind ∨ ((M.B:ℤ) ∣ y-o ∧ (z.at' h y q).kind = .channel k)
  young : ∀ y, zone1 M.B o k N y → ∀ q, a ≤ q → q ≤ t → M.L.present (h y q) → (z.at' h y q).kind = .germ →
    (Control.actor (z.cell (h y q))).wish (!k) = .germ → (z.at' h y q).core.val.age.val+48 < s.U
  calm : ∀ y, landIn M.B o k N y → ∀ q, a ≤ q → q ≤ t → seenLetter M.L (h y q) → ¬SteadyBirth.pressed' (z.at' h y q) k
  hush : k = false → ∀ y, landIn M.B o k N y → ∀ q, a ≤ q → q ≤ t → seenLetter M.L (h y q) → ¬pressed' (z.at' h y q) k

theorem ahead_zone1 (m1 : m+1 ≤ N) (g : ahead (pitchAt M o k (m+1)) M.B k y) : zone1 M.B o k N y := by
  have B := M.width
  have q : ((m+1:ℕ):ℤ)*M.B ≤ (N:ℤ)*M.B := mul_le_mul_of_nonneg_right (by exact_mod_cast m1) (by positivity)
  have p : (M.B:ℤ) ≤ ((m+1:ℕ):ℤ)*M.B := by
    have : (1:ℤ)*M.B ≤ ((m+1:ℕ):ℤ)*M.B := mul_le_mul_of_nonneg_right (by push_cast; omega) (by positivity)
    simpa using this
  have e : ((N:ℤ)+3)*M.B = N*M.B+3*M.B := by ring
  cases k <;> simp only [ahead,zone1,pitchAt,Bool.false_eq_true,ite_false,ite_true] at g ⊢ <;> rw [e] <;> omega

theorem inner1_strip (m1 : m+1 ≤ N) (g : y = pitchAt M o k (m+1) ∨ Seventeen.strip (pitchAt M o k (m+1)) M.B k y) :
    inner1 M.B o k N y := by
  have B := M.width
  have q : ((m+1:ℕ):ℤ)*M.B ≤ (N:ℤ)*M.B := mul_le_mul_of_nonneg_right (by exact_mod_cast m1) (by positivity)
  have p : (M.B:ℤ) ≤ ((m+1:ℕ):ℤ)*M.B := by
    have : (1:ℤ)*M.B ≤ ((m+1:ℕ):ℤ)*M.B := mul_le_mul_of_nonneg_right (by push_cast; omega) (by positivity)
    simpa using this
  have e : ((N:ℤ)+1)*M.B = N*M.B+M.B := by ring
  cases k <;> simp only [inner1,pitchAt,Seventeen.strip,Bool.false_eq_true,ite_false,ite_true] at g ⊢ <;> rw [e] <;> omega

theorem pitch_zone1 {j : ℕ} (j1 : 1 ≤ j) (jN : j ≤ N+2) : zone1 M.B o k N (pitchAt M o k j) := by
  have B := M.width
  have q : (j:ℤ)*M.B ≤ ((N+2:ℕ):ℤ)*M.B := mul_le_mul_of_nonneg_right (by exact_mod_cast jN) (by positivity)
  have p : (M.B:ℤ) ≤ (j:ℤ)*M.B := by
    have : (1:ℤ)*M.B ≤ (j:ℤ)*M.B := mul_le_mul_of_nonneg_right (by exact_mod_cast j1) (by positivity)
    simpa using this
  have e : ((N:ℤ)+3)*M.B = N*M.B+3*M.B := by ring
  have e2 : ((N+2:ℕ):ℤ)*M.B = N*M.B+2*M.B := by push_cast; ring
  rw [e2] at q
  cases k <;> simp only [zone1,pitchAt,Bool.false_eq_true,ite_false,ite_true] <;> rw [e] <;> omega

theorem zone1_zone (g : zone1 M.B o k N y) : zone M.B o k N y := by
  have B := M.width
  cases k <;> simp only [zone1,zone,Bool.false_eq_true,ite_false,ite_true] at g ⊢ <;> omega

theorem inner1_inner (g : inner1 M.B o k N y) : landIn M.B o k N y := by
  have B := M.width
  cases k <;> simp only [inner1,landIn,Bool.false_eq_true,ite_false,ite_true] at g ⊢ <;> omega

theorem inner_zone (g : landIn M.B o k N y) : zone M.B o k N y := by
  have B := M.width
  have e1 : ((N:ℤ)+1)*M.B = N*M.B+M.B := by ring
  have e3 : ((N:ℤ)+3)*M.B = N*M.B+3*M.B := by ring
  cases k <;> simp only [landIn,zone,Bool.false_eq_true,ite_false,ite_true] at g ⊢ <;> rw [e1] at g <;> rw [e3] <;> omega

theorem sighted_up {q : Time} (m1 : m+1 ≤ N) (g : sighted M h (pitchAt M o k (m+1)) k y q) : sighted M h (pitchAt M o k N) k y q := by
  have r : ((m+1:ℕ):ℤ)*M.B ≤ (N:ℤ)*M.B := mul_le_mul_of_nonneg_right (by exact_mod_cast m1) (by positivity)
  refine g.imp (fun g => ?_) (fun ⟨y',n,on,g⟩ => ⟨y',n,on,?_⟩) <;>
  · cases k <;> simp only [pitchAt,Bool.false_eq_true,ite_false,ite_true] at g ⊢ <;> omega

/-- **The weaker land gives each step.** -/
theorem Land'.flank (f : Land' z h o k N a t) (m1 : m+1 ≤ N) (ab : a ≤ b) (r : Sends z h o k m b t) :
    Flank z h (pitchAt M o k (m+1)) k b t := by
  have zo : ∀ {y}, ahead (pitchAt M o k (m+1)) M.B k y → zone1 M.B o k N y := ahead_zone1 m1
  have e := pitch_giver (M := M) (o := o) (k := k) m
  have root : pitchAt M o k m = o ∨ zone1 M.B o k N (pitchAt M o k m) := by
    rcases m with _|m
    · left; cases k <;> simp [pitchAt]
    · right; refine ahead_zone1 (m := m) (by omega) ?_
      have B := M.width; cases k <;> simp [ahead] <;> omega
  refine {
    pass := f.pass, legal := f.legal, ratio := f.ratio, vacancy := f.vacancy, rule := f.rule
    sender := fun q l u => by rw [e]; exact r.ready q l u
    wish := fun q l u v on made => ?_
    clear := fun y g q l u => ?_
    back := fun y g q l u => ?_
    arms := fun y g q l u => f.arms y (inner1_strip m1 g) q (ab.trans_lt l) u
    new := fun y g q l u => f.new y (zo g) q (ab.trans l) u
    wishes := fun y g _ q l u on see => f.wishes y (zo g) q (ab.trans l) u on (sighted_up m1 see)
    kinds := fun y g q l u on => (f.kinds y (inner1_strip m1 (.inr g)) q (ab.trans l) u on).resolve_right fun c => strip_off g c.1
    seat := fun q l u on n => (f.kinds _ (inner1_strip m1 (.inl rfl)) q (ab.trans l) u on).resolve_right fun c => n c.2
    young := fun y g q l u on w => f.young y (zo g) q (ab.trans l) u on w
    room := fun q l u on => r.fits q l u on }
  · rw [e] at made ⊢
    rw [r.wish q l u v on made]
    refine ⟨?_,fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
    have near : ∀ y', Ten.nearSide M.B (pitchAt M o k m) k y' → landIn M.B o k N y' := by
      intro y' n
      have q' : ((m+1:ℕ):ℤ)*M.B ≤ (N:ℤ)*M.B := mul_le_mul_of_nonneg_right (by exact_mod_cast m1) (by positivity)
      have p' : (0:ℤ) ≤ (m:ℤ)*M.B := by positivity
      have e' : ((N:ℤ)+1)*M.B = N*M.B+M.B := by ring
      have e'' : ((m+1:ℕ):ℤ)*M.B = m*M.B+M.B := by push_cast; ring
      have w : (0:ℤ) ≤ M.B := by positivity
      cases k <;> simp only [Ten.nearSide,landIn,pitchAt,Bool.false_eq_true,ite_false,ite_true] at n ⊢ <;> rw [e'] <;> omega
    refine loud_of fun g => ?_
    rcases port_place M h (pitchAt M o k m) q k with c|⟨y',n,sn,c⟩
    · right
      have c' : (z.look h (pitchAt M o k m) q).side k = Control.vac s := by
        change z.cell ((ports M.L (Ten.neighborhood M.L M.B (atTime h q) (pitchAt M o k m))).side k) = _
        rw [c,z.vacant]
      rw [c']; exact fun h => h rfl
    · have c' : (z.look h (pitchAt M o k m) q).side k = z.cell (h y' q) := congrArg z.cell c
      rw [c']
      cases g with
      | true => exact .inr (f.calm y' (near y' n) q (ab.trans l) u sn)
      | false =>
        by_cases kt : k = true
        · left; subst kt; decide
        · have kf : k = false := by cases k <;> simp_all
          right
          have := f.hush kf y' (near y' n) q (ab.trans l) u sn
          subst kf
          exact this
  · rcases g with g|g
    · rw [g,e]; exact f.clear _ root q (ab.trans l) u
    · exact f.clear y (.inr (zo g)) q (ab.trans l) u
  · have h : |y-o| ≤ (M.B:ℤ) ∨ zone1 M.B o k N y := by
      have B : (0:ℤ) < M.B := by exact_mod_cast M.width
      have r1 : ((m+1:ℕ):ℤ)*M.B ≤ (N:ℤ)*M.B := mul_le_mul_of_nonneg_right (by exact_mod_cast m1) (by positivity)
      have r0 : (0:ℤ) ≤ (m:ℤ)*M.B := by positivity
      have e1 : ((m+1:ℕ):ℤ)*M.B = m*M.B+M.B := by push_cast; ring
      have e3 : ((N:ℤ)+3)*M.B = N*M.B+3*M.B := by ring
      rw [e1] at r1
      rw [abs_le] at g ⊢
      cases k <;> simp only [zone1,pitchAt,Bool.false_eq_true,ite_false,ite_true] at g ⊢ <;> rw [e1] at g <;> rw [e3] <;> omega
    exact h.elim (fun h => f.back y h q (ab.trans l) u) fun h => f.clear y (.inr h) q (ab.trans l) u

/-- **Pitch m leads the arm from b on.** It is a steady sender (`Sends`), not a germ, not a member under a freeze mark, at
address A + m·sign k; before b it showed no growth wish toward k (a is the start of the watch); and behind it the pitches
1..m are growth cells toward k, each a sibling of the one before, at all times of [b,t]. -/
structure Leads' (z : Law s M) (h : History ℤ S) (o : ℤ) (k : Bool) (A : ℤ) (a : Time) (m : ℕ) (b t : Time) : Prop
    extends Sends z h o k m b t where
  body : ∀ q, b ≤ q → q ≤ t → (z.at' h (pitchAt M o k m) q).kind ≠ .germ
  still : mellow z h (pitchAt M o k m) b t
  addr : ∀ q, b ≤ q → q ≤ t → (z.at' h (pitchAt M o k m) q).core.val.addr.val = A+m*sign k
  early : ∀ q, a ≤ q → q < b → seenLetter M.L (h (pitchAt M o k m) q) →
    (Control.actor (z.cell (h (pitchAt M o k m) q))).wish k ≠ .channel k
  chain : ∀ j, j < m → ∀ q, b ≤ q → q ≤ t → M.L.present (h (pitchAt M o k (j+1)) q) ∧
    (z.at' h (pitchAt M o k (j+1)) q).kind = .channel k ∧
      siblings (z.at' h (pitchAt M o k (j+1)) q).core.val (z.at' h (pitchAt M o k j) q).core.val (!k)

/-- **What is kept beyond `Land'` and the root.** As `Ground`, but a cell which is not in sight may show any wish. -/
structure Ground' (z : Law s M) (h : History ℤ S) (o : ℤ) (k : Bool) (A : ℤ) (N R : ℕ) (a t : Time) : Prop where
  span : armSpan s k A R
  bare : ∀ j, 1 ≤ j → j ≤ N → ∀ q, a ≤ q → q ≤ a+M.P.upper → (z.at' h (pitchAt M o k j) q).kind ≠ .channel k
  quiet : ∀ j, 1 ≤ j → j ≤ N → ∀ q, a ≤ q → q ≤ t → (z.at' h (pitchAt M o k j) q).kind.live →
    (z.at' h (pitchAt M o k j) q).kind ≠ .channel k → (Control.actor (z.cell (h (pitchAt M o k j) q))).wish k ≠ .channel k

/-- **One pause.** In the way of the arm there are cells which the arm does not call off only within a time W after s₁. -/
def Hole (z : Law s M) (h : History ℤ S) (o : ℤ) (k : Bool) (N : ℕ) (s₁ W a t : Time) : Prop :=
  ∀ y, inner1 M.B o k N y → ∀ q, a ≤ q → q ≤ t → (q < s₁ ∨ s₁+W ≤ q) → yields k (z.at' h y q)

/-- **The next pitch is reached**, the last one of the arm too: within the time of one step after b it receives its growth
cell from pitch m, at address A + (m+1)·sign k. -/
theorem Land'.step (f : Land' z h o k N a t) (G : Ground' z h o k A N R a t) (m1 : m+1 ≤ N) (ab : a ≤ b)
    (L : Leads' z h o k A a m b t) (H : Hole z h o k N s₁ W a t)
    (long : b+((3*growDelay+1440:ℕ):Time)*M.P.upper+W+((3*growDelay+1440:ℕ):Time)*M.P.upper ≤ t) :
    ∃ d, b < d ∧ (d ≤ b+((3*growDelay+1440:ℕ):Time)*M.P.upper ∨
        s₁ ≤ b+((3*growDelay+1440:ℕ):Time)*M.P.upper ∧ d ≤ max b (s₁+W)+((3*growDelay+1440:ℕ):Time)*M.P.upper) ∧ d ≤ t ∧ Landed z h (pitchAt M o k (m+1)) k a d t ∧
      ∀ τ, d ≤ τ → τ ≤ t → (z.at' h (pitchAt M o k (m+1)) τ).core.val.addr.val = A+((m+1:ℕ):ℤ)*sign k := by
  have e := pitch_giver (M := M) (o := o) (k := k) m
  have zx : zone1 M.B o k N (pitchAt M o k (m+1)) := pitch_zone1 (by omega) (by omega)
  have F := f.flank m1 ab L.toSends
  generalize hS : ((3*growDelay+1440:ℕ):Time)*M.P.upper = S₀ at long ⊢
  obtain ⟨b',bb,b't,os,bound⟩ : ∃ b', b ≤ b' ∧ b'+S₀ ≤ t ∧ (∀ q, b' ≤ q → q ≤ b'+S₀ → q < s₁ ∨ s₁+W ≤ q) ∧
      ∀ d, d ≤ b'+S₀ → d ≤ b+S₀ ∨ s₁ ≤ b+S₀ ∧ d ≤ max b (s₁+W)+S₀ := by
    rcases lt_or_ge (b+S₀) s₁ with c|c
    · exact ⟨b,le_rfl,(le_self_add.trans le_self_add).trans long,fun q _ u => .inl (u.trans_lt c),fun d l => .inl l⟩
    · refine ⟨max b (s₁+W),le_max_left _ _,?_,fun q l _ => .inr ((le_max_right _ _).trans l),fun d l => .inr ⟨c,l⟩⟩
      refine le_trans (add_le_add (max_le ?_ ?_) le_rfl) long
      · exact le_self_add.trans le_self_add
      · exact add_le_add c le_rfl
  obtain ⟨d,bd,dl,Ld⟩ := F.reach' ab (fun τ l g => f.clear _ (.inr zx) τ l g)
    (fun τ l g bi => (f.new _ zx τ l.le g bi).1.1) (G.bare (m+1) (by omega) m1)
    (by rw [e]; exact L.early) (by rw [e]; exact L.still) (by rw [e]; exact L.body)
    (by rw [e]; intro τ l g; rw [L.addr τ l g]; exact G.span.out m) bb
    (by
      rw [hS]
      exact fun y g q l u => H y (inner1_strip m1 g) q ((ab.trans bb).trans l) (u.trans b't) (os q l u))
    (by rw [hS]; exact b't)
  rw [hS] at dl
  refine ⟨d,bd,bound d dl,dl.trans b't,Ld,fun τ l g => ?_⟩
  rw [Ld.addr l g,e,L.addr d bd.le (dl.trans b't)]
  push_cast; ring

/-- **The heir leads.** If the pitch reached is not the last of the arm, it leads from its first own switch v after d on. -/
theorem Land'.heir (f : Land' z h o k N a t) (G : Ground' z h o k A N R a t) (m1 : m+1 ≤ N) (mR : m+1 < R) (ab : a ≤ b)
    (L : Leads' z h o k A a m b t) {d v : Time} (bd : b < d) (Ld : Landed z h (pitchAt M o k (m+1)) k a d t)
    (ad : ∀ τ, d ≤ τ → τ ≤ t → (z.at' h (pitchAt M o k (m+1)) τ).core.val.addr.val = A+((m+1:ℕ):ℤ)*sign k)
    (dv : d < v) (sv : switch h (pitchAt M o k (m+1)) v)
    (const : ∀ τ, d ≤ τ → τ < v → h (pitchAt M o k (m+1)) τ = h (pitchAt M o k (m+1)) d) (vt : v ≤ t) :
    Leads' z h o k A a (m+1) v t := by
  have e := pitch_giver (M := M) (o := o) (k := k) m
  have sp := G.span.2 (m+1) (by omega) mR.le
  have sp2 := G.span.2 (m+2) (by omega) (by omega)
  have dt := dv.le.trans vt
  have ad0 := ad d le_rfl dt
  have tip : ¬endCell k (z.at' h (pitchAt M o k (m+1)) d).core.val.toHead := by
    unfold endCell index
    rw [ad0]; exact (sp.2.2.1 mR).1
  have room : ¬channelLimit (z.at' h (pitchAt M o k (m+1)) d).repair.toActor k := fun c =>
    (sp.2.2.1 mR).2 (ad0.symm.trans c)
  have base : ¬endCell (!k) (z.at' h (pitchAt M o k (m+1)) d).core.val.toHead ∨
      (z.at' h (pitchAt M o k (m+1)) d).core.val.addr.val = endAddr s k + sign k := by
    rcases sp.2.2.2 with n|n
    · left; unfold endCell index; rw [ad0]; exact n
    · right; rw [ad0]; exact n
  obtain ⟨rd,ws⟩ := Ld.sends tip room base dv sv
  have kd : ∀ q, d ≤ q → q ≤ t → (z.at' h (pitchAt M o k (m+1)) q).kind = .channel k :=
    fun q l u => (Ld.tie.link Ld.knot l u).2.1
  have ea : A+((m+1:ℕ):ℤ)*sign k + sign k = A+((m+2:ℕ):ℤ)*sign k := by push_cast; ring
  refine ⟨⟨rd,fun q l u => ws q (dv.le.trans l) u,fun q l u pr => ?_⟩,fun q l u e => ?_,fun q l u e => ?_,
    fun q l u => ad q (dv.le.trans l) u,fun q l u pr e => ?_,fun j jm q l u => ?_⟩
  · have e2 := pitch_giver (M := M) (o := o) (k := k) (m+1)
    have zy : zone1 M.B o k N (pitchAt M o k (m+1+1)) := pitch_zone1 (by omega) (by omega)
    have dq := dv.le.trans l
    refine z.fits_ofC f.legal (f.clear _ (.inr zy) q ((ab.trans bd.le).trans dq) u) pr (by rw [e2]; exact kd q dq u) ?_ ?_
    · rw [e2,ad q dq u,ea]; exact sp2.1
    · rw [e2,ad q dq u,ea]; exact sp2.2.1
  · exact Kind.noConfusion ((kd q (dv.le.trans l) u).symm.trans e)
  · exact Kind.noConfusion ((kd q (dv.le.trans l) u).symm.trans e)
  · by_cases c : q < d
    · exact G.quiet (m+1) (by omega) m1 q l (u.le.trans vt) ((z.live_iff _).mpr pr) (Ld.before q l c) e
    · rw [const q (not_lt.mp c) u] at e
      exact Ld.wish (actor_growth e)
  · have dq := dv.le.trans l
    by_cases jm' : j < m
    · exact L.chain j jm' q (bd.le.trans dq) u
    · have je : j = m := by omega
      subst je
      have lk := Ld.tie.link Ld.knot dq u
      rw [e] at lk
      exact lk

/-- The time of one step with at most one pause. -/
theorem pause {b d S₀ U₀ p₀ P₀ P₁ W s₁ : Time} (hp : S₀+U₀ ≤ p₀) (e : P₁ = P₀+p₀) (bm : b ≤ P₀ ∨ s₁ ≤ P₀ ∧ b ≤ P₁+W)
    (dl : d ≤ b+S₀ ∨ s₁ ≤ b+S₀ ∧ d ≤ max b (s₁+W)+S₀) : d+U₀ ≤ P₁ ∨ s₁ ≤ P₁ ∧ d+U₀ ≤ P₁+p₀+W := by
  subst e
  simp only [← NNReal.coe_le_coe,NNReal.coe_add,NNReal.coe_max] at *
  have h1 := U₀.coe_nonneg
  have h2 := S₀.coe_nonneg
  have h3 := W.coe_nonneg
  have h4 := p₀.coe_nonneg
  rcases bm with x|⟨y,x⟩ <;> rcases dl with u|⟨w,u⟩
  · left; linarith
  · right
    rcases max_choice (b:ℝ) (s₁+W) with e|e <;> rw [e] at u <;> constructor <;> linarith
  · right; constructor <;> linarith
  · right
    rcases max_choice (b:ℝ) (s₁+W) with e|e <;> rw [e] at u <;> constructor <;> linarith

/-- **Along the arm.** Over the land, from a leading root, with the three conditions of `Ground` and no input on the heir:
each pitch m ≤ N which is not the last cell of the arm leads from a date b ≤ a + m·pace on, or, after the one pause, a step
and the length of the pause later. -/
theorem Land'.along (f : Land' z h o k N a t) (G : Ground' z h o k A N R a t) (c1 : 1 ≤ c) (av : a ≤ v₀) (root : Leads' z h o k A a 0 v₀ t)
    (H : Hole z h o k N s₁ W a t) :
    ∀ m ≤ N, m < R → v₀+((m+2:ℕ):Time)*pace M c+W+W ≤ t → ∃ b, v₀ ≤ b ∧
      (b ≤ v₀+(m:Time)*pace M c ∨ s₁ ≤ v₀+(m:Time)*pace M c ∧ b ≤ v₀+((m+1:ℕ):Time)*pace M c+W) ∧ Leads' z h o k A a m b t := by
  intro m
  induction m with
  | zero => intro _ _ _; exact ⟨v₀,le_rfl,.inl (by simp),root⟩
  | succ m ih =>
    intro le lR room
    have split : ((3*growDelay+1440:ℕ):Time)*M.P.upper+M.P.upper ≤ pace M c := by
      have one : M.P.upper ≤ (c:Time)*M.P.upper := le_mul_of_one_le_left (by positivity) (by exact_mod_cast c1)
      calc _ ≤ ((3*growDelay+1440:ℕ):Time)*M.P.upper+(c:Time)*M.P.upper := by gcongr
        _ = _ := by unfold pace; push_cast; ring
    have cost (m : ℕ) : v₀+((m+1:ℕ):Time)*pace M c = v₀+(m:Time)*pace M c+pace M c := by push_cast; ring
    have down : v₀+((m+2:ℕ):Time)*pace M c+W+W ≤ t := by
      refine le_trans ?_ room
      gcongr; omega
    obtain ⟨b,ab,bm,L⟩ := ih (Nat.le_of_succ_le le) (Nat.lt_of_succ_lt lR) down
    have c0 := cost m
    have c2 := cost (m+1)
    have c3 : v₀+((m+1+2:ℕ):Time)*pace M c = _ := cost (m+2)
    rw [show ((m+2:ℕ):Time) = ((m+1+1:ℕ):Time) from rfl,c2] at c3
    rw [c3] at room
    rw [c2]
    generalize v₀+((m+1:ℕ):Time)*pace M c = P₁ at *
    generalize v₀+(m:Time)*pace M c = P₀ at *
    generalize pace M c = p₀ at *
    have fit : b+((3*growDelay+1440:ℕ):Time)*M.P.upper+W+((3*growDelay+1440:ℕ):Time)*M.P.upper ≤ t := by
      refine le_trans ?_ room
      have top : b ≤ P₁+W := by
        rcases bm with b0|⟨_,b0⟩
        · exact b0.trans (by rw [c0,add_assoc]; exact le_self_add)
        · exact b0
      have s2 := le_self_add.trans split
      calc _ ≤ P₁+W+p₀+W+p₀ := by gcongr
        _ = _ := by ring
    obtain ⟨d,bd,dl,dt,Ld,ad⟩ := f.step G le (av.trans ab) L H fit
    have E := pause split c0 bm dl
    have du : d+M.P.upper ≤ t := by
      refine le_trans ?_ room
      rcases E with e|⟨_,e⟩
      · exact e.trans (by rw [add_assoc,add_assoc,add_assoc]; exact le_self_add)
      · refine e.trans ?_
        calc P₁+p₀+W ≤ P₁+p₀+W+(p₀+W) := le_self_add
          _ = _ := by ring
    have upx : up M h (pitchAt M o k (m+1)) (d+M.P.upper) :=
      fun v l1 l2 => (Ld.tie.link Ld.knot (le_of_add_le_add_right l2) (l1.trans du)).1
    have ob : observed M h (pitchAt M o k (m+1)) (d+M.P.upper) :=
      fun v l1 l2 => Ld.tie.gx v (le_of_add_le_add_right l2.le) (l1.trans du)
    obtain ⟨v',l1,l2,sv'⟩ := last_switch f.pass upx ob le_add_self
    obtain ⟨v,dv,vv',sv,const⟩ := after f.legal.right f.legal.finite (lt_of_add_lt_add_right l2) sv'
    have vu := vv'.trans l1
    exact ⟨v,(ab.trans bd.le).trans dv.le,E.imp vu.trans (fun e => ⟨e.1,vu.trans e.2⟩),
      f.heir G le lR (av.trans ab) L bd Ld ad dv sv const (vu.trans du)⟩

/-- **The full arm.** With N ≤ R pitches over the land (the N-th may be the last cell of the arm, which is no sender): from
a date b ≤ a + (N+1)·pace + W on, at every date up to t, all pitches 1..N are growth cells toward k and each is a sibling of the
pitch before it. -/
theorem Land'.arm (f : Land' z h o k N a t) (G : Ground' z h o k A N R a t) (c1 : 1 ≤ c) (av : a ≤ v₀) (root : Leads' z h o k A a 0 v₀ t)
    (H : Hole z h o k N s₁ W a t) (NR : N ≤ R) (room : v₀+((N+2:ℕ):Time)*pace M c+W+W ≤ t) :
    ∃ b, v₀ ≤ b ∧ b ≤ v₀+((N+1:ℕ):Time)*pace M c+W ∧ ∀ q, b ≤ q → q ≤ t → ∀ j, j < N →
      M.L.present (h (pitchAt M o k (j+1)) q) ∧ (z.at' h (pitchAt M o k (j+1)) q).kind = .channel k ∧
        siblings (z.at' h (pitchAt M o k (j+1)) q).core.val (z.at' h (pitchAt M o k j) q).core.val (!k) := by
  rcases N with _|n
  · exact ⟨v₀,le_rfl,by rw [add_assoc]; exact le_self_add,fun q _ _ j jn => absurd jn (Nat.not_lt_zero _)⟩
  have split : ((3*growDelay+1440:ℕ):Time)*M.P.upper+M.P.upper ≤ pace M c := by
    have one : M.P.upper ≤ (c:Time)*M.P.upper := le_mul_of_one_le_left (by positivity) (by exact_mod_cast c1)
    calc _ ≤ ((3*growDelay+1440:ℕ):Time)*M.P.upper+(c:Time)*M.P.upper := by gcongr
      _ = _ := by unfold pace; push_cast; ring
  have cost (m : ℕ) : v₀+((m+1:ℕ):Time)*pace M c = v₀+(m:Time)*pace M c+pace M c := by push_cast; ring
  obtain ⟨b,ab,bm,L⟩ := f.along G c1 av root H n (Nat.le_succ n) NR (by
    refine le_trans ?_ room
    gcongr; omega)
  have c0 := cost n
  have c2 := cost (n+1)
  have c3 : v₀+((n+1+2:ℕ):Time)*pace M c = _ := cost (n+2)
  rw [show ((n+2:ℕ):Time) = ((n+1+1:ℕ):Time) from rfl,c2] at c3
  rw [c3] at room
  rw [c2]
  generalize v₀+((n+1:ℕ):Time)*pace M c = P₁ at *
  generalize v₀+(n:Time)*pace M c = P₀ at *
  generalize pace M c = p₀ at *
  have fit : b+((3*growDelay+1440:ℕ):Time)*M.P.upper+W+((3*growDelay+1440:ℕ):Time)*M.P.upper ≤ t := by
    refine le_trans ?_ room
    have top : b ≤ P₁+W := by
      rcases bm with b0|⟨_,b0⟩
      · exact b0.trans (by rw [c0,add_assoc]; exact le_self_add)
      · exact b0
    have s2 := le_self_add.trans split
    calc _ ≤ P₁+W+p₀+W+p₀ := by gcongr
      _ = _ := by ring
  obtain ⟨d,bd,dl,_,Ld,_⟩ := f.step G le_rfl (av.trans ab) L H fit
  have E := pause split c0 bm dl
  refine ⟨d,ab.trans bd.le,?_,fun q l u j jn => ?_⟩
  · rcases E with e|⟨_,e⟩
    · exact (le_self_add.trans e).trans (by rw [add_assoc]; exact le_self_add)
    · exact le_self_add.trans e
  by_cases jm : j < n
  · exact L.chain j jm q (bd.le.trans l) u
  · have je : j = n := by omega
    subst je
    have lk := Ld.tie.link Ld.knot l u
    rw [pitch_giver] at lk
    exact lk

/-- The first word of a newborn, as the present rule writes it (`Follows.canonical`, `Follows.fresh`, `plain_birth`). -/
def plainWord (d : Control.D s) : Prop :=
  firstRead d ∧ (∀ j, d.req j = unloaded) ∧ (∀ j, d.wish j = .latent) ∧ ∀ j g, d.growWait j g = loaded _

/-- **`Land'` from the kinds of the cells.** The kinds, the guards and the newborn word are taken from a₀ on, four upper
periods before the watch. -/
theorem Land'.of_kinds (pass : passed M h) (legal : Regular M.L.vacancy M.B h) (ratio : 2*M.P.upper ≤ 3*M.P.lower)
    (vacancy : ∀ v, ¬M.L.present v → v ∉ M.L.bad → M.L.vacancy.vac ∉ M.L.bad)
    (rule : vacantRule (fun v => Control.raw (z.cell v)) M) (lead : a₀+4*M.P.upper ≤ a)
    (clear : ∀ y, (y = o ∨ zone M.B o k N y) → ∀ q, a₀ ≤ q → q ≤ t → guard M h y q true)
    (back : ∀ y, |y-o| ≤ (M.B:ℤ) → ∀ q, a₀ ≤ q → q ≤ t → guard M h y q true)
    (kinds : ∀ y, landIn M.B o k N y → ∀ q, a₀ ≤ q → q ≤ t → M.L.present (h y q) →
      mild k (z.at' h y q).kind ∨ ((M.B:ℤ) ∣ y-o ∧ (z.at' h y q).kind = .channel k))
    (arms : ∀ y, inner1 M.B o k N y → ∀ q, a < q → q ≤ t → Ten.birth M.L h y q →
      (∃ i, issuedBy z h y q i) ∨ Ten.isolatedBefore M.L M.B h y q)
    (new : ∀ y, zone M.B o k N y → ∀ σ, a₀ < σ → σ ≤ t → Ten.birth M.L h y σ → plainWord (z.at' h y σ))
    (young : ∀ y, zone1 M.B o k N y → ∀ q, a ≤ q → q ≤ t → M.L.present (h y q) → (z.at' h y q).kind = .germ →
      (Control.actor (z.cell (h y q))).wish (!k) = .germ → (z.at' h y q).core.val.age.val+48 < s.U)
    (beyond : ∀ y, zone M.B o k N y → ¬landIn M.B o k N y → ∀ e, a₀ ≤ e → e ≤ t → M.L.present (h y e) →
      (∃ q, e ≤ q ∧ q ≤ e+2*M.P.upper ∧ q ≤ t ∧ sighted M h (pitchAt M o k N) k y q) →
      ¬announces (z.look h y e) (!k) ∧ ¬growingTo (z.look h y e) (!k) ∧ (k = false → ¬extending (z.look h y e) true)) :
    Land' z h o k N a t := by
  have pos : 0 < M.P.upper := M.P.pos.trans_le M.P.ordered
  have four : a₀+4*M.P.upper = a₀+2*M.P.upper+2*M.P.upper := by ring
  have lead2 : (a₀+2*M.P.upper)+2*M.P.upper ≤ a := by rw [←four]; exact lead
  have l0 : a₀ ≤ a₀+2*M.P.upper := le_self_add
  have l1 : a₀+2*M.P.upper ≤ a := le_self_add.trans lead2
  have lt0 : a₀ < a := lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos (by norm_num) pos)) l1
  have latent_mild : mild k .latent := by unfold mild; cases k <;> decide
  have W : ∀ y, zone M.B o k N y → ∀ q, a₀+2*M.P.upper ≤ q → q ≤ t → M.L.present (h y q) →
      sighted M h (pitchAt M o k N) k y q → mild k ((z.at' h y q).wish (!k)) :=
    wishes_zone pass legal le_rfl (fun y g => clear y (.inr g)) kinds
      (fun y g σ l u b => by rw [(new y g σ l u b).2.2.1 (!k)]; exact latent_mild) beyond
  exact {
    pass := pass, legal := legal, ratio := ratio, vacancy := vacancy, rule := rule
    clear := fun y g q l u => clear y (g.imp_right zone1_zone) q (lt0.le.trans l) u
    back := fun y g q l u => back y g q (lt0.le.trans l) u
    arms := arms
    new := fun y g q l u b => ⟨(new y (zone1_zone g) q (lt0.trans_le l) u b).1,
      (new y (zone1_zone g) q (lt0.trans_le l) u b).2.1 (!k)⟩
    wishes := fun y g q l u on see => W y (zone1_zone g) q (l1.trans l) u on see
    kinds := fun y g q l u on => kinds y (inner1_inner g) q (lt0.le.trans l) u on
    young := young
    calm := fun y g q l u sn => by
      exact hush_grow pass legal lead2 (fun y g τ l u => clear y (.inr (inner_zone g)) τ (l0.trans l) u)
        (fun y g σ l u b => by
          unfold SteadyBirth.pressed'
          rw [not_not]
          exact (new y (inner_zone g) σ (lt_of_le_of_lt l0 l) u b).2.2.2 k true)
        W y g q l u sn.1
    hush := fun kf y g q l u sn => by
      subst kf
      exact hush_inner pass legal lead2 (fun y g τ l u => clear y (.inr (inner_zone g)) τ (l0.trans l) u)
        (fun y g σ l u b => by
          unfold pressed'
          rw [not_not]
          exact (new y (inner_zone g) σ (lt_of_le_of_lt l0 l) u b).2.2.2 false false)
        W y g q l u sn.1 }

/-- **`Ground'` from the kinds of the cells.** `span` and `bare` are kept. -/
theorem Ground'.of_kinds (pass : passed M h) (legal : Regular M.L.vacancy M.B h) (lead : a₀+2*M.P.upper ≤ a)
    (sp : armSpan s k A R)
    (bare : ∀ j, 1 ≤ j → j ≤ N → ∀ q, a ≤ q → q ≤ a+M.P.upper → (z.at' h (pitchAt M o k j) q).kind ≠ .channel k)
    (clear : ∀ m, m+1 ≤ N → ∀ τ, a₀ ≤ τ → τ ≤ t → guard M h (pitchAt M o k (m+1)) τ true)
    (kinds : ∀ y, landIn M.B o k N y → ∀ e, a₀ ≤ e → e ≤ t → M.L.present (h y e) →
      mild k (z.at' h y e).kind ∨ ((M.B:ℤ) ∣ y-o ∧ (z.at' h y e).kind = .channel k))
    (new : ∀ m, m+1 ≤ N → ∀ σ, a₀ < σ → σ ≤ t → Ten.birth M.L h (pitchAt M o k (m+1)) σ →
      (z.at' h (pitchAt M o k (m+1)) σ).kind = .latent) :
    Ground' z h o k A N R a t :=
  ⟨sp,bare,fun j j1 jN q l u lv n => by
    obtain ⟨m,rfl⟩ : ∃ m, j = m+1 := ⟨j-1,by omega⟩
    exact quiet_live pass legal lead clear kinds new m jN q l u lv n⟩

end arm

end
end Gacs.Paper.SteadyBirth.Chan
