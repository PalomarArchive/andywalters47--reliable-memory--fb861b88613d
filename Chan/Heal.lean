module

public import Chan.Settle

/-! **The arm heals.** Beside a steady sender the next pitch carries a linked arm cell within a fixed time, whatever stood there
at the start: a leftover arm cell which stays is linked (`Tie.settles`), and one which leaves makes room for a new one. So the
whole arm stands after a time in proportion to its length. No bare ground is assumed (`Ground'.bare`), and no first date of the
wish (`Leads'.early`). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Chan
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Control Gap15
open Ten (Input Rob)
open scoped Classical ENNReal
noncomputable section
set_option linter.unusedSectionVars false

section step
variable {s : Level} [Wide s] {S D : Type} {M : Rob S D} {z : Law s M} {h : History ℤ S} {x u y : ℤ} {a b t : Time} {k : Bool}

/-- The surroundings of the pair, whatever stands at x. -/
theorem Flank.tie (f : Flank z h x k b t) (still : mellow z h (giver M x k) b t) : Tie z h x (giver M x k) k b t := by
  have hx : ahead x M.B k x := by have B := M.width; cases k <;> simp [ahead] <;> omega
  have gx : ∀ τ, b ≤ τ → τ ≤ t → guard M h x τ true := fun τ l g => f.clear x (.inr hx) τ l g
  refine z.tieC f.pass f.legal gx (fun τ l g => f.clear _ (.inl rfl) τ l g) (fun τ l g => f.sender τ l g) still
    (fun τ l g _ _ j of => ?_) (fun τ l g kx _ => ?_)
  · have m : ((z.look h x τ).side j).2.kind = .member := of.1.1
    have wm : (Control.actor ((z.look h x τ).side j)).wish (!j) = .member := of.2.1
    by_cases on : M.L.present (h x τ)
    · by_cases jk : j = k
      · rw [jk] at m wm
        rcases f.far (.inl rfl) l g with v|v
        · exact Kind.noConfusion (m.symm.trans v)
        · rw [wm] at v
          exact not_mild_member _ v
      · have E : j = !k := by cases j <;> cases k <;> simp_all
        rw [E] at wm
        have r := f.sender τ l g
        have e := (z.sender_at f.legal (.inl rfl) (gx τ l g) on ((z.live_iff _).mp r.live)).1
        rw [e,Bool.not_not,r.wish] at wm
        exact Kind.noConfusion wm
    · rw [z.blindC h x τ j on] at m
      exact Kind.noConfusion (show Kind.vac = .member from m)
  · have v : mild k ((Control.actor ((z.look h x τ).side k)).wish (!k)) := by
      rcases f.far (.inl rfl) l g with v|v
      · have nl : ¬((z.look h x τ).side k).2.kind.live := fun c => c.1 v
        have e := z.look_pureC h x τ k nl
        have e' : (Control.actor ((z.look h x τ).side k)).wish (!k) = .latent := by
          change (if _ then Kind.latent else ((z.look h x τ).side k).2.wish (!k)) = _
          split
          · rfl
          · rw [e]; rfl
        rw [e']; unfold mild; cases k <;> decide
      · exact v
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
      have rd := f.sender τ l g
      have e2 := (z.sender_at f.legal (.inl rfl) (gx τ l g) on ((z.live_iff _).mp rd.live)).1
      rw [e2,rd.wish] at e
      exact Kind.noConfusion e

theorem Tie.part (T : Tie z h x u k b t) {b' : Time} (l : b ≤ b') : Tie z h x u k b' t where
  toPost := T.toPost.part l le_rfl
  gx := fun τ a c => T.gx τ (l.trans a) c
  inner := fun τ a c => T.inner τ (l.trans a) c
  outer := fun τ a c => T.outer τ (l.trans a) c
  calm := fun τ a c => T.calm τ (l.trans a) c
  far := fun τ a c => T.far τ (l.trans a) c

/-- The time of one step from any start, in upper periods. -/
def stepN : ℕ := 6*growDelay+3300

/-- **One step from any start.** -/
theorem Flank.settles (f : Flank z h x k b t)
    (new : ∀ τ, b ≤ τ → τ ≤ t → Ten.birth M.L h x τ → (z.at' h x τ).kind = .latent)
    (still : mellow z h (giver M x k) b t)
    (body : ∀ τ, b ≤ τ → τ ≤ t → (z.at' h (giver M x k) τ).kind ≠ .germ)
    (out : ∀ τ, b ≤ τ → τ ≤ t → if k then center s ≤ (z.at' h (giver M x k) τ).core.val.addr.val
      else (z.at' h (giver M x k) τ).core.val.addr.val ≤ center s)
    (old : ∀ τ, b ≤ τ → τ ≤ t → 2 ≤ (z.at' h (giver M x k) τ).core.val.age.val)
    (long : b+((stepN:ℕ):Time)*M.P.upper ≤ t) :
    ∃ d, b < d ∧ d ≤ b+((stepN:ℕ):Time)*M.P.upper ∧ Knot z h x (giver M x k) k d ∧ Tie z h x (giver M x k) k d t := by
  have pU : 0 < M.P.upper := M.P.pos.trans_le M.P.ordered
  have T := f.tie still
  obtain ⟨S₀,eS⟩ : ∃ S₀, S₀ = ((3*growDelay+1440:ℕ):Time)*M.P.upper := ⟨_,rfl⟩
  have eN : ((stepN:ℕ):Time)*M.P.upper = S₀+S₀+420*M.P.upper := by rw [eS]; unfold stepN; push_cast; ring
  rw [eN] at long ⊢
  -- from b+1 on: an arm cell at p₁
  have r1 : b+M.P.upper+S₀ ≤ b+(S₀+S₀+420*M.P.upper) := by
    rw [show b+M.P.upper+S₀ = b+(S₀+M.P.upper) by ring]
    gcongr
    · exact le_self_add
    · exact le_mul_of_one_le_left (by positivity) (by norm_num)
  obtain ⟨_,q₁,l1,l2,l3,g₁,_⟩ := (f.shrink (a' := b+M.P.upper) le_self_add le_rfl).step (fun _ _ _ _ _ => yields_all _ _)
    (by rw [←eS]; exact r1.trans long)
  rw [←eS] at l3
  have b1 : b+M.P.upper ≤ q₁ := l1.trans l2
  have bq : b ≤ q₁ := le_self_add.trans b1
  have r2 : q₁+300*M.P.upper+S₀ ≤ b+(S₀+S₀+420*M.P.upper) := by
    refine (add_le_add_left (add_le_add_left l3 _) _).trans ?_
    rw [show b+M.P.upper+S₀+300*M.P.upper+S₀ = b+(S₀+S₀+301*M.P.upper) by ring]
    gcongr; norm_num
  have r3 : q₁+300*M.P.upper ≤ t := le_self_add.trans (r2.trans long)
  by_cases stay : ∀ τ, q₁ ≤ τ → τ ≤ q₁+300*M.P.upper → (z.at' h x τ).kind = .channel k
  · obtain ⟨d,m1,m2,kn⟩ := (T.part bq).settles f.ratio r3 stay (fun τ l g => body τ (bq.trans l) g)
      (fun τ l g => out τ (bq.trans l) g) (fun τ l g => old τ (bq.trans l) g)
    refine ⟨d,bq.trans_lt m1,?_,kn,T.part (bq.trans m1.le)⟩
    refine (m2.trans ?_).trans (le_self_add.trans r2)
    gcongr; norm_num
  push Not at stay
  obtain ⟨τ₁,n1,n2,off⟩ := stay
  have r4 : τ₁+S₀ ≤ b+(S₀+S₀+420*M.P.upper) := (add_le_add_left n2 _).trans r2
  have bτ : b ≤ τ₁ := bq.trans n1
  obtain ⟨_,q₂,l1',l2',l3',g₂,_⟩ := (f.shrink (a' := τ₁) bτ le_rfl).step (fun _ _ _ _ _ => yields_all _ _)
    (by rw [←eS]; exact r4.trans long)
  rw [←eS] at l3'
  -- the first arm cell after τ₁ is an installation
  obtain ⟨d,m1,m2,sw,gd,bef⟩ := firstExit f.legal.right f.legal.finite (x := x) (P := fun v => (z.cell v).2.kind ≠ .channel k)
    (l1'.trans l2') off (fun n => n g₂)
  have gd' : (z.at' h x d).kind = .channel k := not_not.mp gd
  have dq := m2.trans l3'
  have dt := (dq.trans r4).trans long
  have bd := bτ.trans_lt m1
  obtain ⟨w,c,i,_⟩ := prior f.legal.finite (zero_le.trans_lt m1) sw
  have ond : M.L.present (h x d) := (z.present _).mpr fun e => Kind.noConfusion (gd'.symm.trans e)
  have onw : M.L.present (h x w) := by
    by_contra off'
    have l := new d bd.le dt ⟨ond,h x w,⟨w,i.1,fun τ l1 l2 => throughout f.legal.right i l1.le l2⟩,off'⟩
    exact Kind.noConfusion (gd'.symm.trans l)
  obtain ⟨u,wu,ud',lt,eq,made⟩ := observation f.pass f.legal.right f.legal.finite c i onw (T.gx d bd.le dt)
  have pl : 0 < M.P.lower/4 := by have := M.P.pos; positivity
  have ud : u < d := (lt_add_of_pos_right _ pl).trans_le ud'
  have ut := ud.le.trans dt
  have onu : M.L.present (h x u) := by rw [eq]; exact onw
  have bu : b ≤ u := (lt_of_add_lt_add_right ((b1.trans n1).trans_lt (m1.trans lt))).le
  have nu : (z.at' h x u).kind ≠ .channel k := by
    have m := max_lt m1 ud
    have e : h x (max τ₁ u) = h x w := throughout f.legal.right i (wu.le.trans (le_max_right _ _)) m
    have := bef _ (le_max_left _ _) m
    rw [e,←eq] at this
    exact this
  have o := z.writes (h := h) (x := x) (b := u) onu made
  obtain ⟨lat,due,adj⟩ := o.grownC nu gd'
  obtain ⟨_,sees⟩ := z.adjacent_sideC h x u (!k) adj
  have sees' : (z.look h x u).side (!k) = z.cell (h (giver M x k) u) := sees
  have seated := f.seated bu ut (yields_all _ _) onu nu
  have kn := (T.toPost.part bu dt).knot f.ratio ud.le lt sw onu made lat (seated adj) due sees' (body u bu ut) (out u bu ut)
  exact ⟨d,bd,dq.trans r4,kn,T.part bd.le⟩

end step

section arm
variable {s : Level} [Wide s] {S D : Type} {M : Rob S D} {z : Law s M} {h : History ℤ S} {o x y : ℤ} {a b t : Time} {k : Bool}
  {N m R : ℕ} {A : ℤ}

/-- **Pitch m leads the arm from b on**, as `Leads'` without a word on the time before b. The age bound falls by one a pitch. -/
structure Steers (z : Law s M) (h : History ℤ S) (o : ℤ) (k : Bool) (A : ℤ) (N m : ℕ) (b t : Time) : Prop
    extends Sends z h o k m b t where
  body : ∀ q, b ≤ q → q ≤ t → (z.at' h (pitchAt M o k m) q).kind ≠ .germ
  still : mellow z h (pitchAt M o k m) b t
  addr : ∀ q, b ≤ q → q ≤ t → (z.at' h (pitchAt M o k m) q).core.val.addr.val = A+m*sign k
  old : ∀ q, b ≤ q → q ≤ t → N+2 ≤ (z.at' h (pitchAt M o k m) q).core.val.age.val+m
  chain : ∀ j, j < m → ∀ q, b ≤ q → q ≤ t → M.L.present (h (pitchAt M o k (j+1)) q) ∧
    (z.at' h (pitchAt M o k (j+1)) q).kind = .channel k ∧
      siblings (z.at' h (pitchAt M o k (j+1)) q).core.val (z.at' h (pitchAt M o k j) q).core.val (!k) ∧
      (z.at' h (pitchAt M o k (j+1)) q).core.val.addr.val = A+((j+1:ℕ):ℤ)*sign k

/-- What a linked pitch hands on: the address, and the bound on the age. -/
theorem linked_addr {d : Time} (T : Tie z h x u k d t) (kn : Knot z h x u k d)
    (ad : ∀ q, d ≤ q → q ≤ t → (z.at' h u q).core.val.addr.val = A+m*sign k) {q : Time} (l : d ≤ q) (g : q ≤ t) :
    (z.at' h x q).core.val.addr.val = A+((m+1:ℕ):ℤ)*sign k ∧
      (z.at' h u q).core.val.age.val ≤ (z.at' h x q).core.val.age.val+1 := by
  have H := T.bound kn l g
  have b := kn.bond.addr
  rw [Thirteen.reverse_sign] at b
  have e : (z.at' h x q).core.val.addr.val = (z.at' h x d).core.val.addr.val := congrArg (fun a : Address s => a.val) H.addr
  have a0 := ad d le_rfl (l.trans g)
  refine ⟨?_,H.lay.2⟩
  push_cast
  linarith

/-- **The next pitch.** -/
theorem Land'.settles (f : Land' z h o k N a t) (sp : armSpan s k A R) (m1 : m+1 ≤ N) (ab : a ≤ b)
    (L : Steers z h o k A N m b t) (long : b+((stepN:ℕ):Time)*M.P.upper ≤ t) :
    ∃ d, b < d ∧ d ≤ b+((stepN:ℕ):Time)*M.P.upper ∧ Knot z h (pitchAt M o k (m+1)) (pitchAt M o k m) k d ∧
      Tie z h (pitchAt M o k (m+1)) (pitchAt M o k m) k d t := by
  have e := pitch_giver (M := M) (o := o) (k := k) m
  have zx : zone1 M.B o k N (pitchAt M o k (m+1)) := pitch_zone1 (by omega) (by omega)
  have F := f.flank m1 ab L.toSends
  have w := F.settles (fun τ l g bi => (f.new _ zx τ (ab.trans l) g bi).1.1) (by rw [e]; exact L.still) (by rw [e]; exact L.body)
    (by rw [e]; intro τ l g; rw [L.addr τ l g]; exact sp.out m) (by rw [e]; intro τ l g; have := L.old τ l g; omega) long
  rwa [e] at w

/-- **The heir steers.** -/
theorem Land'.steers (f : Land' z h o k N a t) (sp : armSpan s k A R) (m1 : m+1 ≤ N) (mR : m+1 < R) (ab : a ≤ b)
    (L : Steers z h o k A N m b t) {d v : Time} (bd : b < d) (kn : Knot z h (pitchAt M o k (m+1)) (pitchAt M o k m) k d)
    (T : Tie z h (pitchAt M o k (m+1)) (pitchAt M o k m) k d t)
    (dv : d < v) (sv : switch h (pitchAt M o k (m+1)) v) (vt : v ≤ t) :
    Steers z h o k A N (m+1) v t := by
  have sp1 := sp.2 (m+1) (by omega) mR.le
  have sp2 := sp.2 (m+2) (by omega) (by omega)
  have dt := dv.le.trans vt
  have la := fun q (l : d ≤ q) (g : q ≤ t) => linked_addr T kn (m := m) (fun q l g => L.addr q (bd.le.trans l) g) l g
  have ad0 := (la d le_rfl dt).1
  have tip : ¬endCell k (z.at' h (pitchAt M o k (m+1)) d).core.val.toHead := by
    unfold endCell index
    rw [ad0]; exact (sp1.2.2.1 mR).1
  have room : ¬channelLimit (z.at' h (pitchAt M o k (m+1)) d).repair.toActor k := fun c =>
    (sp1.2.2.1 mR).2 (ad0.symm.trans c)
  have base : ¬endCell (!k) (z.at' h (pitchAt M o k (m+1)) d).core.val.toHead ∨
      (z.at' h (pitchAt M o k (m+1)) d).core.val.addr.val = endAddr s k + sign k := by
    rcases sp1.2.2.2 with n|n
    · left; unfold endCell index; rw [ad0]; exact n
    · right; rw [ad0]; exact n
  have e := pitch_giver (M := M) (o := o) (k := k) m
  have kd : ∀ q, d ≤ q → q ≤ t → (z.at' h (pitchAt M o k (m+1)) q).kind = .channel k := fun q l u => (T.link kn l u).2.1
  have ea : A+((m+1:ℕ):ℤ)*sign k + sign k = A+((m+2:ℕ):ℤ)*sign k := by push_cast; ring
  have ws : ∀ τ, d ≤ τ → τ ≤ t → ∀ w, M.L.present w →
      Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B (atTime h τ) (pitchAt M o k (m+1))) w → (z.cell w).2.wish k = .channel k := by
    intro τ l g w onw made
    have H := T.bound kn l g
    obtain ⟨on,_,_⟩ := T.link kn l g
    have pair := T.pair kn l g
    have o' := z.writes (h := h) (x := pitchAt M o k (m+1)) (b := τ) on made
    have hi : (z.at' h (pitchAt M o k (m+1)) τ).core.val.age.val ≤ s.compute := H.lay.1.trans (T.sender τ l g).high
    have ne : ¬endCell k (z.at' h (pitchAt M o k (m+1)) τ).core.val.toHead := by
      unfold endCell index at tip ⊢
      rw [H.addr]; exact tip
    have nl : ¬channelLimit (front (z.look h (pitchAt M o k (m+1)) τ)).center k := by
      intro m'
      refine room ?_
      unfold channelLimit at m' ⊢
      have a : (z.at' h (pitchAt M o k (m+1)) τ).core.val.addr.val = (z.at' h (pitchAt M o k (m+1)) d).core.val.addr.val := by rw [H.addr]
      exact a.symm.trans m'
    have sup : armSupport (front (z.look h (pitchAt M o k (m+1)) τ)) k := by
      rcases base with n|n
      · refine .inl ⟨pair,?_⟩
        change ¬endCell (!k) (z.at' h (pitchAt M o k (m+1)) τ).core.val.toHead
        unfold endCell index at n ⊢
        rw [H.addr]; exact n
      · refine .inr ⟨⟨.inl H.kind,?_⟩,pair⟩
        change (z.at' h (pitchAt M o k (m+1)) τ).core.val.addr.val = _
        rw [H.addr]; exact n
    rw [o'.wish ((z.present _).mp onw)]
    exact (child_wish (i := z.look h (pitchAt M o k (m+1)) τ) H.kind H.low hi sup ne nl).1
  refine ⟨⟨fun τ l g => T.readyC ⟨kn,tip,room,base⟩ dv sv l g,fun q l u => ws q (dv.le.trans l) u,fun q l u pr => ?_⟩,
    fun q l u e => ?_,fun q l u e => ?_,fun q l u => (la q (dv.le.trans l) u).1,fun q l u => ?_,fun j jm q l u => ?_⟩
  · have e2 := pitch_giver (M := M) (o := o) (k := k) (m+1)
    have zy : zone1 M.B o k N (pitchAt M o k (m+1+1)) := pitch_zone1 (by omega) (by omega)
    have dq := dv.le.trans l
    refine z.fits_ofC f.legal (f.clear _ (.inr zy) q ((ab.trans bd.le).trans dq) u) pr (by rw [e2]; exact kd q dq u) ?_ ?_
    · rw [e2,(la q dq u).1,ea]; exact sp2.1
    · rw [e2,(la q dq u).1,ea]; exact sp2.2.1
  · exact Kind.noConfusion ((kd q (dv.le.trans l) u).symm.trans e)
  · exact Kind.noConfusion ((kd q (dv.le.trans l) u).symm.trans e)
  · have dq := dv.le.trans l
    have := L.old q (bd.le.trans dq) u
    have := (la q dq u).2
    omega
  · have dq := dv.le.trans l
    by_cases jm' : j < m
    · exact L.chain j jm' q (bd.le.trans dq) u
    · have je : j = m := by omega
      subst je
      obtain ⟨p1,p2,p3⟩ := T.link kn dq u
      exact ⟨p1,p2,p3,(la q dq u).1⟩

/-- The time per pitch, in upper periods. -/
def healN : ℕ := stepN+1

/-- **Along the healing arm.** -/
theorem Land'.recovers (f : Land' z h o k N a t) (sp : armSpan s k A R) (ab : a ≤ b) (root : Steers z h o k A N 0 b t) :
    ∀ m ≤ N, m < R → b+((m+1:ℕ):Time)*((healN:ℕ)*M.P.upper) ≤ t →
      ∃ v, b ≤ v ∧ v ≤ b+(m:Time)*((healN:ℕ)*M.P.upper) ∧ Steers z h o k A N m v t := by
  intro m
  induction m with
  | zero => intro _ _ _; exact ⟨b,le_rfl,by simp,root⟩
  | succ m ih =>
    intro le lR room
    have c1 : b+((m+1:ℕ):Time)*((healN:ℕ)*M.P.upper) = b+(m:Time)*((healN:ℕ)*M.P.upper)+(healN:ℕ)*M.P.upper := by push_cast; ring
    have c2 : b+((m+1+1:ℕ):Time)*((healN:ℕ)*M.P.upper) = b+((m+1:ℕ):Time)*((healN:ℕ)*M.P.upper)+(healN:ℕ)*M.P.upper := by push_cast; ring
    have up1 : (healN:ℕ)*M.P.upper = (stepN:ℕ)*M.P.upper+M.P.upper := by unfold healN; push_cast; ring
    rw [c2] at room
    obtain ⟨v,bv,vm,L⟩ := ih (Nat.le_of_succ_le le) (Nat.lt_of_succ_lt lR) (le_self_add.trans room)
    have d1 : v+(stepN:ℕ)*M.P.upper+M.P.upper ≤ b+((m+1:ℕ):Time)*((healN:ℕ)*M.P.upper) := by
      rw [c1,add_assoc,←up1]; exact add_le_add_left vm _
    have rt := le_self_add.trans room
    obtain ⟨d,vd,dl,kn,T⟩ := f.settles sp le (ab.trans bv) L ((le_self_add.trans d1).trans rt)
    have du := (add_le_add_left dl M.P.upper).trans d1
    have upx : up M h (pitchAt M o k (m+1)) (d+M.P.upper) :=
      fun v l1 l2 => (T.link kn (le_of_add_le_add_right l2) (l1.trans (du.trans rt))).1
    have ob : observed M h (pitchAt M o k (m+1)) (d+M.P.upper) :=
      fun v l1 l2 => T.gx v (le_of_add_le_add_right l2.le) (l1.trans (du.trans rt))
    obtain ⟨v',l1,l2,sv'⟩ := last_switch f.pass upx ob le_add_self
    exact ⟨v',bv.trans (vd.le.trans (lt_of_add_lt_add_right l2).le),l1.trans du,
      f.steers sp le lR (ab.trans bv) L vd kn T (lt_of_add_lt_add_right l2) sv' ((l1.trans du).trans rt)⟩

/-- **The healed arm.** From b+(N+1)·heal on, all pitches 1..N are arm cells toward k, each a sibling of the pitch behind it, at
the address of its place, whatever stood there at b. -/
theorem Land'.healed (f : Land' z h o k N a t) (sp : armSpan s k A R) (ab : a ≤ b) (root : Steers z h o k A N 0 b t) (NR : N ≤ R)
    (room : b+((N+1:ℕ):Time)*((healN:ℕ)*M.P.upper) ≤ t) :
    ∀ q, b+((N+1:ℕ):Time)*((healN:ℕ)*M.P.upper) ≤ q → q ≤ t → ∀ j, j < N →
      M.L.present (h (pitchAt M o k (j+1)) q) ∧ (z.at' h (pitchAt M o k (j+1)) q).kind = .channel k ∧
        siblings (z.at' h (pitchAt M o k (j+1)) q).core.val (z.at' h (pitchAt M o k j) q).core.val (!k) ∧
        (z.at' h (pitchAt M o k (j+1)) q).core.val.addr.val = A+((j+1:ℕ):ℤ)*sign k := by
  rcases N with _|n
  · exact fun q _ _ j jn => absurd jn (Nat.not_lt_zero _)
  have up1 : (healN:ℕ)*M.P.upper = (stepN:ℕ)*M.P.upper+M.P.upper := by unfold healN; push_cast; ring
  have c1 : b+((n+1:ℕ):Time)*((healN:ℕ)*M.P.upper) = b+(n:Time)*((healN:ℕ)*M.P.upper)+(healN:ℕ)*M.P.upper := by push_cast; ring
  have c2 : b+((n+1+1:ℕ):Time)*((healN:ℕ)*M.P.upper) = b+((n+1:ℕ):Time)*((healN:ℕ)*M.P.upper)+(healN:ℕ)*M.P.upper := by push_cast; ring
  have half : b+((n+1:ℕ):Time)*((healN:ℕ)*M.P.upper) ≤ t := le_self_add.trans (c2.symm.trans_le room)
  obtain ⟨v,bv,vm,L⟩ := f.recovers sp ab root n (Nat.le_succ n) NR half
  have d1 : v+(stepN:ℕ)*M.P.upper ≤ b+((n+1:ℕ):Time)*((healN:ℕ)*M.P.upper) := by
    have g : (stepN:ℕ)*M.P.upper ≤ (healN:ℕ)*M.P.upper := by rw [up1]; exact le_self_add
    rw [c1]
    exact add_le_add vm g
  obtain ⟨d,vd,dl,kn,T⟩ := f.settles sp le_rfl (ab.trans bv) L (d1.trans half)
  have dq : d ≤ b+((n+1+1:ℕ):Time)*((healN:ℕ)*M.P.upper) := (dl.trans d1).trans (by rw [c2]; exact le_self_add)
  intro q l u j jn
  have l' := dq.trans l
  by_cases jm : j < n
  · exact L.chain j jm q (vd.le.trans l') u
  · have je : j = n := by omega
    subst je
    obtain ⟨p1,p2,p3⟩ := T.link kn l' u
    exact ⟨p1,p2,p3,(linked_addr T kn (m := j) (fun q l g => L.addr q (vd.le.trans l) g) l' u).1⟩

end arm

end
end Gacs.Paper.SteadyBirth.Chan
