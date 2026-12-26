module

public import Chan.Lineage
public import Chan.Land

/-! **Along the arm, with no input on the heir.** The step of `Land.march` took as an input that a new growth cell beside a
steady sender is a steady sender soon. Here this is proved from `Lineage`: the first date at which the next pitch is a growth
cell is an installation by the sender behind it, the link made there lasts, and the cell is a sender from its first own switch
on. The last cell of the arm is linked in the same way, and it is not a sender. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Chan
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Control Gap15
open Ten (Input Rob)
open scoped Classical ENNReal
noncomputable section
set_option linter.unusedSectionVars false

section call
variable {s : Level} [Wide s] {i : Input (Control.S s)} {d : Control.D s} {k : Bool}

/-- A growth wish which a cell shows is its stored wish. -/
theorem actor_growth {v : Control.S s} {j : Bool} (e : (Control.actor v).wish j = .channel k) : v.2.wish j = .channel k := by
  change (if _ then Kind.latent else v.2.wish j) = _ at e
  split at e
  · exact Kind.noConfusion e
  · exact e

/-- Only an arm cell toward k or a member can wish to grow toward k. -/
theorem grower (w : wishStep i k = .channel k) : i.center.2.kind.extension k ∨ i.center.2.kind = .member := by
  unfold wishStep at w
  split_ifs at w with a b c e
  rcases e.2.2.2.1 with x|x
  · exact .inl x.1
  · exact .inr x.2

/-- **Where a growth cell comes from.** A call at an occupied site which is not a growth cell toward k writes one only in
one way: the cell is dormant, the cell behind it is adjacent, and its growth timer for that side is due. -/
theorem _root_.Gacs.Paper.SteadyBirth.Obeys.grownC (o : Obeys i d) (n : i.center.2.kind ≠ .channel k) (g : d.kind = .channel k) :
    i.center.2.kind = .latent ∧ dueExt i (!k) false ∧ i.adjacent (!k) = true := by
  have kd := o.kind
  by_cases l : i.center.2.kind = .latent
  · rw [ite_eq_left l,g] at kd
    refine ⟨l,?_⟩
    have w := dormant_wake o.pure
    generalize dormant' i = e at kd w
    cases w with
    | start => exact Kind.noConfusion (show Kind.channel k = .germ from kd)
    | hold w p => exact Kind.noConfusion ((show Kind.channel k = i.center.2.kind from kd).trans l)
    | gone j n a => exact Kind.noConfusion (show Kind.channel k = .vac from kd)
    | member j q a w => exact Kind.noConfusion (show Kind.channel k = .member from kd)
    | expand j K x e v a h c =>
      have kk : Kind.channel k = K := kd
      rcases v with ⟨r,_⟩|⟨g',r,due⟩
      · exact Kind.noConfusion (kk.trans r)
      · cases g'
        · have kj : k = !j := Kind.channel.inj (show Kind.channel k = .channel (!j) from kk.trans r)
          subst kj
          rw [Bool.not_not]
          exact ⟨due,a⟩
        · exact Kind.noConfusion (show Kind.channel k = .growth (!j) from kk.trans r)
  · rw [ite_eq_right l,g] at kd
    exfalso
    unfold living at kd
    cases t : timerOut i with
    | none =>
      rw [t] at kd
      exact Kind.noConfusion (show Kind.channel k = .latent from kd)
    | some r =>
      rw [t] at kd
      dsimp only at kd
      split at kd
      · unfold finish at kd
        split at kd
        · exact Kind.noConfusion (show Kind.channel k = .latent from kd)
        · exact Kind.noConfusion (show Kind.channel k = .member from kd)
      · exact n (show i.center.2.kind = .channel k from kd.symm)

end call

/-- The addresses which a channel cell may have (T12). -/
def within (s : Level) (X : ℤ) : Prop := usual s X ∧ -(s.Q:ℤ)+1 ≤ X ∧ X ≤ 2*s.Q-2

section time
variable {s : Level} [Wide s] {S D : Type} {M : Rob S D} {z : Law s M} {h : History ℤ S} {x u y : ℤ} {a b t : Time} {k : Bool}

/-- The first switch after d, up to a given one. -/
theorem after (r : rightConstant h) (f : finiteSwitches h) {d v : Time} (dv : d < v) (sv : switch h y v) :
    ∃ v₁, d < v₁ ∧ v₁ ≤ v ∧ switch h y v₁ ∧ ∀ τ, d ≤ τ → τ < v₁ → h y τ = h y d := by
  have fin : {τ | d < τ ∧ τ ≤ v ∧ switch h y τ}.Finite := (f y v).subset fun _ e => ⟨e.2.1,e.2.2⟩
  have ne : fin.toFinset.Nonempty := ⟨v,fin.mem_toFinset.mpr ⟨dv,le_rfl,sv⟩⟩
  have e : d < fin.toFinset.min' ne ∧ fin.toFinset.min' ne ≤ v ∧ switch h y (fin.toFinset.min' ne) :=
    fin.mem_toFinset.mp (Finset.min'_mem _ ne)
  have m : ∀ τ, d < τ → τ ≤ v → switch h y τ → fin.toFinset.min' ne ≤ τ :=
    fun τ a b c => Finset.min'_le _ _ (fin.mem_toFinset.mpr ⟨a,b,c⟩)
  generalize fin.toFinset.min' ne = w at e m
  refine ⟨w,e.1,e.2.1,e.2.2,fun τ l g => ?_⟩
  by_contra n
  obtain ⟨c,p,j,sc⟩ := change_between r l n
  exact (j.trans_lt g).not_ge (m c p ((j.trans g.le).trans e.2.1) sc)

/-- A port which shows an adjacent cell shows the cell one pitch away, and that cell is in sight. -/
theorem _root_.Gacs.Paper.SteadyBirth.Law.adjacent_sideC (z : Law s M) (h : History ℤ S) (x : ℤ) (q : Time) (j : Bool)
    (ad : (z.look h x q).adjacent j = true) :
    seenLetter M.L (h (Ten.shift x j M.B) q) ∧ (z.look h x q).side j = z.cell (h (Ten.shift x j M.B) q) := by
  have ad' : (if M.L.present (Ten.neighborhood M.L M.B (atTime h q) x).center ∧
      seenLetter M.L ((Ten.neighborhood M.L M.B (atTime h q) x).side j)
      then (Ten.neighborhood M.L M.B (atTime h q) x).adjacent j else false) = true := ad
  split at ad'
  · rename_i c
    have a2 : (Ten.port M.L M.B (atTime h q) x j).2 = true := ad'
    by_cases e : ∃ r, Ten.neighbor M.L M.B (atTime h q) x j r
    · rw [Ten.port,dite_eq_left e] at a2
      have ch : e.choose = Ten.shift x j M.B := (of_decide_eq_true a2).1
      have sd : (Ten.neighborhood M.L M.B (atTime h q) x).side j = h (Ten.shift x j M.B) q := by
        change (Ten.port M.L M.B (atTime h q) x j).1 = _
        rw [Ten.port,dite_eq_left e]
        change h e.choose q = _
        rw [ch]
      have see := c.2
      rw [sd] at see
      refine ⟨see,?_⟩
      change z.cell (if seenLetter M.L ((Ten.neighborhood M.L M.B (atTime h q) x).side j) then _ else _) = _
      rw [sd,ite_eq_left see]
    · rw [Ten.port,dite_eq_right e] at a2
      exact Bool.noConfusion a2
  · exact Bool.noConfusion ad'

/-- An empty site reads nothing. -/
theorem _root_.Gacs.Paper.SteadyBirth.Law.blindC (z : Law s M) (h : History ℤ S) (x : ℤ) (q : Time) (j : Bool) (off : ¬M.L.present (h x q)) :
    (z.look h x q).side j = Control.vac s := by
  have e : ¬∃ r, Ten.neighbor M.L M.B (atTime h q) x j r := fun ⟨_,n⟩ => off n.1
  have sd : (Ten.neighborhood M.L M.B (atTime h q) x).side j = M.L.vacancy.vac := by
    change (Ten.port M.L M.B (atTime h q) x j).1 = _
    rw [Ten.port,dite_eq_right e]
  change z.cell (if seenLetter M.L ((Ten.neighborhood M.L M.B (atTime h q) x).side j) then _ else _) = _
  rw [sd]
  split <;> exact z.vacant

/-- **The first date of a growth cell.** At a site which is watched from a on, where a birth gives a dormant cell and which
shows no growth cell toward k in the first upper period: the first date d at which it shows one is a switch whose call read,
after a and less than an upper period before d, an occupied site which was not such a cell. -/
theorem _root_.Gacs.Paper.SteadyBirth.Law.convertedC (z : Law s M) (pass : passed M h) (legal : Regular M.L.vacancy M.B h) {q₁ : Time}
    (gx : ∀ τ, a ≤ τ → τ ≤ q₁ → guard M h x τ true)
    (new : ∀ τ, a < τ → τ ≤ q₁ → Ten.birth M.L h x τ → (z.at' h x τ).kind = .latent)
    (bare : ∀ τ, a ≤ τ → τ ≤ a+M.P.upper → (z.at' h x τ).kind ≠ .channel k)
    (aq : a ≤ q₁) (g : (z.at' h x q₁).kind = .channel k) :
    ∃ d u, a < u ∧ u < d ∧ d < u+M.P.upper ∧ d ≤ q₁ ∧ switch h x d ∧ (z.at' h x d).kind = .channel k ∧
      (∀ τ, a ≤ τ → τ < d → (z.at' h x τ).kind ≠ .channel k) ∧ M.L.present (h x u) ∧
      Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B (atTime h u) x) (h x d) := by
  obtain ⟨d,ad,dq,sw,gd,before⟩ := firstExit legal.right legal.finite (P := fun v => (z.cell v).2.kind ≠ .channel k) aq
    (bare a le_rfl le_self_add) (fun n => n g)
  have gd' : (z.at' h x d).kind = .channel k := not_not.mp gd
  have late : a+M.P.upper < d := by
    by_contra c
    exact bare d ad.le (not_lt.mp c) gd'
  obtain ⟨w,c,i,_⟩ := prior legal.finite (zero_le.trans_lt ad) sw
  have ond : M.L.present (h x d) := (z.present _).mpr fun e => Kind.noConfusion (gd'.symm.trans e)
  have onw : M.L.present (h x w) := by
    by_contra off
    have l := new d ad dq ⟨ond,h x w,⟨w,i.1,fun τ l1 l2 => throughout legal.right i l1.le l2⟩,off⟩
    exact Kind.noConfusion (gd'.symm.trans l)
  obtain ⟨u,_,ud,lt,eq,made⟩ := observation pass legal.right legal.finite c i onw (gx d ad.le dq)
  have pl : 0 < M.P.lower/4 := by have := M.P.pos; positivity
  refine ⟨d,u,lt_of_add_lt_add_right (late.trans lt),(lt_add_of_pos_right _ pl).trans_le ud,lt,dq,sw,gd',before,?_,made⟩
  rw [eq]; exact onw

theorem not_mild_member (k : Bool) : ¬mild k .member := by unfold mild; cases k <;> decide

/-- **The next pitch has received its growth cell from the sender behind it**, at the switch d: the two are linked there, the
surroundings of the pair hold from d on, the site showed no growth cell toward k before, and the new cell has no growth wish
before its first own call. -/
structure Landed (z : Law s M) (h : History ℤ S) (x : ℤ) (k : Bool) (a d t : Time) : Prop where
  knot : Knot z h x (giver M x k) k d
  tie : Tie z h x (giver M x k) k d t
  before : ∀ τ, a ≤ τ → τ < d → (z.at' h x τ).kind ≠ .channel k
  wish : (z.at' h x d).wish k ≠ .channel k

namespace Landed
variable {d : Time} (L : Landed z h x k a d t)
include L

/-- The address of the new cell is one step beyond its sender's, at all times. -/
theorem addr {τ : Time} (l : d ≤ τ) (g : τ ≤ t) :
    (z.at' h x τ).core.val.addr.val = (z.at' h (giver M x k) d).core.val.addr.val + sign k := by
  have H := L.tie.bound L.knot l g
  have b := L.knot.bond.addr
  rw [Thirteen.reverse_sign] at b
  have e : (z.at' h x τ).core.val.addr.val = (z.at' h x d).core.val.addr.val := congrArg (fun a : Address s => a.val) H.addr
  omega

/-- **The heir.** If the new cell is an arm cell which is not the last one, it is a sender from its first own switch on, and
each word it can write from d on carries the growth wish. -/
theorem sends (tip : ¬endCell k (z.at' h x d).core.val.toHead) (room : ¬channelLimit (z.at' h x d).repair.toActor k)
    (base : ¬endCell (!k) (z.at' h x d).core.val.toHead ∨ (z.at' h x d).core.val.addr.val = endAddr s k + sign k)
    {v : Time} (dv : d < v) (sv : switch h x v) :
    (∀ τ, v ≤ τ → τ ≤ t → Ready (z.cell (h x τ)) k) ∧
      ∀ τ, d ≤ τ → τ ≤ t → ∀ w, M.L.present w →
        Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B (atTime h τ) x) w → (z.cell w).2.wish k = .channel k := by
  refine ⟨fun τ l g => L.tie.readyC ⟨L.knot,tip,room,base⟩ dv sv l g,fun τ l g w onw made => ?_⟩
  have H := L.tie.bound L.knot l g
  obtain ⟨on,_,_⟩ := L.tie.link L.knot l g
  have pair := L.tie.pair L.knot l g
  have o := z.writes (h := h) (x := x) (b := τ) on made
  have hi : (z.at' h x τ).core.val.age.val ≤ s.compute := H.lay.1.trans (L.tie.sender τ l g).high
  have ne : ¬endCell k (z.at' h x τ).core.val.toHead := by
    unfold endCell index at tip ⊢
    rw [H.addr]; exact tip
  have nl : ¬channelLimit (front (z.look h x τ)).center k := by
    intro m
    refine room ?_
    unfold channelLimit at m ⊢
    have a : (z.at' h x τ).core.val.addr.val = (z.at' h x d).core.val.addr.val := by rw [H.addr]
    exact a.symm.trans m
  have sup : armSupport (front (z.look h x τ)) k := by
    rcases base with n|n
    · refine .inl ⟨pair,?_⟩
      change ¬endCell (!k) (z.at' h x τ).core.val.toHead
      unfold endCell index at n ⊢
      rw [H.addr]; exact n
    · refine .inr ⟨⟨.inl H.kind,?_⟩,pair⟩
      change (z.at' h x τ).core.val.addr.val = _
      rw [H.addr]; exact n
  rw [o.wish ((z.present _).mp onw)]
  exact (child_wish (i := z.look h x τ) H.kind H.low hi sup ne nl).1

end Landed

/-- **The address which a growth sender hands on is legal**, as the next site reads it. -/
theorem _root_.Gacs.Paper.SteadyBirth.Law.fits_ofC (z : Law s M) (legal : Regular M.L.vacancy M.B h) {q : Time} (gy : guard M h y q true)
    (on : M.L.present (h y q)) (g : (z.at' h (giver M y k) q).kind = .channel k)
    (us : within s ((z.at' h (giver M y k) q).core.val.addr.val + sign k))
    (ar : arm s k ((z.at' h (giver M y k) q).core.val.addr.val + sign k)) : Chan.fits (z.look h y q) k := by
  have lv : (z.at' h (giver M y k) q).kind.live := by
    rw [g]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
  have e1 := (z.sender_at legal (.inl rfl) gy on ((z.live_iff _).mp lv)).1
  have ea : ((front (z.look h y q)).side (!k)).addr.val = (z.at' h (giver M y k) q).core.val.addr.val :=
    congrArg (fun v : Control.S s => v.2.core.val.addr.val) e1
  have ek : ((cells (z.look h y q)).side (!k)).kind = .channel k :=
    (congrArg (fun v : Control.S s => v.2.core.val.kind) e1).trans g
  have sl : slot (z.look h y q) (!k) = (z.at' h (giver M y k) q).core.val.addr.val + sign k := by
    unfold slot; rw [ea,Thirteen.reverse_sign]; ring
  have rng : slot (z.look h y q) (!k) ∈ Set.Ico (-(2*(s.Q:ℤ))) (3*(s.Q:ℤ)) := by
    rw [sl,Set.mem_Ico]
    unfold within usual at us
    omega
  refine ⟨rng,?_,⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩,?_,
    ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion (ek.symm.trans h)⟩,fun h => Kind.noConfusion h,
    fun h => Kind.noConfusion (ek.symm.trans h),fun _ _ => by rw [Bool.not_not]; exact ek.symm⟩
  · change usual s (slot (z.look h y q) (!k)) ∧ arm s (!!k) (slot (z.look h y q) (!k)) ∧
      -(s.Q:ℤ)+1 ≤ slot (z.look h y q) (!k) ∧ slot (z.look h y q) (!k) ≤ 2*s.Q-2
    rw [sl,Bool.not_not]; exact ⟨us.1,ar,us.2⟩
  · rw [ek]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩

end time

section arm
variable {s : Level} [Wide s] {S D : Type} {M : Rob S D} {z : Law s M} {h : History ℤ S} {o x y : ℤ} {a b t : Time} {k : Bool}
  {c N m R : ℕ} {A : ℤ}

/-- The addresses of an arm of R cells which starts beside a cell at address A, on its side k: A is on side k of the centre
of its colony; the m-th arm cell has a legal growth address; it is not at the outer end of the work period unless it is the
last one; and it is at the inner end only if it is the first cell beyond the colony. -/
def armSpan (s : Level) (k : Bool) (A : ℤ) (R : ℕ) : Prop :=
  (if k then center s ≤ A else A ≤ center s) ∧ ∀ m : ℕ, 1 ≤ m → m ≤ R →
    within s (A+m*sign k) ∧ arm s k (A+m*sign k) ∧ (m < R → (A+m*sign k) % s.Q ≠ endAddr s k ∧
      A+m*sign k ≠ (if k then 2*(s.Q:ℤ)-2 else -(s.Q:ℤ)+1)) ∧
      ((A+m*sign k) % s.Q ≠ endAddr s (!k) ∨ A+m*sign k = endAddr s k + sign k)

theorem armSpan.out (sp : armSpan s k A R) (m : ℕ) : if k then center s ≤ A+m*sign k else A+m*sign k ≤ center s := by
  have := sp.1
  cases k <;> simp [sign] at this ⊢ <;> omega

/-- The intended case: the root is the end cell of its colony on side k, and the arm has Q-1 cells. -/
theorem span_end (s : Level) (k : Bool) : armSpan s k (endAddr s k) (s.Q-1) := by
  have q := (stages s).1
  have c : center s = (s.Q:ℤ)/2 := rfl
  have ef : endAddr s false = 0 := rfl
  have et : endAddr s true = (s.Q:ℤ)-1 := rfl
  have sf : sign false = -1 := rfl
  have st : sign true = 1 := rfl
  refine ⟨?_,fun m m1 mQ => ?_⟩
  · cases k
    · change endAddr s false ≤ center s
      omega
    · change center s ≤ endAddr s true
      omega
  · cases k
    · have nf : (!false) = true := rfl
      have e : endAddr s false+(m:ℤ)*sign false = -(m:ℤ) := by rw [ef,sf]; ring
      have md : (-(m:ℤ)) % (s.Q:ℤ) = (s.Q:ℤ)-m := by
        rw [show -(m:ℤ) = ((s.Q:ℤ)-m)+(-1)*(s.Q:ℤ) by ring,Int.add_mul_emod_self_right]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [e,md,nf,et,ef,sf]
      refine ⟨?_,?_,fun lt => ?_,?_⟩
      · change (-(s.Q:ℤ) ≤ -(m:ℤ) ∧ -(m:ℤ) < 2*s.Q) ∧ -(s.Q:ℤ)+1 ≤ -(m:ℤ) ∧ -(m:ℤ) ≤ 2*s.Q-2
        omega
      · change -(m:ℤ) < 0
        omega
      · exact ⟨by omega,by simp; omega⟩
      · omega
    · have nt : (!true) = false := rfl
      have e : endAddr s true+(m:ℤ)*sign true = (s.Q:ℤ)-1+m := by rw [et,st]; ring
      have md : ((s.Q:ℤ)-1+m) % (s.Q:ℤ) = (m:ℤ)-1 := by
        rw [show (s.Q:ℤ)-1+m = ((m:ℤ)-1)+1*(s.Q:ℤ) by ring,Int.add_mul_emod_self_right]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [e,md,nt,et,ef,st]
      refine ⟨?_,?_,fun lt => ?_,?_⟩
      · change (-(s.Q:ℤ) ≤ (s.Q:ℤ)-1+m ∧ (s.Q:ℤ)-1+m < 2*s.Q) ∧ -(s.Q:ℤ)+1 ≤ (s.Q:ℤ)-1+m ∧ (s.Q:ℤ)-1+m ≤ 2*s.Q-2
        omega
      · change (s.Q:ℤ) ≤ (s.Q:ℤ)-1+m
        omega
      · exact ⟨by omega,by simp; omega⟩
      · omega

/-- **Pitch m leads the arm from b on.** It is a steady sender (`Sends`), not a germ, not a member under a freeze mark, at
address A + m·sign k; before b it showed no growth wish toward k (a is the start of the watch); and behind it the pitches
1..m are growth cells toward k, each a sibling of the one before, at all times of [b,t]. -/
structure Leads (z : Law s M) (h : History ℤ S) (o : ℤ) (k : Bool) (A : ℤ) (a : Time) (m : ℕ) (b t : Time) : Prop
    extends Sends z h o k m b t where
  body : ∀ q, b ≤ q → q ≤ t → (z.at' h (pitchAt M o k m) q).kind ≠ .germ
  still : mellow z h (pitchAt M o k m) b t
  addr : ∀ q, b ≤ q → q ≤ t → (z.at' h (pitchAt M o k m) q).core.val.addr.val = A+m*sign k
  early : ∀ q, a ≤ q → q < b → M.L.present (h (pitchAt M o k m) q) →
    (Control.actor (z.cell (h (pitchAt M o k m) q))).wish k ≠ .channel k
  chain : ∀ j, j < m → ∀ q, b ≤ q → q ≤ t → M.L.present (h (pitchAt M o k (j+1)) q) ∧
    (z.at' h (pitchAt M o k (j+1)) q).kind = .channel k ∧
      siblings (z.at' h (pitchAt M o k (j+1)) q).core.val (z.at' h (pitchAt M o k j) q).core.val (!k)

/-- **What is kept beyond `Land` and the root.** The addresses fit (`span`). No pitch of the arm shows a growth cell toward k
in the first upper period of the watch. A cell at a pitch of the arm which is not a growth cell toward k shows no growth
wish toward k. -/
structure Ground (z : Law s M) (h : History ℤ S) (o : ℤ) (k : Bool) (A : ℤ) (N R : ℕ) (a t : Time) : Prop where
  span : armSpan s k A R
  bare : ∀ j, 1 ≤ j → j ≤ N → ∀ q, a ≤ q → q ≤ a+M.P.upper → (z.at' h (pitchAt M o k j) q).kind ≠ .channel k
  quiet : ∀ j, 1 ≤ j → j ≤ N → ∀ q, a ≤ q → q ≤ t → M.L.present (h (pitchAt M o k j) q) →
    (z.at' h (pitchAt M o k j) q).kind ≠ .channel k → (Control.actor (z.cell (h (pitchAt M o k j) q))).wish k ≠ .channel k

end arm

end
end Gacs.Paper.SteadyBirth.Chan
