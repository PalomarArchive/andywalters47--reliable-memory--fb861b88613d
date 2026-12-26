module

public import Estuary23.PacedFork23
public import Estuary23.Pin
public import Gacs.Paper.Frontier.PathHue
public import Gacs.Paper.Frontier.CaptureHue

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15 Seventeen.Locus
open Stage WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}
  {a c t : Time} {o y : ℤ} {k i : ℕ} {d : Bool}
open Ridge
namespace Tide
variable {u v P : Time}


theorem wideJoint (d : Bool) : Joint j e (e.a+10*j.s.high) d := by
  let P := e.a+10*j.s.high
  let r := e.a+7*j.s.high
  have start : r+3*j.s.high = P := by unfold r P;ring
  have guard : j.protectedBand (focus j.s e.x d) e.a r e.v := by
    have right : e.v ≤ e.a+2*j.s.next.high := e.soon
    have fee := passage_room j.s (Assembly.receiver.room g)
    have pos := high_pos j
    have wide := large_half j
    apply j.flank_watch e.wideAt
    · unfold focus leftEdge
      rw [abs_le]
      split <;> omega
    · unfold r
      rify at pos fee wide ⊢;linarith only [pos,fee,wide]
    rify at pos fee right wide ⊢;linarith only [pos,fee,right,wide]
  have strike {z : ℤ} {a b : Time} (site : band j.s e.x d z)
      (since : P ≤ a) (endAt : b ≤ e.v) (bad : ¬Quiet j.s j.L j.h z a b) :
      ∃ x t, j.strike (focus j.s e.x d) r e.v x t ∧ |x-z| ≤ 6*(j.s.B:ℤ) ∧
        a < t+5*j.s.high ∧ t ≤ b+3*j.s.high := by
    unfold Quiet at bad
    push Not at bad
    obtain ⟨x,close,t,lo,hi,damage⟩ := bad
    refine ⟨x,t,⟨reach_of_band site close,?_,hi.trans (add_le_add_left endAt _),damage⟩,
      close,lo,hi⟩
    have H := high_pos j
    rify at start since lo H ⊢
    linarith only [start,since,lo,H]
  intro p q ip iq a b u v pa bv pu vv failP failQ
  obtain ⟨x,t,sx,px,_,upper⟩ := strike ip pa bv failP
  obtain ⟨y,l,sy,qy,lower,_⟩ := strike iq pu vv failQ
  obtain ⟨close,late,_⟩ := j.near_hit guard sx sy
  constructor
  · unfold Restore.near at close
    rw [abs_le] at px qy ⊢
    omega
  rify at upper lower late ⊢
  linarith only [upper,lower,late]


def pocketAt (s : Level) (X : ℤ) (i : ℕ) (y : ℤ) :=
  20*|y-Nineteen.place s X i| ≤ (s.next.B:ℤ)

theorem quarterIn {s : Level} {X z : ℤ} (site : i=s.Q/4 ∨ i=3*(s.Q/4))
    (part : pocketAt s X i z) :
    X < z ∧ z < X + (s.next.B:ℤ) := by
  have B : 0 < (s.B:ℤ) := by exact_mod_cast (limits s).2.1
  have size := reach_modulus s
  have low := mul_le_mul_of_nonneg_right
    (show (s.Q:ℤ) ≤ 5*(i:ℤ) by omega) B.le
  have high := mul_le_mul_of_nonneg_right
    (show 5*(i:ℤ) ≤ 4*(s.Q:ℤ) by omega) B.le
  have eq : (s.next.B:ℤ) = (s.Q:ℤ)*s.B := by rw [(limits s).1,Nat.cast_mul]
  rw [mul_assoc,←eq] at low
  rw [mul_assoc,mul_assoc,←eq] at high
  have pos := width s
  unfold pocketAt Nineteen.place at part
  have lo := neg_le_abs (z-(X+i*(s.B:ℤ)))
  have hi := le_abs_self (z-(X+i*(s.B:ℤ)))
  omega

theorem wideQuarter (j : MachineStage g) (e : j.New) :
    ∃ i < j.s.Q, (i=j.s.Q/4 ∨ i=3*(j.s.Q/4)) ∧
      ∀ z, pocketAt j.s e.x i z → Quiet j.s j.L j.h z (e.a+10*j.s.high) e.v := by
  let q := j.s.Q/4
  have size := reach_modulus j.s
  have left : q < j.s.Q := by unfold q;omega
  have right : 3*q < j.s.Q := by unfold q;omega
  have inBand {k z} (kq : k=q ∨ k=3*q) (key : pocketAt j.s e.x k z) :
      band j.s e.x true z := by
    have hl := quarterIn kq key
    simp only [band,leftEdge,ite_true]
    omega
  by_contra! fail
  obtain ⟨x,xNear,hx⟩ := fail q left (.inl rfl)
  obtain ⟨y,yNear,hy⟩ := fail (3*q) right (.inr rfl)
  have hit := (wideJoint (g:=g) (j:=j) (e:=e) true x y (inBand (.inl rfl) xNear)
    (inBand (.inr rfl) yNear) _ _ _ _ le_rfl le_rfl le_rfl le_rfl hx hy).1
  have B : 0 < (j.s.B:ℤ) := by exact_mod_cast (limits j.s).2.1
  have sep := mul_le_mul_of_nonneg_right
    (show (j.s.Q:ℤ) ≤ 4*(q:ℤ)+3 by unfold q;omega) B.le
  have w := width j.s
  rw [← (show (j.s.next.B:ℤ) = (j.s.Q:ℤ)*j.s.B by rw [(limits j.s).1,Nat.cast_mul]),
      add_mul,mul_assoc] at sep
  rw [abs_le] at hit
  unfold pocketAt Nineteen.place at xNear yNear
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc] at yNear
  have lo := (mul_le_mul_of_nonneg_left (neg_le_abs _) (by decide : (0:ℤ) ≤ 20)).trans yNear
  have hi := (mul_le_mul_of_nonneg_left (le_abs_self _) (by decide : (0:ℤ) ≤ 20)).trans xNear
  omega

theorem noMemberInside {l : Time} (d : Bool)
    (inter : e.x < y ∧ y < e.x + (j.s.next.B:ℤ))
    (born : j.priorCell (Ten.shift e.x (!d) j.s.next.B) l ⟨y,t⟩) :
    (headAt j.r j.h ⟨y,t⟩).kind ≠ .member := by
  intro m
  have lawful := j.legal_read y t
  unfold Twelve.legal at lawful
  rw [show (headAt j.r j.h ⟨y,t⟩).toHead.kind = _ from m] at lawful
  change innerAddr j.s (headAt j.r j.h ⟨y,t⟩).addr.val at lawful
  have pos : 0 < (j.s.B:ℤ) := by exact_mod_cast (limits j.s).2.1
  have low := mul_nonneg lawful.1 pos.le
  have high := mul_lt_mul_of_pos_right lawful.2 pos
  rw [←(show (j.s.next.B:ℤ) = (j.s.Q:ℤ)*j.s.B by rw [(limits j.s).1,Nat.cast_mul])] at high
  have loc := born.1.2.2
  change y = Ten.shift e.x (!d) j.s.next.B + (headAt j.r j.h ⟨y,t⟩).addr.val*j.s.B at loc
  cases d <;> simp only [Ten.shift,Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,
    ite_false] at loc <;> omega

theorem stripPaid (j : MachineStage g) :
    2000*halfRead j.s+400*j.s.high ≤ ((j.s.Q/100:ℕ):Time)*(1000000*j.s.low) := by
  have N := reach_modulus j.s
  have bill : ((3000*j.s.Q+600:ℕ):Time) ≤ ((j.s.Q/100:ℕ):Time)*1000000 := by
    exact_mod_cast (show 3000*j.s.Q+600 ≤ (j.s.Q/100)*1000000 from by omega)
  have p := mul_le_mul_of_nonneg_right bill (show 0 ≤ j.s.low from zero_le)
  have up := (limits j.s).2.2.2.2
  have u := mul_le_mul_of_nonneg_left up (show (0:Time) ≤ j.s.Q from zero_le)
  unfold halfRead
  push_cast at p
  rify at p up u ⊢
  linarith only [p,up,u]

theorem stripPocket {c x : ℤ} (site : i=j.s.Q/4 ∨ i=3*(j.s.Q/4))
    (inside : 25*|c-Nineteen.place j.s e.x i| ≤ (j.s.next.B:ℤ))
    (safe : ∀ z, pocketAt j.s e.x i z → Quiet j.s j.L j.h z (e.a+10*j.s.high) e.v)
    (near : |x-c| ≤ ((j.s.Q/100:ℕ):ℤ)*j.s.B) :
    Quiet j.s j.L j.h x (e.a+10*j.s.high) e.v ∧ e.x < x ∧ x < e.x+(j.s.next.B:ℤ) := by
  have width := mul_le_mul_of_nonneg_right
    (show (100:ℤ)*((j.s.Q/100:ℕ):ℤ) ≤ j.s.Q by omega) (show 0 ≤ (j.s.B:ℤ) by positivity)
  rw [mul_assoc,←(show (j.s.next.B:ℤ) = (j.s.Q:ℤ)*j.s.B by rw [(limits j.s).1,Nat.cast_mul])] at width
  have r := abs_sub_le x c (Nineteen.place j.s e.x i)
  have key : pocketAt j.s e.x i x := by unfold pocketAt;omega
  exact ⟨safe x key,quarterIn site key⟩
end Tide

theorem rootPocket (_init : j.startBirth) (shown : j.U.L.present e.read) {x : ℤ} {b : Time}
    (owner : LastOwner (g:=g) j e.x x b e.v)
    (short : e.v ≤ b+9000000*halfRead j.s)
    (site : i < j.s.Q)
    (safe : ∀ y, 25*|y-Nineteen.place j.s e.x i| ≤ (j.s.next.B:ℤ) →
      ∀ a, 10*j.s.high ≤ a → e.v ≤ a+reachSpan j.s → Quiet j.s j.L j.h y a e.v) :
    ∃ P W k, 10*j.s.high ≤ P ∧ W=P+4200*halfRead j.s ∧
      W+500050*halfRead j.s=b ∧ e.v ≤ P+reachSpan j.s ∧ k < j.s.Q ∧
      let y := Nineteen.place j.s e.x k
      let l := atCell j.A ⟨y,W⟩
      25*|y-Nineteen.place j.s e.x i| ≤ (j.s.next.B:ℤ) ∧
      Quiet j.s j.L j.h y P e.v ∧ Mature l (15000000*j.s.Q) ∧
      Twelve.colony y l.toHead = e.x ∧ beforeFinish l ∧
      l.color = e.read.2.1.core.val.color := by
  have size := Glass.Barrier.huge j
  have pos := Damage.positive j.s
  have span : reachSpan j.s = 10000000*halfRead j.s := by unfold reachSpan halfRead;ring
  have room : 10000000*halfRead j.s+6*j.s.high ≤ j.s.next.high := by
    rw [←span]
    exact (inside_full _).trans (le_add_self.trans (history_paid (Sprout.funds j)))
  have old : j.s.next.high < e.v := (le_add_self.trans_lt e.late)
  obtain ⟨P,date⟩ := exists_add_of_le (show 504250*halfRead j.s ≤ b by
    rify at pos size short room old ⊢; linarith only [pos,size,short,room,old])
  rw [add_comm] at date
  let W := P+4200*halfRead j.s
  let w := P+504200*halfRead j.s
  have when₀ : w+50*halfRead j.s=b := by unfold w;rw [date];ring
  have first : 10*j.s.high ≤ P := by
    rify at pos size short room old date ⊢;linarith only [pos,size,short,room,old,date]
  have enough : e.v ≤ P+reachSpan j.s := by
    rw [span]
    rify at pos size short date ⊢;linarith only [pos,size,short,date]
  obtain ⟨d,eq⟩ := exists_add_of_le (show 2*j.s.high ≤ w by
    have : P ≤ w := le_self_add
    rify at first pos this ⊢;linarith only [first,pos,this])
  rw [add_comm] at eq
  have pd : P ≤ d := by unfold w at eq;rify at eq size pos ⊢;linarith only [size,pos,eq]
  have dw : d+j.s.high < w := by rify at eq pos ⊢;linarith only [pos,eq]
  have wb : w < b := by rify at size when₀ pos ⊢;linarith only [pos,size,when₀]
  have dv := dw.le.trans (wb.le.trans owner.2.1)
  have start : d ≤ e.v := le_self_add.trans dv
  have ready : 2*j.s.high ≤ d := (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 10) zero_le).trans (first.trans pd)
  have col (y) (r : 25*|y-Nineteen.place j.s e.x i| ≤ (j.s.next.B:ℤ)) :=
    j.quiet_column ((safe y r P first enough).inside pd le_rfl) ready
  have row := e.cap.1.2.2
  have f := Sprout.funds j
  have window := enough.trans (add_le_add_left pd _)
  obtain ⟨k,hold⟩ := rooted (j.protocol f) j.clearClock j.orders col
    (Sprout.stamped row site) start window
  have off := k.inside window
  have q := safe _ off P first enough
  have c := col _ off
  have b₀ : b ≤ k.old.t := by
    by_contra! early
    have later := k.dates.1
    refine owner.1.2 _ _ early ?_ k.mem
    rw [mul_assoc]
    change b ≤ k.old.t+600*halfRead j.s
    rify at size pos when₀ eq later ⊢;linarith only [pos,size,when₀,eq,later]
  have wt := wb.le.trans b₀
  have law := j.table f
  have seen (r) (key : r ∈ Set.Icc d e.v) :=
    j.quiet_see (q.inside pd le_rfl) ready key.1 key.2
  have line := initial_segment (c.short k.dates.2) law hold k.mem dw wt
  have m : heldFrom j.A e.x w k.old := line
  have look := seen w ⟨le_self_add.trans dw.le,wb.le.trans owner.2.1⟩
  have clear := seen _ k.dates
  have no : (atCell j.A ⟨k.old.x,w⟩).kind ≠ .member := by
    intro on
    have here := (m.current c law dw k.dates.2 clear look on).1
    apply owner.1.2 _ _ wb _ here
    rw [mul_assoc]
    change b ≤ w+600*halfRead j.s
    exact when₀.ge.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  obtain ⟨h₀⟩ := c.lifetime (z':=k.old) wt m.2.2 dw k.dates.2 look window
  have mature : Mature (atCell j.A ⟨k.old.x,w⟩) (15000000*j.s.Q) :=
    ⟨m.2.2 _ ⟨le_rfl,wt⟩,no,(h₀.old law no k.mem.2).trans (Nat.add_le_add_left h₀.charges _)⟩
  have Ww : W ≤ w := by
    unfold W w; exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have WP : P+j.s.high < W := by
    unfold W; rify at size pos ⊢; linarith only [size,pos]
  have col₀ := j.quiet_column q (show 2*j.s.high ≤ P by rify at first pos ⊢; linarith only [first,pos])
  have past := j.quiet_column (q.inside le_rfl (wb.le.trans owner.2.1))
    (show 2*j.s.high ≤ P by rify at first pos ⊢; linarith only [first,pos])
  have limit : 15000000*j.s.Q ≤ lossJ j.s := by
    exact (Nat.mul_le_mul_right j.s.Q (by decide : 15000000 ≤ 6*attribUnits)).trans
      (le_self_add.trans le_self_add)
  have intact := past.old_unbroken law j.orders ((wb.le.trans owner.2.1).trans enough) mature limit
  have alive (t) (date₀ : t ∈ Set.Icc W w) :=
    past.old_live intact (WP.trans_le date₀.1) date₀.2 law mature.live
  have earlier : heldFrom j.A e.x W k.old := by
    refine ⟨Ww.trans wt, k.mem, ?_⟩
    intro t h'
    rcases le_total w t with lt|gt
    · exact m.2.2 t ⟨lt,h'.2⟩
    exact alive t ⟨h'.1,gt⟩
  have there := j.quiet_see q
    (show 2*j.s.high ≤ P by rify at first pos ⊢; linarith only [first,pos])
    (le_self_add.trans WP.le) (Ww.trans (wb.le.trans owner.2.1))
  obtain ⟨sub⟩ := past.lifetime (z':=⟨k.old.x,w⟩) Ww alive WP le_rfl there
    ((wb.le.trans owner.2.1).trans enough)
  have old := (sub.older_role law mature).former
  obtain ⟨h⟩ := col₀.lifetime (z':=k.old) earlier.1 earlier.2.2 WP k.dates.2 there enough
  have ink : (atCell j.A ⟨k.old.x,W⟩).color = e.read.2.1.core.val.color :=
    (Splice.flows (Splice.fixed j) h).trans ((Splice.path_hue (Splice.fixed j) k.trace window).trans
      (WorkBand.row_hue (Ribbon.receiver305 g) j shown e.cap site))
  obtain ⟨n,lim,addr⟩ := Splice.spot k.mem
  have cut : W+500050*halfRead j.s = b := by unfold W;rw [date];ring
  refine ⟨P,W,n,first,rfl,cut,enough,lim,?_⟩
  dsimp only
  change k.old.x = Nineteen.place j.s e.x n at addr
  rw [←addr]
  exact ⟨off,q,⟨earlier.2.2 _ ⟨le_rfl,earlier.1⟩,old,
    (h.old law old k.mem.2).trans (Nat.add_le_add_left h.charges _)⟩,
    earlier.colony col₀ law WP k.dates.2 clear,h.prior_role law old k.mem.2,ink⟩
end
end Gacs.Paper.Frontier.Cradle.Glass
