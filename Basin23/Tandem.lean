module

public import Basin23.Reef

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Soundings
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4800
set_option maxHeartbeats 2800000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}
  {init : j.startBirth} {a : Row j e} {c w U : Time}

open Harbor


/-- Only the selected row is at issue. An already late family of
summits gives the direct route even if the narrow seed was present. -/
def excluded (r : Row j e) (i : j.startBirth) :=
  ¬Basin.Seeded r ∨ ∀ p : Slot r i, r.z+2000*halfRead j.s ≤ p.s.summit

theorem boundAt (h : excluded a init) (p : Slot a init)
    (recent : a.z ≤ p.s.summit+1100000000000000000000000000*halfRead j.s) :
    a.z+2000*halfRead j.s ≤ p.s.summit := by
  rcases h with h|late
  case inr => exact late p
  by_contra! short
  have price := summitRoom p
  have H := Span.wide j
  have hi := Damage.positive j.s
  obtain ⟨u,eq⟩ := exists_add_of_le (show 20*j.s.high ≤ a.z by
    rify at price H hi short ⊢
    linarith only [price,H,hi,short,NNReal.coe_nonneg p.p.u])
  rw [add_comm] at eq
  exact h ⟨u,eq.symm,basinSeed p short recent eq.symm⟩

namespace Slot
variable (p : Slot a init)

/-- Absence of the short and mismatched exceptions tests the *same* flight
against two independently obtained active member observations. -/
theorem pricedPermission (after : a.z+2000*halfRead j.s ≤ p.s.summit) (no : ¬Mismatch a p) :
    a.z+2000*halfRead j.s ≤ p.s.summit ∧
    (j.U.Tr p.f.vote.arg).1.approval a.d = true ∧
    (j.U.Tr p.f.vote.arg).1.core.val.color = e.read.2.1.core.val.color := by
  have dry : j.clearBand p.p.y (a.z+18*j.s.high) a.T := by rw [p.home];exact a.dry
  have mem : belonging j.A p.p.y a.y a.T := by rw [p.home];exact a.mem
  have prev : ∀ c, a.z+21*j.s.high ≤ c → c+3*j.s.high ≤ a.T → ¬captures j.r j.h p.p.y c := by
    rw [p.home]
    exact fun c left right => a.last c left (le_self_add.trans right) (right.trans a.signal.1.le)
  have owners : ∀ X b, LastOwner (g:=g) j p.p.y X b a.T → b < a.z+2000018*j.s.high := by
    rw [p.home];exact a.owners
  have both := Thrust.bothBefore init p.p p.s p.first after dry mem prev owners
    a.offset a.signal.2.2.2.1 a.d (j.data a.y a.T).core.val.color a.signal.2.2.2.2.1 rfl
  rw [p.home] at both
  have yes : (j.U.Tr p.f.vote.arg).1.approval a.d = true := by
    cases h : (j.U.Tr p.f.vote.arg).1.approval a.d with
    | false => exact (no ⟨after,both.1,both.2,.inl h⟩).elim
    | true => rfl
  have hue : (j.data a.y a.T).core.val.color = (j.U.Tr p.f.vote.arg).1.core.val.color :=
    Classical.byContradiction fun h => no ⟨after,both.1,both.2,.inr ⟨yes,h⟩⟩
  exact ⟨after,yes,hue.symm.trans a.signal.2.2.2.2.2⟩

theorem pricedAnswer (after : a.z+2000*halfRead j.s ≤ p.s.summit) (no : ¬Mismatch a p) :
    a.z+2000*halfRead j.s ≤ p.s.summit ∧
    signaled j e (!a.d) (Wings.word (g:=g) j a.o p.p.u) ∧
    ∀ w : j.U.S, w.2 = j.U.Tr p.f.vote.arg → signaled j e (!a.d) w := by
  obtain ⟨after,yes,hue⟩ := p.pricedPermission after no
  have act := executedReal (j:=j) p.f.vote.arg
  have live := bidLive act yes
  obtain ⟨active,alive,bid,order⟩ := Wings.dualVote act live yes
  have matchHue := (act.live_hue active live).symm.trans hue
  have center : p.f.vote.arg.center = Wings.word (g:=g) j a.o p.p.u := by
    rw [←p.home]
    exact (Duet.Any.vote_seat p.fits p.cap p.center active.1).trans (Nineteen.raw_at j.r j.h j.gridline p.cap)
  refine ⟨after,?_,?_⟩
  · rw [←center]
    unfold signaled
    rw [Bool.not_not]
    exact ⟨active.1,active.2,bid,matchHue⟩
  intro w out
  change w.2.1.kind ≠ .vac ∧ w.2.1.kind ≠ .latent ∧ (w.2.1.req (!(!a.d))).on = true ∧
    w.2.1.core.val.color = _
  rw [out,Bool.not_not]
  exact ⟨live,alive.2,order,hue⟩

end Slot

local notation "runner" => GTargets.relight_bound

/-- If the signal must cross a real task, its canonical output is the one
tested at this task's own summit. Its start need not be the first capture. -/
theorem pricedSwitch (h : excluded a init) (good : ∀ p : Slot a init, ¬Mismatch a p)
    (finish : installed j init) (right : U ≤ a.T) (left : a.z ≤ U)
    (charge : Charge j e a.o U a.x a.z)
    (live : j.U.L.present (decoded j.r j.h a.o U)) :
    onNext j e a.o (!a.d) U := by
  intro k loc early later stop guard same
  have byT := early.trans right
  have cap := Loading.Post.firstCut (Ribbon.receiver305 g) j k (Assembly.receiver.room g) init
  have stamp : captures j.r j.h a.o k.u := by rw [←loc];exact cap
  have cost := charge.timely live early (fun t l r => same t ⟨l,r⟩)
  have mx : k.u ≤ a.z+21*j.s.high := (a.recentCap stamp byT).le
  have soon : a.z ≤ k.u+j.s.next.high+603*halfRead j.s :=
    left.trans (cost.trans le_self_add)
  have start : k.a ≤ k.u := (Twenty.first j.r j.h k.event).1
  have bound := k.event.2.2.2.trans (add_le_add_left start _)
  let b := decide (skip k runner init = 1)
  let f := Harbor.chosen k init b
  have eq := chosen_eq k init b
  have center : f.home = Nineteen.letter j.r.tracks (Nineteen.block j.s j.L j.h k.x k.u) := chosen_home k init b
  let p : Slot a init :=
    ⟨(completed k).window,itinerary k runner init,loc,cap,mx,soon,bound,_,f,
      fitsChosen k init b,center,.inr ⟨k,byT,stop,rfl,HEq.rfl,HEq.rfl⟩⟩
  have out : (decoded j.r j.h a.o k.v).2 = j.U.Tr p.f.vote.arg := by
    rw [←loc]
    exact (exactOutput k init finish).trans (congrArg j.U.Tr eq.symm)
  have atTop := boundAt h p (switchNear p k rfl later guard left live same)
  have bid := (p.pricedAnswer atTop (good p)).2.2 _ out
  exact ⟨bid.1,fun _ => bid⟩

theorem tandem (clock : Twenty.Clock j.r j.h j.c j.M)
    (finish : installed j init) (old : Prior a) (h : excluded a init) :
    Newborn.originAt j e ∨ ∃ p : Slot a init, Mismatch a p := by
  by_cases m : ∃ p : Slot a init, Mismatch a p
  · exact .inr m
  have good : ∀ p : Slot a init, ¬Mismatch a p := fun p bad => m ⟨p,bad⟩
  left
  obtain ⟨p,base,wide,byT,last⟩ := initial init old
  obtain ⟨after,word,_⟩ := p.pricedAnswer (boundAt h p (summitNear init a old p last)) (good p)
  obtain ⟨funded,upper,floor⟩ := p.prices base wide after
  let U := min a.T p.s.summit
  have right : U ≤ a.T := min_le_left _ _
  have height : U ≤ p.s.summit := min_le_right _ _
  have first : p.p.u ≤ U := le_min byT p.s.above.date.1
  have afterHit : a.z ≤ U := le_min (le_self_add.trans a.offset) (le_self_add.trans after)
  have left : a.T ≤ U+1000000000000000000000000000*halfRead j.s := by
    unfold U
    rcases le_total a.T p.s.summit with h|h
    · rw [min_eq_left h]
      exact le_self_add
    rw [min_eq_right h]
    exact floor
  have charge := Slot.chargeAt (a:=a) init clock left right
  have strip : linkedDates j.r j.h a.o p.p.u U := by
    rw [←p.home]
    exact link p.p p.s p.cap base height p.span
  have stamp : captures j.r j.h a.o p.p.u := by rw [←p.home];exact p.cap
  have bid : signaled j e (!a.d) (decoded j.r j.h a.o U) := by
    apply paidDisplay init a.side stamp first ((le_self_add.trans funded).trans first)
      charge.recent.le (charge.recent.le.trans upper) strip
    intro t period found
    have eq := le_antisymm (last t (period.2.trans right) found) period.1
    rw [eq]
    exact word
  obtain ⟨⟨w,ok⟩,live⟩ := charge.result a.side bid
    (pricedSwitch h good finish right afterHit charge bid.1)
  rw [a.side] at live
  exact .inl ⟨(!a.d,w),ok,live⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Soundings
