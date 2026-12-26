module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.WorkBandActive
public import Provenance22.Pin
public import Spent21.NoConversion

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Provenance
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Ballot WorkBand WorkBand.Cycle
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 6000

variable {g : Goal} {j : MachineStage g} {o : ℤ} {a v u w : Time}

theorem next_occupied (clear : j.clearBand o a w) (early : a+3*j.s.high ≤ u)
    (before : u < w) (first : captures j.r j.h o u) (second : captures j.r j.h o w)
    (between : ∀ t, u < t → t < w → ¬captures j.r j.h o t)
    (link : linkedDates j.r j.h o u w) :
    j.U.L.present (fromRow j.r j.h o w) := by
  let A := Ribbon.receiver305 g
  have room := Assembly.receiver.room g
  have fund : Gap15.funded j.s := Gap15.affordable (le_trans (by decide) room)
  obtain ⟨lo,hi,_,uh,hw,dry,paid,b,continues⟩ := Stage.linkedPassage first second before link clear early room fund
  let x := atMachine A j o lo hi
  have data : WorkBand.Two j o lo hi x := actualFeeds A j b
  have clean : j.proper x := machineClean A j
  obtain ⟨old,kept⟩ := WorkBand.kept_pair A j b data continues
  have up : j.undoomed o hi := fun _ on =>
    (WorkBand.retire A j b data on).trans (decide_eq_false (not_or.mpr ⟨old,kept⟩))
  have alive : (j.U.Tr x).1.kind ≠ .vac := by
    rw [Finish.issuedExact A j clean] at kept
    exact kept
  have bound : w ≤ splitEnd j.s hi := by
    by_contra! slow
    have band : j.clearBand o lo (splitEnd j.s hi) :=
      fun y h t l r => dry y h t l (r.trans (add_le_add_left slow.le _))
    obtain ⟨c,next,stop,cap⟩ := postCut b room paid band up
    exact between c (uh.trans next) (stop.trans_lt slow) cap
  have clip : Caller.Clip j o lo hi w (j.s.Q/2) :=
    ⟨room,b.strip,paid,b.late,up,hw.le,.inl bound,j.outer_rim dry,untilEnd b dry⟩
  have final := (Finish.native A j b data clean old alive clip second).2
  exact (congrArg j.U.L.present final).mpr alive


open Splice Gap15 Seventeen.Locus
open Stage.Pending WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier


open Blank
variable {b c d v q r : Time} {x : ℤ} {i : ℕ} {e : j.New}

theorem stock_occupied (start : d+attribSpan j.s+56000010*j.s.high ≤ b)
    (paid : j.clearBand o d c) (stamp : captures j.r j.h o c)
    (home : belonging j.A o x b) (stock : LastStock (g:=g) j o b c q i)
    (bu : b ≤ u) (uc : u < c) (prev : captures j.r j.h o u) :
    j.U.L.present (RawPrint j o c) := by
  have absent : ∀ dye, ¬Splice.Mark j o b dye (12000*j.s.Q) := by
    obtain ⟨k,on,rfl⟩ := Cradle.Splice.spot home
    exact fun _ full => (full k on).1.former home.2
  have broken : BrokenRow j o d b c := ⟨paid,start,absent⟩
  have ban : ∀ t ∈ Set.Ioc u c, ¬j.physicalConversion o t :=
    fun _ date => broken.window.noConversion stock le_rfl bu prev.1.2.2 date
  have late : d+56000010*j.s.high ≤ u :=
    (add_le_add_left le_self_add _).trans (start.trans bu)
  have anchor : j.DryAnchor o d u c :=
    ⟨paid,by simpa [clockDate] using late,uc,prev,ban,stamp.2.1⟩
  obtain ⟨t,ut,tc,first,btw⟩ := j.latest_before prev uc
  have occupied := next_occupied paid ((add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 56000010) zero_le) _).trans
    (late.trans ut)) tc first stamp btw ((renewed_links anchor).start_at ut first.1)
  exact (congrArg j.U.L.present (Nineteen.raw_at j.r j.h j.gridline stamp)).mp occupied

theorem source_occupied (init : j.startBirth) (last : LastStamp j e.x c e.v)
    (own : LastOwner (g:=g) j e.x x b e.v) (before : b ≤ c)
    (clear : j.clearBand e.x d c) (paid : d+102*cycleCost j ≤ b) :
    j.U.L.present (RawPrint j e.x c) := by
  have fee := reserveCost j
  have pos := Damage.positive j.s
  have wide := Blank.room j
  have limit := bandCharge j d
  have given : bandEnd j d+1200*halfRead j.s ≤ b := by
    rify at fee pos wide limit paid ⊢
    linarith only [fee,pos,wide,limit,paid]
  obtain ⟨p,early,broken⟩ := break_in_band clear (le_self_add.trans (given.trans before))
  have lead := (add_le_add_left early _).trans given
  have owner : LastOwner (g:=g) j e.x x b c :=
    ⟨own.1,before,fun y t h => own.2.2 y t (h.trans last.strict.le)⟩
  have src : FreshSource j e.x p x b c := ⟨broken.window,by rw [mul_assoc]; exact lead,owner⟩
  obtain ⟨a,w,color,seed,_⟩ := src.datedSource
  have row := last.stamp.1.2.2
  rcases lt_or_ge c (w+(j.s.compute:Time)*j.s.low) with soon|long
  · have ink := seed.letters src row soon
    rw [RawPrint,ink.word]
    exact fun bad => Kind.noConfusion (show Kind.latent = .vac from bad)
  obtain ⟨q,n,stock⟩ := src.lastStock row seed.late
  obtain ⟨u,bu,uc,cap,_⟩ := seed.occupied src init row stock long broken
  exact stock_occupied (broken.paid.trans (le_self_add.trans lead)) clear last.stamp
    own.1.1 stock bu uc cap

theorem earlier_occupied (paid : j.clearBand o a w)
    (start : a+attribSpan j.s+56000010*j.s.high ≤ u) (uw : u < w)
    (prev : captures j.r j.h o u) (stamp : captures j.r j.h o w)
    (past : Spent (g:=g) j o u w) :
    j.U.L.present (fromRow j.r j.h o w) := by
  have broken : BrokenRow j o a u w := by
    refine ⟨paid,start,fun _ full => ?_⟩
    have on : 0 < j.s.Q := by have := (stages j.s).1;omega
    exact (full 0 on).1.former (prev.1.2.2.2 0 on).2
  have ban : ∀ c ∈ Set.Ioc u w, ¬j.physicalConversion o c := by
    intro c date conv
    obtain ⟨i,on,t,early,_,read⟩ := broken.window.terminalRead date conv
    let x := Nineteen.place j.s o i
    have member : (atCell j.A ⟨x,u⟩).kind = .member := (prev.1.2.2.2 i on).2
    have ut : u < t := by
      by_contra! before
      obtain ⟨p,_,step,pt,eq⟩ := read.prior
      have hold := (throughout j.ground.regular.right step (pt.le.trans before) date.1).trans eq.symm
      have same : atCell j.A ⟨x,u⟩ = atCell j.A ⟨x,t⟩ :=
        congrArg (fun z => (j.A.F z).toCell) hold
      exact read.stock.former ((congrArg (fun z : Cell j.s => z.kind) same).symm.trans member)
    exact past t ⟨ut.le,early.le.trans date.2⟩ x read.base
      ⟨read.stock.live,read.stock.former,read.stock.age.trans (Nat.add_le_add_left (Nat.zero_le _) _)⟩
  have late : a+56000010*j.s.high ≤ u := (add_le_add_left le_self_add _).trans start
  have anchor : j.DryAnchor o a u w := ⟨paid,by simpa [clockDate] using late,uw,prev,ban,stamp.2.1⟩
  obtain ⟨v,uv,vw,first,btw⟩ := j.latest_before prev uw
  exact next_occupied paid ((add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 56000010) zero_le) _).trans
    (late.trans uv)) vw first stamp btw ((renewed_links anchor).start_at uv first.1)


end
end Gacs.Paper.Frontier.Cradle.Glass.Provenance
