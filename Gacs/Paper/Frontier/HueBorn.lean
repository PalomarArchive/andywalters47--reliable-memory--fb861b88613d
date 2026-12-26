module

public import Gacs.Paper.Frontier.HueArmRoot
public import Gacs.Paper.Frontier.HueGermAge

/-! §§14.13, 19.12, 21.12. Where the first member of a color on a clean body comes from. It is not a grant: it is a cell which
finished its period, a germ on its own inner address or a growth arm of a neighboring body. Both take a long time. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
open Control
open Ten (Input)
set_option maxRecDepth 4096
set_option maxHeartbeats 750000
noncomputable section

open Time19.Chase Time19.Chase.Pressure Time19.Chase.Pressure.Ripe
open Seventeen.Locus Gap15 Cradle Cradle.Glass Ribbon
variable {g : Goal} {j : MachineStage g} {o c x : ℤ} {v t q r : Time}

open Stage Cradle.Splice Ridge
variable {D d : Bool} {s : Level} {i : Address j.s}
variable {w : Input (Control.S s)} {z : Control.D s}

/-- One call which writes a member. -/
theorem memberCall (act : Follows w z) (on : w.center.2.kind ≠ .vac) (new : z.kind = .member) :
    (w.center.2.kind.live ∧ z.core.val.color = w.center.2.core.val.color ∧
      ((w.center.2.kind = .member ∧ z.core.val.addr = w.center.2.core.val.addr) ∨
        (w.center.2.core.val.age.val = s.U-1 ∧
          z.core.val.addr.val = Twelve.index (cells w).center.toHead ∧
          (w.center.2.kind = .member ∨ (∃ D, w.center.2.kind = .growth D) ∨
            (w.center.2.kind = .germ ∧ innerAddr s w.center.2.core.val.addr.val))))) ∨
    ∃ b, w.adjacent b = true ∧ (w.side b).2.kind = .member ∧
      (w.side b).2.core.val.addr.val = z.core.val.addr.val+sign b ∧
      z.core.val.color = (w.side b).2.core.val.color := by
  have live : z.kind.live := by simp [new,Kind.live]
  by_cases lat : w.center.2.kind = .latent
  · right
    have wake := change_latent _ act.clean lat
    have head := act.head live.1
    have kind := act.kind.symm.trans new
    generalize change w = e at wake head kind
    cases wake with
    | start => exact absurd (show Kind.germ = Kind.member from kind) (by decide)
    | hold => exact absurd (lat.symm.trans kind) (by decide)
    | gone => exact absurd (show Kind.vac = Kind.member from kind) (by decide)
    | member b offer adj _ =>
      have tint := congrArg Head.color head
      refine ⟨b,adj,offer.1.1,?_,tint⟩
      have place : z.core.val.addr.val = Control.slot w b := congrArg (fun h => h.addr.val) head
      rw [place,Control.slot]
      change _ = (w.side b).2.core.val.addr.val - sign b + sign b
      ring
    | expand b k y _ right _ _ _ =>
      have k' : k = Kind.member := kind
      rcases right with ⟨h,_⟩|⟨g,h,_⟩
      · exact absurd (h.symm.trans k') (by decide)
      rw [k'] at h
      cases g <;> simp [Fourteen.ext] at h
  left
  have alive : w.center.2.kind.live := ⟨on,lat⟩
  refine ⟨alive,act.live_hue alive live.1,?_⟩
  have head := act.head live.1
  rcases (act.survivor alive live).2 with ⟨_,eq⟩|⟨e,stay,eq⟩
  · left
    rw [eq] at head
    have tag := congrArg Head.kind head
    have seat := congrArg Head.addr head
    exact ⟨tag.symm.trans new,seat⟩
  right
  rw [eq] at head
  refine ⟨e.1,congrArg (fun h => h.addr.val) head,?_⟩
  cases tag : w.center.2.kind with
  | vac => exact (on tag).elim
  | latent => exact (lat tag).elim
  | member => exact .inl rfl
  | growth D => exact .inr (.inl ⟨D,rfl⟩)
  | channel D => exact (e.2.2.1 ⟨D,tag⟩).elim
  | germ =>
    refine .inr (.inr ⟨rfl,?_⟩)
    by_contra out
    exact stay (.inr ⟨tag,out⟩)

/-- The first member of a color on a clean body was a germ of this color at its own inner address, or a growth arm of this color,
at the last age. -/
theorem firstSource (start : j.startBirth) (dry : Dry (g:=g) j o t)
    (born : Cradle.Splice.First j o x t d) :
    ∃ k < j.s.Q, x = pitch j o k ∧ ∃ q < t, let y := j.data (pitch j o k) q
      y.core.val.color = d ∧ y.core.val.age.val = j.s.U-1 ∧
      ((y.kind = .germ ∧ y.core.val.addr.val = k) ∨
        ∃ D, y.kind = .growth D ∧ y.core.val.addr.val = (k:ℤ)+sign D*j.s.Q) := by
  obtain ⟨k,ok,place⟩ := spot born.1.1
  refine ⟨k,ok,place,?_⟩
  subst place
  let i : Address j.s := ⟨(k:ℤ),by rw [Set.mem_Ico];omega⟩
  have mem : (j.data (pitch j o k) t).kind = .member := born.1.1.2
  have seat (u : Time) : col j (axis j o) i.val u = j.data (pitch j o k) u := by
    unfold col;rw [atPitch]
  have live : (col j (axis j o) i.val t).kind.live := by rw [seat,mem];simp [Kind.live]
  obtain ⟨q,_,older,_,_,_,_,on,act⟩ := priorPaid start dry le_rfl (i:=i)
    ⟨by change (-1:ℤ) ≤ k;omega,by change (k:ℤ) ≤ j.s.Q;omega⟩ live
  have strict : q < t := by
    by_contra! h
    exact older.not_ge (Nat.floor_mono h)
  have here : (atCol j (axis j o) i.val q).center.2 = j.data (pitch j o k) q := seat q
  have there := seat t
  rw [there] at act
  have width : (j.s.B:ℤ) ≠ 0 := by exact_mod_cast (limits j.s).2.1.ne'
  have raw : (j.data (pitch j o k) t).core.val.addr.val = (k:ℤ) := by
    have base : pitch j o k - (j.data (pitch j o k) t).core.val.addr.val*j.s.B = o := born.1.1.1
    unfold pitch Nineteen.place at base
    apply mul_right_cancel₀ width
    unfold pitch Nineteen.place
    linarith only [base]
  have ink : (j.data (pitch j o k) t).core.val.color = d := born.1.2
  have occupied : (atCol j (axis j o) i.val q).center.2.kind ≠ .vac :=
    ((Assembly.receiver.design g).present _ _).mp on
  have none (y : ℤ) (a : ℤ) (site : y = o+a*j.s.B) (m : (j.data y q).kind = .member)
      (addr : (j.data y q).core.val.addr.val = a) (hue : (j.data y q).core.val.color = d) : False := by
    refine born.2 y q strict ⟨⟨?_,m⟩,hue⟩
    change y - (j.data y q).core.val.addr.val*j.s.B = o
    rw [addr,site];ring
  have legal : @Twelve.legal j.s (j.data (pitch j o k) q).core.val.toHead := (j.data _ q).core.property
  rcases memberCall act occupied mem with ⟨_,hue,(⟨m,addr⟩|⟨last,addr,src⟩)⟩|⟨b,adj,m,addr,hue⟩
  · rw [here] at m addr hue
    exact (none _ k rfl m (addr ▸ raw) (hue.symm.trans ink)).elim
  · rw [here] at last hue src
    have idx : Twelve.index (j.data (pitch j o k) q).core.val.toHead = (k:ℤ) := by
      rw [←raw,addr]
      change _ = Twelve.index (atCol j (axis j o) i.val q).center.2.core.val.toHead
      rw [here]
    have flat (h : innerAddr j.s (j.data (pitch j o k) q).core.val.addr.val) :
        (j.data (pitch j o k) q).core.val.addr.val = (k:ℤ) :=
      (Int.emod_eq_of_lt h.1 h.2).symm.trans idx
    rcases src with m|⟨D,grow⟩|⟨germ,inside⟩
    · refine (none _ k rfl m (flat ?_) (hue.symm.trans ink)).elim
      have m' : (j.data (pitch j o k) q).core.val.toHead.kind = .member := m
      simpa [Twelve.legal,m'] using legal
    · refine ⟨q,strict,hue.symm.trans ink,last,.inr ⟨D,grow,?_⟩⟩
      refine seatShift (z:=o) ?_ legal grow
      unfold Twelve.colony Nineteen.place
      change o+(k:ℤ)*j.s.B - Twelve.index (j.data (pitch j o k) q).core.val.toHead*j.s.B = o
      rw [idx];ring
    exact ⟨q,strict,hue.symm.trans ink,last,.inl ⟨germ,flat inside⟩⟩
  obtain ⟨_,same⟩ := Stage.nearby (j:=j) (x:=Pressure.body j (axis j o) i.val) (t:=q) (i:=b) adj
  change ((atCol j (axis j o) i.val q).side b).2 =
    j.data (donor j (Pressure.body j (axis j o) i.val) b) q at same
  rw [donorBody] at same
  rw [same] at m addr hue
  rw [raw] at addr
  refine (none _ ((k:ℤ)+sign b) ?_ m addr (hue.symm.trans ink)).elim
  unfold Pressure.body axis
  change o+center j.s*j.s.B+((k:ℤ)+sign b-center j.s)*j.s.B = _
  ring

#print axioms firstSource

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk
