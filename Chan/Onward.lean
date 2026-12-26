module

public import Chan.Pitch
public import Chan.Seat

/-! **One whole step of a growth arm under the candidate law**, from facts about the sender and a calm far side only. The step
takes 3·growDelay + 1440 periods: the next pitch is then a growth cell, and it has been occupied since it was filled. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Chan
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Control Gap15
open Ten (Input Rob)
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {M : Rob S D} {z : Law s M} {h : History ℤ S} {x y : ℤ} {a b t : Time} {k : Bool}

/-- The land from the base up to three bodies ahead of it. -/
def ahead (x : ℤ) (B : ℕ) (k : Bool) (y : ℤ) : Prop :=
  if k then x ≤ y ∧ y < x+3*B else x-3*B < y ∧ y ≤ x

/-- A wish of the site y counts at the date q: y is less than two bodies ahead of x, or a present cell before the next pitch has y on its
far side. -/
def sighted (M : Rob S D) (h : History ℤ S) (x : ℤ) (k : Bool) (y : ℤ) (q : Time) : Prop :=
  (if k then y < x+2*M.B else x-2*M.B < y) ∨
    ∃ r, Ten.nearSide M.B r k y ∧ M.L.present (h r q) ∧ if k then r < x+M.B else x-M.B < r

/-- A wish of the site y counts at some date of the two upper dwells after q. -/
def glimpsed (M : Rob S D) (h : History ℤ S) (x : ℤ) (k : Bool) (y : ℤ) (q : Time) : Prop :=
  ∃ q', q ≤ q' ∧ q' ≤ q+2*M.P.upper ∧ sighted M h x k y q'

/-- A port reads the vacancy or a cell in the open double body on its side. -/
theorem port_place (M : Rob S D) (h : History ℤ S) (y : ℤ) (q : Time) (j : Bool) :
    (ports M.L (Ten.neighborhood M.L M.B (atTime h q) y)).side j = M.L.vacancy.vac ∨
      ∃ r, Ten.nearSide M.B y j r ∧ seenLetter M.L (h r q) ∧
        (ports M.L (Ten.neighborhood M.L M.B (atTime h q) y)).side j = h r q := by
  by_cases e : ∃ r, Ten.neighbor M.L M.B (atTime h q) y j r
  · have eq : (Ten.neighborhood M.L M.B (atTime h q) y).side j = h e.choose q := by
      change (Ten.port M.L M.B (atTime h q) y j).1 = _
      rw [Ten.port,dite_eq_left e]
      rfl
    by_cases l : seenLetter M.L (h e.choose q)
    · refine .inr ⟨_,e.choose_spec.2.2.1,l,?_⟩
      change (if seenLetter M.L ((Ten.neighborhood M.L M.B (atTime h q) y).side j) then _ else _) = _
      rw [eq,ite_eq_left l]
    · left
      change (if seenLetter M.L ((Ten.neighborhood M.L M.B (atTime h q) y).side j) then _ else _) = _
      rw [eq,ite_eq_right l]
  · left
    have eq : (Ten.neighborhood M.L M.B (atTime h q) y).side j = M.L.vacancy.vac := by
      change (Ten.port M.L M.B (atTime h q) y j).1 = _
      rw [Ten.port,dite_eq_right e]
    change (if seenLetter M.L ((Ten.neighborhood M.L M.B (atTime h q) y).side j) then _ else _) = _
    rw [eq]
    split <;> rfl

theorem _root_.Gacs.Paper.SteadyBirth.Law.look_pureC (z : Law s M) (h : History ℤ S) (y : ℤ) (q : Time) : Pure (z.look h y q) := by
  intro j n
  rcases port_place M h y q j with c|⟨r',_,see',c⟩
  · have c' : (z.look h y q).side j = Control.vac s := by
      change z.cell ((ports M.L (Ten.neighborhood M.L M.B (atTime h q) y)).side j) = _
      rw [c,z.vacant]
    rw [c']; rfl
  · refine (n ?_).elim
    change (z.cell ((ports M.L (Ten.neighborhood M.L M.B (atTime h q) y)).side j)).2.kind.live
    rw [c]; exact (z.live_iff _).mpr see'

/-- A growth sender with a calm far side. All conditions speak of the states of cells, not of what the arm achieves. -/
structure Flank (z : Law s M) (h : History ℤ S) (x : ℤ) (k : Bool) (a t : Time) : Prop where
  pass : passed M h
  legal : Regular M.L.vacancy M.B h
  ratio : 2*M.P.upper ≤ 3*M.P.lower
  vacancy : ∀ v, ¬M.L.present v → v ∉ M.L.bad → M.L.vacancy.vac ∉ M.L.bad
  rule : vacantRule (fun v => Control.raw (z.cell v)) M
  sender : ∀ q, a ≤ q → q ≤ t → Ready (z.cell (h (giver M x k) q)) k
  wish : ∀ q, a ≤ q → q ≤ t → ∀ v, M.L.present v →
    Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B (atTime h q) (giver M x k)) v →
      loud ((z.look h (giver M x k) q).side k).2 k ((z.cell v).2.wish k) ∧ firm ((z.cell v).2.wish k)
  clear : ∀ y, (y = giver M x k ∨ ahead x M.B k y) → ∀ q, a ≤ q → q ≤ t → guard M h y q true
  back : ∀ y, |y-x| ≤ 2*(M.B:ℤ) → ∀ q, a ≤ q → q ≤ t → guard M h y q true
  arms : ∀ y, Seventeen.site x M.B k y → ∀ q, a < q → q ≤ t → Ten.birth M.L h y q →
    (∃ i, issuedBy z h y q i) ∨ Ten.isolatedBefore M.L M.B h y q
  new : ∀ y, ahead x M.B k y → ∀ q, a ≤ q → q ≤ t → Ten.birth M.L h y q →
    firstRead (z.at' h y q) ∧ (z.at' h y q).req (!k) = unloaded
  -- calm: no cell ahead has a wish toward the arm as strong as the arm's; no kind as strong in the first body
  wishes : ∀ y, ahead x M.B k y → y ≠ x → ∀ q, a ≤ q → q ≤ t → M.L.present (h y q) → sighted M h x k y q → mild k ((z.at' h y q).wish (!k))
  kinds : ∀ y, Seventeen.strip x M.B k y → ∀ q, a ≤ q → q ≤ t → M.L.present (h y q) → mild k (z.at' h y q).kind
  seat : ∀ q, a ≤ q → q ≤ t → M.L.present (h x q) → (z.at' h x q).kind ≠ .channel k → mild k (z.at' h x q).kind
  young : ∀ y, ahead x M.B k y → ∀ q, a ≤ q → q ≤ t → M.L.present (h y q) → (z.at' h y q).kind = .germ →
    (Control.actor (z.cell (h y q))).wish (!k) = .germ → (z.at' h y q).core.val.age.val+48 < s.U
  room : ∀ q, a ≤ q → q ≤ t → M.L.present (h x q) → let i := z.look h x q
    ∃ b : slot i (!k) ∈ Set.Ico (-(2*(s.Q:ℤ))) (3*(s.Q:ℤ)),
      Twelve.legal (animate (cells i).center ((cells i).side (!k)) (.channel (!!k)) ⟨slot i (!k),b⟩).toHead ∧
        Fourteen.compatible ((cells i).side (!k)) (!k) (.channel (!!k))

theorem weak_actor {v : Control.S s} (j : Bool) (w : mild k (v.2.wish j)) : mild k ((Control.actor v).wish j) := by
  change mild k (if _ then Kind.latent else v.2.wish j)
  split
  · unfold mild; cases k <;> decide
  · exact w

namespace Flank
variable (f : Flank z h x k a t)
include f

theorem far {q : Time} (g : y = x ∨ Seventeen.strip x M.B k y ∧ M.L.present (h y q)) (l : a ≤ q) (u : q ≤ t) :
    ((z.look h y q).side k).2.kind = .vac ∨ mild k ((Control.actor ((z.look h y q).side k)).wish (!k)) := by
  rcases port_place M h y q k with e|⟨r,n,see,e⟩
  · left
    change (z.cell ((ports M.L (Ten.neighborhood M.L M.B (atTime h q) y)).side k)).2.kind = _
    rw [e,z.vacant]; rfl
  · right
    change mild k ((Control.actor (z.cell ((ports M.L (Ten.neighborhood M.L M.B (atTime h q) y)).side k))).wish (!k))
    rw [e]
    have g' : y = x ∨ Seventeen.strip x M.B k y := g.imp_right And.left
    refine weak_actor _ (f.wishes r ?_ ?_ q l u see.1 ?_)
    · cases k <;> simp [ahead,Ten.nearSide,Seventeen.strip] at n g' ⊢ <;> omega
    · cases k <;> simp [Ten.nearSide,Seventeen.strip] at n g' ⊢ <;> omega
    · rcases g with rfl|g
      · left; cases k <;> simp [Ten.nearSide] at n ⊢ <;> omega
      · refine .inr ⟨y,n,g.2,?_⟩
        cases k <;> simp [Seventeen.strip] at g ⊢ <;> omega

theorem served (g : Seventeen.site x M.B k y) {q : Time} (l : a ≤ q) (u : q ≤ t) (no : yields k (z.at' h y q)) (on : M.L.present (h y q))
    (up : settled ((z.at' h (giver M x k) q).req k)) (nk : y = x → (z.at' h y q).kind ≠ .channel k)
    (ne : ¬(y = x ∧ M.L.fits (h y q) (h (giver M x k) q))) : Served (z.look h y q) (!k) := by
  have r := f.sender q l u
  have see : seenLetter M.L (h (giver M x k) q) := (z.live_iff _).mp r.live
  have ha : ahead x M.B k y := by have width := M.width; cases k <;> simp [ahead,Seventeen.site,Seventeen.strip] at g ⊢ <;> omega
  have e := z.sender_at f.legal g (f.clear y (.inr ha) q l u) on see
  have wk : mild k (z.at' h y q).kind := by
    rcases g with e|g
    · subst e; exact f.seat q l u on (nk rfl)
    · exact f.kinds y g q l u on
  refine Ready.serves (z.look_pureC h y q) (by rw [e.1]; exact r) (by rw [e.1]; exact up) (Bool.eq_false_iff.mpr fun h => ne (e.2.mp h))
    ((z.present _).mp on) wk no (f.far (g.imp_right fun g => ⟨g,on⟩) l u)

theorem posed {q : Time} (l : a ≤ q) (u : q ≤ t) (no : yields k (z.at' h x q)) (on : M.L.present (h x q)) (n : (z.at' h x q).kind ≠ .channel k)
    (fr : M.L.fits (h x q) (h (giver M x k) q) ∨ (z.at' h x q).kind.live) : Posed (z.look h x q) (!k) := by
  have r := f.sender q l u
  have see : seenLetter M.L (h (giver M x k) q) := (z.live_iff _).mp r.live
  have B := M.width
  have ha : ahead x M.B k x := by cases k <;> simp [ahead] <;> omega
  have e := z.sender_at f.legal (.inl rfl) (f.clear x (.inr ha) q l u) on see
  have r' : Ready ((z.look h x q).side (!k)) k := by rw [e.1]; exact r
  have pure := z.look_pureC h x q
  have asked := r'.asks ((z.present _).mp on) (f.seat q l u on n) no (f.far (.inl rfl) l u)
  have o := asked_only pure r' asked
  refine ⟨asked,o.1,fun j g due => ?_,o.2,?_⟩
  swap
  · by_cases ft : M.L.fits (h x q) (h (giver M x k) q)
    · exact .inl ⟨e.2.mpr ⟨rfl,ft⟩,f.room q l u on⟩
    · exact .inr ⟨Bool.eq_false_iff.mpr fun h => ft (e.2.mp h).2,fr.resolve_left ft⟩
  have q' := due.1
  have live : ((z.look h x q).side j).2.kind.live := by
    by_contra m
    have w := q'.2.2.2.1
    change ((z.look h x q).side j).2.repair.wish (!j) = _ at w
    rw [pure j m] at w
    cases g <;> exact Kind.noConfusion w
  have je : j = !k := by
    by_contra ne
    have E : j = k := by cases j <;> cases k <;> simp_all
    subst E
    have m := asked.2.2.1
    cases j
    · exact unique_arm (front _) live.1 r'.live.1 ⟨q'.2.2.1,m⟩
    · exact unique_arm (front _) r'.live.1 live.1 ⟨m,q'.2.2.1⟩
  refine ⟨je,?_⟩
  subst je
  have w := q'.2.2.2.1
  have w' := asked.2.2.2.1
  rw [w'] at w
  cases g
  · rfl
  · exact absurd (show Kind.channel (!!k) = Kind.growth (!!k) from w) (fun h => Kind.noConfusion h)

theorem seated {q : Time} (l : a ≤ q) (u : q ≤ t) (no : yields k (z.at' h x q)) (on : M.L.present (h x q)) (n : (z.at' h x q).kind ≠ .channel k)
    (near : (z.look h x q).adjacent (!k) = true) : Seated (z.look h x q) (!k) := by
  refine (f.posed l u no on n (.inl ?_)).near near
  have r := (z.adjacent_fits near).2.2
  exact r

theorem pressing (os : ∀ y, (y = x ∨ Seventeen.strip x M.B k y) → ∀ q, a ≤ q → q ≤ t → yields k (z.at' h y q))
    {a' t' : Time} (la : a ≤ a') (lt : t' ≤ t) (nk : ∀ q, a' ≤ q → q ≤ t' → (z.at' h x q).kind ≠ .channel k)
    (bare : barren M h x k a' t') : Pressing z h x k a' t' := by
  have width := M.width
  have ha : ∀ {y}, Seventeen.site x M.B k y → ahead x M.B k y := fun {y} g => by
    cases k <;> simp [ahead,Seventeen.site,Seventeen.strip] at g ⊢ <;> omega
  have hb : ∀ {y}, Seventeen.site x M.B k y → ahead x M.B k (Ten.shift y k M.B) ∧ Ten.shift y k M.B ≠ x := fun {y} g => by
    cases k <;> simp [ahead,Ten.shift,Seventeen.site,Seventeen.strip] at g ⊢ <;> omega
  refine {
    pass := f.pass, legal := f.legal, ratio := f.ratio, vacancy := f.vacancy, rule := f.rule
    donor := fun q l u => (z.live_iff _).mp (f.sender q (la.trans l) (u.trans lt)).live
    clear := fun q l u => f.clear _ (.inl rfl) q (la.trans l) (u.trans lt)
    wish := fun q l u => f.wish q (la.trans l) (u.trans lt)
    region := fun y g q l u => f.back y g q (la.trans l) (u.trans lt)
    bare := bare
    hatch := fun q l u b => (f.new x (ha (.inl rfl)) q (la.trans l.le) (u.trans lt) b).1.1
    arms := fun y g q l u => f.arms y g q (la.trans_lt l) (u.trans lt)
    across := fun y g q l u => f.clear _ (.inr (hb g).1) q (la.trans l) (u.trans lt)
    unloaded := fun y g q l u b => (f.new _ (hb g).1 q (la.trans l.le) (u.trans lt) b).2
    weak := fun y g q l u on => f.wishes _ (hb g).1 (hb g).2 q (la.trans l) (u.trans lt) on
      (.inl (by cases k <;> simp [Ten.shift,Seventeen.site,Seventeen.strip] at g ⊢ <;> omega))
    strip := fun y g q l u => f.clear y (.inr (ha g)) q (la.trans l) (u.trans lt)
    served := fun y g q l u on up => f.served g (la.trans l) (u.trans lt) (os y g q (la.trans l) (u.trans lt)) on up
      (by rintro e; subst e; exact nk q l u) (by rintro ⟨e,ft⟩; subst e; exact bare q l u on ft)
    new := fun y g q l u b => (f.new y (ha g) q (la.trans l) (u.trans lt) b).1
    src := fun y g q l u on j o => ?_ }
  have l' := la.trans l
  have u' := u.trans lt
  have r := f.sender q l' u'
  have see : seenLetter M.L (h (giver M x k) q) := (z.live_iff _).mp r.live
  have e := z.sender_at f.legal g (f.clear y (.inr (ha g)) q l' u') on see
  by_cases jk : j = k
  · subst jk
    have gk : ((z.look h y q).side j).2.kind = .germ := o.1
    rcases port_place M h y q j with c|⟨r',n,see',c⟩
    · have c' : (z.look h y q).side j = Control.vac s := by
        change z.cell ((ports M.L (Ten.neighborhood M.L M.B (atTime h q) y)).side j) = _
        rw [c,z.vacant]
      rw [c'] at gk
      exact absurd (show Kind.vac = Kind.germ from gk) (by decide)
    · have c' : (z.look h y q).side j = z.cell (h r' q) := congrArg z.cell c
      have wk : (Control.actor ((z.look h y q).side j)).wish (!j) = .germ := o.2.1
      rw [c'] at gk wk ⊢
      refine f.young r' ?_ q l' u' see'.1 gk wk
      cases j <;> simp [ahead,Ten.nearSide,Seventeen.site,Seventeen.strip] at n g ⊢ <;> omega
  · have E : j = !k := by cases j <;> cases k <;> simp_all
    subst E
    have w := o.2.1
    change (Control.actor ((z.look h y q).side (!k))).wish (!!k) = _ at w
    rw [e.1,Bool.not_not,r.wish] at w
    exact absurd w (fun h => Kind.noConfusion h)

/-- **One step of the arm.** -/
theorem step (os : ∀ y, (y = x ∨ Seventeen.strip x M.B k y) → ∀ q, a ≤ q → q ≤ t → yields k (z.at' h y q))
    (long : a+((3*growDelay+1440:ℕ):Time)*M.P.upper ≤ t) :
    ∃ p q, a ≤ p ∧ p ≤ q ∧ q ≤ a+((3*growDelay+1440:ℕ):Time)*M.P.upper ∧ (z.at' h x q).kind = .channel k ∧
      ∀ r, p ≤ r → r ≤ q → M.L.present (h x r) := by
  have hx : ahead x M.B k x := by have B := M.width; cases k <;> simp [ahead] <;> omega
  let e := a+((3*growDelay+1440:ℕ):Time)*M.P.upper
  let m := a+M.P.upper+((2*growDelay+1170:ℕ):Time)*M.P.upper
  have me : m+((growDelay+269:ℕ):Time)*M.P.upper ≤ e := by
    refine le_of_eq ?_
    dsimp only [m,e]; push_cast; ring
  have m' : m ≤ t := (le_self_add.trans me).trans long
  by_contra none
  have no : ∀ q, a ≤ q → q ≤ e → (z.at' h x q).kind ≠ .channel k := fun q l u g => none ⟨q,q,l,le_rfl,u,g,fun r l' r' => by
    rw [le_antisymm r' l']; exact (z.present _).mpr fun e => Kind.noConfusion (g.symm.trans e)⟩
  -- a cell which fits stays and becomes a growth cell in time
  have bare : barren M h x k (a+M.P.upper) m := by
    intro p ap pm on ft
    have run : ∀ q, a ≤ q → q ≤ t → s.n ≠ 0 → (z.at' h (giver M x k) q).core.val.color = (z.at' h (giver M x k) a).core.val.color :=
      fun q l u up => z.hue_run up ⟨f.pass,f.legal.right,f.legal.finite,
        fun r l' u' => (z.present _).mpr (f.sender r l' (u'.trans u)).live.1,fun r l' u' => f.clear _ (.inl rfl) r l' (u'.trans u)⟩ l
    obtain ⟨q,pq,qe,g,_⟩ := z.convertsC (o := a) (t := e) (k := k) (c := (z.at' h (giver M x k) a).core.val.color) f.pass f.legal
      (fun q l u => f.clear x (.inr hx) q l (u.trans long))
      (fun q l u on n hue => f.posed l (u.trans long) (os x (.inl rfl) q l (u.trans long)) on n (by
        by_cases up : s.n = 0
        · by_cases lat : (z.at' h x q).kind = .latent
          · exact .inl ((z.fits _ _ on ((z.present _).mpr (f.sender q l (u.trans long)).live.1)).mpr (.inl ⟨up,.inl lat⟩))
          · exact .inr ⟨(z.present _).mp on,lat⟩
        · exact .inl (z.fits_hue on ((z.present _).mpr (f.sender q l (u.trans long)).live.1) ((hue up).trans (run q l (u.trans long) up).symm)))) ap on
      (fun up => (((z.fits _ _ on ((z.present _).mpr (f.sender p (le_self_add.trans ap) (pm.trans m')).live.1)).mp ft).resolve_left fun h => up h.1).trans (run p (le_self_add.trans ap) (pm.trans m') up))
      ((add_le_add_left pm _).trans me)
    exact no q ((le_self_add.trans ap).trans pq) qe g
  exact (f.pressing os (a' := a+M.P.upper) (t' := m) le_self_add m'
    (fun q l u => no q (le_self_add.trans l) (u.trans (le_self_add.trans me))) bare).fills le_rfl

/-- The surroundings on a part of the time. -/
theorem shrink {a' t' : Time} (la : a ≤ a') (ut : t' ≤ t) : Flank z h x k a' t' where
  pass := f.pass
  legal := f.legal
  ratio := f.ratio
  vacancy := f.vacancy
  rule := f.rule
  sender := fun q l u => f.sender q (la.trans l) (u.trans ut)
  wish := fun q l u => f.wish q (la.trans l) (u.trans ut)
  clear := fun y g q l u => f.clear y g q (la.trans l) (u.trans ut)
  back := fun y g q l u => f.back y g q (la.trans l) (u.trans ut)
  arms := fun y g q l u => f.arms y g q (la.trans_lt l) (u.trans ut)
  new := fun y g q l u => f.new y g q (la.trans l) (u.trans ut)
  wishes := fun y g n q l u => f.wishes y g n q (la.trans l) (u.trans ut)
  kinds := fun y g q l u => f.kinds y g q (la.trans l) (u.trans ut)
  seat := fun q l u => f.seat q (la.trans l) (u.trans ut)
  young := fun y g q l u => f.young y g q (la.trans l) (u.trans ut)
  room := fun q l u => f.room q (la.trans l) (u.trans ut)

end Flank
end
end Gacs.Paper.SteadyBirth.Chan
