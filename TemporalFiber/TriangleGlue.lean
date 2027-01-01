module
public import TemporalFiber.TriangleTorus
public import TemporalFiber.PositiveSAT
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod

@[expose] public section
noncomputable section
namespace TemporalFiber.TriangleGlue
open Finset TriangleTorus PositiveSAT
open scoped Classical

variable (F : PositiveSAT.Pos)
abbrev Var := Fin F.vars
abbrev ClauseId := Fin F.clauses.length
abbrev Site := V F.clauses.length
abbrev Node := Site F × Option (Var F)
def participants (c : ClauseId F) := names (F.clauses.get c)
def holes (v : Var F) := univ.filter fun c => v ∈ participants F c

theorem three (c : ClauseId F) : #(participants F c) = 3 := by
  obtain ⟨a,b,d⟩ := F.valid.2.2.1 _ (List.get_mem F.clauses c)
  simp only [List.get_eq_getElem] at a b d
  simp [participants,names,a,b,d]

def Shared (v : Var F) (x : Site F) :=
  ∃ c ∈ holes F v, ∃ i, x = vertex c i

def label (v : Var F) (x : Site F) : Node F :=
  (x, if Shared F v x then none else some v)

theorem shared_iff (v : Var F) (c : ClauseId F) (i : Fin 6) :
    Shared F v (vertex c i) ↔ v ∈ participants F c := by
  constructor
  · rintro ⟨d,hd,j,h⟩
    obtain ⟨rfl,_⟩ := vertex_injective h
    exact (mem_filter.mp hd).2
  · exact fun h => ⟨c,mem_filter.mpr ⟨mem_univ _,h⟩,i,rfl⟩

theorem private_eq {v w : Var F} {x : Site F} (h : label F v x = label F w x)
    (hp : ¬ Shared F v x) : v = w := by
  by_cases hw : Shared F w x <;> simp [label,hp,hw] at h
  exact h

def Link (a b : Node F) (v : Var F) :=
  label F v a.1 = a ∧ label F v b.1 = b ∧ Adj (holes F v) a.1 b.1

theorem link_symm {a b : Node F} {v : Var F} (h : Link F a b v) : Link F b a v :=
  ⟨h.2.1,h.1,TriangleTorus.symm _ h.2.2⟩

theorem both {a b : Node F} {v : Var F} (h : Link F a b v)
    (ha : a.2 = none) (hb : b.2 = none) :
    ∃ c : ClauseId F, ∃ i j : Fin 6, a.1 = vertex c i ∧ b.1 = vertex c j ∧
    (j = i+1 ∨ i = j+1) ∧ ∀ w, Link F a b w ↔ w ∈ participants F c := by
  have hs (x : Node F) (hx : label F v x.1 = x) (hn : x.2 = none) : Shared F v x.1 := by
    by_contra bad
    have e := (congrArg Prod.snd hx).trans hn
    simp [label,bad] at e
  obtain ⟨c,hc,i,hi⟩ := hs a h.1 ha
  obtain ⟨d,_,j,hj⟩ := hs b h.2.1 hb
  have e := h.2.2
  rw [hi,hj] at e
  obtain ⟨rfl,he⟩ := (boundary_cycle _ hc i j).mp e
  refine ⟨c,i,j,hi,hj,he,fun w => ?_⟩
  constructor
  · intro hw
    have hh := (congrArg Prod.snd hw.1).trans ha
    simpa [label,hi,shared_iff] using hh
  · intro hw
    have hm : c ∈ holes F w := mem_filter.mpr ⟨mem_univ _,hw⟩
    refine ⟨Prod.ext rfl ?_,Prod.ext rfl ?_,?_⟩
    · simp [label,hi,shared_iff,hw,ha]
    · simp [label,hj,shared_iff,hw,hb]
    · rw [hi,hj]; exact (boundary_cycle _ hm i j).mpr ⟨rfl,he⟩

theorem unique_at {a : Node F} {v w : Var F} (ha : a.2 ≠ none)
    (hv : label F v a.1 = a) (hw : label F w a.1 = a) : v = w := by
  apply private_eq F (hv.trans hw.symm)
  intro h
  exact ha (by rw [← hv]; simp [label,h])

theorem edge_fiber {a b : Node F} {v : Var F} (h : Link F a b v) :
    (∃ c, ∀ w, Link F a b w ↔ w ∈ participants F c) ∨
    (∀ w, Link F a b w ↔ w = v) := by
  by_cases ha : a.2 = none
  · by_cases hb : b.2 = none
    · obtain ⟨c,_,_,_,_,_,he⟩ := both F h ha hb
      exact Or.inl ⟨c,he⟩
    exact Or.inr fun w => ⟨fun hw => unique_at F hb hw.2.1 h.2.1,by rintro rfl; exact h⟩
  exact Or.inr fun w => ⟨fun hw => unique_at F ha hw.1 h.1,by rintro rfl; exact h⟩

theorem transfer {a b : Node F} {v : Var F} (h : Link F a b v) (w : Var F)
    (ha : label F w a.1 = a) (hb : label F w b.1 = b) : Link F a b w := by
  by_cases ea : a.2 = none
  · by_cases eb : b.2 = none
    · obtain ⟨c,i,j,hi,_,_,he⟩ := both F h ea eb
      apply (he w).mpr
      have e := (congrArg Prod.snd ha).trans ea
      simpa [label,hi,shared_iff] using e
    rwa [unique_at F eb hb h.2.1]
  rwa [unique_at F ea ha h.1]

def Lift (a b c : Node F) (v : Var F) :=
  label F v a.1 = a ∧ label F v b.1 = b ∧ label F v c.1 = c ∧
    Face (holes F v) a.1 b.1 c.1

theorem triangle_lift {a b c : Node F} {u v w : Var F}
    (hab : Link F a b u) (hac : Link F a c v) (hbc : Link F b c w) :
    ∃! t, Lift F a b c t := by
  have make (t : Var F) (ha : label F t a.1 = a) (hb : label F t b.1 = b)
      (hc : label F t c.1 = c) : Lift F a b c t :=
    ⟨ha,hb,hc,(triangle_iff_face _ _ _ _).mp
      ⟨(transfer F hab t ha hb).2.2,(transfer F hac t ha hc).2.2,(transfer F hbc t hb hc).2.2⟩⟩
  by_cases ea : a.2 = none
  case neg =>
    obtain rfl := unique_at F ea hab.1 hac.1
    exact ⟨_,make _ hab.1 hab.2.1 hac.2.1,fun _ ht => unique_at F ea ht.1 hab.1⟩
  by_cases eb : b.2 = none
  case neg =>
    obtain rfl := unique_at F eb hab.2.1 hbc.1
    exact ⟨_,make _ hab.1 hab.2.1 hbc.2.1,fun _ ht => unique_at F eb ht.2.1 hab.2.1⟩
  by_cases ec : c.2 = none
  case neg =>
    obtain rfl := unique_at F ec hac.2.1 hbc.2.1
    exact ⟨_,make _ hac.1 hbc.1 hac.2.1,fun _ ht => unique_at F ec ht.2.2.1 hac.2.1⟩
  obtain ⟨d,i,j,hi,hj,hij,_⟩ := both F hab ea eb
  obtain ⟨d',i',k,hi',hk,hik,_⟩ := both F hac ea ec
  obtain ⟨rfl,rfl⟩ := vertex_injective (hi.symm.trans hi')
  obtain ⟨d'',j',k',hj',hk',hjk,_⟩ := both F hbc eb ec
  obtain ⟨rfl,rfl⟩ := vertex_injective (hj.symm.trans hj')
  obtain ⟨_,rfl⟩ := vertex_injective (hk.symm.trans hk')
  have bad : ∀ x y z : Fin 6, (y = x+1 ∨ x = y+1) → (z = x+1 ∨ x = z+1) →
      (z = y+1 ∨ y = z+1) → False := by decide
  exact (bad _ _ _ hij hik hjk).elim

variable {m : ℕ}
theorem reverse_edge {H : Finset (Fin m)} {p t x y : V m} (h : Edge H p t x y) :
    Edge H p t y x := by
  obtain ⟨hp,i,rfl,rfl,rfl⟩ := h
  have tab : ∀ j : Fin 6, dir j + dir (j+3) = (0,0) ∧ dir j + anchor (j+3) = anchor j ∧
      side (j+3) = side j := by decide
  exact ⟨hp,i+3,by rw [shift,(tab i).1,at_zero],by rw [shift,(tab i).2.1],
    by rw [(tab i).2.2]⟩

theorem endpoints {H : Finset (Fin m)} {p t x y a b : V m}
    (h : Edge H p t x y) (g : Edge H p t a b) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have direct (u v : V m) (i j : Fin 6) (he : atV u (anchor i) = atV v (anchor j))
      (hi : i = j) : u = v ∧ atV u (dir i) = atV v (dir j) := by
    subst j
    have e := congrArg (fun t => atV t (-anchor i)) he
    simp only [shift,add_neg_cancel] at e
    change atV u (0,0) = atV v (0,0) at e
    rw [at_zero,at_zero] at e
    subst v; exact ⟨rfl,rfl⟩
  obtain ⟨_,i,rfl,hp,ht⟩ := h
  obtain ⟨_,j,rfl,gp,gt⟩ := g
  have tab : ∀ i j : Fin 6, smallEq (side i) (side j) → i = j ∨ i = j+3 := by decide
  rcases tab i j (local_eq (ht.symm.trans gt)) with hi|hi
  · exact Or.inl (direct x a i j (hp.symm.trans gp) hi)
  have tr : ∀ j : Fin 6, dir j + dir (j+3) = (0,0) ∧ dir j + anchor (j+3) = anchor j := by decide
  have e := direct x (atV a (dir j)) i (j+3) (by rw [shift,(tr j).2,hp.symm,gp]) hi
  rw [shift,(tr j).1,at_zero] at e
  exact Or.inr e

theorem boundary_shared {a b : Node F} {v : Var F} {p t : Site F} (h : Link F a b v)
    (e : Edge (holes F v) p t a.1 b.1) :
    ¬ Neg (holes F v) t ↔ a.2 = none ∧ b.2 = none := by
  constructor
  · intro hn
    obtain ⟨c,hc,i,rfl,rfl⟩ := (boundary_iff _ _ _).mp ⟨e.1,edge_touch _ e,hn⟩
    have z (u : Node F) (hu : label F v u.1 = u) (j : Fin 6) (hj : u.1 = vertex c j) :
        u.2 = none := by
      rw [← hu]
      simp [label,hj,shared_iff,(mem_filter.mp hc).2]
    rcases endpoints e (rim_incidence _ c i) with ⟨x,y⟩|⟨x,y⟩ <;>
      exact ⟨z a h.1 _ x,z b h.2.1 _ y⟩
  · rintro ⟨ha,hb⟩
    obtain ⟨c,i,j,hi,hj,r,he⟩ := both F h ha hb
    have hc : c ∈ holes F v := mem_filter.mpr ⟨mem_univ _,(he v).mp h⟩
    rw [hi,hj] at e
    rcases r with rfl|rfl
    · obtain ⟨_,rfl⟩ := edge_unique _ e (rim_incidence _ c i)
      exact (rim_boundary _ hc i).2.2
    · obtain ⟨_,rfl⟩ := edge_unique _ (reverse_edge e) (rim_incidence _ c j)
      exact (rim_boundary _ hc j).2.2

abbrev Hue := ZMod 3
def paint (x : V m) : Hue :=
  let g := ZMod.castHom (show 3 ∣ L m from dvd_mul_of_dvd_left (by decide) _) Hue
  g x.1 - g x.2
def tint (a : Offset) : Hue := a.1 - (a.2 : Hue)
theorem paint_at (x : V m) (a : Offset) : paint (atV x a) = paint x + tint a := by
  simp only [paint,atV,map_add,map_intCast,tint]
  abel

def offV (b : Bool) (j : Hue) : Offset :=
  if j = 0 then (if b then (0,0) else (1,1)) else if j = 1 then (1,0) else (0,1)
def turn (b : Bool) (j : Hue) : Fin 6 :=
  if j = 1 then 2 else if (decide (j = 0)) = b then 0 else 4
def back (b : Bool) (i : Fin 6) := if b then anchor i else anchor i + side i
def point (b : Bool) (p : V m) (c : Hue) := atV p (offV b (c - paint p))
def alive (H : Finset (Fin m)) (b : Bool) (p : V m) := if b then TriangleTorus.Pos H p else Neg H p

theorem point_spec (b : Bool) (p : V m) (c : Hue) :
    paint (point b p c) = c ∧ ∃ i : Fin 6, point b p (c+1) = atV (point b p c) (dir i) ∧
      p = atV (point b p c) (back b i) := by
  have tab : ∀ b : Bool, ∀ j : Hue, tint (offV b j) = j ∧
      offV b j + dir (turn b j) = offV b (j+1) ∧
      offV b j + back b (turn b j) = (0,0) := by decide
  obtain ⟨a,d,e⟩ := tab b (c-paint p)
  unfold point
  refine ⟨by rw [paint_at,a]; abel,turn b (c-paint p),?_,?_⟩
  · rw [shift,d,show c+1-paint p = c-paint p+1 by abel]
  · rw [shift,e,at_zero]

theorem point_inv (b : Bool) (x : V m) (i : Fin 6) (h : tint (dir i) = 1) :
    let p := atV x (back b i)
    point b p (paint x) = x ∧ point b p (paint x+1) = atV x (dir i) := by
  have tab : ∀ b : Bool, ∀ i : Fin 6, tint (dir i) = 1 →
      back b i + offV b (-tint (back b i)) = (0,0) ∧
      back b i + offV b (1-tint (back b i)) = dir i := by decide
  dsimp only [point]
  rw [paint_at,show paint x - (paint x + tint (back b i)) = -tint (back b i) by abel,
    show paint x+1-(paint x+tint (back b i)) = 1-tint (back b i) by abel,
    shift,shift,(tab b i h).1,(tab b i h).2,at_zero]
  exact ⟨rfl,rfl⟩

abbrev Cell := Var F × Site F
abbrev Arc := Node F × Node F
def cells (b : Bool) : Finset (Cell F) :=
  univ.filter fun s => alive (holes F s.1) b s.2
def node (b : Bool) (c : Hue) (s : Cell F) := label F s.1 (point b s.2 c)
def arc (b : Bool) (c : Hue) (s : Cell F) := (node F b c s,node F b (c+1) s)
def arcs (c : Hue) := (cells F true).image (arc F true c)

theorem link_of_cell (b : Bool) (c : Hue) {s : Cell F} (hs : s ∈ cells F b) :
    Link F (node F b c s) (node F b (c+1) s) s.1 := by
  obtain ⟨_,i,hi,hp⟩ := point_spec b s.2 c
  refine ⟨rfl,rfl,i,hi,?_⟩
  have ha := (mem_filter.mp hs).2
  cases b
  · change Neg _ s.2 at ha
    simp only [back,Bool.false_eq_true,↓reduceIte,← shift] at hp
    have ht : ∀ j : Fin 6, side j = (0,0) ∨ side j = (-1,0) ∨ side j = (0,-1) := by decide
    apply incident _ ha
    change Touch (atV (point false s.2 c) (anchor i)) s.2
    generalize point false s.2 c = x at *
    rcases ht i with h|h|h <;> rw [h] at hp
    · exact Or.inl (by simpa using hp.symm)
    · exact Or.inr (Or.inl (by rw [hp]; simp [atV,e]))
    · exact Or.inr (Or.inr (by rw [hp]; simp [atV,f]))
  · change TriangleTorus.Pos _ s.2 at ha
    change s.2 = atV _ (anchor i) at hp
    exact hp ▸ ha

theorem cell_exists (c : Hue) (a d : Node F) (v : Var F)
    (hc : paint a.1 = c) (hd : paint d.1 = c+1) (b : Bool) :
    (∃ p, (v,p) ∈ cells F b ∧ arc F b c (v,p) = (a,d)) ↔
      Link F a d v ∧ (b = true ∨ ¬ (a.2 = none ∧ d.2 = none)) := by
  constructor
  · rintro ⟨p,hp,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have h := link_of_cell F b c hp
    refine ⟨h,?_⟩
    cases b
    · obtain ⟨_,i,hi,ht⟩ := point_spec false p c
      have g : Edge (holes F v) (atV (point false p c) (anchor i)) p
          (point false p c) (point false p (c+1)) := by
        have hneg : Neg (holes F v) p := (mem_filter.mp hp).2
        have e' : ∀ j : Fin 6, side j = (0,0) ∨ side j = (-1,0) ∨ side j = (0,-1) := by decide
        change p = atV _ (anchor i + side i) at ht
        rw [← shift] at ht
        refine ⟨incident _ hneg ?_,i,hi,rfl,ht⟩
        generalize point false p c = x at *
        rcases e' i with e1|e1|e1 <;> rw [e1] at ht
        · exact Or.inl (by simpa using ht.symm)
        · exact Or.inr (Or.inl (by rw [ht]; simp [atV,e]))
        · exact Or.inr (Or.inr (by rw [ht]; simp [atV,f]))
      exact Or.inr fun bad => (boundary_shared F h g).mpr bad (mem_filter.mp hp).2
    · exact Or.inl rfl
  · rintro ⟨h,he⟩
    obtain ⟨i,hi,hp⟩ := h.2.2
    have h1 : tint (dir i) = 1 := by rw [hi,paint_at,hc] at hd; exact add_left_cancel hd
    refine ⟨atV a.1 (back b i),mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · cases b
      · have g : Edge (holes F v) (atV a.1 (anchor i)) (atV a.1 (back false i)) a.1 d.1 :=
          ⟨hp,i,hi,rfl,(shift _ _ _).symm⟩
        change Neg _ _
        by_contra hn
        exact (he.resolve_left (by decide)) ((boundary_shared F h g).mp hn)
      · exact hp
    · obtain ⟨x,y⟩ := point_inv b a.1 i h1
      simp only [arc,node,← hc,x,y,← hi,h.1,h.2.1]

theorem same_cell (b : Bool) (c : Hue) {s t : Cell F}
    (he : arc F b c s = arc F b c t) (hv : s.1 = t.1) : s = t := by
  obtain ⟨_,i,hi,hp⟩ := point_spec b s.2 c
  obtain ⟨_,j,hj,hq⟩ := point_spec b t.2 c
  have x : point b s.2 c = point b t.2 c := congrArg (fun a => a.1.1) he
  have y : point b s.2 (c+1) = point b t.2 (c+1) := congrArg (fun a => a.2.1) he
  rw [hi,hj,x] at y
  have eq : ∀ i j : Fin 6, smallEq (dir i) (dir j) → i = j := by decide
  rw [x,eq i j (local_eq y)] at hp
  exact Prod.ext hv (hp.trans hq.symm)

def fiber (b : Bool) (c : Hue) (a : Arc F) :=
  (cells F b).filter fun s => arc F b c s = a

theorem fiber_size (b : Bool) (c : Hue) {a d : Node F} (hc : paint a.1 = c)
    (hd : paint d.1 = c+1) :
    #(fiber F b c (a,d)) =
    #{v | Link F a d v ∧ (b = true ∨ ¬ (a.2 = none ∧ d.2 = none))} := by
  rw [← card_image_of_injOn (f := Prod.fst) (s := fiber F b c (a,d)) (by
    intro s hs t ht hv
    exact same_cell F b c ((mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm) hv)]
  congr 1
  ext v
  rw [mem_image,mem_filter,and_iff_right (mem_univ v),← cell_exists F c a d v hc hd b]
  constructor
  · rintro ⟨⟨w,p⟩,hs,rfl⟩
    exact ⟨p,mem_filter.mp hs⟩
  · rintro ⟨p,hp⟩
    exact ⟨(v,p),mem_filter.mpr hp,rfl⟩

set_option maxHeartbeats 1000000 in
theorem arc_mem (b : Bool) (c : Hue) {s : Cell F} (hs : s ∈ cells F b) :
    arc F b c s ∈ arcs F c := by
  have h := link_of_cell F b c hs
  obtain ⟨p,hp,e⟩ := (cell_exists F c (node F b c s) (node F b (c+1) s) s.1 (point_spec b s.2 c).1
    (point_spec b s.2 (c+1)).1 true).mpr ⟨h,Or.inl rfl⟩
  exact mem_image.mpr ⟨_,hp,e⟩

theorem mass (c : Hue) {a : Arc F} (h : a ∈ arcs F c) :
    #(fiber F true c a) + 2 * #(fiber F false c a) = 3 := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp h
  let x := node F true c s
  let y := node F true (c+1) s
  have hx : paint x.1 = c := (point_spec true s.2 c).1
  have hy : paint y.1 = c+1 := (point_spec true s.2 (c+1)).1
  have hv : Link F x y s.1 := link_of_cell F true c hs
  rw [arc,fiber_size F true c hx hy,fiber_size F false c hx hy]
  by_cases e : x.2 = none ∧ y.2 = none
  · obtain ⟨d,_,_,_,_,_,he⟩ := both F hv e.1 e.2
    change _ + 2 * _ = _
    simp only [he,e,not_true_eq_false, Bool.false_eq_true, or_self,and_false,true_or,
      and_true,filter_false,card_empty,mul_zero,add_zero]
    simpa using three F d
  · have hu (v) : Link F x y v ↔ v = s.1 := by
      refine ⟨fun hv' => ?_,by rintro rfl; exact hv⟩
      by_cases ha : x.2 = none
      · exact unique_at F (fun h => e ⟨ha,h⟩) hv'.2.1 hv.2.1
      exact unique_at F ha hv'.1 hv.1
    have singleton : univ.filter (fun v => v = s.1) = {s.1} := by ext; simp
    simp [hu,e,singleton]

theorem weighted (c : Hue) (g : Arc F → ℕ) :
    3 * (∑ a ∈ arcs F c, g a) =
      (∑ s ∈ cells F true, g (arc F true c s)) +
        2 * (∑ s ∈ cells F false, g (arc F false c s)) := by
  have aux (b : Bool) :
      ∑ s ∈ cells F b, g (arc F b c s) = ∑ a ∈ arcs F c, #(fiber F b c a) * g a := by
    rw [← sum_fiberwise_of_maps_to (g := arc F b c) (t := arcs F c)
      (fun _ h => arc_mem F b c h)]
    apply sum_congr rfl
    intro a _
    unfold fiber
    rw [← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun s hs => congrArg g (mem_filter.mp hs).2
  rw [aux,aux,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  rw [← mul_assoc,← add_mul,mass F c ha]

theorem balance (c : Hue) (g : Node F → ℕ) :
    ∑ a ∈ arcs F c, g a.2 = ∑ a ∈ arcs F (c+1), g a.1 := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 3 by decide)
  rw [weighted F c (fun a => g a.2),weighted F (c+1) (fun a => g a.1)]
  rfl

def N := #(arcs F 0)

theorem length_eq (c : Hue) : #(arcs F c) = N F := by
  have h := weighted F c (fun _ => 1)
  have e := weighted F 0 (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at h e
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (h.trans e.symm)

theorem n_bound : N F ≤ F.vars * (12*(F.clauses.length+1))^2 := by
  apply le_trans (card_image_le (s := cells F true) (f := arc F true 0))
  apply le_trans (card_le_univ _)
  simp [Cell,Var,Site,V,Z,ZMod.card,L,pow_two]

theorem positive : 0 < N F := by
  have h := F.valid.1
  have hc : 0 < F.clauses.length := List.length_pos_iff.mpr h
  let v := (F.clauses.get ⟨0,hc⟩).1
  have hp : TriangleTorus.Pos (holes F v) (0,1) := off _ (by
    simpa using (nz (m := F.clauses.length) (j := 1) (by decide) (by unfold L; omega)))
  exact card_pos.mpr ⟨_,mem_image.mpr ⟨(v,(0,1)),mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩⟩

def raw : List (Cell F) :=
  (List.finRange F.vars).flatMap fun v =>
    (List.finRange (L F.clauses.length)).flatMap fun i =>
      (List.finRange (L F.clauses.length)).map fun j => (v,(↑i.val,↑j.val))

theorem raw_mem (s : Cell F) : s ∈ raw F := by
  obtain ⟨v,x,y⟩ := s
  exact List.mem_flatMap.mpr ⟨v,List.mem_finRange _,List.mem_flatMap.mpr
    ⟨⟨x.val,ZMod.val_lt x⟩,List.mem_finRange _,List.mem_map.mpr
      ⟨⟨y.val,ZMod.val_lt y⟩,List.mem_finRange _,by simp⟩⟩⟩

def ordered {α : Type} (l : List α) := l.reverse.dedup.reverse
theorem ordered_nd {α : Type} (l : List α) : (ordered l).Nodup := by
  simp [ordered,List.nodup_dedup]
theorem ordered_mem {α : Type} (l : List α) (x : α) : x ∈ ordered l ↔ x ∈ l := by
  simp [ordered]

def edges (c : Hue) := ordered (((raw F).filter (fun s => decide (s ∈ cells F true))).map
    (arc F true c))
def vertices (c : Hue) := ordered ((edges F c).map Prod.fst)

theorem edges_mem (c : Hue) (a : Arc F) : a ∈ edges F c ↔ a ∈ arcs F c := by
  simp only [edges,ordered_mem,List.mem_map,List.mem_filter,raw_mem,true_and,
    decide_eq_true_eq,arcs,mem_image]

theorem edge_length (c : Hue) : (edges F c).length = N F := by
  have he : (edges F c).toFinset = arcs F c := by ext; simp [edges_mem]
  rw [← List.toFinset_card_of_nodup (show (edges F c).Nodup from ordered_nd _),
    he,length_eq]

def fetch (c : Hue) (i : Fin (N F)) := (edges F c).get (Fin.cast (edge_length F c).symm i)
theorem fetch_mem (c : Hue) (i : Fin (N F)) : fetch F c i ∈ arcs F c :=
  (edges_mem F c _).mp (List.get_mem _ _)
theorem fetch_inj (c : Hue) : Function.Injective (fetch F c) := by
  intro i j h
  have he := List.nodup_iff_injective_get.mp (show (edges F c).Nodup from ordered_nd _) h
  have hv := congrArg Fin.val he
  exact Fin.ext hv
theorem fetch_onto (c : Hue) {a : Arc F} (ha : a ∈ arcs F c) : ∃ i, fetch F c i = a := by
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ((edges_mem F c _).mpr ha)
  exact ⟨Fin.cast (edge_length F c) j,rfl⟩

abbrev Id (c : Hue) := Fin (vertices F c).length
def read (c : Hue) : Id F c → Node F := (vertices F c).get
theorem read_inj (c : Hue) : Function.Injective (read F c) :=
  List.nodup_iff_injective_get.mp (ordered_nd _)

theorem lookup (c : Hue) (s : Cell F) (hs : s ∈ cells F true) :
    ∃ j, read F c j = node F true c s := by
  apply List.mem_iff_get.mp
  rw [vertices,ordered_mem]
  exact List.mem_map.mpr ⟨_,(edges_mem F c _).mpr (arc_mem F true c hs),rfl⟩

theorem indices (c : Hue) (i : Fin (N F)) :
    ∃ p : Id F c × Id F (c+1),
      (read F c p.1, read F (c+1) p.2) = fetch F c i := by
  obtain ⟨s,hs,he⟩ := mem_image.mp (fetch_mem F c i)
  obtain ⟨a,ha⟩ := lookup F c s hs
  obtain ⟨b,hb⟩ := lookup F (c+1) s hs
  exact ⟨(a,b),by rw [← he]; exact Prod.ext ha hb⟩

def pair (c : Hue) (i : Fin (N F)) := (indices F c i).choose
theorem pair_spec (c : Hue) (i : Fin (N F)) :
    (read F c (pair F c i).1,read F (c+1) (pair F c i).2) = fetch F c i :=
  (indices F c i).choose_spec
theorem pair_inj (c : Hue) : Function.Injective (pair F c) := by
  intro i j h
  apply fetch_inj F c
  rw [← pair_spec,← pair_spec,h]

theorem sums (c : Hue) (g : Arc F → ℕ) :
    ∑ i, g (fetch F c i) = ∑ a ∈ arcs F c, g a := by
  apply sum_bij (fun i _ => fetch F c i)
  · exact fun i _ => fetch_mem F c i
  · exact fun _ _ _ _ h => fetch_inj F c h
  · intro a ha
    obtain ⟨i,hi⟩ := fetch_onto F c ha
    exact ⟨i,mem_univ _,hi⟩
  · intros; rfl

theorem balanced (c : Hue) :
    TriangleNumbers.Balanced (fun i => (pair F c i).2) (fun i => (pair F (c+1) i).1) := by
  intro t
  let g : Node F → ℕ := fun x => if x = read F (c+1) t then 1 else 0
  have he := balance F c g
  rw [← sums F c (fun a => g a.2),← sums F (c+1) (fun a => g a.1)] at he
  simp only [← pair_spec,g,(read_inj F (c+1)).eq_iff] at he
  simpa only [card_eq_sum_ones,sum_filter] using he

theorem src_onto (c : Hue) : Function.Surjective (fun i => (pair F c i).1) := by
  intro t
  have ht : read F c t ∈ vertices F c := List.get_mem _ _
  rw [vertices,ordered_mem,List.mem_map] at ht
  obtain ⟨a,ha,h⟩ := ht
  obtain ⟨i,rfl⟩ := fetch_onto F c ((edges_mem F c _).mp ha)
  exact ⟨i,read_inj F c ((congrArg Prod.fst (pair_spec F c i)).trans h)⟩

theorem dst_onto (c : Hue) : Function.Surjective (fun i => (pair F c i).2) := by
  intro t
  obtain ⟨i,hi⟩ := src_onto F (c+1) t
  have h : 0 < #{j | (pair F c j).2 = t} := by
    rw [balanced F c t]
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨j,hj⟩ := card_pos.mp h
  exact ⟨j,(mem_filter.mp hj).2⟩

def graph : TriangleNumbers.Graph (vertices F 0).length (vertices F 1).length
    (vertices F 2).length (N F) (N F) (N F) where
  X i := (pair F 2 i).swap
  Y := pair F 1
  Z := pair F 0
  sx := fun _ _ h => pair_inj F 2 (congrArg Prod.swap h)
  sy := pair_inj F 1
  sz := pair_inj F 0

theorem graph_balance : (graph F).balance :=
  ⟨balanced F 2,fun t => (balanced F 0 t).symm,fun t => (balanced F 1 t).symm⟩

theorem graph_covered : (graph F).covered := ⟨dst_onto F 2,src_onto F 1,src_onto F 2⟩

def buildGadget : StrongMatching.Gadget :=
  ⟨_,_,_,_,graph F,positive F,graph_balance F,graph_covered F⟩

theorem pair_link (c : Hue) (i : Fin (N F)) :
    ∃ v, Link F (read F c (pair F c i).1) (read F (c+1) (pair F c i).2) v := by
  have hm := fetch_mem F c i
  rw [← pair_spec] at hm
  obtain ⟨s,hs,he⟩ := mem_image.mp hm
  obtain ⟨h1,h2⟩ := Prod.mk.inj he
  rw [← h1,← h2]
  exact ⟨s.1,link_of_cell F true c hs⟩

theorem graph_triangle_lift (i j k : Fin (N F)) (h : (graph F).triangle i j k) :
    ∃! v, Lift F (read F 0 (pair F 0 k).1) (read F 1 (pair F 1 j).1)
      (read F 2 (pair F 2 i).1) v := by
  have a : (pair F 2 i).2 = (pair F 0 k).1 := h.1
  have b : (pair F 1 j).1 = (pair F 0 k).2 := h.2.1
  have d : (pair F 2 i).1 = (pair F 1 j).2 := h.2.2
  obtain ⟨v,hv⟩ := pair_link F 0 k
  obtain ⟨w,hw⟩ := pair_link F 1 j
  obtain ⟨u,hu⟩ := pair_link F 2 i
  rw [← b] at hv
  rw [← d] at hw
  rw [a] at hu
  exact triangle_lift F hv (link_symm F hu) hw

end TemporalFiber.TriangleGlue
