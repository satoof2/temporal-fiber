module
public import TemporalFiber.TriangleGlue

@[expose] public section
noncomputable section
namespace TemporalFiber.TriangleEquiv
open TriangleGlue TriangleTorus PositiveSAT Finset
open scoped Classical
variable (F : PositiveSAT.Pos)

abbrev Tile := {s : Bool × Cell F // s.2 ∈ cells F s.1}
abbrev I := Fin (N F)
abbrev Solution := {w // posSat F w}
abbrev Part := (graph F).Partition
def pt (s : Tile F) (c : Hue) := node F s.val.1 c s.val.2
def line (s : Tile F) (c : Hue) := arc F s.val.1 c s.val.2
def idx (s : Tile F) (c : Hue) : I F :=
  (fetch_onto F c (arc_mem F _ c s.property)).choose
theorem lookup_idx (s : Tile F) (c : Hue) : fetch F c (idx F s c) = line F s c :=
  (fetch_onto F c (arc_mem F _ c s.property)).choose_spec

def Exact (S : Tile F → Prop) := ∀ c i, ∃! s, S s ∧ idx F s c = i
abbrev Selection := {S // Exact F S}
def chosen (w : Word F.vars) (s : Tile F) := w s.val.2.1 = s.val.1

theorem same {s t : Tile F} {c : Hue} (h : line F s c = line F t c)
    (hb : s.val.1 = t.val.1) (hv : s.val.2.1 = t.val.2.1) : s = t := by
  rcases s with ⟨⟨b,x⟩,hx⟩
  rcases t with ⟨⟨d,y⟩,hy⟩
  change b = d at hb
  subst d
  exact Subtype.ext (Prod.ext rfl (same_cell F b c h hv))

theorem sat_iff (w : Word F.vars) :
    posSat F w ↔ ∀ d, ∃! v, v ∈ participants F d ∧ w v = true := by
  have aux (d : ClauseId F) :
      (∃! v, v ∈ participants F d ∧ w v = true) ↔
      (w (F.clauses.get d).1).toNat + (w (F.clauses.get d).2.1).toNat +
        (w (F.clauses.get d).2.2).toNat = 1 := by
    obtain ⟨a,b,h⟩ := F.valid.2.2.1 _ (List.get_mem F.clauses d)
    have sub : ∑ v ∈ participants F d, (w v).toNat =
        #( (participants F d).filter fun v => w v = true) := by
      rw [card_eq_sum_ones,sum_filter]
      apply sum_congr rfl
      intro v _
      cases w v <;> rfl
    rw [← show ∑ v ∈ participants F d, (w v).toNat =
        (w (F.clauses.get d).1).toNat + (w (F.clauses.get d).2.1).toNat +
        (w (F.clauses.get d).2.2).toNat by
          unfold participants names
          rw [sum_insert (by simp only [mem_insert,mem_singleton]; tauto),
              sum_insert (by simpa only [mem_singleton]),sum_singleton,add_assoc],sub,card_eq_one]
    constructor
    · rintro ⟨v,hv,hu⟩
      refine ⟨v,?_⟩
      ext u
      rw [mem_filter,mem_singleton]
      exact ⟨hu u,by rintro rfl; exact hv⟩
    · rintro ⟨v,hv⟩
      have he (u) : u ∈ participants F d ∧ w u = true ↔ u = v := by
        have e := congrArg (fun t : Finset (Var F) => u ∈ t) hv
        simpa only [mem_filter,mem_singleton,eq_iff_iff] using e
      exact ⟨v,(he v).mpr rfl,fun u => (he u).mp⟩
  simp_rw [aux]
  exact ⟨fun h d => h _ (List.get_mem _ d),by
    intro h t ht
    obtain ⟨d,rfl⟩ := List.mem_iff_get.mp ht
    exact h d⟩

theorem tile_iff (a d : Node F) (c : Hue) (hc : paint a.1 = c) (hd : paint d.1 = c+1)
    (v : Var F) (b : Bool) :
    (∃ s : Tile F, line F s c = (a,d) ∧ s.val.2.1 = v ∧ s.val.1 = b) ↔
      Link F a d v ∧ (b = true ∨ ¬ (a.2 = none ∧ d.2 = none)) := by
  rw [← cell_exists F c a d v hc hd b]
  constructor
  · rintro ⟨⟨⟨u,x,p⟩,h⟩,e,rfl,rfl⟩
    exact ⟨p,h,e⟩
  · rintro ⟨p,h,e⟩
    exact ⟨⟨(b,v,p),h⟩,e,rfl,rfl⟩

theorem forward_exact (w : Solution F) : Exact F (chosen F w.val) := by
  intro c i
  obtain ⟨s,hs,e⟩ := mem_image.mp (fetch_mem F c i)
  let a := node F true c s
  let d := node F true (c+1) s
  have h := link_of_cell F true c hs
  have key (v b) := tile_iff F a d c (point_spec true s.2 c).1
    (point_spec true s.2 (c+1)).1 v b
  have choose : ∃! v, Link F a d v ∧
      (w.val v = true ∨ ¬ (a.2 = none ∧ d.2 = none)) := by
    by_cases he : a.2 = none ∧ d.2 = none
    · obtain ⟨r,_,_,_,_,_,hr⟩ := both F h he.1 he.2
      have hh : ∀ v, Link F a d v ↔ v ∈ participants F r := hr
      simp only [hh,he.1,he.2,true_and,not_true_eq_false,or_false]
      exact (sat_iff F _).mp w.property r
    refine ⟨s.1,⟨h,Or.inr he⟩,?_⟩
    intro v hv
    by_cases ha : a.2 = none
    · exact unique_at F (fun hd => he ⟨ha,hd⟩) hv.1.2.1 h.2.1
    exact unique_at F ha hv.1.1 h.1
  obtain ⟨v,hv,hu⟩ := choose
  obtain ⟨t,ht,htv,htb⟩ := (key v (w.val v)).mpr hv
  have eq : (a,d) = fetch F c i := e
  refine ⟨t,⟨by unfold chosen; rw [htv,htb],fetch_inj F c
    ((lookup_idx F t c).trans (ht.trans eq))⟩,?_⟩
  rintro u ⟨hw,hi⟩
  have he : line F u c = (a,d) := by rw [← lookup_idx,hi,eq]
  have ev := hu u.val.2.1 ((key _ _).mp ⟨u,he,rfl,hw.symm⟩)
  exact same F (he.trans ht.symm) (hw.symm.trans ((congrArg w.val ev).trans htb.symm))
    (ev.trans htv.symm)

variable {F}
theorem tile_link (s : Tile F) (c : Hue) :
    Link F (line F s c).1 (line F s c).2 s.val.2.1 := link_of_cell F _ _ s.property

theorem one_line (S : Selection F) (s : Tile F) (c : Hue) :
    ∃! u, S.val u ∧ line F u c = line F s c := by
  have he (u : Tile F) : line F u c = line F s c ↔ idx F u c = idx F s c := by
    rw [← lookup_idx,← lookup_idx,(fetch_inj F c).eq_iff]
  simp_rw [he]
  exact S.property c _

def hit (S : Selection F) (b : Bool) (v : Var F) (p : Site F) :=
  ∃ s, S.val s ∧ s.val = (b,v,p)
theorem hit_iff (S : Selection F) (s : Tile F) :
    hit S s.val.1 s.val.2.1 s.val.2.2 ↔ S.val s := by
  constructor
  · rintro ⟨t,h,e⟩
    exact (Subtype.ext e : t = s) ▸ h
  exact fun h => ⟨s,h,rfl⟩

theorem oriented {m : ℕ} {H : Finset (Fin m)} {p t : V m} (hp : TriangleTorus.Pos H p)
    (ht : Touch p t) : ∃ x y, Edge H p t x y ∧ paint y = paint x + 1 := by
  obtain ⟨x,y,e⟩ := (edge_iff H p t).mpr ⟨hp,ht⟩
  have g := e
  obtain ⟨_,i,rfl,_,_⟩ := g
  have tab : ∀ i : Fin 6, tint (dir i) = 1 ∨ tint (dir i) + 1 = 0 := by decide
  rcases tab i with h|h
  · exact ⟨_,_,e,by rw [paint_at,h]⟩
  · exact ⟨_,_,reverse_edge e,by rw [paint_at,add_assoc,h,add_zero]⟩

theorem match_line {v : Var F} {p t x y : Site F}
    (e : Edge (holes F v) p t x y) (h : paint y = paint x+1) (b : Bool) :
    arc F b (paint x) (v,if b then p else t) = (label F v x,label F v y) := by
  obtain ⟨_,i,rfl,hp,ht⟩ := e
  rw [paint_at] at h
  have eq : (if b then p else t) = atV x (back b i) := by
    cases b
    · rw [ht,hp,shift]; rfl
    · exact hp
  obtain ⟨a,d⟩ := point_inv b x i (add_left_cancel h)
  simp only [arc,node,eq,a,d]

theorem internal (S : Selection F) (v : Var F) (t : Site F) (hn : Neg (holes F v) t)
    (p : Site F) (ht : Touch p t) : hit S true v p = (¬ hit S false v t) := by
  have hp := incident _ hn ht
  obtain ⟨x,y,e,h⟩ := oriented hp ht
  let s : Tile F := ⟨(true,v,p),mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  let u : Tile F := ⟨(false,v,t),mem_filter.mpr ⟨mem_univ _,hn⟩⟩
  let c := paint x
  have a : line F s c = (label F v x,label F v y) := match_line e h true
  have d : line F u c = line F s c := (match_line e h false).trans a.symm
  have hl : Link F (label F v x) (label F v y) v := ⟨rfl,rfl,(adj_iff _ _ _).mpr ⟨p,t,e⟩⟩
  have ne := mt (boundary_shared F hl e).mpr (not_not.mpr hn)
  obtain ⟨r,⟨hr,he⟩,hu⟩ := one_line S s c
  have hv : r.val.2.1 = v := by
    have g := tile_link r c
    rw [he,a] at g
    by_cases hx : (label F v x).2 = none
    · exact unique_at F (fun hy => ne ⟨hx,hy⟩) g.2.1 hl.2.1
    exact unique_at F hx g.1 hl.1
  change hit S s.val.1 s.val.2.1 s.val.2.2 = (¬ hit S u.val.1 u.val.2.1 u.val.2.2)
  rw [hit_iff,hit_iff]
  apply propext
  constructor
  · intro hs hu'
    have eq := (hu s ⟨hs,rfl⟩).trans (hu u ⟨hu',d⟩).symm
    exact (by decide : true ≠ false) (congrArg (fun q : Tile F => q.val.1) eq)
  · intro hnu
    cases hb : r.val.1
    · exact (hnu (same F (he.trans d.symm) hb hv ▸ hr)).elim
    · exact same F he hb hv ▸ hr

def recover (S : Selection F) : Word F.vars := fun v => decide (hit S true v (0,1))

theorem phase_iff (S : Selection F) (s : Tile F) : S.val s ↔ chosen F (recover S) s := by
  rcases s with ⟨⟨b,v,p⟩,hs⟩
  obtain ⟨a,d⟩ := dual_connected (holes F v) (hit S true v)
    (fun t => ¬ hit S false v t) (internal S v)
  rw [← hit_iff]
  change hit S b v p ↔ decide (hit S true v (0,1)) = b
  cases b
  · rw [← d p (mem_filter.mp hs).2]; simp
  · rw [a p (mem_filter.mp hs).2]; simp

theorem recover_sat (S : Selection F) : posSat F (recover S) := by
  rw [sat_iff]
  intro d
  let x : Node F := (vertex d 1,none)
  let y : Node F := (vertex d 0,none)
  let c := paint x.1
  have hy : paint y.1 = c+1 := by
    change paint (atV (hole d) (rim 0)) = paint (atV (hole d) (rim 1)) + 1
    rw [paint_at,paint_at,add_assoc]
    congr 1
  have he (v : Var F) : Link F x y v ↔ v ∈ participants F d := by
    constructor
    · intro h
      have hh := congrArg Prod.snd h.1
      simpa [label,x,shared_iff] using hh
    · intro h
      have hd : d ∈ holes F v := mem_filter.mpr ⟨mem_univ _,h⟩
      exact ⟨by simp [x,label,shared_iff,h],by simp [y,label,shared_iff,h],
        TriangleTorus.symm _ (rim_edge _ d 0)⟩
  have get (v : Var F) (hv : v ∈ participants F d) :=
    (tile_iff F x y c rfl hy v true).mpr ⟨(he v).mpr hv,Or.inl rfl⟩
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #(participants F d) by rw [three]; decide)
  obtain ⟨s,hs,_,_⟩ := get v hv
  obtain ⟨r,⟨hr,hline⟩,hu⟩ := one_line S s c
  obtain ⟨hlink,hb⟩ := (tile_iff F x y c rfl hy r.val.2.1 r.val.1).mp
    ⟨r,hline.trans hs,rfl,rfl⟩
  have ew := (phase_iff S r).mp hr
  refine ⟨r.val.2.1,⟨(he _).mp hlink,ew.trans (hb.resolve_right (not_not.mpr ⟨rfl,rfl⟩))⟩,?_⟩
  rintro u ⟨hm,ht⟩
  obtain ⟨q,hq,ev,eb⟩ := get u hm
  have eq := hu q ⟨(phase_iff S q).mpr (by unfold chosen; rw [ev,eb,ht]),hq.trans hs.symm⟩
  exact ev.symm.trans (congrArg (fun z : Tile F => z.val.2.1) eq)

def select (w : Solution F) : Selection F := ⟨_,forward_exact F w⟩

theorem recover_select (w : Solution F) : recover (select w) = w.val := by
  funext v
  have hp : TriangleTorus.Pos (holes F v) (0,1) := off _ (by
    simpa using (nz (m := F.clauses.length) (j := 1) (by decide) (by unfold L; omega)))
  let s : Tile F := ⟨(true,v,(0,1)),mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  apply Bool.eq_iff_iff.mpr
  exact (phase_iff (select w) s).symm

def selectionEquiv (F : PositiveSAT.Pos) : Solution F ≃ Selection F where
  toFun := select
  invFun S := ⟨recover S,recover_sat S⟩
  left_inv w := Subtype.ext (recover_select w)
  right_inv S := Subtype.ext (funext fun s => propext (phase_iff S s).symm)

def byColor (S : Selection F) (c : Hue) : {s // S.val s} ≃ I F :=
  Equiv.ofBijective (fun s => idx F s.val c) (by
    constructor
    · intro s t h
      obtain ⟨_,_,hu⟩ := S.property c (idx F t.val c)
      exact Subtype.ext ((hu _ ⟨s.property,h⟩).trans (hu _ ⟨t.property,rfl⟩).symm)
    · intro i
      obtain ⟨s,⟨hs,hi⟩,_⟩ := S.property c i
      exact ⟨⟨s,hs⟩,hi⟩)

theorem read_pair (s : Tile F) (c : Hue) :
    read F c (pair F c (idx F s c)).1 = pt F s c ∧
    read F (c+1) (pair F c (idx F s c)).2 = pt F s (c+1) :=
  Prod.mk.inj ((pair_spec F c _).trans (lookup_idx F s c))

theorem tile_triangle (s : Tile F) :
    (graph F).triangle (idx F s 2) (idx F s 1) (idx F s 0) := by
  have a := read_pair s 0
  have b := read_pair s 1
  have d := read_pair s 2
  exact ⟨read_inj F 0 (d.2.trans a.1.symm),read_inj F 1 (b.1.trans a.2.symm),
    read_inj F 2 (d.1.trans b.2.symm)⟩

def partition (S : Selection F) : Part F :=
  ⟨((byColor S 2).symm.trans (byColor S 1),(byColor S 2).symm.trans (byColor S 0)),
    fun i => by
      have h := tile_triangle ((byColor S 2).symm i).val
      change (graph F).triangle ((byColor S 2) ((byColor S 2).symm i)) _ _ at h
      rw [Equiv.apply_symm_apply] at h
      exact h⟩

theorem pt_color (s : Tile F) (c : Hue) : paint (pt F s c).1 = c :=
  (point_spec _ _ c).1

theorem src_color (F : PositiveSAT.Pos) (c : Hue) (i : I F) :
    paint (read F c (pair F c i).1).1 = c := by
  obtain ⟨s,_,he⟩ := mem_image.mp (fetch_mem F c i)
  have h := congrArg Prod.fst ((pair_spec F c i).trans he.symm)
  change read F c _ = node F true c s at h
  rw [h]
  exact (point_spec true s.2 c).1

def signOf (i : Fin 6) := decide (i.val % 2 = 0)
def rel (i : Fin 6) (c : Hue) := center i + offV (signOf i) (c - tint (center i))

theorem lift_tile {x y z : Node F} {v : Var F} (h : Lift F x y z v)
    (hx : paint x.1 = 0) (hy : paint y.1 = 1) (hz : paint z.1 = 2) :
    ∃ s : Tile F, pt F s 0 = x ∧ pt F s 1 = y ∧ pt F s 2 = z := by
  obtain ⟨a,b,d,i,hi,he⟩ := h
  let p := atV x.1 (center i)
  have hm : alive (holes F v) (signOf i) p := by
    simpa [alive,signOf,p,Live] using hi
  let s : Tile F := ⟨(signOf i,v,p),mem_filter.mpr ⟨mem_univ _,hm⟩⟩
  have get (c : Hue) : pt F s c = label F v (atV x.1 (rel i c)) := by
    change label F v (point (signOf i) (atV x.1 (center i)) c) = _
    rw [point,paint_at,hx,zero_add,shift]; rfl
  have tab : ∀ i : Fin 6, rel i 0 = (0,0) ∧
      (tint (dir i) = 1 → rel i 1 = dir i ∧ rel i 2 = dir (i+1)) ∧
      (tint (dir i) = 2 → rel i 2 = dir i ∧ rel i 1 = dir (i+1)) := by decide
  refine ⟨s,by rw [get,(tab i).1,at_zero,a],?_⟩
  rw [get,get]
  rcases he with ⟨h1,h2⟩|⟨h1,h2⟩
  · rw [h1,paint_at,hx,zero_add] at hy
    obtain ⟨r,u⟩ := (tab i).2.1 hy
    rw [r,u,← h1,← h2,b,d]
    exact ⟨rfl,rfl⟩
  · rw [h1,paint_at,hx,zero_add] at hz
    obtain ⟨r,u⟩ := (tab i).2.2 hz
    rw [r,u,← h1,← h2,b,d]
    exact ⟨rfl,rfl⟩

def delta (b : Bool) (q c : Hue) := offV b (c-q) - offV b (0-q)
theorem move (s : Tile F) (c : Hue) :
    atV (pt F s 0).1 (delta s.val.1 (paint s.val.2.2) c) = (pt F s c).1 := by
  change atV (point _ _ _) _ = point _ _ _
  unfold point delta
  rw [shift,add_sub_cancel]

theorem lift_of_tile (s : Tile F) : Lift F (pt F s 0) (pt F s 1) (pt F s 2) s.val.2.1 := by
  have a : Link F (pt F s 0) (pt F s 1) s.val.2.1 := tile_link s 0
  have b : Link F (pt F s 1) (pt F s 2) s.val.2.1 := tile_link s 1
  have d : Link F (pt F s 2) (pt F s 0) s.val.2.1 := tile_link s 2
  exact ⟨a.1,b.1,d.1,(triangle_iff_face _ _ _ _).mp
    ⟨a.2.2,(link_symm F d).2.2,b.2.2⟩⟩

theorem pt_inj {s t : Tile F} (e0 : pt F s 0 = pt F t 0) (e1 : pt F s 1 = pt F t 1)
    (e2 : pt F s 2 = pt F t 2) : s = t := by
  have a : Link F (pt F t 0) (pt F t 1) t.val.2.1 := tile_link t 0
  have b : Link F (pt F t 1) (pt F t 2) t.val.2.1 := tile_link t 1
  have d : Link F (pt F t 2) (pt F t 0) t.val.2.1 := tile_link t 2
  have h := lift_of_tile s
  rw [e0,e1,e2] at h
  have hv := (triangle_lift F a (link_symm F d) b).unique h (lift_of_tile t)
  have disp (c : Hue) (ec : pt F s c = pt F t c) :
      smallEq (delta s.val.1 (paint s.val.2.2) c) (delta t.val.1 (paint t.val.2.2) c) := by
    apply local_eq (t := (pt F s 0).1)
    rw [move,ec,e0,move]
  have table : ∀ b d : Bool, ∀ p q : Hue,
      smallEq (delta b p 1) (delta d q 1) → smallEq (delta b p 2) (delta d q 2) → b = d := by
    decide
  exact same F (c := 0) (Prod.ext e0 e1) (table _ _ _ _ (disp 1 e1) (disp 2 e2)) hv

theorem triangle_tile (i j k : I F) (h : (graph F).triangle i j k) :
    ∃ s : Tile F, idx F s 2 = i ∧ idx F s 1 = j ∧ idx F s 0 = k := by
  obtain ⟨v,hv,_⟩ := graph_triangle_lift F i j k h
  obtain ⟨s,h0,h1,h2⟩ := lift_tile hv (src_color F 0 k) (src_color F 1 j) (src_color F 2 i)
  have a : (pair F 2 i).2 = (pair F 0 k).1 := h.1
  have b : (pair F 1 j).1 = (pair F 0 k).2 := h.2.1
  have d : (pair F 2 i).1 = (pair F 1 j).2 := h.2.2
  refine ⟨s,fetch_inj F 2 ?_,fetch_inj F 1 ?_,fetch_inj F 0 ?_⟩
  · rw [lookup_idx,← pair_spec,a]
    exact Prod.ext h2 h0
  · rw [lookup_idx,← pair_spec,← d]
    exact Prod.ext h1 h2
  · rw [lookup_idx,← pair_spec,← b]
    exact Prod.ext h0 h1

theorem idx_inj {s t : Tile F} (e2 : idx F s 2 = idx F t 2)
    (e1 : idx F s 1 = idx F t 1) (e0 : idx F s 0 = idx F t 0) : s = t := by
  have get (c : Hue) (e : idx F s c = idx F t c) : pt F s c = pt F t c := by
    rw [← (read_pair s c).1,e,(read_pair t c).1]
  exact pt_inj (get 0 e0) (get 1 e1) (get 2 e2)

theorem part_lookup (S : Selection F) (s : Tile F) (hs : S.val s) :
    (partition S).val.1 (idx F s 2) = idx F s 1 ∧
    (partition S).val.2 (idx F s 2) = idx F s 0 := by
  let u : {t // S.val t} := ⟨s,hs⟩
  change byColor S 1 ((byColor S 2).symm (byColor S 2 u)) = _ ∧
    byColor S 0 ((byColor S 2).symm (byColor S 2 u)) = _
  rw [Equiv.symm_apply_apply]
  exact ⟨rfl,rfl⟩

theorem part_iff (S : Selection F) (s : Tile F) :
    S.val s ↔ (partition S).val.1 (idx F s 2) = idx F s 1 ∧
    (partition S).val.2 (idx F s 2) = idx F s 0 := by
  refine ⟨part_lookup S s,?_⟩
  rintro ⟨a,b⟩
  obtain ⟨t,⟨ht,he⟩,_⟩ := S.property 2 (idx F s 2)
  obtain ⟨x,y⟩ := part_lookup S t ht
  rw [he,a] at x
  rw [he,b] at y
  exact idx_inj he x.symm y.symm ▸ ht

theorem partition_inj : Function.Injective (partition (F := F)) := by
  intro S R he
  apply Subtype.ext
  funext s
  apply propext
  rw [part_iff,part_iff R,he]

theorem partition_onto : Function.Surjective (partition (F := F)) := by
  intro p
  choose tile ht using fun i => triangle_tile i _ _ (p.property i)
  have bij (c : Hue) : Function.Bijective (fun i => idx F (tile i) c) := by
    have cases3 : ∀ c : Hue, c = 0 ∨ c = 1 ∨ c = 2 := by decide
    rcases cases3 c with rfl|rfl|rfl
    · have e : (fun i => idx F (tile i) 0) = p.val.2 := funext fun i => (ht i).2.2
      rw [e]; exact p.val.2.bijective
    · have e : (fun i => idx F (tile i) 1) = p.val.1 := funext fun i => (ht i).2.1
      rw [e]; exact p.val.1.bijective
    · have e : (fun i => idx F (tile i) 2) = id := funext fun i => (ht i).1
      rw [e]; exact Function.bijective_id
  have ex : Exact F (fun s => ∃ i, tile i = s) := by
    intro c i
    obtain ⟨j,hj⟩ := (bij c).2 i
    refine ⟨tile j,⟨⟨j,rfl⟩,hj⟩,?_⟩
    rintro _ ⟨⟨k,rfl⟩,hk⟩
    exact congrArg tile ((bij c).1 (hk.trans hj.symm))
  let S : Selection F := ⟨_,ex⟩
  have look (i : I F) : (partition S).val.1 i = p.val.1 i ∧
      (partition S).val.2 i = p.val.2 i := by
    have e := part_lookup S (tile i) ⟨i,rfl⟩
    rwa [(ht i).1,(ht i).2.1,(ht i).2.2] at e
  exact ⟨S,Subtype.ext (Prod.ext (Equiv.ext fun i => (look i).1)
    (Equiv.ext fun i => (look i).2))⟩

def assignmentEquiv (F : PositiveSAT.Pos) :
    {w // posSat F w} ≃ (buildGadget F).graph.Partition :=
  (selectionEquiv F).trans (Equiv.ofBijective partition ⟨partition_inj,partition_onto⟩)

theorem forward_lookup (w : Solution F) (s : Tile F) :
    w.val s.val.2.1 = s.val.1 ↔
    (assignmentEquiv F w).val.1 (idx F s 2) = idx F s 1 ∧
    (assignmentEquiv F w).val.2 (idx F s 2) = idx F s 0 :=
  part_iff (select w) s

def probe (F : PositiveSAT.Pos) (v : Var F) : Tile F :=
  ⟨(true,v,(0,1)),mem_filter.mpr ⟨mem_univ _,show TriangleTorus.Pos (holes F v) (0,1) from
    off _ (by simpa using (nz (m := F.clauses.length) (j := 1) (by decide)
      (by unfold L; omega)))⟩⟩

theorem inverse_lookup (p : Part F) (v : Var F) :
    ((assignmentEquiv F).symm p).val v = true ↔
    p.val.1 (idx F (probe F v) 2) = idx F (probe F v) 1 ∧
    p.val.2 (idx F (probe F v) 2) = idx F (probe F v) 0 := by
  have h := forward_lookup ((assignmentEquiv F).symm p) (probe F v)
  rw [(assignmentEquiv F).apply_symm_apply p] at h
  exact h

end TemporalFiber.TriangleEquiv
