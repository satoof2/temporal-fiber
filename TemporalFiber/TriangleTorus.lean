module
public import TemporalFiber.TriangleNumbers
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel

@[expose] public section
namespace TemporalFiber.TriangleTorus
variable {m : ℕ}

abbrev L (m : ℕ) := 12*(m+1)
instance period (m : ℕ) : NeZero (L m) := ⟨by unfold L; omega⟩
abbrev Z (m : ℕ) := ZMod (L m)
abbrev V (m : ℕ) := Z m × Z m
def e : V m := (1,0)
def f : V m := (0,1)
def hole (c : Fin m) : V m := (↑(12*(c.val+1) : ℕ),0)
variable (H : Finset (Fin m))

def Pos (t : V m) := ∀ c ∈ H, t ≠ hole c
def Neg (t : V m) := Pos H t ∧ Pos H (t+e) ∧ Pos H (t+f)
def Touch (p t : V m) := p = t ∨ p = t+e ∨ p = t+f
theorem incident {t p : V m} (ht : Neg H t) (hp : Touch p t) : Pos H p := by
  rcases hp with rfl|rfl|rfl
  · exact ht.1
  · exact ht.2.1
  · exact ht.2.2

theorem four_faces (t : V m) :
    ¬ Neg H t ↔ ∃ c ∈ H, t = hole c ∨ t = hole c - e ∨ t = hole c - f := by
  simp only [Neg, Pos, eq_sub_iff_add_eq]
  constructor
  · intro h
    by_contra! he
    exact h ⟨fun c hc => (he c hc).1,fun c hc => (he c hc).2.1,fun c hc => (he c hc).2.2⟩
  · rintro ⟨c,hc,ht⟩ ⟨a,b,d⟩
    exact ht.elim (a c hc) (fun h => h.elim (b c hc) (d c hc))

theorem off {t : V m} (h : t.2 ≠ 0) : Pos H t := by
  intro c _ he
  exact h (congrArg Prod.snd he)

theorem nz {j : ℕ} (hj : 0 < j) (hl : j < L m) : (j : Z m) ≠ 0 := by
  intro h
  have hd := (ZMod.natCast_eq_zero_iff j (L m)).mp h
  exact (Nat.le_of_dvd hj hd).not_gt hl

theorem safe (x : Z m) (j : ℕ) (hj : 0 < j) (hl : j+1 < L m) :
    Neg H (x,↑j) := by
  refine ⟨off H (nz hj (by omega)),off H ?_,off H ?_⟩
  · simpa [e] using (nz hj (m := m) (by omega))
  · simpa [f] using (nz (Nat.succ_pos j) hl)

theorem dual_connected {α : Type} (P N : V m → α)
    (join : ∀ t, Neg H t → ∀ p, Touch p t → P p = N t) :
    (∀ p, Pos H p → P p = P (0,1)) ∧ (∀ t, Neg H t → N t = P (0,1)) := by
  have big : 11 < L m := by unfold L; omega
  have row (x : Z m) : P (x,1) = P (0,1) := by
    rw [← ZMod.natCast_zmod_val x]
    generalize x.val = i
    induction i with
    | zero => simp
    | succ i ih =>
      have h : Neg H (↑i,1) := by simpa using safe H i 1 (by decide) (by omega)
      rw [← ih]
      exact (join _ h _ (Or.inr (Or.inl (by simp [e])))).trans
        (join _ h _ (Or.inl rfl)).symm
  have high (x : Z m) (j : ℕ) (hj : 0 < j) (hl : j < L m) :
      P (x,↑j) = P (0,1) := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases he : j = 0
      · subst j; simpa using row x
      have h := safe H x j (by omega) hl
      rw [← ih (by omega) (by omega)]
      exact (join _ h _ (Or.inr (Or.inr (by simp [f])))).trans
        (join _ h _ (Or.inl rfl)).symm
  have up (x y : Z m) (hy : y ≠ 0) : P (x,y) = P (0,1) := by
    have h := high x y.val (Nat.pos_of_ne_zero (fun he => hy (by
      rw [← ZMod.natCast_zmod_val y,he,Nat.cast_zero]))) (ZMod.val_lt y)
    simpa using h
  have allP (p : V m) (hp : Pos H p) : P p = P (0,1) := by
    obtain ⟨x,y⟩ := p
    by_cases hy : y = 0
    · subst y
      have h1 : (1 : Z m) ≠ 0 := by simpa using (nz (m := m) (j := 1) (by decide) (by omega))
      have hn : Neg H (x,-1) := by
        refine ⟨off H (neg_ne_zero.mpr h1),off H ?_,?_⟩
        · simpa [e] using h1
        · simpa [f] using hp
      exact (join _ hn _ (Or.inr (Or.inr (by simp [f])))).trans
        ((join _ hn _ (Or.inl rfl)).symm.trans (up x _ (neg_ne_zero.mpr h1)))
    exact up x y hy
  exact ⟨allP,fun t ht => (join _ ht _ (Or.inl rfl)).symm.trans (allP t ht.1)⟩

/-- Values on missing faces are fixed to false. Each internal edge has
one positive and one negative incident face. -/
structure Cover where
  P : V m → Bool
  N : V m → Bool
  absentP : ∀ t, ¬ Pos H t → P t = false
  absentN : ∀ t, ¬ Neg H t → N t = false
  once : ∀ t, Neg H t → ∀ p, Touch p t → P p = !N t

open scoped Classical
noncomputable def phase (b : Bool) : Cover H where
  P p := if Pos H p then b else false
  N t := if Neg H t then !b else false
  absentP _ h := by simp [h]
  absentN _ h := by simp [h]
  once t ht p hp := by simp [ht,incident H ht hp]

noncomputable def two_states : Cover H ≃ Bool where
  toFun w := w.P (0,1)
  invFun := phase H
  left_inv w := by
    obtain ⟨a,b⟩ := dual_connected H w.P (fun t => !w.N t) w.once
    have ep : (phase H (w.P (0,1))).P = w.P := by
      funext p
      by_cases h : Pos H p
      · simp [phase,h,a p h]
      simp [phase,h,w.absentP p h]
    have en : (phase H (w.P (0,1))).N = w.N := by
      funext t
      by_cases h : Neg H t
      · simp [phase,h,← b t h]
      simp [phase,h,w.absentN t h]
    generalize phase H (w.P (0,1)) = v at *
    cases v; cases w; congr
  right_inv b := by
    have h : Pos H (0,1) := off H (by
      simpa using (nz (m := m) (j := 1) (by decide) (by unfold L; omega)))
    simp [phase,h]

abbrev Offset := ℤ × ℤ
def atV (t : V m) (a : Offset) : V m := (t.1 + a.1,t.2 + a.2)
@[simp] theorem at_zero (t : V m) : atV t (0,0) = t := by simp [atV]
theorem shift (t : V m) (a b : Offset) : atV (atV t a) b = atV t (a+b) := by
  simp [atV,add_assoc]

def smallEq (a b : Offset) : Prop := a.1 % 12 = b.1 % 12 ∧ a.2 % 12 = b.2 % 12
instance (a b : Offset) : Decidable (smallEq a b) := by unfold smallEq; infer_instance

theorem residue {a b : ℤ} (h : (a : Z m) = (b : Z m)) : a % 12 = b % 12 := by
  have g := ZMod.castHom (show 12 ∣ L m from dvd_mul_right _ _) (ZMod 12)
  apply (ZMod.intCast_eq_intCast_iff' a b 12).mp
  simpa only [map_intCast] using congrArg g h

theorem local_eq {t : V m} {a b : Offset} (h : atV t a = atV t b) : smallEq a b :=
  ⟨residue (m := m) (add_left_cancel (congrArg Prod.fst h)),
   residue (m := m) (add_left_cancel (congrArg Prod.snd h))⟩

theorem nearby {c d : Fin m} {a b : Offset} (h : atV (hole c) a = atV (hole d) b) :
    smallEq a b := by
  have g := ZMod.castHom (show 12 ∣ L m from dvd_mul_right _ _) (ZMod 12)
  have h1 := congrArg g (congrArg Prod.fst h)
  have h2 := congrArg g (congrArg Prod.snd h)
  simp only [atV,hole,map_add,map_intCast] at h1 h2
  have hz (i : ℕ) : g (↑(12*i : ℕ)) = 0 := by
    rw [map_natCast,ZMod.natCast_eq_zero_iff]; exact dvd_mul_right _ _
  simp only [hz,zero_add] at h1
  exact ⟨(ZMod.intCast_eq_intCast_iff' _ _ 12).mp h1,
    (ZMod.intCast_eq_intCast_iff' _ _ 12).mp (add_left_cancel h2)⟩

def dir : Fin 6 → Offset := ![(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def anchor : Fin 6 → Offset := ![(0,0),(0,0),(-1,0),(-1,0),(0,-1),(0,-1)]
def center : Fin 6 → Offset := ![(0,0),(-1,0),(-1,0),(-1,-1),(0,-1),(0,-1)]
def Adj (x y : V m) := ∃ i, y = atV x (dir i) ∧ Pos H (atV x (anchor i))

theorem symm {x y : V m} (h : Adj H x y) : Adj H y x := by
  obtain ⟨i,rfl,hp⟩ := h
  have he : ∀ j : Fin 6, dir j + dir (j+3) = (0,0) ∧
      dir j + anchor (j+3) = anchor j := by decide
  refine ⟨i+3,?_,?_⟩
  · rw [shift,(he i).1,at_zero]
  · rwa [shift,(he i).2]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem directions : ∀ i j k : Fin 6, smallEq (dir i + dir j) (dir k) →
    k = i+1 ∧ j = i+2 ∨ i = k+1 ∧ j = k+5 := by decide

def Live (x : V m) (i : Fin 6) :=
  if i.val % 2 = 0 then Pos H (atV x (center i)) else Neg H (atV x (center i))

theorem live_iff (x : V m) (i : Fin 6) :
    Live H x i ↔ Pos H (atV x (anchor i)) ∧ Pos H (atV x (anchor (i+1))) ∧
      Pos H (atV x (dir i + anchor (i+2))) := by
  have ha (a : Offset) : atV x a + e = atV x (a+(1,0)) := by simp [atV,e,add_assoc]
  have hb (a : Offset) : atV x a + f = atV x (a+(0,1)) := by simp [atV,f,add_assoc]
  unfold Live Neg
  simp only [ha,hb]
  fin_cases i
  · exact ⟨fun h => ⟨h,h,h⟩,fun h => h.1⟩
  · exact ⟨fun ⟨a,b,c⟩ => ⟨b,a,c⟩,fun ⟨b,a,c⟩ => ⟨a,b,c⟩⟩
  · exact ⟨fun h => ⟨h,h,h⟩,fun h => h.1⟩
  · exact ⟨fun ⟨a,b,c⟩ => ⟨c,b,a⟩,fun ⟨c,b,a⟩ => ⟨a,b,c⟩⟩
  · exact ⟨fun h => ⟨h,h,h⟩,fun h => h.1⟩
  · exact ⟨fun ⟨a,b,c⟩ => ⟨a,c,b⟩,fun ⟨a,c,b⟩ => ⟨a,b,c⟩⟩

def Face (x y z : V m) := ∃ i : Fin 6, Live H x i ∧
    ((y = atV x (dir i) ∧ z = atV x (dir (i+1))) ∨
     (z = atV x (dir i) ∧ y = atV x (dir (i+1))))

theorem corner (x : V m) (i : Fin 6) (h : Live H x i) :
    Adj H x (atV x (dir i)) ∧ Adj H x (atV x (dir (i+1))) ∧
    Adj H (atV x (dir i)) (atV x (dir (i+1))) := by
  obtain ⟨a,b,c⟩ := (live_iff H x i).mp h
  have e : ∀ j : Fin 6, dir j + dir (j+2) = dir (j+1) := by decide
  exact ⟨⟨i,rfl,a⟩,⟨i+1,rfl,b⟩,i+2,by rw [shift,e],by rwa [shift]⟩

theorem triangle_iff_face (x y z : V m) :
    Adj H x y ∧ Adj H x z ∧ Adj H y z ↔ Face H x y z := by
  constructor
  · rintro ⟨⟨i,rfl,a⟩,⟨k,rfl,b⟩,j,h,c⟩
    rw [shift] at h c
    rcases directions i j k (local_eq h.symm) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨i,(live_iff H x i).mpr ⟨a,b,c⟩,Or.inl ⟨rfl,rfl⟩⟩
    · have e : ∀ u : Fin 6, dir (u+1) + anchor (u+5) = dir u + anchor (u+2) := by decide
      rw [e] at c
      exact ⟨k,(live_iff H x k).mpr ⟨b,a,c⟩,Or.inr ⟨rfl,rfl⟩⟩
  · rintro ⟨i,h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact corner H x i h
    · obtain ⟨a,b,c⟩ := corner H x i h
      exact ⟨b,a,symm H c⟩

def rim : Fin 6 → Offset := ![(0,0),(1,-1),(1,0),(1,1),(0,1),(-1,1)]
def along : Fin 6 → Fin 6 := ![5,1,1,3,3,5]
def outer (i : Fin 6) := rim i + anchor (along i)
def inner : Fin 6 → Offset := ![(0,-1),(0,-1),(0,0),(0,0),(-1,0),(-1,0)]
def vertex (c : Fin m) (i : Fin 6) := atV (hole c) (rim i)
def Boundary (p t : V m) := Pos H p ∧ Touch p t ∧ ¬ Neg H t

theorem separated {c d : Fin m} {a : Offset}
    (h : atV (hole c) a = atV (hole d) a) : c = d := by
  have e : (↑(12*(c.val+1) : ℕ) : Z m) = ↑(12*(d.val+1) : ℕ) :=
    add_right_cancel (congrArg Prod.fst h)
  have he := (ZMod.natCast_eq_natCast_iff' _ _ (L m)).mp e
  rw [Nat.mod_eq_of_lt (by unfold L; omega),Nat.mod_eq_of_lt (by unfold L; omega)] at he
  exact Fin.ext (by omega)

theorem outer_pos (c : Fin m) (i : Fin 6) : Pos H (atV (hole c) (outer i)) := by
  intro d _ h
  have hn : ∀ j : Fin 6, ¬ smallEq (outer j) (0,0) := by decide
  exact hn i (nearby (h.trans (at_zero _).symm))

theorem vertex_injective {c d : Fin m} {i j : Fin 6} (h : vertex c i = vertex d j) :
    c = d ∧ i = j := by
  have e : ∀ a b : Fin 6, smallEq (rim a) (rim b) → a = b := by decide
  obtain rfl := e i j (nearby h)
  exact ⟨separated h,rfl⟩

theorem rim_edge (c : Fin m) (i : Fin 6) : Adj H (vertex c i) (vertex c (i+1)) := by
  have e : ∀ j : Fin 6, rim j + dir (along j) = rim (j+1) := by decide
  unfold vertex
  exact ⟨along i,by rw [shift,e],by rw [shift]; exact outer_pos H c i⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem rim_table : ∀ i j k : Fin 6, smallEq (rim i + dir k) (rim j) →
    rim i + dir k = rim j ∧ (j = i+1 ∨ i = j+1 ∨ rim i + anchor k = (0,0)) := by decide

theorem boundary_cycle {c d : Fin m} (hc : c ∈ H) (i j : Fin 6) :
    Adj H (vertex c i) (vertex d j) ↔ c = d ∧ (j = i+1 ∨ i = j+1) := by
  constructor
  · rintro ⟨k,h,p⟩
    unfold vertex at h p
    rw [shift] at h p
    obtain ⟨e,r⟩ := rim_table i j k (nearby h.symm)
    rw [e] at h
    refine ⟨separated h.symm,?_⟩
    rcases r with a|a|a
    · exact Or.inl a
    · exact Or.inr a
    · rw [a,at_zero] at p
      exact (p c hc rfl).elim
  · rintro ⟨rfl,rfl|rfl⟩
    · exact rim_edge H c i
    · exact symm H (rim_edge H c j)

/-- A geometric edge is indexed by the positive and negative cells on
its sides, even if the negative cell was removed. -/
def side : Fin 6 → Offset := ![(0,-1),(-1,0),(0,0),(0,-1),(-1,0),(0,0)]
def Edge (p t x y : V m) := Pos H p ∧ ∃ i, y = atV x (dir i) ∧
  p = atV x (anchor i) ∧ t = atV p (side i)

theorem adj_iff (x y : V m) : Adj H x y ↔ ∃ p t, Edge H p t x y := by
  constructor
  · rintro ⟨i,rfl,hp⟩
    exact ⟨_,_,hp,i,rfl,rfl,rfl⟩
  · rintro ⟨p,t,hp,i,rfl,rfl,_⟩
    exact ⟨i,rfl,hp⟩

theorem edge_touch {p t x y : V m} (h : Edge H p t x y) : Touch p t := by
  obtain ⟨_,i,_,_,rfl⟩ := h
  have e : ∀ j : Fin 6, side j = (0,0) ∨ side j = (-1,0) ∨ side j = (0,-1) := by decide
  rcases e i with a|a|a
  · exact Or.inl (by rw [a,at_zero])
  · exact Or.inr (Or.inl (by rw [a]; simp [atV,TriangleTorus.e]))
  · exact Or.inr (Or.inr (by rw [a]; simp [atV,f]))

theorem rim_incidence (c : Fin m) (i : Fin 6) :
    Edge H (atV (hole c) (outer i)) (atV (hole c) (inner i))
      (vertex c i) (vertex c (i+1)) := by
  have a : ∀ j : Fin 6, rim j + dir (along j) = rim (j+1) ∧
      outer j + side (along j) = inner j := by decide
  unfold vertex
  exact ⟨outer_pos H c i,along i,by rw [shift,(a i).1],by rw [shift]; rfl,
    by rw [shift,(a i).2]⟩

theorem rim_boundary {c : Fin m} (hc : c ∈ H) (i : Fin 6) :
    Boundary H (atV (hole c) (outer i)) (atV (hole c) (inner i)) := by
  refine ⟨outer_pos H c i,edge_touch H (rim_incidence H c i),(four_faces H _).mpr ⟨c,hc,?_⟩⟩
  have a : ∀ j : Fin 6, inner j = (0,0) ∨ inner j = (-1,0) ∨ inner j = (0,-1) := by decide
  rcases a i with b|b|b
  · exact Or.inl (by rw [b,at_zero])
  · exact Or.inr (Or.inl (by rw [b]; simp [Prod.ext_iff,atV,e,sub_eq_add_neg]))
  · exact Or.inr (Or.inr (by rw [b]; simp [Prod.ext_iff,atV,f,sub_eq_add_neg]))

theorem boundary_iff (p t : V m) : Boundary H p t ↔
    ∃ c ∈ H, ∃ i : Fin 6, p = atV (hole c) (outer i) ∧ t = atV (hole c) (inner i) := by
  constructor
  · rintro ⟨hp,ht,hn⟩
    obtain ⟨c,hc,he⟩ := (four_faces H t).mp hn
    refine ⟨c,hc,?_⟩
    have ne := hp c hc
    rcases he with rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl
    · exact (ne rfl).elim
    · refine ⟨2,?_,?_⟩
      · change _ = atV _ (1,0); simp [Prod.ext_iff,atV,e]
      · exact (at_zero _).symm
    · refine ⟨3,?_,?_⟩
      · change _ = atV _ (0,1); simp [Prod.ext_iff,atV,f]
      · exact (at_zero _).symm
    · refine ⟨5,?_,?_⟩ <;> change _ = atV _ (-1,0) <;> simp [Prod.ext_iff,atV,e,sub_eq_add_neg]
    · exact (ne (sub_add_cancel _ _)).elim
    · refine ⟨4,?_,?_⟩
      · change _ = atV _ (-1,1); simp [Prod.ext_iff,atV,e,f,sub_eq_add_neg]
      · change _ = atV _ (-1,0); simp [Prod.ext_iff,atV,e,sub_eq_add_neg]
    · refine ⟨0,?_,?_⟩ <;> change _ = atV _ (0,-1) <;> simp [Prod.ext_iff,atV,f,sub_eq_add_neg]
    · refine ⟨1,?_,?_⟩
      · change _ = atV _ (1,-1); simp [Prod.ext_iff,atV,e,f,sub_eq_add_neg]
      · change _ = atV _ (0,-1); simp [Prod.ext_iff,atV,f,sub_eq_add_neg]
    · exact (ne (sub_add_cancel _ _)).elim
  · rintro ⟨c,hc,i,rfl,rfl⟩
    exact rim_boundary H hc i

theorem boundary_value (w : Cover H) {p t : V m} (h : Boundary H p t) :
    w.P p = two_states H w ∧ w.N t = false :=
  ⟨(dual_connected H w.P (fun s => !w.N s) w.once).1 p h.1,w.absentN t h.2.2⟩

theorem covers_cycle (w : Cover H) {c : Fin m} (hc : c ∈ H) :
    (∀ i, w.P (atV (hole c) (outer i)) = true) ↔ two_states H w = true := by
  have e (i) := (boundary_value H w (rim_boundary H hc i)).1
  exact ⟨fun h => (e 0).symm.trans (h 0),fun h i => (e i).trans h⟩

theorem edge_iff (p t : V m) :
    (∃ x y, Edge H p t x y) ↔ Pos H p ∧ Touch p t := by
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨h.1,edge_touch H h⟩
  · rintro ⟨hp,h⟩
    have make (i : Fin 6) (hi : t = atV p (side i)) : ∃ x y, Edge H p t x y := by
      refine ⟨atV p (-anchor i),_,hp,i,rfl,?_,hi⟩
      rw [shift,neg_add_cancel]
      exact (at_zero _).symm
    rcases h with h|h|h
    · apply make 2
      rw [h]
      exact (at_zero _).symm
    · apply make 1
      rw [h]
      change t = atV (t+e) (-1,0)
      simp [atV,e]
    · apply make 0
      rw [h]
      change t = atV (t+f) (0,-1)
      simp [atV,f]

theorem edge_unique {x y p t p' t' : V m}
    (h : Edge H p t x y) (h' : Edge H p' t' x y) : p = p' ∧ t = t' := by
  obtain ⟨_,i,hy,rfl,rfl⟩ := h
  obtain ⟨_,j,hy',rfl,rfl⟩ := h'
  have u : ∀ a b : Fin 6, smallEq (dir a) (dir b) → a = b := by decide
  obtain rfl := u i j (local_eq (hy.symm.trans hy'))
  exact ⟨rfl,rfl⟩

/-- The two corners at a directed edge give the two incident cell indices. -/
theorem edge_centers (x : V m) (i : Fin 6) :
    let p := atV x (anchor i)
    let t := atV p (side i)
    (if i.val % 2 = 0 then (p,t) else (t,p)) =
      (atV x (center i),atV x (center (i+5))) := by
  have tab : ∀ j : Fin 6,
      (if j.val % 2 = 0 then (anchor j,anchor j + side j)
       else (anchor j + side j,anchor j)) = (center j,center (j+5)) := by decide
  dsimp only
  rw [shift]
  have ht := congrArg (fun v : Offset × Offset => (atV x v.1,atV x v.2)) (tab i)
  split <;> rename_i h <;> simpa only [h,↓reduceIte] using ht

theorem internal_once (w : Cover H) {p t x y : V m} (h : Edge H p t x y) (ht : Neg H t) :
    (w.P p).toNat + (w.N t).toNat = 1 := by
  rw [w.once t ht p (edge_touch H h)]
  cases w.N t <;> rfl

end TemporalFiber.TriangleTorus
