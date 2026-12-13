/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Inaccessible-Aleph.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Solution: Erdős Problem 1111, El-Zahar–Erdős bound `d(3, 3) ≤ 8`

Sorry-free Lean 4 proof of `Erdos1111.erdos_1111.variants.three_three` (El-Zahar & Erdős, 1985),
using a shortest odd closed walk `w` and an explicit 5-coloring (`m = 5`) or 4-coloring (`m ≥ 7`)
of its neighborhood.
-/

@[expose] public section

namespace Erdos1111

/-- Two sets `A` and `B` of vertices of `G` are *anticomplete* if they are disjoint and `G` has
no edge between `A` and `B`. -/
def Anticomplete {V : Type*} (G : SimpleGraph V) (A B : Set V) : Prop :=
  Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

/--
A triangle-free graph (`G.CliqueFree 3`) contains no three pairwise adjacent vertices `a, b, c`.

- **Intuition**: by irreflexivity of `G.Adj`, `a, b, c` are pairwise distinct, so `{a, b, c}` is
  a `3`-clique, contradicting `G.CliqueFree 3`.
- **Necessity of hypotheses**:
  - Without `G.CliqueFree 3`, the complete graph `K_3` on `Fin 3` has `0 ~ 1 ~ 2 ~ 0`.
-/
lemma not_triangle_of_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : False := by
  classical
  have hne_ab : a ≠ b := hab.ne
  have hne_bc : b ≠ c := hbc.ne
  have hne_ca : c ≠ a := hca.ne
  have hcl : G.IsNClique 3 ({a, b, c} : Finset V) := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact hab
      · exact hca.symm
      · exact hab.symm
      · exact (hxy rfl).elim
      · exact hbc
      · exact hca
      · exact hbc.symm
      · exact (hxy rfl).elim
    · rw [Finset.card_insert_of_notMem, Finset.card_pair hne_bc]
      simp [hne_ab, hne_ca.symm]
  exact hcf {a, b, c} hcl

/--
If `G.induce A` is `p`-colorable and `G.induce Aᶜ` is `q`-colorable, then `G` is
`(p + q)`-colorable.

- **Intuition**: map colors on `A` into `{0, ..., p - 1}` and colors on `Aᶜ` into
  `{p, ..., p + q - 1}`; edges inside `A` or `Aᶜ` respect their respective colorings, and edges
  crossing between `A` and `Aᶜ` receive colors in disjoint ranges.
- **Necessity of hypotheses**:
  - Replacing `p + q` by `max p q` fails on `K_2` with `A = {0}`, where `p = q = 1` yet
    `K_2` is not `1`-colorable.
-/
lemma colorable_add_of_induce_compl {V : Type*} {G : SimpleGraph V} {A : Set V} {p q : ℕ}
    (hA : (G.induce A).Colorable p) (hAc : (G.induce Aᶜ).Colorable q) :
    G.Colorable (p + q) := by
  classical
  obtain ⟨c₁⟩ := hA
  obtain ⟨c₂⟩ := hAc
  refine ⟨SimpleGraph.Coloring.mk
    (fun v ↦ if h : v ∈ A then ⟨(c₁ ⟨v, h⟩).1, by omega⟩ else ⟨p + (c₂ ⟨v, h⟩).1, by omega⟩)
    ?_⟩
  intro u v huv
  by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
  · simp only [hu, hv, ↓reduceDIte, ne_eq, Fin.mk.injEq]
    exact Fin.val_ne_of_ne (c₁.valid (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) huv)
  · simp only [hu, hv, ↓reduceDIte, ne_eq, Fin.mk.injEq]
    omega
  · simp only [hu, hv, ↓reduceDIte, ne_eq, Fin.mk.injEq]
    omega
  · simp only [hu, hv, ↓reduceDIte, ne_eq, Fin.mk.injEq]
    have hval := Fin.val_ne_of_ne (c₂.valid (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) huv)
    omega

/--
Every graph with no odd closed walk is `2`-colorable.

- **Intuition**: pick a representative vertex `r` in each connected component of `G` and color
  each vertex `v` by the parity of the length of a walk from `r` to `v`. If two adjacent vertices
  `u ~ v` received the same color, concatenating `r → u`, the edge `u ~ v`, and the reverse of
  `r → v` would yield a closed walk of odd length.
- **Necessity of hypotheses**:
  - Without `hno`, `C_3` (or `C_5`) contains an odd closed walk and is not `2`-colorable.
-/
lemma colorable_two_of_no_odd_closed_walk {V : Type*} {G : SimpleGraph V}
    (hno : ∀ u : V, ∀ w : G.Walk u u, ¬ Odd w.length) : G.Colorable 2 := by
  classical
  let rep : V → V := fun v ↦ Quotient.out (Quotient.mk G.reachableSetoid v)
  have hreach : ∀ v : V, G.Reachable (rep v) v := fun v ↦
    Quotient.exact (Quotient.out_eq (Quotient.mk G.reachableSetoid v))
  let walk : ∀ v : V, G.Walk (rep v) v := fun v ↦ Classical.choice (hreach v)
  refine ⟨SimpleGraph.Coloring.mk
    (fun v ↦ ⟨(walk v).length % 2, Nat.mod_lt _ (by omega)⟩) ?_⟩
  intro u v huv heq
  have hrep : rep u = rep v :=
    congrArg Quotient.out (Quotient.sound (SimpleGraph.Adj.reachable huv))
  have hmod : (walk u).length % 2 = (walk v).length % 2 := congrArg Fin.val heq
  let wv : G.Walk (rep u) v := hrep ▸ walk v
  have hlen_wv : wv.length = (walk v).length := by
    have hcopy : ∀ {r₁ r₂ : V} (hr : r₁ = r₂) (p : G.Walk r₂ v),
        (hr ▸ p : G.Walk r₁ v).length = p.length := by
      rintro r _ rfl _
      rfl
    exact hcopy hrep (walk v)
  let closed : G.Walk (rep u) (rep u) :=
    (walk u).append ((SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil).append wv.reverse)
  have hodd : Odd closed.length := by
    have hlen : closed.length = (walk u).length + 1 + (walk v).length := by
      simp only [closed, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_nil, SimpleGraph.Walk.length_reverse, hlen_wv]
      omega
    rw [hlen]
    exact Nat.odd_iff.mpr (by omega)
  exact hno (rep u) closed hodd

/--
The vertex set `S = {v | v ∈ w.support}` of an odd closed walk `w` induces a subgraph of chromatic
number at least `3`.

- **Intuition**: `w` lifts to an odd closed walk inside `G.induce S`. Along any walk in a
  `2`-colored graph, the `Fin 2` color flips at every step, so every closed walk has even length;
  hence `G.induce S` is not `2`-colorable, giving `3 ≤ (G.induce S).chromaticNumber`.
- **Necessity of hypotheses**:
  - Without `Odd w.length`, a length-`2` closed walk `u ~ v ~ u` induces `K_2` with chromatic
    number `2 < 3`.
-/
lemma three_le_chromaticNumber_of_odd_closed_walk {V : Type*} {G : SimpleGraph V}
    {u : V} (w : G.Walk u u) (hodd : Odd w.length) :
    3 ≤ (G.induce {v : V | v ∈ w.support}).chromaticNumber := by
  let S : Set V := {v : V | v ∈ w.support}
  have hnot2 : ¬ (G.induce S).Colorable 2 := by
    rintro ⟨c⟩
    have hwalk_parity : ∀ {a b : V} (p : G.Walk a b) (ha : a ∈ S) (hb : b ∈ S)
        (_hsub : ∀ x ∈ p.support, x ∈ S),
        ((c ⟨a, ha⟩).1 + p.length) % 2 = (c ⟨b, hb⟩).1 % 2 := by
      intro a b p
      induction p with
      | nil =>
        intro ha hb _
        simp
      | @cons a b d hab p ih =>
        intro ha hd hsub
        have hb : b ∈ S := hsub b (by simp)
        have hsub' : ∀ x ∈ p.support, x ∈ S := fun x hx ↦ hsub x (by simp [hx])
        have hih := ih hb hd hsub'
        have hne : (c ⟨a, ha⟩).1 ≠ (c ⟨b, hb⟩).1 :=
          Fin.val_ne_of_ne (c.valid (v := ⟨a, ha⟩) (w := ⟨b, hb⟩) hab)
        have ha2 : (c ⟨a, ha⟩).1 < 2 := (c ⟨a, ha⟩).2
        have hb2 : (c ⟨b, hb⟩).1 < 2 := (c ⟨b, hb⟩).2
        simp only [SimpleGraph.Walk.length_cons]
        omega
    have huS : u ∈ S := by
      dsimp only [S]
      cases w <;> simp
    have hpar := hwalk_parity w huS huS (fun _ hx ↦ hx)
    have hodd' : w.length % 2 = 1 := Nat.odd_iff.mp hodd
    omega
  change ((3 : ℕ) : ℕ∞) ≤ (G.induce S).chromaticNumber
  rw [SimpleGraph.le_chromaticNumber_iff_colorable]
  intro m hm
  by_contra hlt
  exact hnot2 (hm.mono (by omega : m ≤ 2))

/--
Every vertex on a walk of positive length is adjacent to some vertex on the same walk.

- **Intuition**: by induction on `w`, the first vertex is adjacent to the second, and every later
  vertex already has an adjacent neighbor on the walk (either the previous or next step). In
  particular, `S ⊆ N(S)` for any positive-length closed walk, so `S` and `N(S)ᶜ` are disjoint.
- **Necessity of hypotheses**:
  - Without `0 < w.length`, the empty walk `Walk.nil` at `u` has support `[u]` and no edge at all.
-/
lemma exists_adj_mem_support_of_length_pos {V : Type*} {G : SimpleGraph V}
    {u v : V} (w : G.Walk u v) (hlen : 0 < w.length) {x : V} (hx : x ∈ w.support) :
    ∃ y ∈ w.support, G.Adj x y := by
  induction w with
  | nil => simp at hlen
  | @cons a b d hab p ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hxp
    · refine ⟨b, ?_, hab⟩
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
      right
      cases p <;> simp
    · cases p with
      | nil =>
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hxp
        subst x
        exact ⟨a, by simp, hab.symm⟩
      | cons hbc q =>
        obtain ⟨y, hy, hxy⟩ := ih (by simp) hxp
        exact ⟨y, List.mem_cons_of_mem a hy, hxy⟩

/--
Any walk `w` contains a subwalk of length `b - a` from `w.getVert a` to `w.getVert b` whenever
`a ≤ b ≤ w.length`.

- **Intuition**: by induction on `w`, drop the first `a` edges and keep the next `b - a` edges.
- **Necessity of hypotheses**:
  - Without `a ≤ b`, `b - a` truncates to `0` in `ℕ`, while `w.getVert a` and `w.getVert b` need
    not be equal.
  - Without `b ≤ w.length`, `w.getVert b` clamps to `v` and the length need not be `b - a`.
-/
lemma exists_walk_getVert_of_le {V : Type*} {G : SimpleGraph V}
    {u v : V} (w : G.Walk u v) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ w.length) :
    ∃ p : G.Walk (w.getVert a) (w.getVert b), p.length = b - a := by
  induction w generalizing a b with
  | nil =>
    have hb0 : b = 0 := by simp at hb; omega
    have ha0 : a = 0 := by omega
    subst ha0; subst hb0
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | @cons x y z hxy q ih =>
    cases a with
    | zero =>
      cases b with
      | zero => exact ⟨SimpleGraph.Walk.nil, rfl⟩
      | succ b' =>
        simp only [SimpleGraph.Walk.length_cons] at hb
        obtain ⟨p, hp⟩ := ih (a := 0) (b := b') (Nat.zero_le b') (by omega)
        rw [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_cons_succ]
        refine ⟨SimpleGraph.Walk.cons hxy (p.copy (SimpleGraph.Walk.getVert_zero q) rfl), ?_⟩
        simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_copy]
        omega
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [SimpleGraph.Walk.length_cons] at hb
        obtain ⟨p, hp⟩ := ih (a := a') (b := b') (by omega) (by omega)
        simp only [SimpleGraph.Walk.getVert_cons_succ]
        refine ⟨p, ?_⟩
        omega

/--
Shortest-odd-walk attachment constraint: if `G` is triangle-free and `w` is a shortest odd closed
walk of length `m`, then any adjacent pair `x ~ y` attached to `w.getVert a` and `w.getVert b`
with `a ≤ b < m` satisfies `b - a ∈ {1, 3, m - 3, m - 1}`.

- **Intuition**: triangle-freeness rules out `a = b`. Splitting `w` at `a` and `b` yields two
  walks between `w.getVert a` and `w.getVert b` of lengths `d = b - a` and `m - d`. Since `m` is
  odd, one of these lengths is even; concatenating that even walk with `v_a ~ x ~ y ~ v_b` gives
  an odd closed walk of length `d + 3` or `(m - d) + 3`, which must be at least `m` by minimality
  of `w`, forcing `d ∈ {1, 3, m - 3, m - 1}`.
- **Necessity of hypotheses**:
  - Without `G.CliqueFree 3`, taking `a = b` with a triangle `v_a ~ x ~ y ~ v_a` gives `b - a = 0`.
  - Without minimality `hmin`, adding a chord to `C_7` allows `x ~ y` with `b - a = 2` (creating a
    shorter `C_5`).
-/
lemma walk_neighbor_diff_cases {V : Type*} {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) {u : V} {w : G.Walk u u}
    (hodd : Odd w.length)
    (hmin : ∀ v : V, ∀ q : G.Walk v v, Odd q.length → w.length ≤ q.length)
    {x y : V} (hxy : G.Adj x y) {a b : ℕ}
    (ha : a < w.length) (hb : b < w.length)
    (hxa : G.Adj x (w.getVert a)) (hyb : G.Adj y (w.getVert b)) (hab : a ≤ b) :
    b - a = 1 ∨ b - a = 3 ∨ b - a + 3 = w.length ∨ b - a + 1 = w.length := by
  have hne : a ≠ b := by
    rintro rfl
    exact not_triangle_of_cliqueFree_three hcf hxy hyb hxa.symm
  obtain ⟨p₁, hp₁⟩ := exists_walk_getVert_of_le w hab (by omega)
  obtain ⟨p₂_hi, hp₂_hi⟩ := exists_walk_getVert_of_le w (by omega : b ≤ w.length) le_rfl
  obtain ⟨p₂_lo, hp₂_lo⟩ := exists_walk_getVert_of_le w (Nat.zero_le a) (by omega)
  let p₂ : G.Walk (w.getVert b) (w.getVert a) :=
    (p₂_hi.copy rfl (SimpleGraph.Walk.getVert_length w)).append
      (p₂_lo.copy (SimpleGraph.Walk.getVert_zero w) rfl)
  have hp₂ : p₂.length = w.length - b + a := by
    simp only [p₂, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy, hp₂_hi, hp₂_lo]
    omega
  let bridge : G.Walk (w.getVert a) (w.getVert b) :=
    SimpleGraph.Walk.cons hxa.symm
      (SimpleGraph.Walk.cons hxy (SimpleGraph.Walk.cons hyb SimpleGraph.Walk.nil))
  have hbridge : bridge.length = 3 := rfl
  have hm_odd : w.length % 2 = 1 := Nat.odd_iff.mp hodd
  by_cases hpar : (b - a) % 2 = 0
  · let q : G.Walk (w.getVert a) (w.getVert a) := bridge.append p₁.reverse
    have hq_len : q.length = 3 + (b - a) := by
      simp only [q, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hbridge, hp₁]
    have hq_odd : Odd q.length := Nat.odd_iff.mpr (by omega)
    have hle := hmin (w.getVert a) q hq_odd
    omega
  · let q : G.Walk (w.getVert a) (w.getVert a) := bridge.append p₂
    have hq_len : q.length = 3 + (w.length - b + a) := by
      simp only [q, SimpleGraph.Walk.length_append, hbridge, hp₂]
    have hq_odd : Odd q.length := Nat.odd_iff.mpr (by omega)
    have hle := hmin (w.getVert a) q hq_odd
    omega

/-- Explicit `4`-coloring of the circulant graph `Circ(m; {1, 3})` on `{0, ..., m - 1}` for odd
`m ≥ 7`: `{0, m - 2} ↦ 0`, `{m - 1} ↦ 1`, even interior indices `↦ 2`, odd interior indices `↦ 3`.
-/
def circ13Color (m i : ℕ) : Fin 4 :=
  if i = 0 ∨ i = m - 2 then 0
  else if i = m - 1 then 1
  else if i % 2 = 0 then 2
  else 3

/--
For every `m ≥ 7`, `circ13Color m` assigns distinct colors to any `a < b < m` with
`b - a ∈ {1, 3, m - 3, m - 1}`.

- **Intuition**: `{0, m - 2}` has difference `m - 2 ≥ 5` (distinct from `1, 3, m - 3, m - 1`);
  `{m - 1}` is a singleton; same-parity vertices in `{1, ..., m - 3}` have even difference `b - a`,
  which cannot equal `1` or `3`, and when `m` is odd satisfies `b - a ≤ m - 5 < m - 3` (while when
  `m` is even, `m - 3` and `m - 1` are odd).
- **Necessity of hypotheses**:
  - Without `7 ≤ m`, at `m = 5` the vertices `a = 0` and `b = 3 = m - 2` both receive color `0`
    while `b - a = 3`.
-/
lemma circ13Color_ne {m a b : ℕ} (hm : 7 ≤ m)
    (ha : a < m) (hb : b < m) (hab : a < b)
    (hdiff : b - a = 1 ∨ b - a = 3 ∨ b - a + 3 = m ∨ b - a + 1 = m) :
    circ13Color m a ≠ circ13Color m b := by
  unfold circ13Color
  intro h
  have hv := congrArg Fin.val h
  split_ifs at hv <;> simp at hv <;> omega

/--
El-Zahar and Erdős [ElEr85] proved $d(3,3) \le 8$: every finite triangle-free graph `G` with
chromatic number at least `8` contains two anticomplete vertex subsets `A, B` each inducing a
subgraph of chromatic number at least `3`.
-/
theorem erdos_1111.variants.three_three :
    ∀ (V : Type*) [Finite V] (G : SimpleGraph V),
      8 ≤ G.chromaticNumber → G.CliqueFree 3 →
        ∃ A B : Set V, Anticomplete G A B ∧
          3 ≤ (G.induce A).chromaticNumber ∧ 3 ≤ (G.induce B).chromaticNumber := by
  classical
  intro V _ G hchi hcf
  have hnot7 : ¬ G.Colorable 7 := by
    intro h7
    have hle : G.chromaticNumber ≤ (7 : ℕ) := h7.chromaticNumber_le
    have h87 : ((8 : ℕ) : ℕ∞) ≤ (7 : ℕ) := hchi.trans hle
    exact absurd (Nat.cast_le.mp h87) (by omega)
  have hex_odd : ∃ m : ℕ, ∃ u : V, ∃ w : G.Walk u u, Odd w.length ∧ w.length = m := by
    by_contra hno
    push Not at hno
    have h2 : G.Colorable 2 :=
      colorable_two_of_no_odd_closed_walk (fun u w hodd ↦ hno w.length u w hodd rfl)
    exact hnot7 (h2.mono (by omega : 2 ≤ 7))
  let m : ℕ := Nat.find hex_odd
  obtain ⟨u, w, hodd, hlen⟩ := Nat.find_spec hex_odd
  change w.length = m at hlen
  have hmin : ∀ v : V, ∀ q : G.Walk v v, Odd q.length → w.length ≤ q.length := by
    intro v q hq
    rw [hlen]
    exact Nat.find_min' hex_odd ⟨v, q, hq, rfl⟩
  have hm_ne1 : m ≠ 1 := by
    intro hm1
    have hw1 : w.length = 1 := hlen.trans hm1
    cases w with
    | nil => simp at hw1
    | @cons _ b _ hab p =>
      cases p with
      | nil => exact hab.ne rfl
      | cons _ _ => simp at hw1
  have hm_ne3 : m ≠ 3 := by
    intro hm3
    have hw3 : w.length = 3 := hlen.trans hm3
    cases w with
    | nil => simp at hw3
    | @cons _ b _ hab p =>
      cases p with
      | nil => simp at hw3
      | @cons _ c _ hbc q =>
        cases q with
        | nil => simp at hw3
        | @cons _ d _ hcd r =>
          cases r with
          | nil => exact not_triangle_of_cliqueFree_three hcf hab hbc hcd
          | cons _ _ => simp at hw3
  have hm_odd : m % 2 = 1 := by
    rw [← hlen]
    exact Nat.odd_iff.mp hodd
  have hm_ge5 : 5 ≤ m := by omega
  let S : Set V := {v : V | v ∈ w.support}
  let N : Set V := {x : V | ∃ v ∈ S, G.Adj x v}
  have hS_chi : 3 ≤ (G.induce S).chromaticNumber :=
    three_le_chromaticNumber_of_odd_closed_walk w hodd
  have hS_sub_N : S ⊆ N := fun x hx ↦ exists_adj_mem_support_of_length_pos w (by omega) hx
  have hanti : Anticomplete G S Nᶜ :=
    ⟨Set.disjoint_left.mpr fun a ha hb ↦ hb (hS_sub_N ha),
      fun a ha b hb hab ↦ hb ⟨a, ha, hab.symm⟩⟩
  by_contra hno_pair
  have hNc_not3 : ¬ (3 ≤ (G.induce Nᶜ).chromaticNumber) :=
    fun h3 ↦ hno_pair ⟨S, Nᶜ, hanti, hS_chi, h3⟩
  have hNc_col2 : (G.induce Nᶜ).Colorable 2 := by
    by_contra hnot2
    have h3le : 3 ≤ (G.induce Nᶜ).chromaticNumber := by
      change ((3 : ℕ) : ℕ∞) ≤ (G.induce Nᶜ).chromaticNumber
      rw [SimpleGraph.le_chromaticNumber_iff_colorable]
      intro k hk
      by_contra hlt
      exact hnot2 (hk.mono (by omega : k ≤ 2))
    exact hNc_not3 h3le
  have hmem_getVert : ∀ v ∈ S, ∃ i < m, w.getVert i = v := by
    intro v hv
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hv
    have hi_le : i ≤ w.length := by
      have hsl : w.support.length = w.length + 1 := SimpleGraph.Walk.length_support w
      omega
    have hgv : w.getVert i = v := by
      rw [SimpleGraph.Walk.getVert_eq_support_getElem w hi_le]
      exact hget
    by_cases him : i = w.length
    · refine ⟨0, by omega, ?_⟩
      rw [SimpleGraph.Walk.getVert_zero, ← SimpleGraph.Walk.getVert_length w, ← him]
      exact hgv
    · exact ⟨i, by omega, hgv⟩
  have hN_idx : ∀ x : N, ∃ i < m, G.Adj x.1 (w.getVert i) := by
    intro x
    obtain ⟨v, hvS, hxv⟩ := x.2
    obtain ⟨i, hi, rfl⟩ := hmem_getVert v hvS
    exact ⟨i, hi, hxv⟩
  let idx : N → ℕ := fun x ↦ Classical.choose (hN_idx x)
  have hidx_lt : ∀ x : N, idx x < m := fun x ↦ (Classical.choose_spec (hN_idx x)).1
  have hidx_adj : ∀ x : N, G.Adj x.1 (w.getVert (idx x)) :=
    fun x ↦ (Classical.choose_spec (hN_idx x)).2
  by_cases hm5 : m = 5
  · have hN_col5 : (G.induce N).Colorable 5 := by
      refine ⟨SimpleGraph.Coloring.mk
        (fun x ↦ ⟨idx x, by have := hidx_lt x; omega⟩) ?_⟩
      intro x y hxy heq
      have hidx_eq : idx x = idx y := congrArg Fin.val heq
      have hxa : G.Adj x.1 (w.getVert (idx x)) := hidx_adj x
      have hya : G.Adj y.1 (w.getVert (idx x)) := hidx_eq ▸ hidx_adj y
      exact not_triangle_of_cliqueFree_three hcf hxy hya hxa.symm
    exact hnot7 (colorable_add_of_induce_compl hN_col5 hNc_col2)
  · have hm7 : 7 ≤ m := by omega
    have hN_col4 : (G.induce N).Colorable 4 := by
      refine ⟨SimpleGraph.Coloring.mk (fun x ↦ circ13Color m (idx x)) ?_⟩
      intro x y hxy
      have hne_idx : idx x ≠ idx y := by
        intro heq
        have hya : G.Adj y.1 (w.getVert (idx x)) := heq ▸ hidx_adj y
        exact not_triangle_of_cliqueFree_three hcf hxy hya (hidx_adj x).symm
      rcases lt_or_gt_of_ne hne_idx with hlt | hgt
      · have hdiff := walk_neighbor_diff_cases hcf hodd hmin hxy
          (by rw [hlen]; exact hidx_lt x) (by rw [hlen]; exact hidx_lt y)
          (hidx_adj x) (hidx_adj y) (le_of_lt hlt)
        rw [hlen] at hdiff
        exact circ13Color_ne hm7 (hidx_lt x) (hidx_lt y) hlt hdiff
      · have hdiff := walk_neighbor_diff_cases hcf hodd hmin hxy.symm
          (by rw [hlen]; exact hidx_lt y) (by rw [hlen]; exact hidx_lt x)
          (hidx_adj y) (hidx_adj x) (le_of_lt hgt)
        rw [hlen] at hdiff
        exact (circ13Color_ne hm7 (hidx_lt y) (hidx_lt x) hgt hdiff).symm
    have hcol6 : G.Colorable (4 + 2) := colorable_add_of_induce_compl hN_col4 hNc_col2
    exact hnot7 (hcol6.mono (by omega : 4 + 2 ≤ 7))

end Erdos1111
