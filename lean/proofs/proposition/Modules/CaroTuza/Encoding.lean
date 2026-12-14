import Mathlib
import Target
import CaroTuza.Arithmetic
import CaroTuza.Prototype

open Finset SimpleGraph
open scoped BigOperators
open private ctBaseSize ctSquareBudget from Target

namespace CaroTuza

variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

def cleanVertices (part : V → I) (marked : Finset V) (i : I) : Finset V :=
  univ.filter (fun v => v ∉ marked ∧ part v = i)

def cleanFiberEquiv (part : V → I) (marked : Finset V) (i : I) :
    {v : {x : V // x ∉ marked} // part v.1 = i} ≃ ↥(cleanVertices part marked i) where
  toFun v := ⟨v.1.1, by simp [cleanVertices, v.1.2, v.2]⟩
  invFun v := ⟨⟨v.1, ((mem_filter.mp v.2).2).1⟩, ((mem_filter.mp v.2).2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq I] in
def markedOfCompl (marked : Finset V) : {v : V // ¬ (v ∉ marked)} ≃ ↥marked where
  toFun v := ⟨v.1, by simpa using v.2⟩
  invFun v := ⟨v.1, by simp [v.2]⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def vertexLabels (part : V → I) (marked : Finset V) :
    Prototype (fun i => (cleanVertices part marked i).card) marked.card ≃ V := by
  let fiber := fun i => (Finset.equivFinOfCardEq (s := cleanVertices part marked i) rfl).symm
  let clean := Equiv.sigmaCongrRight (fun i => (fiber i).trans (cleanFiberEquiv part marked i).symm)
  let flatten := Equiv.sigmaFiberEquiv (fun v : {x : V // x ∉ marked} => part v.1)
  let named := (Finset.equivFinOfCardEq (s := marked) rfl).symm.trans (markedOfCompl marked).symm
  exact (Equiv.sumCongr (clean.trans flatten) named).trans (Equiv.sumCompl (fun v => v ∉ marked))

noncomputable def decodeNamed (part : V → I) (marked : Finset V) := fun v : Fin marked.card =>
  vertexLabels part marked (.inr v)

noncomputable def namePart (part : V → I) (marked : Finset V) : Fin marked.card → I :=
  fun i => part (vertexLabels part marked (.inr i))

theorem decode_marked (part : V → I) (marked : Finset V) (v : Fin marked.card) :
    vertexLabels part marked (.inr v) ∈ marked := by
  change ((Finset.equivFinOfCardEq (s := marked) rfl).symm v).1 ∈ marked
  exact ((Finset.equivFinOfCardEq (s := marked) rfl).symm v).2

theorem decode_clean (part : V → I) (marked : Finset V)
    (v : Σ i : I, Fin (cleanVertices part marked i).card) :
    vertexLabels part marked (.inl v) ∉ marked ∧ part (vertexLabels part marked (.inl v)) = v.1 := by
  obtain ⟨i,a⟩ := v
  let decoded := (Finset.equivFinOfCardEq (s := cleanVertices part marked i) rfl).symm a
  change decoded.1 ∉ marked ∧ part decoded.1 = i
  exact (mem_filter.mp decoded.2).2

theorem label_preserves_part (part : V → I) (marked : Finset V)
    (v : Prototype (fun i => (cleanVertices part marked i).card) marked.card) :
    part (vertexLabels part marked v) = prototypePart (namePart part marked) v := by
  cases v with
  | inl a => exact (decode_clean part marked a).2
  | inr a => rfl

end CaroTuza

namespace CaroTuza

variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

noncomputable def encodedMissing (part : V → I) (G : SimpleGraph V) [DecidableRel G.Adj] :
    let M := affectedVertices (missingEdges part G)
    Finset (Fin M.card × Fin M.card) := by
  let F := missingEdges part G
  let M := affectedVertices F
  exact univ.filter fun e => e.1 < e.2 ∧ s(decodeNamed part M e.1, decodeNamed part M e.2) ∈ F

theorem encoded_valid (part : V → I) (G : SimpleGraph V) [DecidableRel G.Adj] :
    let M := affectedVertices (missingEdges part G)
    ∀ e ∈ encodedMissing part G, e.1 < e.2 ∧
      namePart part M e.1 ≠ namePart part M e.2 := by
  dsimp only
  intro e he
  obtain ⟨hlt, present⟩ := (mem_filter.mp he).2
  exact ⟨hlt, mem_edgeFinset.mp (mem_sdiff.mp present).1⟩

theorem encode_omission_matches (part : V → I) (G : SimpleGraph V) [DecidableRel G.Adj] :
    let F := missingEdges part G
    let M := affectedVertices F
    ∀ (a b : Prototype (fun i => (cleanVertices part M i).card) M.card),
      omitted (encodedMissing part G) a b ↔ s(vertexLabels part M a, vertexLabels part M b) ∈ F := by
  let F := missingEdges part G
  let M := affectedVertices F
  change ∀ (a b : Prototype (fun i => (cleanVertices part M i).card) M.card), _
  intro a b
  have not_missing_left (u : Σ i : I, Fin (cleanVertices part M i).card) (v : V) :
      s(vertexLabels part M (.inl u), v) ∉ F := by
    intro h
    exact (decode_clean part M u).1 ((mem_affectedVertices _ _).mpr ⟨_, h, by simp⟩)
  cases a with
  | inl u =>
    change False ↔ s(vertexLabels part M (.inl u), vertexLabels part M b) ∈ F
    exact iff_of_false id (not_missing_left u (vertexLabels part M b))
  | inr u =>
    cases b with
    | inl v =>
      change False ↔ s(vertexLabels part M (.inr u), vertexLabels part M (.inl v)) ∈ F
      rw [Sym2.eq_swap]
      simp [not_missing_left]
    | inr v =>
      change ((u,v) ∈ encodedMissing part G ∨ (v,u) ∈ encodedMissing part G) ↔
        s(decodeNamed part M u, decodeNamed part M v) ∈ F
      simp only [encodedMissing, mem_filter, mem_univ, true_and]
      rw [show s(decodeNamed part M v, decodeNamed part M u) =
        s(decodeNamed part M u, decodeNamed part M v) from Sym2.eq_swap]
      constructor
      · tauto
      · intro mem
        rcases lt_trichotomy u v with h | h | h
        · exact Or.inl ⟨h,mem⟩
        · subst v
          have hcross : (crossGraph part).Adj (decodeNamed part M u) (decodeNamed part M u) :=
            mem_edgeFinset.mp (mem_sdiff.mp mem).1
          exact ((show part (decodeNamed part M u) ≠ part (decodeNamed part M u) from hcross) rfl).elim
        · exact Or.inr ⟨h,mem⟩

noncomputable def encoded_graph_iso (part : V → I) (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G ≤ crossGraph part) :
    let M := affectedVertices (missingEdges part G)
    prototypeGraph (free := fun i => (cleanVertices part M i).card)
      (namePart part M) (encodedMissing part G) ≃g G where
  toEquiv := vertexLabels part _
  map_rel_iff' := by
    intro a b
    change G.Adj (vertexLabels part _ a) (vertexLabels part _ b) ↔ _
    rw [adj_iff_cross_and_present part G h]
    rw [label_preserves_part part (affectedVertices (missingEdges part G)) a,
        label_preserves_part part (affectedVertices (missingEdges part G)) b,
        ← encode_omission_matches part G a b]
    rfl

end CaroTuza

namespace CaroTuza

variable {V W I : Type*} [Fintype V] [Fintype W] [DecidableEq I]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem transport_degree (iso : G ≃g H) (v : V) : H.degree (iso v) = G.degree v := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact (Fintype.card_congr (iso.mapNeighborSet v)).symm

theorem transport_edge_count (iso : G ≃g H) : G.edgeFinset.card = H.edgeFinset.card := by
  simpa [edgeFinset] using (Fintype.card_congr iso.mapEdgeSet)

theorem transport_part_count (equiv : V ≃ W) (vpart : V → I) (wpart : W → I)
    (same : ∀ v, wpart (equiv v) = vpart v) (i : I) :
    partCount vpart i = partCount wpart i := by
  unfold partCount
  simp only [← Fintype.card_subtype]
  exact Fintype.card_congr (equiv.subtypeEquiv (fun v => by rw [same v]))

theorem transport_paths_forward (iso : G ≃g H) (r : ℕ)
    (vertex : Fin (r+1) → V) (hv : Function.Injective vertex)
    (steps : ∀ j : Fin r, G.Adj (vertex j.castSucc) (vertex j.succ) ∧
      G.degree (vertex j.castSucc) ≤ G.degree (vertex j.succ)) :
    ∃ w : Fin (r+1) → W, Function.Injective w ∧ ∀ j : Fin r,
      H.Adj (w j.castSucc) (w j.succ) ∧ H.degree (w j.castSucc) ≤ H.degree (w j.succ) := by
  refine ⟨fun j => iso (vertex j), iso.injective.comp hv, ?_⟩
  intro j
  obtain ⟨edge, order⟩ := steps j
  exact ⟨iso.map_rel_iff.mpr edge, by simpa [transport_degree iso] using order⟩

theorem transport_paths (iso : G ≃g H) (r : ℕ) :
    (∃ vertex : Fin (r+1) → V, Function.Injective vertex ∧
      ∀ j : Fin r, G.Adj (vertex j.castSucc) (vertex j.succ) ∧
        G.degree (vertex j.castSucc) ≤ G.degree (vertex j.succ)) ↔
    (∃ vertex : Fin (r+1) → W, Function.Injective vertex ∧
      ∀ j : Fin r, H.Adj (vertex j.castSucc) (vertex j.succ) ∧
        H.degree (vertex j.castSucc) ≤ H.degree (vertex j.succ)) :=
  ⟨fun ⟨v,hv,hs⟩ => transport_paths_forward iso r v hv hs,
    fun ⟨v,hv,hs⟩ => transport_paths_forward iso.symm r v hv hs⟩

end CaroTuza

namespace CaroTuza

theorem shifted_graph_budget {r s q m : ℕ} (a : Fin r → ℕ)
    (hs : s ≤ r) (sum_a : (∑ i, a i) = (r+1).choose 2+r*q+s) :
    let offset := fun i => (a i : ℤ)-q
    (∑ i, offset i) = ((r+1).choose 2+s : ℕ) ∧
    ((∑ i, (a i)^2) + 2*m < ∑ i : Fin r, (q + ctBaseSize s i)^2 ↔
      (∑ i, (offset i).natAbs^2) + 2*m < ctSquareBudget r s) := by
  dsimp only
  have sum_offsets : (∑ i, ((a i : ℤ)-q)) = (((r+1).choose 2+s : ℕ) : ℤ) := by
    rw [sum_sub_distrib]
    simp only [sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Nat.cast_sum, sum_a]
    push_cast
    ring
  refine ⟨sum_offsets, ?_⟩
  let base : Fin r → ℤ := fun i => ctBaseSize s i
  have total_eq : (∑ i, ((a i : ℤ)-q)) = ∑ i, base i := by
    rw [sum_offsets, ← Nat.cast_sum, sum_base_sizes hs]
  have equivalent := square_budget_shift (q : ℤ) (m : ℤ) (fun i => (a i : ℤ)-q) base total_eq
  simp only [add_sub_cancel] at equivalent
  have term (i : Fin r) : ((a i : ℤ) - q)^2 = ((((a i : ℤ)-q).natAbs^2 : ℕ) : ℤ) := by
    rw [Nat.cast_pow, Int.natAbs_sq]
  unfold ctSquareBudget
  simp_rw [term] at equivalent
  unfold base at equivalent
  exact_mod_cast equivalent

theorem budget_of_gain {r s q n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (part : Fin n → Fin r) (hcross : G ≤ crossGraph part)
    (hs : s ≤ r) (hn : n = (r+1).choose 2+r*q+s)
    (gain : ∀ a : List ℕ, (a.length=r ∧ a.sum=n ∧ a.Pairwise (· < ·) ∧ (∀ x ∈ a, 1 ≤ x)) →
      n.choose 2 - (a.map fun x => x.choose 2).sum < G.edgeFinset.card) :
    let offset := fun i => (partCount part i : ℤ)-q
    (∑ i, offset i) = ((r+1).choose 2+s : ℕ) ∧
    (∑ i, (offset i).natAbs^2) + 2*(missingEdges part G).card < ctSquareBudget r s := by
  have hgraph := graph_edge_count part G hcross
  rw [Fintype.card_fin] at hgraph
  have arithmetic := (beats_all_benchmarks_iff hs hn (by
    rw [← add_assoc]
    exact hgraph)).mp gain
  have offset_arithmetic := shifted_graph_budget (m := (missingEdges part G).card)
    (partCount part) hs ((sum_partCount part).trans ((Fintype.card_fin n).trans hn))
  exact ⟨offset_arithmetic.1, offset_arithmetic.2.mp arithmetic⟩

end CaroTuza

namespace CaroTuza

theorem transported_vertex_count {r n : ℕ} (part : Fin n → Fin r) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (i : Fin r) :
    let M := affectedVertices (missingEdges part G)
    namedCount (namePart part M) i + (cleanVertices part M i).card = partCount part i := by
  let M := affectedVertices (missingEdges part G)
  change namedCount (namePart part M) i + (cleanVertices part M i).card = partCount part i
  have moved := transport_part_count (vertexLabels part M) (prototypePart (namePart part M)) part
    (label_preserves_part part M) i
  rw [prototype_part_count] at moved
  change (cleanVertices part M i).card + namedCount (namePart part M) i = _ at moved
  omega

theorem encoded_card {r n : ℕ} (part : Fin n → Fin r) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hcross : G ≤ crossGraph part) :
    (encodedMissing part G).card = (missingEdges part G).card := by
  let M := affectedVertices (missingEdges part G)
  let decoded := vertexLabels part M
  let mpart := prototypePart (free := fun i => (cleanVertices part M i).card) (namePart part M)
  let model := prototypeGraph (free := fun i => (cleanVertices part M i).card) (namePart part M) (encodedMissing part G)
  let iso := encoded_graph_iso part G hcross
  have sameCount : (∑ i : Fin r, (partCount mpart i)^2) = ∑ i : Fin r, (partCount part i)^2 := by
    apply sum_congr rfl
    intro i hi
    rw [transport_part_count decoded mpart part (label_preserves_part part M)]
  have hc := Fintype.card_congr decoded
  have orig := graph_edge_count part G hcross
  have reconstructed := graph_edge_count mpart model (prototype_cross_supergraph _ _)
  have he : model.edgeFinset.card = G.edgeFinset.card := transport_edge_count iso
  have hd : (missingEdges mpart model).card = (encodedMissing part G).card :=
    prototype_deletion_count (namePart part M) (encodedMissing part G) (encoded_valid part G)
  change 2 * model.edgeFinset.card + (∑ i, partCount mpart i ^ 2) +
    2 * (missingEdges mpart model).card = _ at reconstructed
  change 2 * G.edgeFinset.card + (∑ i, partCount part i ^ 2) +
    2 * (missingEdges part G).card = _ at orig
  rw [hd, he, sameCount] at reconstructed
  rw [hc] at reconstructed
  omega

theorem pos_part_count {r n : ℕ} (part : Fin n → Fin r) (surj : Function.Surjective part) (i : Fin r) :
    1 ≤ partCount part i := by
  obtain ⟨v,hv⟩ := surj i
  exact Finset.card_pos.mpr ⟨v, by simp [hv]⟩

theorem local_square_bound {r B m : ℕ} (d : Fin r → ℤ)
    (b : (∑ i, (d i).natAbs^2) + 2*m < B) (i : Fin r) :
    (d i)^2 + 2*(m : ℤ) < (B : ℤ) := by
  have each := Finset.single_le_sum (f := fun i : Fin r => (d i).natAbs^2)
    (fun j _ => Nat.zero_le _) (mem_univ i)
  have h : (d i).natAbs^2 + 2*m < B := by omega
  rw [← Int.natAbs_sq]
  exact_mod_cast h

theorem offset_bounds {r B m : ℕ} (d : Fin r → ℤ)
    (bound : (∑ i, (d i).natAbs^2) + 2*m < B) (i : Fin r) :
    - (B : ℤ) ≤ d i ∧ d i ≤ (B : ℤ) := by
  have h := local_square_bound d bound i
  constructor <;> by_contra! hn
  · have h' : 0 ≤ (-(d i)-1)*(-(d i)-1) := mul_self_nonneg _
    nlinarith only [h, hn, h', show 0 ≤ (B : ℤ) by positivity, show 0 ≤ (m : ℤ) by positivity]
  · have h' : 0 ≤ (d i-1)*(d i-1) := mul_self_nonneg _
    nlinarith only [h, hn, h', show 0 ≤ (B : ℤ) by positivity, show 0 ≤ (m : ℤ) by positivity]

end CaroTuza
