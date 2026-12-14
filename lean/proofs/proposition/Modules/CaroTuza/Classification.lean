import Mathlib
import Target
import CaroTuza.Cutoff

open Finset SimpleGraph
open scoped BigOperators
open private ctAccepts ctBaseSize ctExceptional ctOrders ctPathBound ctPrototypeFits ctSquareBudget ctWordFits from Target

namespace CaroTuza

theorem exceptional_to_prototype {r n : ℕ} (hr : 2 ≤ r) (exceptional : ctExceptional r n) :
    ∃ s < r, ∃ q < 2*ctSquareBudget r s+r+1,
      n = (r+1).choose 2+r*q+s ∧ ctAccepts r s q := by
  classical
  obtain ⟨large,G,decidableG,part,surj,crossing,missing,path_bound,gain⟩ := exceptional
  let _ := decidableG
  let q := (n - (r+1).choose 2) / r
  let s := (n - (r+1).choose 2) % r
  obtain ⟨hs,hn⟩ := decomposition (by omega : 0 < r) large
  change s < r at hs
  change n = (r+1).choose 2+r*q+s at hn
  have hcross : G ≤ crossGraph part := crossing
  let B := ctSquareBudget r s
  let F := missingEdges part G
  let M := affectedVertices F
  let d : Fin r → ℤ := fun i => (partCount part i : ℤ)-q
  obtain ⟨offset_sum,budget⟩ := budget_of_gain G part hcross (le_of_lt hs) hn gain
  change (∑ i, d i) = _ at offset_sum
  change (∑ i, (d i).natAbs^2) + 2*F.card < B at budget
  have qbound := no_large_q G part surj hcross hr path_bound gain
    (fun i => by simpa [pow_two, B, F, d] using local_square_bound d budget i)
  have qcut : q < 2*B + r + 1 := by change q < B / 2 + 2 at qbound; omega
  refine ⟨s,hs,q,qcut,hn,?_⟩
  have named_bound : M.card < B+1 := by
    have cap := card_affectedVertices F
    change M.card ≤ 2*F.card at cap
    omega
  let k : Fin (B+1) := ⟨M.card,named_bound⟩
  let digits : Fin r → Fin (2*B+1) := fun i => ⟨(d i+B).toNat, by
    obtain ⟨lower,upper⟩ := offset_bounds d budget i
    omega⟩
  have reconstruct : (fun i => ((digits i).val : ℤ) - (B : ℤ)) = d := by
    funext i
    obtain ⟨lower,upper⟩ := offset_bounds d budget i
    change ((d i + B).toNat : ℤ) - (B : ℤ) = d i
    omega
  let names := namePart part M
  let removed := encodedMissing part G
  refine ⟨k,digits,names,removed,?_⟩
  dsimp only
  have recovered_at (i : Fin r) : ((digits i).val : ℤ) - (ctSquareBudget r s : ℤ) = d i := congrFun reconstruct i
  simp only [recovered_at]
  refine ⟨offset_sum, ?_⟩
  have card_removed : removed.card = F.card := encoded_card part G hcross
  have removed_nonempty : removed.Nonempty := by
    obtain ⟨u,v,different,absent⟩ := missing
    have e : s(u,v) ∈ F := by
      apply mem_sdiff.mpr
      exact ⟨mem_edgeFinset.mpr different, fun g => absent (mem_edgeFinset.mp g)⟩
    have pos : 0 < F.card := Finset.card_pos.mpr ⟨_,e⟩
    exact Finset.card_pos.mp (card_removed.symm ▸ pos)
  let free := fun i => (cleanVertices part M i).card
  have counts (i : Fin r) : ((namedCount names i : ℕ) : ℤ) + (free i : ℤ) = (q : ℤ)+d i := by
    have hc := transported_vertex_count part G i
    change namedCount names i + free i = partCount part i at hc
    simp [d]
    exact_mod_cast hc
  refine ⟨removed_nonempty, encoded_valid part G, by simpa [card_removed] using budget, ?_, ?_⟩
  · intro i
    have size := transported_vertex_count part G i
    change namedCount names i + free i = partCount part i at size
    have pos := pos_part_count part surj i
    change ((max 1 (namedCount names i)) : ℤ) ≤ (q : ℤ)+d i
    rw [← counts]
    exact_mod_cast (max_le (by omega) (by omega) : max 1 (namedCount names i) ≤ namedCount names i + free i)
  · intro word fits
    let model := prototypeGraph (free := free) names removed
    let iso := encoded_graph_iso part G hcross
    have model_path := (prototype_words_iff q d names removed counts
      ((Fintype.card (Prototype free k.val) : ℤ)-q)
      (prototype_degree_label_eq names removed q d (encoded_valid part G) counts)).mp ⟨word,fits⟩
    exact (frozen_path_criterion G r).mp path_bound ((transport_paths iso r).mp model_path)

theorem exceptional_to_mem {r n : ℕ} (hr : 2 ≤ r) (exc : ctExceptional r n) : n ∈ ctOrders r := by
  obtain ⟨s,hs,q,hq,hn,ha⟩ := exceptional_to_prototype hr exc
  simp only [ctOrders, mem_biUnion, mem_range, mem_image, mem_filter]
  exact ⟨s,hs,q,⟨hq,ha⟩,hn.symm⟩

end CaroTuza

namespace CaroTuza

theorem prototype_to_exceptional {r s q : ℕ} (hs : s ≤ r) (accepted : ctAccepts r s q) :
    ctExceptional r ((r+1).choose 2+r*q+s) := by
  classical
  let n := (r+1).choose 2+r*q+s
  let D := (r+1).choose 2
  let B := ctSquareBudget r s
  obtain ⟨k,digits,part,F,properties⟩ := accepted
  let d : Fin r → ℤ := fun i => ((digits i).val : ℤ)-(B : ℤ)
  change (∑ i, d i) = _ ∧ F.Nonempty ∧
    (∀ e ∈ F, e.1 < e.2 ∧ part e.1 ≠ part e.2) ∧
    (∑ i, (d i).natAbs^2) + 2*F.card < B ∧ ctPrototypeFits q d part ∧
    ∀ word, ¬ ctWordFits q d part F word at properties
  obtain ⟨d_sum,missing,valid,budget,fits,no_word⟩ := properties
  let free := fun i => ((q : ℤ)+d i-(namedCount part i : ℤ)).toNat
  have size_lower (i : Fin r) : ((max 1 (namedCount part i)) : ℤ) ≤ (q : ℤ)+d i := fits i
  have counts (i : Fin r) : (namedCount part i : ℤ)+(free i : ℤ) = (q : ℤ)+d i := by
    have hmax : (namedCount part i : ℤ) ≤ (max 1 (namedCount part i) : ℤ) := by
      exact_mod_cast le_max_right 1 (namedCount part i)
    have h := hmax.trans (size_lower i)
    simp [free]
    omega
  let T := Prototype free k.val
  let p : T → Fin r := prototypePart part
  let model : SimpleGraph T := prototypeGraph part F
  have part_size (i : Fin r) : (partCount p i : ℤ) = (q : ℤ)+d i := by
    have equality := prototype_part_count (free := free) part i
    change partCount p i = free i + namedCount part i at equality
    rw [equality]
    push_cast
    have count := counts i
    omega
  have sum_sizes : (∑ i : Fin r, partCount p i) = n := by
    have sum_identity : (∑ i : Fin r, (partCount p i : ℤ)) = (n : ℤ) := by
      simp_rw [part_size]
      rw [sum_add_distrib, d_sum]
      simp [n]
      ring
    exact_mod_cast sum_identity
  have card_T : Fintype.card T = n := (sum_partCount p).symm.trans sum_sizes
  let equiv : T ≃ Fin n := Fintype.equivFinOfCardEq card_T
  let G : SimpleGraph (Fin n) := model.comap equiv.symm
  let _ : DecidableRel G.Adj := fun v w => inferInstanceAs (Decidable (model.Adj (equiv.symm v) (equiv.symm w)))
  let iso : G ≃g model := SimpleGraph.Iso.comap equiv.symm model
  let finalPart : Fin n → Fin r := fun x => p (equiv.symm x)
  have exists_vertex (i : Fin r) : ∃ v : T, p v = i := by
    have pos : 1 ≤ partCount p i := by
      have h := size_lower i
      have cast_one : (1 : ℤ) ≤ (max 1 (namedCount part i) : ℤ) := by exact_mod_cast le_max_left 1 (namedCount part i)
      have hsize := part_size i
      omega
    obtain ⟨v,hv⟩ := Finset.card_pos.mp pos
    exact ⟨v,(mem_filter.mp hv).2⟩
  have surj : Function.Surjective finalPart := by
    intro i
    obtain ⟨v,hv⟩ := exists_vertex i
    exact ⟨equiv v, by simpa [finalPart] using hv⟩
  have proper : ∀ ⦃u v⦄, G.Adj u v → finalPart u ≠ finalPart v := fun {_ _} h => h.1
  have absent : ∃ u v, finalPart u ≠ finalPart v ∧ ¬ G.Adj u v := by
    obtain ⟨⟨u,v⟩,he⟩ := missing
    refine ⟨equiv (.inr u),equiv (.inr v),?_⟩
    change p (equiv.symm (equiv (.inr u))) ≠ p (equiv.symm (equiv (.inr v))) ∧
      ¬ model.Adj (equiv.symm (equiv (.inr u))) (equiv.symm (equiv (.inr v)))
    simp only [Equiv.symm_apply_apply]
    exact ⟨(valid _ he).2, fun hadj => hadj.2 (Or.inl he)⟩
  have path_bound : ctPathBound G r := by
    apply (frozen_path_criterion G r).mpr
    intro path
    have model_path := (transport_paths iso r).mp path
    obtain ⟨w,hw⟩ := (prototype_words_iff q d part F counts ((Fintype.card T : ℤ)-q)
      (prototype_degree_label_eq part F q d valid counts)).mpr model_path
    exact no_word w hw
  have edges := graph_edge_count p model (prototype_cross_supergraph _ _)
  have m := prototype_deletion_count (free := free) part F valid
  have gain := shifted_graph_budget (m := F.card) (partCount p) hs sum_sizes
  have same_d : (fun i => (partCount p i : ℤ)-q) = d := by
    funext i
    rw [part_size]
    omega
  have enough : (∑ i, (partCount p i)^2) + 2*F.card < ∑ i : Fin r, (q + ctBaseSize s i)^2 := by
    apply gain.2.mpr
    have hsimp (i : Fin r) : (partCount p i : ℤ)-q = d i := congrFun same_d i
    simpa only [hsimp] using budget
  have budget_eq : 2*G.edgeFinset.card + ((∑ i, (partCount p i)^2) + 2*F.card) = n^2 := by
    change 2*model.edgeFinset.card + (∑ i, (partCount p i)^2) + 2*(missingEdges p model).card = _ at edges
    rw [show (missingEdges p model).card = F.card from m, card_T] at edges
    rw [transport_edge_count iso]
    omega
  have all := (beats_all_benchmarks_iff hs (rfl : n = D+r*q+s) budget_eq).mpr enough
  refine ⟨by omega,G,inferInstance,finalPart,surj,proper,absent,path_bound,all⟩

theorem mem_to_exceptional {r n : ℕ} (membership : n ∈ ctOrders r) : ctExceptional r n := by
  simp only [ctOrders, mem_biUnion, mem_range, mem_image, mem_filter] at membership
  obtain ⟨s,hs,q,⟨hq,ha⟩,rfl⟩ := membership
  exact prototype_to_exceptional (le_of_lt hs) ha

end CaroTuza
