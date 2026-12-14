import Target
import CaroTuza.Classification

open private ctOrders ctExceptional from Target

theorem wishpool_solution : wishpool_target_prop := by
  intro r hr
  have membership : ∀ n : ℕ, n ∈ ctOrders r ↔ ctExceptional r n :=
    fun _ => ⟨CaroTuza.mem_to_exceptional, CaroTuza.exceptional_to_mem hr⟩
  exact ⟨membership, CaroTuza.frozen_largest_from_membership membership⟩
