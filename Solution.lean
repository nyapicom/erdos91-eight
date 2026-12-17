module

public import Erdos91Eight

/-!
# Proof of the statement in `Challenge.lean`
-/

public section

namespace Erdos91Eight

/-- There exist two non-similar optimal 8-point configurations in `ℝ²`
(`¬ UniqueMinimizer 8`, matching `Erdos91.erdos_91.variants.eight`).

The minimum number of distinct distances for 8 points in `ℝ²` is `4`
(`minimalDistinctDistances_eight_eq_four`), attained by both the 8-point triangular-lattice patch
`triGrid8Set` and the regular octagon `oct8Set`, which are not similar
(`not_dilationEquivSimilar_triGrid8_oct8`). -/
theorem erdos_91_eight : ¬ UniqueMinimizer 8 := by
  intro huniq
  have hmin : minimalDistinctDistances Plane 8 = 4 := minimalDistinctDistances_eight_eq_four
  have hopt1 : IsOptimal triGrid8Set 8 := by
    refine ⟨triGrid8Set_card_and_dists.1, ?_⟩
    rw [hmin]
    exact le_antisymm triGrid8Set_card_and_dists.2
      (four_le_distinctDistances_of_card_eight triGrid8Set_card_and_dists.1)
  have hopt2 : IsOptimal oct8Set 8 := by
    refine ⟨oct8Set_card_and_dists.1, ?_⟩
    rw [hmin]
    exact le_antisymm oct8Set_card_and_dists.2
      (four_le_distinctDistances_of_card_eight oct8Set_card_and_dists.1)
  exact not_dilationEquivSimilar_triGrid8_oct8 (huniq triGrid8Set oct8Set hopt1 hopt2)

end Erdos91Eight
