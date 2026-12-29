-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Wake.Definitions

@[expose] public section
noncomputable section

open MeasureTheory Real Matrix Filter
open scoped InnerProductSpace Topology ContDiff ENNReal

namespace Wake

open Vortex

/-- At every boundary point there is a fixed cone of directions that lead into the set. -/
def LocalCone (G : Set X) : Prop :=
  ∀ p ∈ frontier G, ∃ (d : X) (r δ ε : ℝ), 0 < r ∧ 0 < δ ∧ 0 < ε ∧
    ∀ y ∈ closure G ∩ Metric.ball p r, ∀ t ∈ Set.Ioo 0 ε, ∀ z ∈ Metric.ball d δ, y + t • z ∈ G

end Wake
end
