import Mathlib



noncomputable def grayJohnsonColourClassSize {V : Type} [Fintype V] (colour : V → Bool) (c : Bool) : ℕ := by
  classical
  exact (Finset.univ.filter fun v => colour v = c).card

/-- Count the length-t walks in the full graph whose vertices all have colour c. -/
noncomputable def grayJohnsonSurvivingWalkCount {V : Type} [Fintype V] (G : SimpleGraph V)
    (colour : V → Bool) (t : ℕ) (c : Bool) : ℕ := by
  classical
  exact (Finset.univ.filter fun walk : Fin (t + 1) → V =>
    (∀ i : Fin t, G.Adj (walk i.castSucc) (walk i.succ)) ∧
      (∀ i : Fin (t + 1), colour (walk i) = c)).card

noncomputable def grayJohnsonSurvivalProbability {V : Type} [Fintype V] (G : SimpleGraph V)
    (colour : V → Bool) (d t : ℕ) (c : Bool) : ℚ :=
  (grayJohnsonSurvivingWalkCount G colour t c : ℚ) /
    ((grayJohnsonColourClassSize colour c : ℚ) * (d : ℚ) ^ t)

/-- The false coordinate is red and the true coordinate is blue. -/
def grayJohnsonAttainable (d t : ℕ) (z : Bool → ℚ) : Prop := by
  classical
  exact ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V)
      (colour : V → Bool),
    G.IsRegularOfDegree d ∧
      grayJohnsonColourClassSize colour false = grayJohnsonColourClassSize colour true ∧
      (fun c => grayJohnsonSurvivalProbability G colour d t c) = z

def grayJohnsonRealPair (z : Bool → ℚ) : Bool → ℝ :=
  fun c => (z c : ℝ)

def wishpool_target_prop : Prop :=
  ∀ d t : ℕ, 0 < d →
    ∃ generators : Finset (Bool → ℚ),
      let K := convexHull ℝ (grayJohnsonRealPair '' (generators : Set (Bool → ℚ)))
      (∀ z : Bool → ℚ, grayJohnsonAttainable d t z ↔ grayJohnsonRealPair z ∈ K) ∧
        (∀ y ∈ K, ∀ c : Bool, 0 ≤ y c ∧ y c ≤ 1)

