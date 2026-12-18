-- trureturing-ref: f756fd7a6fd9869b09ad875b9114a42b6a8d663d
import Target
import D5.S3.Combinatorics.Graph.Walks.ColorSurvival.ProbabilityHull

open scoped BigOperators Classical

private abbrev grayJohnsonSequencesFrom {V : Type} (G : SimpleGraph V) (t : ℕ) (v : V) :=
  {p : Fin (t + 1) → V // p 0 = v ∧ ∀ i : Fin t, G.Adj (p i.castSucc) (p i.succ)}

private theorem grayJohnson_sequence_sigma_ext {V : Type} {s : Finset V}
    {G : SimpleGraph V} {t : ℕ}
    (a b : Σ v : ↥s, grayJohnsonSequencesFrom G t v.1)
    (h : a.2.1 = b.2.1) : a = b := by
  rcases a with ⟨v, p⟩
  rcases b with ⟨w, q⟩
  have hvw : v = w :=
    Subtype.ext (p.2.1.symm.trans ((congrFun h 0).trans q.2.1))
  subst w
  have hpq : p = q := Subtype.ext h
  subst q
  rfl

/-- Splitting off the first vertex leaves a sequence starting at one of its neighbours. -/
private noncomputable def grayJohnsonSequenceStep {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (v : V) :
    grayJohnsonSequencesFrom G (k + 1) v ≃
      Σ u : ↥(G.neighborFinset v), grayJohnsonSequencesFrom G k u.1 where
  toFun p := by
    refine ⟨⟨p.1 (0 : Fin (k + 1)).succ, ?_⟩, ⟨fun i => p.1 i.succ, rfl, ?_⟩⟩
    · rw [SimpleGraph.mem_neighborFinset]
      have hz : (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 1 + 1)) :=
        Fin.ext (by simp)
      simpa only [hz, p.2.1] using p.2.2 (0 : Fin (k + 1))
    · intro i
      exact p.2.2 i.succ
  invFun q := by
    refine ⟨Fin.cons v q.2.1, by simp, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · have hz : (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 1 + 1)) :=
        Fin.ext (by simp)
      have h : G.Adj v q.1.1 := (G.mem_neighborFinset v q.1.1).mp q.1.2
      simpa only [hz, Fin.cons_zero, Fin.cons_succ, q.2.2.1] using h
    · change G.Adj
        ((Fin.cons v q.2.1 : Fin (k + 1 + 1) → V) j.castSucc.succ)
        ((Fin.cons v q.2.1 : Fin (k + 1 + 1) → V) j.succ.succ)
      simpa only [Fin.cons_succ] using q.2.2.2 j
  left_inv p := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change (Fin.cons v (fun j => p.1 j.succ) : Fin (k + 1 + 1) → V) 0 = p.1 0
      rw [Fin.cons_zero, p.2.1]
    · change (Fin.cons v (fun j => p.1 j.succ) : Fin (k + 1 + 1) → V) j.succ = p.1 j.succ
      rw [Fin.cons_succ]
  right_inv q := by
    apply grayJohnson_sequence_sigma_ext
    funext i
    change (Fin.cons v q.2.1 : Fin (k + 1 + 1) → V) i.succ = q.2.1 i
    rw [Fin.cons_succ]

private theorem grayJohnson_card_sigma_finset {V : Type} [Fintype V] [DecidableEq V]
    (s : Finset V) (B : V → Type) [∀ v, Fintype (B v)] :
    Fintype.card (Σ v : ↥s, B v.1) = ∑ v ∈ s, Fintype.card (B v) := by
  rw [Fintype.card_sigma]
  exact (Finset.sum_subtype s (fun _ => Iff.rfl) (fun v => Fintype.card (B v))).symm

private theorem grayJohnson_sequence_count {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (v : V) :
    Fintype.card (grayJohnsonSequencesFrom G t v) = GrayJohnson.walkCount G t v := by
  induction t generalizing v with
  | zero =>
    rw [GrayJohnson.walkCount_zero]
    let e : grayJohnsonSequencesFrom G 0 v ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨fun _ => v, rfl, fun i => Fin.elim0 i⟩
        left_inv := by
          intro p
          apply Subtype.ext
          funext i
          have hi : i = 0 := by
            apply Fin.ext
            have hbound := i.isLt
            change i.val < 1 at hbound
            change i.val = 0
            omega
          simpa only [hi] using p.2.1.symm
        right_inv := fun u => by cases u; rfl }
    simpa using Fintype.card_congr e
  | succ k ih =>
    calc
      _ = Fintype.card (Σ u : ↥(G.neighborFinset v), grayJohnsonSequencesFrom G k u.1) :=
        Fintype.card_congr (grayJohnsonSequenceStep G k v)
      _ = ∑ u ∈ G.neighborFinset v, Fintype.card (grayJohnsonSequencesFrom G k u) :=
        grayJohnson_card_sigma_finset (G.neighborFinset v) (grayJohnsonSequencesFrom G k)
      _ = _ := by
        rw [GrayJohnson.walkCount_succ]
        simp only [ih]

private abbrev grayJohnsonSurvivingSequences {V : Type} (G : SimpleGraph V)
    (colour : V → Bool) (t : ℕ) (c : Bool) :=
  {p : Fin (t + 1) → V // (∀ i : Fin t, G.Adj (p i.castSucc) (p i.succ)) ∧
    (∀ i : Fin (t + 1), colour (p i) = c)}

private noncomputable def grayJohnsonSurvivingSequencesEquiv {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (colour : V → Bool) (t : ℕ) (c : Bool) :
    grayJohnsonSurvivingSequences G colour t c ≃
      Σ v : ↥(GrayJohnson.colourClass colour c),
        grayJohnsonSequencesFrom (GrayJohnson.monoGraph G colour) t v.1 where
  toFun p := by
    refine ⟨⟨p.1 0, ?_⟩, ⟨p.1, rfl, ?_⟩⟩
    · simpa [GrayJohnson.colourClass] using p.2.2 0
    · intro i
      exact ⟨p.2.1 i, (p.2.2 i.castSucc).trans (p.2.2 i.succ).symm⟩
  invFun q := by
    refine ⟨q.2.1, fun i => (q.2.2.2 i).1, ?_⟩
    intro i
    induction i using Fin.induction with
    | zero =>
      rw [q.2.2.1]
      have hmem : q.1.1 ∈ Finset.univ.filter (fun x : V => colour x = c) := q.1.2
      exact (Finset.mem_filter.mp hmem).2
    | succ i ih => exact (q.2.2.2 i).2.symm.trans ih
  left_inv p := Subtype.ext rfl
  right_inv q := grayJohnson_sequence_sigma_ext _ _ rfl

private theorem grayJohnson_surviving_count {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (colour : V → Bool) (t : ℕ) (c : Bool) :
    grayJohnsonSurvivingWalkCount G colour t c =
      ∑ v ∈ GrayJohnson.colourClass colour c, GrayJohnson.monoWalkCount G colour t v := by
  calc
    _ = Fintype.card (grayJohnsonSurvivingSequences G colour t c) := by
      unfold grayJohnsonSurvivingSequences
      rw [Fintype.card_subtype] <;>
        (unfold grayJohnsonSurvivingWalkCount
         apply congrArg Finset.card
         ext p
         simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    _ = Fintype.card (Σ v : ↥(GrayJohnson.colourClass colour c),
          grayJohnsonSequencesFrom (GrayJohnson.monoGraph G colour) t v.1) :=
      Fintype.card_congr (grayJohnsonSurvivingSequencesEquiv G colour t c)
    _ = ∑ v ∈ GrayJohnson.colourClass colour c,
          Fintype.card (grayJohnsonSequencesFrom (GrayJohnson.monoGraph G colour) t v) :=
      grayJohnson_card_sigma_finset (GrayJohnson.colourClass colour c)
        (grayJohnsonSequencesFrom (GrayJohnson.monoGraph G colour) t)
    _ = _ := Finset.sum_congr rfl fun v _ =>
      grayJohnson_sequence_count (GrayJohnson.monoGraph G colour) t v

private theorem grayJohnson_walkCount_card {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (v : V) :
    GrayJohnson.walkCount G t v = ∑ u, Fintype.card {p : G.Walk v u // p.length = t} :=
  Finset.sum_congr rfl fun u _ => G.adjMatrix_pow_apply_eq_card_walk t v u

private theorem grayJohnson_mono_support {V : Type} (G : SimpleGraph V)
    (colour : V → Bool) {v u : V} (p : (GrayJohnson.monoGraph G colour).Walk v u) :
    ∀ x ∈ p.support, colour x = colour v := by
  induction p with
  | nil => simp
  | cons h p ih =>
    intro x hx
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rfl
    · exact (ih x hx).trans h.2.symm

private theorem grayJohnson_mono_edges {V : Type} (G : SimpleGraph V)
    (colour : V → Bool) {v u : V} (p : G.Walk v u)
    (h : ∀ x ∈ p.support, colour x = colour v) :
    ∀ e ∈ p.edges, e ∈ (GrayJohnson.monoGraph G colour).edgeSet := by
  induction p with
  | nil => simp
  | @cons v w u hvw p ih =>
    have hw : colour w = colour v := h w (by simp [p.start_mem_support])
    intro e he
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨hvw, hw.symm⟩
    · exact ih (fun x hx => (h x (List.mem_cons_of_mem _ hx)).trans hw.symm) e he

/-- Transfer preserves length and support in either direction. -/
private noncomputable def grayJohnsonMonoWalkEquiv {V : Type} (G : SimpleGraph V)
    (colour : V → Bool) (v u : V) (t : ℕ) :
    {p : (GrayJohnson.monoGraph G colour).Walk v u // p.length = t} ≃
      {p : {w : G.Walk v u // w.length = t} // ∀ x ∈ p.1.support, colour x = colour v} where
  toFun p :=
    let hle : GrayJohnson.monoGraph G colour ≤ G := fun _ _ h => h.1
    let hG e he := SimpleGraph.edgeSet_mono hle (p.1.edges_subset_edgeSet he)
    ⟨⟨p.1.transfer G hG, by simpa using p.2⟩, by
      simpa using grayJohnson_mono_support G colour p.1⟩
  invFun p := ⟨p.1.1.transfer (GrayJohnson.monoGraph G colour)
      (grayJohnson_mono_edges G colour p.1.1 p.2), by simpa using p.1.2⟩
  left_inv p := Subtype.ext (by simp [SimpleGraph.Walk.transfer_self])
  right_inv p := Subtype.ext (Subtype.ext (by simp [SimpleGraph.Walk.transfer_self]))

private theorem grayJohnson_class_size {V : Type} [Fintype V] (colour : V → Bool) (c : Bool) :
    grayJohnsonColourClassSize colour c = (GrayJohnson.colourClass colour c).card := by
  unfold grayJohnsonColourClassSize GrayJohnson.colourClass
  apply congrArg Finset.card
  ext v
  simp only [Finset.mem_filter]

private theorem grayJohnson_probability_eq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (colour : V → Bool) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (t : ℕ) (c : Bool) :
    GrayJohnson.probability G colour d t c = grayJohnsonSurvivalProbability G colour d t c := by
  have hmono (v : V) : GrayJohnson.monoWalkCount G colour t v =
      ∑ u, Fintype.card {p : {w : G.Walk v u // w.length = t} //
        ∀ x ∈ p.1.support, colour x = colour v} := by
    change GrayJohnson.walkCount (GrayJohnson.monoGraph G colour) t v = _
    rw [grayJohnson_walkCount_card]
    exact Finset.sum_congr rfl fun u _ =>
      Fintype.card_congr (grayJohnsonMonoWalkEquiv G colour v u t)
  have htotal (v : V) : (∑ u, (Fintype.card {p : G.Walk v u // p.length = t} : ℚ)) =
      (d : ℚ) ^ t := by
    rw [← Nat.cast_sum, ← grayJohnson_walkCount_card, GrayJohnson.walkCount_regular G hreg,
      Nat.cast_pow]
  rw [GrayJohnson.probability_eq_walk_ratio G colour hreg t c]
  simp_rw [htotal, ← Nat.cast_sum, ← hmono]
  rw [← grayJohnson_surviving_count G colour t c]
  simp only [Finset.sum_const, nsmul_eq_mul, grayJohnsonSurvivalProbability, grayJohnson_class_size]

private theorem grayJohnson_attainable_iff (d t : ℕ) (z : Bool → ℚ) :
    grayJohnsonAttainable d t z ↔ GrayJohnson.Attainable d t z := by
  unfold grayJohnsonAttainable GrayJohnson.Attainable
  constructor
  · rintro ⟨V, hfin, hV, G, colour, hreg, hbal, hz⟩
    letI := hfin
    have hprob := funext (grayJohnson_probability_eq G colour hreg t)
    exact ⟨V, hfin, hV, G, colour, hreg,
      by simpa only [GrayJohnson.Balanced, grayJohnson_class_size] using hbal, hprob.trans hz⟩
  · rintro ⟨V, hfin, hV, G, colour, hreg, hbal, hz⟩
    letI := hfin
    have hprob := funext (grayJohnson_probability_eq G colour hreg t)
    exact ⟨V, hfin, hV, G, colour, hreg,
      by simpa only [GrayJohnson.Balanced, grayJohnson_class_size] using hbal, hprob.symm.trans hz⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro d t hd
  obtain ⟨generators, _hreadout, hiff, hbounds⟩ :=
    GrayJohnson.probability_pairs_eq_rational_hull (d := d) (t := t) hd
  refine ⟨generators, ?_, ?_⟩
  · intro z
    -- Both casts from rational pairs to real pairs act coordinatewise.
    exact (grayJohnson_attainable_iff d t z).trans (hiff z)
  · exact hbounds
