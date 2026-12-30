# Lean formalization

Lean 4.35.0 with Mathlib v4.35.0. Both theorems are proved in full. No published theorem is assumed, there is no `sorry` and no added axiom. The main theorems use only `propext`, `Classical.choice` and `Quot.sound`; [ProofAudit.lean](../../lean/ProofAudit.lean) prints this and CI checks it.

All names are in the namespace `GraphicFlatCounts`, all files in [lean/Conjectures/GraphicFlatCounts](../../lean/Conjectures/GraphicFlatCounts/).

| Written proof | Lean | File |
| --- | --- | --- |
| Flats of the cycle matroid are the partitions into connected blocks | `whitney_cycleMatroid` | [CycleMatroid.lean](../../lean/Conjectures/GraphicFlatCounts/CycleMatroid.lean) |
| Lemma 1(a), 1(b) | `flatCount_ge`, `card_conn_le` | [Transfer.lean](../../lean/Conjectures/GraphicFlatCounts/Transfer.lean) |
| Lemma 2 | `inc_expansion` | [Incidence.lean](../../lean/Conjectures/GraphicFlatCounts/Incidence.lean) |
| Lemma 3 | `card_compat_le`, `card_indep_le` | [Count.lean](../../lean/Conjectures/GraphicFlatCounts/Count.lean), [Auxiliary.lean](../../lean/Conjectures/GraphicFlatCounts/Auxiliary.lean) |
| Concentration, and valleys by pigeonhole | `chebyshev`, `peaks_of_mass` | [Concentration.lean](../../lean/Conjectures/GraphicFlatCounts/Concentration.lean) |
| **Theorem 1** | `exists_cycleMatroid_many_peaks` | [Main.lean](../../lean/Conjectures/GraphicFlatCounts/Main.lean) |
| **Failure of unimodality for graphs** | `exists_cycleMatroid_not_unimodal` | [Main.lean](../../lean/Conjectures/GraphicFlatCounts/Main.lean) |
| Lemma 4 | `whitney_lower`, `whitney_upper` | [VectorMatroid.lean](../../lean/Conjectures/GraphicFlatCounts/VectorMatroid.lean) |
| **Theorem 2** | `exists_vectorMatroid_ratios` | [Ratios.lean](../../lean/Conjectures/GraphicFlatCounts/Ratios.lean) |

## The statements

```lean
theorem exists_cycleMatroid_many_peaks (m : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Colorable 2 ∧ HasPeaks (whitney (cycleMatroid G)) m

theorem exists_vectorMatroid_ratios (m : ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k) (ε : ℝ) (hε : 0 < ε) :
    ∃ (q₀ N : ℕ) (lam : ℝ), 0 < lam ∧
      ∀ (K : Type*) [Field K], (q₀ : Cardinal) ≤ Cardinal.mk K →
        ∃ (ι κ : Type) (_ : Finite ι) (_ : Finite κ) (v : ι → κ → K),
          (∀ x y, (vectorMatroid K v).Indep {x, y}) ∧
          ∀ k, 1 ≤ k → k ≤ m → |lam * whitney (vectorMatroid K v) (N + k) - c k| < ε
```

- `cycleMatroid G` is a Mathlib `Matroid` on `Sym2 V`. Its ground set is `G.edgeSet`, and a set of edges is independent if it forms a graph without cycles.
- `vectorMatroid K v` is the matroid of the finite family of vectors `v`, with linear independence as independence.
- `whitney M k` is the number of sets `F` with `M.IsFlat F` and `M.eRk F = k`. For `k` above the rank it is `0`, so the sequence is extended by zeros. This does not affect unimodality, and peaks lie within the rank because their values are positive.
- `HasPeaks w m` asks for `k 0 < l 0 < k 1 < ⋯ < k (m-1)` with `w (l i)` smaller than `w (k i)` and `w (k (i+1))`. For `m ≤ 1` it holds for every sequence.
- The condition on pairs `{x, y}` says that the matroid is simple. It includes `x = y`, so no vector is zero.
- `c` is given for all `k`, but only `c 1, …, c m` matter.

## Differences from the written proof

- That cycle matroids of graphs are regular, and so binary, is a classical fact. It is used in the text and is not formalized.
- The auxiliary graph `F` may have repeated edges in Lean. The matching has one edge twice, so both building blocks have three edges, and in Theorem 2 every edge of the join is listed in both directions. This does not change the independent sets, and the resulting graphs and matroids are still simple.
- Lean takes $`s`$ first and a prime $`p`$ with $`s^2<p\le2s^2`$, from Bertrand's postulate. The sizes of $`I`$ and $`\chi^{-1}(\{1,2\})`$ are controlled separately by Chebyshev's inequality.
- The error in Lemma 4 is bounded by $`2^{|V|}((s+2)^N-s^N)`$.
- The remarks in Section 5 of the written proof are not formalized.

## Build

```bash
cd lean
lake exe cache get
lake build
lake env lean ProofAudit.lean
```
