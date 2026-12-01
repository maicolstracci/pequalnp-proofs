import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_meta_120129 : ¬ (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18399759 (5 * i.val + j.val)) C)) := by
  apply not_not_intro
  let circuit : Circuit :=
    ⟨[⟨.not, [9]⟩,
      ⟨.and, [0, 10]⟩,
      ⟨.or, [3, 4]⟩,
      ⟨.and, [12, 5]⟩,
      ⟨.not, [0]⟩,
      ⟨.and, [14, 9]⟩,
      ⟨.or, [11, 13]⟩,
      ⟨.or, [16, 15]⟩], 17⟩
  refine ⟨circuit, ?_, by decide, by decide, by decide +kernel⟩
  intro gate hgate
  change gate ∈ circuit.gates at hgate
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hgate
  rcases hgate with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
