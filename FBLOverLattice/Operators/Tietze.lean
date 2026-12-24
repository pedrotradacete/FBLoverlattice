module

public import Mathlib.Topology.TietzeExtension

/-! # Extension of continuous functions along compact embeddings -/

public section
namespace FBLOverLattice

/-- The extension step in Remark 7.4. Every continuous real function on a compact space
factors through a continuous injection into a compact Hausdorff space. -/
theorem exists_extension_of_compact_injection {K S : Type*}
    [TopologicalSpace K] [CompactSpace K] [TopologicalSpace S] [CompactSpace S] [T2Space S]
    {i : K → S} (hi : Continuous i) (hinj : Function.Injective i) (f : C(K, ℝ)) :
    ∃ g : C(S, ℝ), ∀ x, g (i x) = f x :=
  (f.exists_extension' (hi.isClosedEmbedding hinj)).imp fun _ hg => congrFun hg

end FBLOverLattice
