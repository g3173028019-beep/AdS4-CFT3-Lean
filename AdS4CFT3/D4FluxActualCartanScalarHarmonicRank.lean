import AdS4CFT3.D4FluxActualCartanScalarTraceSurjectivity
import AdS4CFT3.D4FluxActualCartanScalarShellSpace

/-! # Exact four-weight actual scalar harmonic rank

Laplace surjectivity at each full Cartan weight was constructed
from the genuine real differential equation and exact null
projection. Its kernel is the original homogeneous harmonic
sector. Rank-nullity, using the true monomial shell count,
therefore yields the refined harmonic rank. If the degree is
|q|₁+2r the rank is choose(r+2,2), otherwise zero. This is
a physical scalar angular coefficient count, proved without
a prior SO(8) character table.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanScalarHarmonicRank
open D4FluxActualCartanScalarTraceSurjectivity (actual_cartan_trace_preimage)
open D4FluxActualNullScalarCartanLaplacian (traceNull traceNull_apply)
open D4FluxActualNullScalarCartanProjection (trace_weight ScalarWeightSupport)
open D4FluxActualCartanScalarShellSpace (shellSpace exact_shell_rank true_shell_rank_card)
open D4FluxActualCartanScalarShellCount (TorusLabel admissible true_paired_shell_count inadmissible_empty)
open D4FluxActualCartanOrbitalOccupations (absWeight)
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open D4FluxRaritaHopfNullClifford (dual)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 110000

def nullHarmonicCartan (n:ℕ) (q:Fin 4→ℤ):Submodule ℂ P:=shellSpace n q⊓LinearMap.ker traceNull

instance null_harmonic_finite (n:ℕ) (q:Fin 4→ℤ):FiniteDimensional ℂ (nullHarmonicCartan n q):=
  Submodule.finiteDimensional_of_le (show nullHarmonicCartan n q ≤ shellSpace n q from inf_le_left)

theorem trace_lower_homogeneous (n:ℕ) {f:P} (H:f.IsHomogeneous (n+2)):
    (traceNull f).IsHomogeneous n:=by
  rw [traceNull_apply]
  apply IsHomogeneous.sum
  intro i _
  have A: (pderiv i f).IsHomogeneous (n+1):=by simpa using H.pderiv (i:=i)
  simpa using A.pderiv (i:=dual i)

def traceCartanMap (n:ℕ) (q:Fin 4→ℤ):shellSpace (n+2) q→ₗ[ℂ]shellSpace n q where
  toFun f:=⟨traceNull f.val,⟨trace_lower_homogeneous n f.2.1,trace_weight f.2.2⟩⟩
  map_add' f g:=Subtype.ext (map_add _ _ _)
  map_smul' a f:=Subtype.ext (map_smul _ _ _)

theorem actual_trace_surj (n:ℕ) (q:Fin 4→ℤ):Function.Surjective (traceCartanMap n q):=by
  intro f
  obtain ⟨g,G,W,E⟩:=actual_cartan_trace_preimage n q f.val f.2.1 f.2.2
  exact ⟨⟨g,G,W⟩,Subtype.ext E⟩

def true_harmonic_ker_equiv (n:ℕ) (q:Fin 4→ℤ):
    LinearMap.ker (traceCartanMap n q)≃ₗ[ℂ]nullHarmonicCartan (n+2) q where
  toFun f:=⟨f.val.val,f.val.2,congrArg Subtype.val f.2⟩
  invFun f:=⟨⟨f.val,f.2.1⟩,Subtype.ext f.2.2⟩
  left_inv f:=Subtype.ext (Subtype.ext rfl)
  right_inv f:=Subtype.ext rfl
  map_add' f g:=Subtype.ext rfl
  map_smul' a f:=Subtype.ext rfl

theorem true_harmonic_rank_add (n:ℕ) (q:Fin 4→ℤ):
    Module.finrank ℂ (nullHarmonicCartan (n+2) q)+Module.finrank ℂ (shellSpace n q)=
      Module.finrank ℂ (shellSpace (n+2) q):=by
  have E:=LinearMap.finrank_range_add_finrank_ker (traceCartanMap n q)
  rw [LinearMap.range_eq_top.mpr (actual_trace_surj n q),finrank_top,(true_harmonic_ker_equiv n q).finrank_eq] at E
  omega

theorem small_degree_trace_zero {n:ℕ} {f:P} (H:f.IsHomogeneous n) (N:n<2):traceNull f=0:=by
  have Z(i j:Axis):pderiv j (pderiv i f)=0:=by
    have E: D4FluxRaritaActualEulerHomogeneity.scalarEuler f=(n:ℂ) • f:=
      (D4FluxRaritaActualEulerHomogeneity.homogeneous_iff _ _).mpr H
    have B:n=0∨n=1:=by omega
    rcases B with rfl|rfl
    · rw [D4FluxActualTensorPolynomialTT.degree_zero_derivative (by simpa using E) i,map_zero]
    · exact D4FluxActualTensorPolynomialTT.degree_one_second (by simpa using E) j i
  simp [traceNull_apply,Z]

theorem true_harmonic_rank_small (n:ℕ) (q:Fin 4→ℤ) (H:n<2):
    nullHarmonicCartan n q=shellSpace n q:=by
  apply le_antisymm inf_le_left
  intro f hf
  exact ⟨hf,small_degree_trace_zero hf.1 H⟩

theorem true_harmonic_rank_subtract (n:ℕ) (q:Fin 4→ℤ):
    Module.finrank ℂ (nullHarmonicCartan n q)=
      Module.finrank ℂ (shellSpace n q)-if n<2 then 0 else Module.finrank ℂ (shellSpace (n-2) q):=by
  by_cases H:n<2
  · rw [if_pos H,true_harmonic_rank_small n q H,Nat.sub_zero]
  · rw [if_neg H]
    have E:=true_harmonic_rank_add (n-2) q
    rw [Nat.sub_add_cancel (by omega:2≤n)] at E
    omega

theorem paired_harmonic_rank (q:Fin 4→ℤ) (r:ℕ):
    Module.finrank ℂ (nullHarmonicCartan (absWeight q+2*r) q)=(r+2).choose 2:=by
  cases r with
  | zero=>
    rw [true_harmonic_rank_subtract,true_shell_rank_card,true_paired_shell_count]
    by_cases H:absWeight q+2*0<2
    · rw [if_pos H]
      norm_num
    · rw [if_neg H,true_shell_rank_card,inadmissible_empty]
      · norm_num
      · unfold admissible
        omega
  | succ r=>
    have E:absWeight q+2*(r+1)=absWeight q+2*r+2:=by omega
    rw [E,true_harmonic_rank_subtract,if_neg (by omega),Nat.add_sub_cancel,true_shell_rank_card,true_shell_rank_card]
    rw [show absWeight q+2*r+2=absWeight q+2*(r+1) by omega,true_paired_shell_count,true_paired_shell_count]
    rw [show r+1+3=(r+3)+1 by omega,Nat.choose_succ_succ]
    rw [show r+1+2=r+3 by omega]
    change (r+3).choose 2+(r+3).choose 3-(r+3).choose 3=(r+3).choose 2
    omega

theorem true_scalar_cartan_rank (n:ℕ) (q:Fin 4→ℤ):
    Module.finrank ℂ (nullHarmonicCartan n q)=
      if admissible n q then ((n-absWeight q)/2+2).choose 2 else 0:=by
  by_cases H:admissible n q
  · rw [if_pos H]
    have E:n=absWeight q+2*((n-absWeight q)/2):=by unfold admissible at H;omega
    conv_lhs=>rw [E]
    exact paired_harmonic_rank q _
  · rw [if_neg H,true_harmonic_rank_subtract,true_shell_rank_card,inadmissible_empty n q H]
    simp

end D4FluxActualCartanScalarHarmonicRank
#print axioms AdS4CFT3.D4FluxActualCartanScalarHarmonicRank.true_scalar_cartan_rank
