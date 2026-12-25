import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exact norm convergence from spectral energy saturation
For the actual QES gradient vector, Parseval saturation and
the exact cross-pairing identities suffice to prove that
the finite classical Fourier projections converge in the
physical energy norm. This argument requires neither
pointwise convergence nor a closed classical graph space.
-/
noncomputable section
open Filter Real
open scoped Topology InnerProductSpace BigOperators
namespace AdS4CFT3.DiskQES.Angular

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}

theorem spectral_finite_projection_norm_sq (v : ι→E)
    (O : ∀i j,i≠j→inner ℝ (v i) (v j)=0) (s : Finset ι):
    ‖∑i∈s,v i‖^2=∑i∈s,‖v i‖^2 := by
  classical
  rw [←real_inner_self_eq_norm_sq,sum_inner]
  apply Finset.sum_congr rfl
  intro i I
  rw [inner_sum,Finset.sum_eq_single i,real_inner_self_eq_norm_sq]
  · intro j J N
    exact O i j N.symm
  · exact fun N=>False.elim (N I)

theorem spectral_finite_projection_residual (u m : E) (v : ι→E)
    (M : inner ℝ m u=‖m‖^2) (P : ∀i,inner ℝ (v i) u=‖v i‖^2)
    (Z : ∀i,inner ℝ m (v i)=0)
    (O : ∀i j,i≠j→inner ℝ (v i) (v j)=0) (s : Finset ι):
    ‖m+(∑i∈s,v i)-u‖^2=‖u‖^2-‖m‖^2-∑i∈s,‖v i‖^2 := by
  have A:inner ℝ m (∑i∈s,v i)=0:=by rw [inner_sum];simp [Z]
  have B:inner ℝ (∑i∈s,v i) u=∑i∈s,‖v i‖^2:=by rw [sum_inner];simp only [P]
  rw [norm_sub_sq_real,norm_add_sq_real,inner_add_left,M,A,B,
    spectral_finite_projection_norm_sq v O s]
  ring

theorem spectral_finite_projection_energy_converges (u m : E) (v : ι→E)
    (M : inner ℝ m u=‖m‖^2) (P : ∀i,inner ℝ (v i) u=‖v i‖^2)
    (Z : ∀i,inner ℝ m (v i)=0)
    (O : ∀i j,i≠j→inner ℝ (v i) (v j)=0)
    (S : HasSum (fun i=>‖v i‖^2) (‖u‖^2-‖m‖^2)):
    Tendsto (fun s:Finset ι=>m+∑i∈s,v i) atTop (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have L:Tendsto (fun s:Finset ι=>‖m+(∑i∈s,v i)-u‖^2) atTop (𝓝 0):=by
    have A: Tendsto (fun s:Finset ι=>‖u‖^2-‖m‖^2-(∑i∈s,‖v i‖^2)) atTop (𝓝 ((‖u‖^2-‖m‖^2)-(‖u‖^2-‖m‖^2))):=tendsto_const_nhds.sub S
    rw [sub_self] at A
    exact A.congr fun s=>(spectral_finite_projection_residual u m v M P Z O s).symm
  have L0: Tendsto (fun s:Finset ι=>sqrt (‖m+(∑i∈s,v i)-u‖^2)) atTop (𝓝 (sqrt 0)):=
    (continuous_sqrt.tendsto 0).comp L
  simpa [sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)] using L0

#print axioms spectral_finite_projection_energy_converges
end AdS4CFT3.DiskQES.Angular
