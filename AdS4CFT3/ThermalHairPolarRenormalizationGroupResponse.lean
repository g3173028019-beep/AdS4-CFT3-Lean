import AdS4CFT3.ThermalHairPolarActualDrivenGerm

/-!
# Exact BF scale dependence of the full normalized polar tensor

At the three-dimensional BF logarithm the reference-scale change
μ→ν shifts β by ℓα and the equilibrium vev B by ℓA, with
ℓ=log(ν/μ). Running κ along with them leaves *all five mixed outputs*
and the mixed source determinant unchanged. In standard quantization
the only surviving change of the full metric/scalar driven response
is explicitly local and independent of frequency. In particular poles
and their residues are not arbitrary-scale artifacts.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex
open scoped Topology

def scaleStep (μ ν : ℝ) : ℂ:=Real.log (ν/μ)

theorem scaleStep_difference {μ ν : ℝ} (mp : 0<μ) (np : 0<ν) :
    scaleStep μ ν=(Real.log ν:ℂ)-(Real.log μ:ℂ) :=by dsimp [scaleStep];rw [Real.log_div np.ne' mp.ne',ofReal_sub]

theorem rate_contact_row (U : BoundaryChannels) (γ lam A B κ : ℂ) {μ ν : ℝ} (mp : 0<μ) (np : 0<ν) (z : ℂ) :
    let ℓ:=scaleStep μ ν
    U.betaAt ν z=U.betaAt μ z+ℓ*U.alpha z ∧ U.source (κ+ℓ) ν z=U.source κ μ z ∧
      U.mixFields γ lam A (B+ℓ*A) (κ+ℓ) ν z=U.mixFields γ lam A B κ μ z :=by
  have h:=scaleStep_difference mp np
  dsimp only;rw [h]
  refine ⟨?_,?_,?_⟩
  · dsimp [BoundaryChannels.betaAt];ring
  · dsimp [BoundaryChannels.source,BoundaryChannels.betaAt];ring
  · funext i;fin_cases i <;> dsimp [BoundaryChannels.mixFields,BoundContact,BoundaryChannels.dirFields,dirichletPressure,BoundaryChannels.betaAt,pack] <;> ring

def localDirichletContact (γ A ℓ m j : ℂ) : Cell :=pack 0 0 (2*γ*ℓ*A*j) (-(2*γ*ℓ*A*j)) (ℓ*(j+2*A*m))

theorem dirichlet_contact_row (U : BoundaryChannels) (γ lam A B : ℂ) {μ ν : ℝ} (mp : 0<μ) (np : 0<ν) (z : ℂ) :
    let ℓ:=scaleStep μ ν
    U.dirFields γ lam A (B+ℓ*A) ν z=U.dirFields γ lam A B μ z+localDirichletContact γ A ℓ (U.m z) (U.alpha z) :=by
  dsimp only;rw [scaleStep_difference mp np]
  funext i;fin_cases i <;> dsimp [BoundaryChannels.dirFields,BoundaryChannels.betaAt,localDirichletContact,dirichletPressure,scalarDensity,pack] <;> ring

theorem running_mixed_matrix (U V : BoundaryChannels) (κ : ℂ) {μ ν : ℝ} (mp : 0<μ) (np : 0<ν) :
    mixedMatrix U V (κ+scaleStep μ ν) ν=mixedMatrix U V κ μ :=by
  have e (X : BoundaryChannels):X.source (κ+scaleStep μ ν) ν=X.source κ μ:=funext (fun z=>(rate_contact_row X 0 0 0 0 κ mp np z).2.1)
  dsimp only [mixedMatrix];rw [e,e]

theorem running_mixed_tensor (U V : BoundaryChannels) (γ lam A B κ : ℂ) {μ ν : ℝ} (mp : 0<μ) (np : 0<ν) (m j : ℂ) :
    let ℓ:=scaleStep μ ν
    (mixedMatrix U V (κ+ℓ) ν).tensor (U.mixFields γ lam A (B+ℓ*A) (κ+ℓ) ν) (V.mixFields γ lam A (B+ℓ*A) (κ+ℓ) ν) m j=
      (mixedMatrix U V κ μ).tensor (U.mixFields γ lam A B κ μ) (V.mixFields γ lam A B κ μ) m j :=by
  dsimp only;rw [running_mixed_matrix U V κ mp np]
  have e (X : BoundaryChannels):X.mixFields γ lam A (B+scaleStep μ ν*A) (κ+scaleStep μ ν) ν=X.mixFields γ lam A B κ μ:=
    funext (fun z=>(rate_contact_row X γ lam A B κ mp np z).2.2)
  rw [e,e]

theorem running_dirichlet_tensor (U V : BoundaryChannels) (γ lam A B : ℂ) {μ ν : ℝ} (mp : 0<μ) (np : 0<ν)
    (m j z : ℂ) (reg : (fixedMatrix U V).det z≠0) :
    let ℓ:=scaleStep μ ν;let M:=fixedMatrix U V
    M.tensor (U.dirFields γ lam A (B+ℓ*A) ν) (V.dirFields γ lam A (B+ℓ*A) ν) m j z=
      M.tensor (U.dirFields γ lam A B μ) (V.dirFields γ lam A B μ) m j z+localDirichletContact γ A ℓ m j :=by
  let ℓ:=scaleStep μ ν;let M:=fixedMatrix U V
  let c:=M.size m j z;let v:=M.matter m j z
  have e:=M.explicit_solve reg m j
  have em:c*U.m z+v*V.m z=m:=e.1
  have ej:c*U.alpha z+v*V.alpha z=j:=e.2
  dsimp only [SpectralMatrix.tensor];rw [dirichlet_contact_row U γ lam A B mp np,dirichlet_contact_row V γ lam A B mp np]
  change c • (_+_)+v • (_+_)=c • _+v • _+_
  have co:c • localDirichletContact γ A ℓ (U.m z) (U.alpha z)+v • localDirichletContact γ A ℓ (V.m z) (V.alpha z)=localDirichletContact γ A ℓ m j:=by
    rw [←em,←ej];funext i;fin_cases i <;> dsimp [localDirichletContact,pack] <;> ring
  rw [smul_add,smul_add,←co];abel

#print axioms running_mixed_tensor
#print axioms running_dirichlet_tensor
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
