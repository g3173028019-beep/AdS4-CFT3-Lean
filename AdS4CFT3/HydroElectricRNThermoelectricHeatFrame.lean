import AdS4CFT3.HydroElectricRNThermoelectricSourcedWave
/-!
# Boundary source frame, pressure contact and heat-current readout

A homogeneous spatial translation with velocity v produces h_tx=v. The
actual contravariant Brown--York energy flux changes by −εv; subtracting
the ideal metric pressure response p δgᵗˣ gives transport momentum
P=P_flat−(ε+p)v. For J the shift is −ρv. This keeps the genuine pressure
contact separate from heat current Q=P−μJ and fixes its sign.
-/
noncomputable section
set_option maxHeartbeats 300000
open Real Complex Matrix Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Thermoelectric

abbrev Pair:=Fin 2
def jacobian (v:ℂ):Matrix Pair Pair ℂ:=!![1,0;v,1]
def inverseChange (v:ℂ):Matrix Pair Pair ℂ:=!![1,0;-v,1]
def minkowski:Matrix Pair Pair ℂ:=!![-1,0;0,1]
def seedStress (ε p P:ℂ):Matrix Pair Pair ℂ:=!![ε,P;P,p]

theorem source_shear (v:ℂ):
    let G:=(jacobian v).transpose*minkowski*jacobian v
    let Gi:=inverseChange v*minkowski*(inverseChange v).transpose
    G 0 1=v ∧ Gi 0 1=v ∧ Gi*G=1:=by
  dsimp only;refine ⟨?_,?_,?_⟩
  · norm_num [jacobian,minkowski,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two]
  · norm_num [inverseChange,minkowski,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two]
  · ext i j;fin_cases i <;>fin_cases j <;>norm_num [jacobian,inverseChange,minkowski,Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail,Function.swap] <;>ring

theorem current_transport_contact (ρ ε p P J v:ℂ):
    let σ:=inverseChange v*seedStress ε p P*(inverseChange v).transpose
    let Gi:=inverseChange v*minkowski*(inverseChange v).transpose
    σ 0 1=P-ε*v ∧ σ 0 1-p*Gi 0 1=P-(ε+p)*v ∧
      ((inverseChange v).mulVec ![ρ,J]) 1=J-ρ*v:=by
  dsimp only;refine ⟨?_,?_,?_⟩ <;>
    norm_num [inverseChange,seedStress,minkowski,Matrix.mul_apply,Matrix.transpose_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;>ring

def rate (ω:ℝ):ℂ:= -1/(I*(ω:ℂ))
def electricResponse {a:ℝ} (an:0≤a) (hot:a<3) (ρ μ ω:ℝ) (E Z:ℂ):ℂ:=
  DC.optical an hot 1 ω*(E-(μ:ℂ)*Z)-(ρ:ℂ)*sourceV ω Z
def transportMomentum {a:ℝ} (an:0≤a) (hot:a<3) (ρ μ ω:ℝ) (E Z:ℂ) (r:ℝ):ℂ:=
  amplitude an hot μ ω E Z*stress an hot ρ ω r-(DC.enthalpy a:ℂ)*sourceV ω Z
def transportHeat {a:ℝ} (an:0≤a) (hot:a<3) (ρ μ ω:ℝ) (E Z:ℂ) (r:ℝ):ℂ:=
  transportMomentum an hot ρ μ ω E Z r-
    (μ:ℂ)*current an hot ρ ω (amplitude an hot μ ω E Z) (sourceV ω Z) (1/r)

theorem electric_at_boundary {a ρ μ ω:ℝ} (an:0≤a) (hot:a<3) (hw:|ω|<DC.radius a) (wn:ω≠0) (E Z:ℂ):
    Tendsto (fun r:ℝ=>current an hot ρ ω (amplitude an hot μ ω E Z) (sourceV ω Z) (1/r))
      atTop (𝓝 (electricResponse an hot ρ μ ω E Z)):=by
  have u:Tendsto (fun r:ℝ=>1/r) atTop (𝓝[>]0):=by simpa only [one_div] using (tendsto_inv_atTop_nhdsGT_zero (𝕜:=ℝ))
  exact (measured_electric an hot hw wn E Z).comp u

theorem momentum_transport_limit {a ρ μ ω:ℝ} (an:0≤a) (hot:a<3) (hw:|ω|<DC.radius a) (wn:ω≠0) (E Z:ℂ):
    Tendsto (transportMomentum an hot ρ μ ω E Z) atTop
      (𝓝 (rate ω*((ρ:ℂ)*E+((DC.enthalpy a:ℂ)-(μ:ℂ)*ρ)*Z))) := by
  let c:=amplitude an hot μ ω E Z;let v:=sourceV ω Z
  have H:=((optical_metric_trace an hot ρ ω).const_mul c).sub_const ((DC.enthalpy a:ℂ)*v)
  have n:=DC.boundary_nonzero an hot hw;have wc:=Complex.ofReal_ne_zero.mpr wn
  have id:c*(-(ρ:ℂ)*DC.source an hot ω)-(DC.enthalpy a:ℂ)*v=
      rate ω*((ρ:ℂ)*E+((DC.enthalpy a:ℂ)-(μ:ℂ)*ρ)*Z):=by
    unfold c v amplitude sourceA sourceV rate;field_simp [n,wc,I_ne_zero] <;>ring
  rw [id] at H;exact H

def matrix (W ρ μ:ℝ) (ω:ℝ) (σ:ℂ):Matrix Pair Pair ℂ:=
  let a:=rate ω*(ρ:ℂ)-(μ:ℂ)*σ
  !![σ,a;a,rate ω*((W:ℂ)-2*(μ:ℂ)*ρ)+(μ:ℂ)^2*σ]

theorem thermo_matrix_limits {a ρ μ ω:ℝ} (an:0≤a) (hot:a<3) (hw:|ω|<DC.radius a) (wn:ω≠0) (E Z:ℂ):
    let M:=matrix (DC.enthalpy a) ρ μ ω (DC.optical an hot 1 ω)
    Tendsto (fun r:ℝ=>current an hot ρ ω (amplitude an hot μ ω E Z) (sourceV ω Z) (1/r)) atTop
      (𝓝 (M.mulVec ![E,Z] 0)) ∧
    Tendsto (transportHeat an hot ρ μ ω E Z) atTop (𝓝 (M.mulVec ![E,Z] 1)):=by
  have J:=electric_at_boundary (ρ:=ρ) (μ:=μ) an hot hw wn E Z
  have P:=momentum_transport_limit (ρ:=ρ) (μ:=μ) an hot hw wn E Z
  have Q:=P.sub (J.const_mul (μ:ℂ));let σ:=DC.optical an hot 1 ω
  have j:electricResponse an hot ρ μ ω E Z=(matrix (DC.enthalpy a) ρ μ ω σ).mulVec ![E,Z] 0:=by
    norm_num [electricResponse,matrix,Matrix.mulVec,dotProduct,Fin.sum_univ_two,rate,sourceV,σ];ring
  have d:rate ω*((ρ:ℂ)*E+((DC.enthalpy a:ℂ)-(μ:ℂ)*ρ)*Z)-(μ:ℂ)*electricResponse an hot ρ μ ω E Z=
      (matrix (DC.enthalpy a) ρ μ ω σ).mulVec ![E,Z] 1:=by
    norm_num [electricResponse,matrix,Matrix.mulVec,dotProduct,Fin.sum_univ_two,rate,sourceV,σ];ring
  rw [j] at J;rw [d] at Q;exact ⟨J,Q⟩

end AdS4CFT3.Planar.Hydro.FluidGravity.Thermoelectric
