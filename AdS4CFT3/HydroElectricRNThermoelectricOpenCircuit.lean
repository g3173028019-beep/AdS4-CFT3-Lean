import AdS4CFT3.HydroElectricRNThermoelectricHeatFrame
/-!
# Open-circuit and isothermal transport are different clean limits

The full electric and heat responses have a common translation pole.
Their determinant only has a single pole: the dissipative and coherent
matrices have rank one in complementary current directions. The open-
circuit procedure solves J=0 *before* ω→0; taking entrywise dc limits
and subtracting infinities would not be a valid derivation.
-/
noncomputable section
set_option maxHeartbeats 380000
open Real Complex Matrix Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Thermoelectric

def frequency (ω:ℝ):ℂ:= -I*(ω:ℂ)
def regularPart (W ρ ω:ℝ) (σ:ℂ):ℂ:=σ-rate ω*(ρ:ℂ)^2/(W:ℂ)
def denominator (W ρ ω:ℝ) (R:ℂ):ℂ:=(ρ:ℂ)^2+frequency ω*(W:ℂ)*R
def thermalAtJZero (M:Matrix Pair Pair ℂ):ℂ:=M 1 1-M 1 0*M 0 1/M 0 0
def voltageRatio (M:Matrix Pair Pair ℂ):ℂ:=M 0 1/M 0 0

theorem frequency_rate {ω:ℝ} (wn:ω≠0):frequency ω*rate ω=1:=by
  unfold frequency rate;field_simp [ofReal_ne_zero.mpr wn,I_ne_zero]

theorem pole_coefficient (ω:ℝ):rate ω=I/(ω:ℂ):=by
  by_cases w:ω=0
  · simp [w,rate]
  · unfold rate;field_simp [ofReal_ne_zero.mpr w,I_ne_zero];norm_num

theorem two_rank_one_forms {W:ℝ} (wp:0<W) (ρ μ ω:ℝ) (σ:ℂ) (i j:Pair):
    let v:Pair→ℂ:=![(ρ:ℂ),(W:ℂ)-μ*ρ]
    let a:Pair→ℂ:=![1,-(μ:ℂ)]
    matrix W ρ μ ω σ i j=rate ω/(W:ℂ)*v i*v j+regularPart W ρ ω σ*a i*a j:=by
  have w:((W:ℝ):ℂ)≠0:=ofReal_ne_zero.mpr wp.ne'
  fin_cases i <;>fin_cases j <;>norm_num [matrix,regularPart] <;>field_simp [w] <;>ring

theorem determinant {W:ℝ} (wp:0<W) (ρ μ ω:ℝ) (σ:ℂ):
    (matrix W ρ μ ω σ).det=rate ω*(W:ℂ)*regularPart W ρ ω σ:=by
  have w:((W:ℝ):ℂ)≠0:=ofReal_ne_zero.mpr wp.ne'
  norm_num [Matrix.det_fin_two,matrix,regularPart];field_simp [w] <;>ring

theorem conductivity_cleared {W ω:ℝ} (wp:0<W) (wn:ω≠0) (ρ:ℝ) (σ:ℂ):
    denominator W ρ ω (regularPart W ρ ω σ)=frequency ω*(W:ℂ)*σ:=by
  have w:((W:ℝ):ℂ)≠0:=ofReal_ne_zero.mpr wp.ne'
  have x:=frequency_rate wn
  calc denominator W ρ ω (regularPart W ρ ω σ) =
          (ρ:ℂ)^2+frequency ω*(W:ℂ)*σ-frequency ω*rate ω*(ρ:ℂ)^2:=by
            unfold denominator regularPart;field_simp [w] <;>ring
       _=_:=by rw [x];ring

theorem open_solution {M:Matrix Pair Pair ℂ} (hn:M 0 0≠0) (Z:ℂ):
    let E:= -voltageRatio M*Z
    M.mulVec ![E,Z] 0=0 ∧ M.mulVec ![E,Z] 1=thermalAtJZero M*Z ∧
      ∀e:ℂ,M.mulVec ![e,Z] 0=0→e=E := by
  dsimp only;unfold voltageRatio thermalAtJZero
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons]
  refine ⟨?_,?_,?_⟩
  · field_simp [hn] <;>ring
  · field_simp [hn] <;>ring
  · intro e h;field_simp [hn];linear_combination (norm:=ring) h

theorem finite_open_forms {W ω:ℝ} (wp:0<W) (wn:ω≠0) (ρ μ:ℝ) {σ:ℂ}
    (d:denominator W ρ ω (regularPart W ρ ω σ)≠0):
    let M:=matrix W ρ μ ω σ;let R:=regularPart W ρ ω σ;let y:=denominator W ρ ω R
    M 0 0≠0 ∧ thermalAtJZero M=(W:ℂ)^2*R/y ∧
      voltageRatio M=((ρ:ℂ)*((W:ℂ)-μ*ρ)-(μ:ℂ)*frequency ω*W*R)/y := by
  have F:=conductivity_cleared wp wn ρ σ;have s:σ≠0:=by
    intro hz;apply d;rw [F,hz,mul_zero]
  dsimp only;refine ⟨s,?_,?_⟩
  · have det:=determinant wp ρ μ ω σ
    calc thermalAtJZero (matrix W ρ μ ω σ)=(matrix W ρ μ ω σ).det/σ:=by
           unfold thermalAtJZero;norm_num [Matrix.det_fin_two,matrix];field_simp [s] <;>ring
         _=(W:ℂ)^2*regularPart W ρ ω σ/denominator W ρ ω (regularPart W ρ ω σ):=by
           rw [det];apply (div_eq_div_iff s d).mpr;rw [F]
           linear_combination (norm:=ring) (W:ℂ)^2*regularPart W ρ ω σ*σ*(frequency_rate wn)
  · unfold voltageRatio;norm_num [matrix]
    have N:(ρ:ℂ)*((W:ℂ)-μ*ρ)-(μ:ℂ)*frequency ω*W*regularPart W ρ ω σ =
        (ρ:ℂ)*W-(μ:ℂ)*denominator W ρ ω (regularPart W ρ ω σ):=by
      unfold denominator;ring
    apply (div_eq_div_iff s d).mpr;rw [N,F]
    linear_combination (norm:=ring) (ρ:ℂ)*(W:ℂ)*σ*(frequency_rate wn)

end AdS4CFT3.Planar.Hydro.FluidGravity.Thermoelectric
