import AdS4CFT3.DiskQESCovariantArea
import AdS4CFT3.DiskQESQuadraticVariation

/-!
# Indefinite HRT Jacobi form and null polarizations

The signed second area variation is extracted from the real induced
Gram determinant with a legitimately spacelike small-parameter
neighborhood. No branch of a complex square root is used.
The spatial Jacobi quadratic form enters with a plus sign, the
temporal one with a minus sign; the orientation and the relative
normalization follow from the Poincaré metric. Thus quantum
extremization is a saddle, not minimization in both normal directions.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Covariant
open AnnularRT AnnularHRT

def smoothResponse (t h p q a b η : ℝ) := K t p q-redshift (η*h)*K t a b-
  η^2*redshift (η*h)*(minor p q a b)^2
def signedArea (t u h τ φ p q a b η : ℝ) :=
  surfaceArea t u (η*h) (η*τ) φ (η*p) (η*q) (η*a) (η*b)
def signedDensity (t p q a b : ℝ) := quadratic t p q-quadratic t a b

theorem scaled_determinant (t h p q a b η : ℝ) :
    determinant t (η*h) (η*p) (η*q) (η*a) (η*b)=1+η^2*smoothResponse t h p q a b η := by
  unfold determinant smoothResponse K minor; ring

theorem smooth_response (t h p q a b : ℝ) : Continuous (smoothResponse t h p q a b) := by
  unfold smoothResponse redshift; fun_prop

theorem response_zero (t h p q a b : ℝ) : smoothResponse t h p q a b 0=K t p q-K t a b := by
  simp [smoothResponse,redshift]

theorem graph_spacelike_near (t h p q a b : ℝ) : ∀ᶠ η in 𝓝 (0:ℝ),0<determinant t (η*h) (η*p) (η*q) (η*a) (η*b) := by
  have C:=(continuous_const (y:=(1:ℝ))).add ((continuous_id.pow 2).mul (smooth_response t h p q a b))
  have Z : (0:ℝ)<1+0^2*smoothResponse t h p q a b 0 := by norm_num
  filter_upwards [C.continuousAt.eventually (Ioi_mem_nhds Z)] with η H
  rwa [scaled_determinant]

theorem rationalized {t η : ℝ} (I : t∈Ioo (0:ℝ) 1) (E : η≠0) (u h τ φ p q a b : ℝ)
    (space : 0≤1+η^2*smoothResponse t h p q a b η) :
    (signedArea t u h τ φ p q a b η-1/t^2)/η^2=
      smoothResponse t h p q a b η/((sqrt (1+η^2*smoothResponse t h p q a b η)+1)*t^2) := by
  let z:=smoothResponse t h p q a b η
  have P : 0≤determinant t (η*h) (η*p) (η*q) (η*a) (η*b) := (scaled_determinant ..) ▸ space
  unfold signedArea; rw [true_area I _ _ _ _ _ _ _ _ P,scaled_determinant]
  change (sqrt (1+η^2*z)/t^2-1/t^2)/η^2=z/((sqrt (1+η^2*z)+1)*t^2)
  have pos : 0<sqrt (1+η^2*z)+1 := by positivity
  have K:=sq_sqrt space
  field_simp [I.1.ne',E,pos.ne']; change (sqrt (1+η^2*z))^2=1+η^2*z at K
  nlinarith only [K]

theorem signed_density_eq {t : ℝ} (I : t∈Ioo (0:ℝ) 1) (p q a b : ℝ) :
    signedDensity t p q a b=(K t p q-K t a b)/(2*t^2) := by
  unfold signedDensity quadratic radialWeight angularWeight K
  field_simp [I.1.ne',(ang_pos I).ne'] <;> ring

theorem geometric_HRT_hessian {t : ℝ} (I : t∈Ioo (0:ℝ) 1) (u h τ φ p q a b : ℝ) :
    Tendsto (fun η=>(signedArea t u h τ φ p q a b η-1/t^2)/η^2) (𝓝[≠] (0:ℝ)) (𝓝 (signedDensity t p q a b)) := by
  let Z:=smoothResponse t h p q a b
  let f:=fun η:ℝ=>Z η/((sqrt (1+η^2*Z η)+1)*t^2)
  have V : Continuous Z:=smooth_response t h p q a b
  have C : ContinuousAt f 0 := by unfold f; fun_prop (disch:=simp [I.1.ne'])
  have val : f 0=signedDensity t p q a b := by
    unfold f Z; rw [response_zero,signed_density_eq I]; norm_num
  rw [←val]; apply C.continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin,(graph_spacelike_near t h p q a b).filter_mono nhdsWithin_le_nhds] with η (E:η≠0) H
  exact (rationalized I E u h τ φ p q a b ((scaled_determinant ..) ▸ H.le)).symm

theorem nontrivial_time_negative {t : ℝ} (I : t∈Ioo (0:ℝ) 1) {a b : ℝ} (nz : a≠0 ∨ b≠0) :
    signedDensity t 0 0 a b<0 := by
  rw [signed_density_eq I]; have G:=ang_pos I
  have Q : 0<K t a b := by
    unfold K; rcases nz with A|B
    · exact add_pos_of_pos_of_nonneg (mul_pos G (sq_pos_of_ne_zero A)) (div_nonneg (sq_nonneg _) G.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg G.le (sq_nonneg _)) (div_pos (sq_pos_of_ne_zero B) G)
  simp only [K,zero_pow two_ne_zero,mul_zero,zero_div,add_zero,zero_sub] at *
  exact div_neg_of_neg_of_pos (neg_neg_of_pos Q) (mul_pos two_pos (sq_pos_of_pos I.1))

theorem null_Hessian (t p q σ : ℝ) (unit : σ^2=1) : signedDensity t p q (σ*p) (σ*q)=0 := by
  unfold signedDensity quadratic; rw [mul_pow,mul_pow,unit]; ring

#print axioms geometric_HRT_hessian
#print axioms null_Hessian
end AdS4CFT3.DiskQES.Covariant
