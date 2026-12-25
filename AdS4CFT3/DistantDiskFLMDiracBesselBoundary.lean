import AdS4CFT3.DistantDiskFLMDiracBesselSchlafli
import AdS4CFT3.DistantDiskFLMDiracBesselUniqueness

/-!
# General-mass chiral UV source and alternate quantization window

The convergent real-order bulk Dirac solution has standard source
coefficient determined by ν_+=m+1/2. When −1/2<m<1/2 both chiral
powers have finite independent coefficients, and their ratio gives
the exact source-normalized response (Γ ratio) for either choice
of quantization. Half-integer degeneracies at the closed endpoints
are excluded since their logarithmic counterterms are distinct.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.DiracBessel
open DiracRadial (Pair)

def amplitude (ν p : ℝ) := 2^(ν-1)*Gamma ν/p^ν
def source (p m : ℝ) := -amplitude (m+1/2) p
def response (p m : ℝ) := amplitude (1/2-m) p

theorem amplitude_positive {p ν : ℝ} (P : 0<p) (N : 0<ν) : 0<amplitude ν p := by
  unfold amplitude; exact div_pos (mul_pos (rpow_pos_of_pos zero_lt_two _) (Gamma_pos_of_pos N)) (rpow_pos_of_pos P _)

theorem scaled_UV {ν p : ℝ} (N : 0<ν) (P : 0<p) :
    Tendsto (fun z:ℝ=>z^ν*bessel ν (p*z)) (𝓝[>] (0:ℝ)) (𝓝 (amplitude ν p)) := by
  have V : Tendsto (fun z:ℝ=>p*z) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have J : Continuous (fun z:ℝ=>p*z):=continuous_const.mul continuous_id
      simpa using J.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ))
    · filter_upwards [self_mem_nhdsWithin] with z (Z:0<z); exact mul_pos P Z
  have H:=((UV_coefficient N).comp V).div_const (p^ν)
  apply H.congr'; filter_upwards [self_mem_nhdsWithin] with z (Z:0<z)
  simp only [Function.comp_apply]; rw [mul_rpow P.le Z.le]; field_simp [(rpow_pos_of_pos P ν).ne']

theorem physical_source {p m : ℝ} (P : 0<p) (N : -1/2<m) :
    Tendsto (fun z:ℝ=>z^m*(spinor p m).g z) (𝓝[>] (0:ℝ)) (𝓝 (source p m)) := by
  have H:=(scaled_UV (show 0<m+1/2 by linarith only [N]) P).neg
  apply H.congr'; filter_upwards [self_mem_nhdsWithin] with z (Z:0<z)
  unfold spinor; dsimp only
  rw [mul_neg,←mul_assoc,←rpow_add Z]

theorem physical_response {p m : ℝ} (P : 0<p) (N : m<1/2) :
    Tendsto (fun z:ℝ=>z^(-m)*(spinor p m).f z) (𝓝[>] (0:ℝ)) (𝓝 (response p m)) := by
  have H:=scaled_UV (show 0<1/2-m by linarith only [N]) P
  apply H.congr'; filter_upwards [self_mem_nhdsWithin] with z (Z:0<z)
  have E (x : ℝ) : bessel (1/2-m) x=bessel (m-1/2) x := by
    unfold bessel; apply setIntegral_congr_fun measurableSet_Ioi; intro t _
    unfold integrand; rw [show (1/2-m)*t= -((m-1/2)*t) by ring,cosh_neg]
  rw [E]; unfold spinor; dsimp; rw [←mul_assoc,←rpow_add Z]; ring

def standardCoefficient (p m : ℝ) := response p m/source p m
def alternateCoefficient (p m : ℝ) := source p m/response p m

theorem standard_gamma_ratio {p m : ℝ} (P : 0<p) (M : -1/2<m) (U : m<1/2) :
    standardCoefficient p m= -(2^(-2*m))*p^(2*m)*Gamma (1/2-m)/Gamma (1/2+m) := by
  unfold standardCoefficient response source amplitude
  have A : 0<Gamma (m+1/2):=Gamma_pos_of_pos (by linarith only [M])
  have E : (2:ℝ)^(1/2-m-1)=2^(-2*m)*2^(m+1/2-1) := by rw [←rpow_add zero_lt_two]; congr 1; ring
  have F : p^(m+1/2)=p^(2*m)*p^(1/2-m) := by rw [←rpow_add P]; congr 1; ring
  rw [show 1/2+m=m+1/2 by ring,E]
  field_simp [(rpow_pos_of_pos P _).ne',(rpow_pos_of_pos zero_lt_two _).ne',A.ne']
  have F1 : p^((2*m+1)/2)=p^((1-2*m)/2)*p^(2*m) := by rw [←rpow_add P]; congr 1; ring
  rw [F1]; ring

theorem inverse_quantization {p m : ℝ} (P : 0<p) (M : -1/2<m) (U : m<1/2) :
    standardCoefficient p m*alternateCoefficient p m=1 := by
  have A : source p m≠0 := neg_ne_zero.mpr (amplitude_positive P (by linarith only [M])).ne'
  have B : response p m≠0:= (amplitude_positive P (by linarith only [U])).ne'
  unfold standardCoefficient alternateCoefficient; field_simp [A,B]

theorem fixed_source {p m s : ℝ} (P : 0<p) (M : -1/2<m) (U : m<1/2) {Y : Pair}
    (H : DiracRadial.Solution p m Y) (F : Tendsto Y.f atTop (𝓝 0)) (G : Tendsto Y.g atTop (𝓝 0))
    (S : Tendsto (fun z:ℝ=>z^m*Y.g z) (𝓝[>] (0:ℝ)) (𝓝 s)) :
    Tendsto (fun z:ℝ=>z^(-m)*Y.f z) (𝓝[>] (0:ℝ)) (𝓝 (s*standardCoefficient p m)) := by
  obtain ⟨a,A⟩:=unique_regular P H F G
  have T:=(physical_source P M).const_mul a
  have J : Tendsto (fun z:ℝ=>z^m*Y.g z) (𝓝[>] (0:ℝ)) (𝓝 (a*source p m)) := by
    apply T.congr'; filter_upwards [self_mem_nhdsWithin] with z (Z:0<z); rw [(A z Z).2]; ring
  have S0 : source p m≠0:=neg_ne_zero.mpr (amplitude_positive P (by linarith only [M])).ne'
  have E : a=s/source p m:=(eq_div_iff S0).mpr (tendsto_nhds_unique J S)
  have D:=(physical_response P U).const_mul a; rw [E,show s/source p m*response p m=s*standardCoefficient p m by unfold standardCoefficient; ring] at D
  apply D.congr'; filter_upwards [self_mem_nhdsWithin] with z (Z:0<z); rw [(A z Z).1,E]; ring

#print axioms physical_source
#print axioms standard_gamma_ratio
#print axioms fixed_source
end AdS4CFT3.DistantDiskFLM.DiracBessel
