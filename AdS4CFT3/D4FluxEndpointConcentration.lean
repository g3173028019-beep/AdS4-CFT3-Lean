import AdS4CFT3.D4FluxStringEndpointSections
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Exact endpoint concentration at finite monopole charge

For uniform round S² area the fractional cap coordinate u=(1+cos θ)/2
has flat measure du after integrating the azimuth. Normalize the actual
south/north highest-weight sections in this coordinate. A polar cap of
fraction f catches exactly 1−(1−f)^(M+1) of the north probability, so the
classical pole picture is an asymptotic claim, not a finite-charge delta
function. The angular first and second central moments are supplied. -/
noncomputable section
namespace AdS4CFT3.D4FluxEndpointConcentration
open MeasureTheory
open OneLoop.Frame OneLoop.MatrixModes
open D4FluxStringEndpointSections (zcoord north south)
def u (q:S3):ℝ:=(1+zcoord q)/2
def density (M:ℕ) (x:ℝ):ℝ:=((M:ℝ)+1)*x^M
theorem profiles (M:ℕ) (q:S3) :
    (M+1:ℝ)*Complex.normSq (north M q.val)=density M (u q) ∧
    (M+1:ℝ)*Complex.normSq (south M q.val)=density M (1-u q) := by
  rw [(D4FluxStringEndpointSections.densities M q).1,(D4FluxStringEndpointSections.densities M q).2]
  unfold density u;constructor
  · rfl
  · rw [show 1-(1+zcoord q)/2=(1-zcoord q)/2 by ring]
theorem unit_interval (q:S3):0≤u q ∧ u q≤1:=by
  have z:=D4FluxStringEndpointSections.zrange q;unfold u;constructor <;>linarith [z.1,z.2]
theorem cumulative (M:ℕ) (a:ℝ) : (∫x:ℝ in 0..a,density M x)=a^(M+1) := by
  simp only [density,intervalIntegral.integral_const_mul,integral_pow]
  rw [zero_pow (by omega : M+1≠0),sub_zero]
  have z:(M:ℝ)+1≠0:=by positivity
  push_cast;field_simp
theorem normalized (M:ℕ) : (∫x:ℝ in 0..1,density M x)=1:=by rw [cumulative,one_pow]
theorem cap (M:ℕ) (f:ℝ): (∫x:ℝ in (1-f)..1,density M x)=1-(1-f)^(M+1) := by
  have cf:Continuous (density M):=continuous_const.mul (continuous_id.pow _)
  have add:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (cf.intervalIntegrable 0 (1-f))
      (cf.intervalIntegrable (1-f) 1)
  rw [cumulative,normalized] at add;linarith
theorem cap_limit {f:ℝ} (hf:0<f) (h1:f≤1) :
    Filter.Tendsto (fun M:ℕ=>∫x:ℝ in (1-f)..1,density M x) Filter.atTop (nhds 1) := by
  simp_rw [cap,pow_succ]
  have p:Filter.Tendsto (fun M:ℕ=>(1-f)^M) Filter.atTop (nhds 0):=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (p.mul_const (1-f))
theorem raw_moment (M r:ℕ) :
    (∫x:ℝ in 0..1,x^r*density M x)=((M:ℝ)+1)/(M+r+1) := by
  have funs:(fun x:ℝ=>x^r*density M x)=fun x=>((M:ℝ)+1)*x^(M+r):=by
    funext x;unfold density;rw [pow_add];ring
  rw [funs,intervalIntegral.integral_const_mul,integral_pow]
  simp;ring
theorem mean (M:ℕ) :
    (∫x:ℝ in 0..1,(2*x-1)*density M x)=(M:ℝ)/(M+2) := by
  have eq:(fun x:ℝ=>(2*x-1)*density M x)=fun x=>2*(x^1*density M x)-density M x:=by funext x;ring
  have cd:Continuous (density M):=continuous_const.mul (continuous_id.pow _)
  have cx:Continuous (fun x:ℝ=>2*(x^1*density M x)):=by unfold density;fun_prop
  rw [eq,intervalIntegral.integral_sub (cx.intervalIntegrable ..) (cd.intervalIntegrable ..),
    intervalIntegral.integral_const_mul,raw_moment,normalized]
  push_cast;field_simp;ring
theorem angular_width (M:ℕ) :
    (∫x:ℝ in 0..1,(1-(2*x-1))*density M x)=2/((M:ℝ)+2) := by
  have eq:(fun x:ℝ=>(1-(2*x-1))*density M x)=fun x=>density M x-(2*x-1)*density M x:=by funext x;ring
  have cd:Continuous (density M):=continuous_const.mul (continuous_id.pow _)
  have ch:Continuous (fun x:ℝ=>(2*x-1)*density M x):=((continuous_const.mul continuous_id).sub continuous_const).mul cd
  rw [eq,intervalIntegral.integral_sub (cd.intervalIntegrable ..) (ch.intervalIntegrable ..),normalized,mean]
  field_simp;ring
theorem finite_spread (M:ℕ) : 0<(∫x:ℝ in 0..1,(1-(2*x-1))*density M x) := by
  rw [angular_width];positivity
theorem u_variance (M:ℕ) :
    (∫x:ℝ in 0..1,x^2*density M x)-(∫x:ℝ in 0..1,x^1*density M x)^2=
       ((M:ℝ)+1)/(((M:ℝ)+2)^2*((M:ℝ)+3)) := by
  rw [raw_moment,raw_moment];push_cast
  have H:(M:ℝ)+2≠0:=by positivity
  have G:(M:ℝ)+3≠0:=by positivity
  rw [show (M:ℝ)+2+1=M+3 by ring,show (M:ℝ)+1+1=M+2 by ring]
  field_simp;ring
end AdS4CFT3.D4FluxEndpointConcentration
#print axioms AdS4CFT3.D4FluxEndpointConcentration.cap_limit
#print axioms AdS4CFT3.D4FluxEndpointConcentration.angular_width
