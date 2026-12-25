import AdS4CFT3.TwistedSaddle
import AdS4CFT3.Gravity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! # Magnetic STU black hole: horizon sections, magnetic charges, and area
We start on the gravity side from the standard analytic magnetic STU ansatz,
not from a boundary index or an area formula in the charges. In units of the
asymptotic AdS radius, its blackening factor has a double zero; the pulled-back
sphere area is calculated from its actual coordinate determinant.
Physical source: Benini–Hristov–Zaffaroni, arXiv:1511.04085v2, §3. -/
noncomputable section
namespace AdS4CFT3.Twisted
open Charges MeasureTheory Filter Matrix
open scoped Topology
def squares (β:Charges):ℝ:=β.a^2+β.b^2+β.c^2+β.d^2
def rhSquared (β:Charges):ℝ:=4*squares β-1/2
def magnetic (β:Charges):Charges:=
  ⟨16*β.a^2-rhSquared β,16*β.b^2-rhSquared β,16*β.c^2-rhSquared β,16*β.d^2-rhSquared β⟩
def sections (β:Charges)(r:ℝ):Charges:=
  ⟨1/4-β.a/r,1/4-β.b/r,1/4-β.c/r,1/4-β.d/r⟩
theorem magnetic_twist (β:Charges):(magnetic β).sum=2:=by unfold magnetic rhSquared squares sum;ring
theorem section_one {β:Charges}(hβ:β.sum=0){r:ℝ}(hr:r≠0):(sections β r).sum=1:=by
  unfold sum at hβ;unfold sections sum;field_simp [hr];linarith
def quadCharge (r x:ℝ):ℝ:=8*r^2*x*(2*x-1)
def Attractor (r:ℝ)(X n:Charges):Prop:=
  n.a=quadCharge r X.a ∧ n.b=quadCharge r X.b ∧ n.c=quadCharge r X.c ∧ n.d=quadCharge r X.d
theorem magnetic_attractor (β:Charges){r:ℝ}(hr:0<r)(hh:r^2=rhSquared β):
    Attractor r (sections β r) (magnetic β) := by
  simp only [Attractor,sections,magnetic,quadCharge,←hh]
  refine ⟨?_,?_,?_,?_⟩ <;>field_simp [hr.ne'] <;>ring
/-- Blackening factor in g=1/√2 units before the regular Kähler warp. -/
def blackening (rh r:ℝ):ℝ:=(r-rh^2/r)/Real.sqrt 2
theorem throat_scale {r:ℝ}(hr:0<r):Tendsto
    (fun ε:ℝ=>blackening r (r+ε)/ε) (𝓝[>] 0) (𝓝 (Real.sqrt 2)):=by
  have h:ContinuousAt (fun e:ℝ=>(2*r+e)/((r+e)*Real.sqrt 2)) 0:=by
    fun_prop (disch:=first | positivity | simpa using hr.ne')
  have h':=h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  have H0:(2*r+0)/((r+0)*Real.sqrt 2)=Real.sqrt 2:=by
    simp only [add_zero];apply (div_eq_iff (mul_ne_zero hr.ne' (by positivity))).2
    calc 2*r=r*(Real.sqrt 2)^2:=by rw [Real.sq_sqrt (by norm_num:(0:ℝ)≤2)];ring
         _=_:=by ring
  rw [H0] at h';apply h'.congr'
  filter_upwards [self_mem_nhdsWithin] with ε he
  change 0<ε at he;unfold blackening
  field_simp [he.ne',(add_pos hr he).ne',show Real.sqrt (2:ℝ)≠0 by positivity] <;>ring
def kahler (X:Charges):ℝ:=8*Real.sqrt X.prod
def horizonScale (Lads rh:ℝ)(X:Charges):ℝ:=2*Lads^2*kahler X*rh^2
def angularMetric (s θ:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![s,0;0,s*(Real.sin θ)^2]
def sphereArea (s:ℝ):ℝ:=∫_φ in (0:ℝ)..2*Real.pi,∫θ in (0:ℝ)..Real.pi,
  Real.sqrt (angularMetric s θ).det
theorem sphere_area {s:ℝ}(hs:0≤s):sphereArea s=4*Real.pi*s := by
  have hh (θ:ℝ)(hθ:θ∈Set.uIcc (0:ℝ) Real.pi):Real.sqrt (angularMetric s θ).det=s*Real.sin θ:=by
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    have hd:(angularMetric s θ).det=(s*Real.sin θ)^2:=by simp [angularMetric,Matrix.det_fin_two];ring
    rw [hd,Real.sqrt_sq (mul_nonneg hs (Real.sin_nonneg_of_mem_Icc hθ))]
  unfold sphereArea
  rw [intervalIntegral.integral_congr hh,intervalIntegral.integral_const_mul,
    integral_sin,Real.cos_zero,Real.cos_pi]
  simp [intervalIntegral.integral_const];ring
def entropy (G Lads rh:ℝ)(X:Charges):ℝ:=sphereArea (horizonScale Lads rh X)/(4*G)
theorem horizon_entropy (G Lads rh:ℝ)(X:Charges):entropy G Lads rh X=
    16*Real.pi*Lads^2/G*rh^2*Real.sqrt X.prod := by
  unfold entropy
  rw [sphere_area (s:=horizonScale Lads rh X) (by unfold horizonScale kahler;positivity)]
  unfold horizonScale kahler;ring
/-- Flux integral of the actual background two-form on S², normalizing the
four integer twist charges of the field theory. -/
theorem magnetic_flux (n:ℝ):
    (∫_φ in (0:ℝ)..2*Real.pi,∫ θ in (0:ℝ)..Real.pi,(-n/Real.sqrt 2)*Real.sin θ)=
      -4*Real.pi*n/Real.sqrt 2:=by
  rw [intervalIntegral.integral_const_mul,integral_sin,Real.cos_zero,Real.cos_pi]
  simp [intervalIntegral.integral_const];ring
#print axioms throat_scale
#print axioms magnetic_attractor
#print axioms horizon_entropy
end AdS4CFT3.Twisted
