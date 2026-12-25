import AdS4CFT3.PlanarVolterraEquation
import AdS4CFT3.PlanarTransportLimit
import AdS4CFT3.PlanarOptical
/-! # Retarded boundary conductivity of the interacting charged planar brane
A nonzero radial shear is reconstructed at *zero boundary metric source*.
The boundary ratio of actual Maxwell momentum to boundary electric field is
evaluated before taking ω→0. The translation pole is separate from the regular
conductivity; no finite total DC conductivity is asserted in the clean state. -/
noncomputable section
namespace AdS4CFT3.Planar.DC
open Complex Real Filter Set MeasureTheory
open scoped Topology
lemma psiC{a:ℝ}(ha:0≤a)(ht:a<3)(ω:ℝ):Continuous (psi ha ht ω):=
  (show Continuous (zeroMode a) by unfold zeroMode;fun_prop).ofReal.mul (liftC _)
def grav{a:ℝ}(ha:0≤a)(ht:a<3)(μ ω u:ℝ):=∫t in 0..u,(μ*t^2:ℝ)*psi ha ht ω t
lemma gravD{a:ℝ}(ha:0≤a)(ht:a<3)(μ ω u:ℝ):HasDerivAt (grav ha ht μ ω) ((μ*u^2:ℝ)*psi ha ht ω u) u:=by
  have c:Continuous (fun t:ℝ=>((μ*t^2:ℝ):ℂ)*psi ha ht ω t):=(show Continuous (fun t:ℝ=>(μ*t^2:ℝ)) by fun_prop).ofReal.mul (psiC ha ht ω)
  exact (c.integral_hasStrictDerivAt 0 u).hasDerivAt
theorem actual_coupled{a μ ω u:ℝ}(ha:0≤a)(ht:a<3)(q:μ^2=4*a)(w:ω≠0)(hw:abs ω<radius a)(hu:u∈Ioo (0:ℝ) 1):
    (deriv (fun t=>(f a t:ℂ)*deriv (psi ha ht ω) t) u+2*I*ω*deriv (psi ha ht ω) u-(μ:ℂ)*deriv (grav ha ht μ ω) u=0) ∧
    (-I*(ω:ℂ))*(deriv (grav ha ht μ ω) u/(u:ℂ)^2)=(μ:ℂ)*((-I*ω)*psi ha ht ω u):=by
  apply (Mix.coupled (ω:=(ω:ℂ)) (μ:=(μ:ℂ)) hu.1.ne' (by exact_mod_cast w) (by exact_mod_cast q) _ _).mpr
  refine ⟨?_,?_⟩
  · rw [Mix.radial,(solves ha ht hw hu).deriv];ring
  · rw [(gravD ha ht μ ω u).deriv];push_cast;ring
lemma phase_uv{a:ℝ}(ht:a<3)(ω:ℝ):Tendsto (phase a ω) (𝓝[>] 0) (𝓝 1):=by
  have d:ContinuousAt (fun t:ℝ=>Complex.exp ((2*ω*depth a t:ℝ)*I)) 0:=by
    have c:ContinuousAt (fun t:ℝ=>2*ω*depth a t) 0:=continuousAt_const.mul (depthD ht le_rfl zero_lt_one).continuousAt
    exact (c.ofReal.mul continuousAt_const).cexp
  have s:=d.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0));simp only [depth,intervalIntegral.integral_same,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero] at s
  apply s.congr';filter_upwards [left_end] with t h using (if_pos (show t∈Ico (0:ℝ) 1 from ⟨h.1.le,h.2⟩):phase a ω t=_).symm
def density{a:ℝ}(ha:0≤a)(ht:a<3)(μ ω u:ℝ):=(f a u:ℂ)*deriv (psi ha ht ω) u+I*ω*psi ha ht ω u-(μ:ℂ)*grav ha ht μ ω u
def J0{a:ℝ}(ha:0≤a)(ht:a<3)(ω:ℝ):= -(b a:ℂ)*source ha ht ω+2*I*ω*tail a ω (mode ha ht ω) 0+I*ω*source ha ht ω
lemma boundary_flux{a ω:ℝ}(ha:0≤a)(ht:a<3)(hw:abs ω<radius a)(μ:ℝ):
    Tendsto (density ha ht μ ω) (𝓝[>] 0) (𝓝 (J0 ha ht ω)):=by
  let Y:=mode ha ht ω
  have cast:Tendsto (fun x:ℝ=>(x:ℂ)) (𝓝 (1:ℝ)) (𝓝 (1:ℂ)):=by rw [←Complex.ofReal_one];exact Complex.continuous_ofReal.continuousAt.tendsto
  have z:Tendsto (fun t:ℝ=>(zeroMode a t:ℂ)) (𝓝[>] 0) (𝓝 1):=cast.comp (by simpa only [mode0] using (zD a 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
  have F:Tendsto (fun t:ℝ=>(f a t:ℂ)) (𝓝[>] 0) (𝓝 1):=cast.comp (by simpa only [f0] using (fD a 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
  have u:Tendsto (reducedMode ha ht ω) (𝓝[>] 0) (𝓝 (source ha ht ω)):=(liftC Y).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have d:Tendsto (tail a ω Y) (𝓝[>] 0) (𝓝 (tail a ω Y 0)):=(tail_cont ha ht ω Y).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have g:Tendsto (grav ha ht μ ω) (𝓝[>] 0) (𝓝 0):=by simpa [grav] using (gravD ha ht μ ω 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have gy:=(d.const_mul (2*I*ω)).div (phase_uv ht ω) one_ne_zero
  have j:=((F.mul_const (-(b a:ℂ))).mul u).add (gy.div z one_ne_zero)
  have l:=(j.add ((z.mul u).const_mul (I*ω))).sub (g.const_mul (μ:ℂ))
  simp only [one_mul,div_one,mul_zero,sub_zero] at l
  apply l.congr';filter_upwards [left_end] with t hh
  unfold density;rw [psi_flux ha ht hw hh,flux_value ha ht hw hh];rfl
def optical{a:ℝ}(ha:0≤a)(ht:a<3)(g ω:ℝ):= ((g:ℂ)^2)⁻¹*(I*(b a:ℂ)/ω+absorb ha ht ω)
lemma kubo_value{a ω g:ℝ}(ha:0≤a)(ht:a<3)(hw:abs ω<radius a)(w:ω≠0):
    ((g:ℂ)^2)⁻¹*J0 ha ht ω/(I*ω*source ha ht ω)=optical ha ht g ω:=by
  unfold J0 optical absorb
  have wc:(ω:ℂ)≠0:=by exact_mod_cast w
  field_simp [boundary_nonzero ha ht hw,wc,Complex.I_ne_zero]
  linear_combination (norm:=ring) (-(b a:ℂ)*source ha ht ω*((g:ℂ)^2)⁻¹)*Complex.I_sq
theorem Kubo_actual{a ω g:ℝ}(ha:0≤a)(ht:a<3)(hw:abs ω<radius a)(w:ω≠0)(μ:ℝ):
    Tendsto (fun u:ℝ=>((g:ℂ)^2)⁻¹*density ha ht μ ω u/(I*ω*source ha ht ω)) (𝓝[>] 0) (𝓝 (optical ha ht g ω)):=by
  rw [←kubo_value ha ht hw w];exact ((boundary_flux ha ht hw μ).const_mul (((g:ℂ)^2)⁻¹)).div_const _
theorem pole_subtracted{a μ g:ℝ}(ha:0≤a)(ht:a<3)(q:μ^2=4*a):
    Tendsto (fun ω:ℝ=>optical ha ht g ω-I*((μ:ℂ)^2/((g:ℂ)^2*enthalpy a))/ω) (𝓝[≠] 0)
      (𝓝 ((((entropy*temp a/enthalpy a)^2/g^2:ℝ):ℂ))) :=by
  obtain ⟨_,bq,hq⟩:=thermodynamics ha q
  have b':(b a:ℂ)=(μ:ℂ)^2/(enthalpy a:ℂ):=by exact_mod_cast bq
  rw [←hq];have l:=(regular_limit ha ht).const_mul (((g:ℂ)^2)⁻¹)
  have e:((g:ℂ)^2)⁻¹*(h a:ℂ)^2=(((h a)^2/g^2:ℝ):ℂ):=by push_cast;ring
  rw [e] at l
  apply (l.mono_left nhdsWithin_le_nhds).congr;intro ω;unfold optical;rw [b'];ring
end AdS4CFT3.Planar.DC
