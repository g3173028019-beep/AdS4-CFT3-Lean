import AdS4CFT3.MellinFlatReal
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
/-! # Highest nonanalytic Mellin symbol versus polynomial and digamma terms
After pulling back to a fixed Euclidean ray (-s)=u, lower homogeneous
degrees are polynomials in 1/u. All such terms, including the non-polynomial
digamma tail in the mixed diagram, vanish after leading rescaling. -/
namespace AdS4CFT3.MellinFlatSymbol
open Real Set Filter Asymptotics MellinFlatPoleMaster MellinFlatBranch
open scoped Topology Polynomial
noncomputable section
def psi (x:ℝ):=deriv (Real.log ∘ Real.Gamma) x
theorem slope_exact {x:ℝ}(hx:0<x):slope (Real.log ∘ Real.Gamma) x (x+1)=Real.log x:=by
  rw [slope_def_field];simp only [Function.comp_apply,Gamma_add_one hx.ne',log_mul hx.ne' (Gamma_pos_of_pos hx).ne'];ring
theorem psi_bounds {x:ℝ}(hx:0<x):Real.log x≤psi (x+1) ∧ psi (x+1)≤Real.log (x+1):=by
  have hy:0<x+1:=by linarith
  have d:DifferentiableAt ℝ (Real.log ∘ Real.Gamma) (x+1):=
    (Real.differentiableAt_log (Gamma_pos_of_pos hy).ne').comp _ (Real.differentiableAt_Gamma (fun m=>by linarith [Nat.cast_nonneg (α:=ℝ) m]))
  constructor
  · rw [←slope_exact hx];exact convexOn_log_Gamma.slope_le_deriv hx hy (by linarith) d
  · rw [←slope_exact hy];exact convexOn_log_Gamma.deriv_le_slope hy (show (x+1)+1∈Ioi (0:ℝ) from by change 0<(x+1)+1;linarith) (by linarith) d
theorem psi_sub:Tendsto (fun u:ℝ=>psi (u/2+1)/sqrt u) atTop (𝓝 0):=by
  have l:= (isLittleO_log_rpow_atTop (by norm_num:(0:ℝ)<1/2)).tendsto_div_nhds_zero
  refine squeeze_zero' (g:=fun u:ℝ=>Real.log u/sqrt u) ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with u hu
    have p:=psi_bounds (x:=u/2) (by linarith)
    exact div_nonneg ((log_nonneg (by linarith:1≤u/2)).trans p.1) (sqrt_nonneg _)
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with u hu
    have p:=psi_bounds (x:=u/2) (by linarith)
    exact div_le_div_of_nonneg_right (p.2.trans (Real.log_le_log (by linarith) (by linarith))) (sqrt_nonneg _)
  · simpa only [Real.sqrt_eq_rpow] using l
/-- Generic scale polynomial along a ray; its coefficients may depend
arbitrarily on the fixed angle, R-symmetry polarization, and contact choices. -/
def channel (k:ℕ)(top:ℝ)(P Q H:ℝ[X])(u:ℝ):=
  master (u/2)*(u^(k+1)*top+u^k*P.eval u⁻¹)+u^k*(Q.eval u⁻¹+psi (u/2+1)*H.eval u⁻¹)
theorem normalized {u:ℝ}(hu:0<u)(k:ℕ)(a:ℝ)(P Q H:ℝ[X]):
    channel k a P Q H u/(u^k*sqrt u)=
      (sqrt u*master (u/2))*a+(sqrt u*master (u/2))*u⁻¹*P.eval u⁻¹+
      (sqrt u)⁻¹*Q.eval u⁻¹+(psi (u/2+1)/sqrt u)*H.eval u⁻¹:=by
  unfold channel;rw [pow_succ];field_simp [hu.ne',(sqrt_pos.2 hu).ne']
  ring_nf;simp only [sq_sqrt hu.le];ring
theorem subleading (k:ℕ)(a:ℝ)(P Q H:ℝ[X]):
    Tendsto (fun u:ℝ=>channel k a P Q H u/(u^k*sqrt u)) atTop (𝓝 (sqrt 2*C*a)):=by
  have v:Tendsto (fun u:ℝ=>u⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have poly (T:ℝ[X]):Tendsto (fun u:ℝ=>T.eval u⁻¹) atTop (𝓝 (T.eval 0)):=T.continuous.continuousAt.tendsto.comp v
  have inv:Tendsto (fun u:ℝ=>(sqrt u)⁻¹) atTop (𝓝 0):=Real.tendsto_sqrt_atTop.inv_tendsto_atTop
  have m:=MellinFlatReal.mellin_ray
  have t:=(((m.mul_const a).add ((m.mul v).mul (poly P))).add (inv.mul (poly Q))).add (psi_sub.mul (poly H))
  apply Filter.Tendsto.congr' (f₁:=fun u:ℝ=>(sqrt u*master (u/2))*a+(sqrt u*master (u/2))*u⁻¹*P.eval u⁻¹+
      (sqrt u)⁻¹*Q.eval u⁻¹+(psi (u/2+1)/sqrt u)*H.eval u⁻¹) _ (by simpa using t)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu;exact (normalized hu k a P Q H).symm
/-- Homogeneous polarizations from the ancillary's eleven s-channel terms in
each sector, grouped into six angular polynomials (multiplicities 2,2,2,2,1,2).
These are just their top symbols, not a republication of the full amplitude. -/
def tensor11 (s t a b:ℝ):=
  2*(s^4+10*s^3*t+45*s^2*t^2+70*s*t^3+35*t^4)/70-
  2*s*(s+2*t)*(a-b)*(s^2+5*s*t+5*t^2)/10+
  2*s^2*(s^2+6*s*t+6*t^2)*(4*a+4*b-1)/36-
  2*s^3*(s+2*t)*(a-b)*(5*a+5*b-2)/20+
  s^4*(15*a^2+60*a*b-10*a+15*b^2-10*b+1)/90+
  2*s^2*(s^2+3*s*t+3*t^2)*(21*a^2-42*a*b-7*a+21*b^2-7*b+1)/126
def Pflat (s t a b:ℝ):=t*(-a*s+s+t)+s*b*(s+t)
theorem factor (s t a b:ℝ):tensor11 s t a b=Pflat s t a b^2:=by unfold tensor11 Pflat;ring
theorem homogeneous (r s t a b:ℝ):Pflat (r*s) (r*t) a b=r^2*Pflat s t a b:=by unfold Pflat;ring
#print axioms psi_bounds
#print axioms subleading
#print axioms factor
end
end AdS4CFT3.MellinFlatSymbol
