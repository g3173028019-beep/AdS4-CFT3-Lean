import AdS4CFT3.ThermalHairPolarConstraintJacobiLift
import AdS4CFT3.ThermalHairPolarPhysicalAxis

/-!
# Actual compact hyperbolic backgrounds have no Schur zero for Re z≥0

The real radial enthalpy L=r²Z/2−rS has L'=D>0 and strictly positive
nonextremal horizon limit R²k/2. Thus Z>0 and rZ−2S>0 on the entire
exterior. The physical Schur denominator is a quadratic in the growth
frequency with three strictly positive real coefficients, including
the scalar-gradient correction for γ≥0. Its real part alone need not
be positive; use its imaginary equation first. The result concerns the
local reconstruction chart, never the holographic source determinant.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.ConstraintLift
open Set Filter Complex
open scoped Topology

def enthalpy (Z s : ℝ→ℝ) (r : ℝ) :=r^2*Z r/2-r*s r

theorem enthalpy_jet {R : ℝ} {d s Z p b : ℝ→ℝ} (G : Background R (reField d) (reField s) (reField Z) (reField p) (reField b))
    {r : ℝ} (e : R<r) : HasDerivAt (enthalpy Z s) (d r) r :=by
  have j:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (G.enthalpy r e)
  have eq:(fun t : ℝ=>Complex.reCLM ((t:ℂ)^2*reField Z t/2-(t:ℂ)*reField s t))=enthalpy Z s:=by
    funext t;change (((t:ℂ)^2*(Z t:ℂ)/2-(t:ℂ)*(s t:ℂ)):ℂ).re=_
    norm_num [enthalpy,Complex.sub_re,Complex.div_ofNat_re,Complex.mul_re,Complex.mul_im,pow_two]
  change HasDerivAt (fun t : ℝ=>Complex.reCLM ((t:ℂ)^2*reField Z t/2-(t:ℂ)*reField s t)) (d r) r at j
  rwa [eq] at j

theorem enthalpy_from_horizon {R k : ℝ} {d s Z p b : ℝ→ℝ}
    (G : Background R (reField d) (reField s) (reField Z) (reField p) (reField b))
    (kp : 0<k) (dp : ∀r,R<r → 0<d r) (s₀ : Tendsto s (𝓝[>]R) (𝓝 0)) (z₀ : Tendsto Z (𝓝[>]R) (𝓝 k)) :
    ∀r,R<r → 0<enthalpy Z s r :=by
  have r0:Tendsto (fun r : ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have lim:Tendsto (enthalpy Z s) (𝓝[>]R) (𝓝 (R^2*k/2)):=by
    change Tendsto (fun r=>r^2*Z r/2-r*s r) _ _
    simpa only [mul_zero,sub_zero] using ((((r0.pow 2).mul z₀).div_const 2).sub (r0.mul s₀))
  have mono:MonotoneOn (enthalpy Z s) (Ioi R):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi R)
    · exact fun r e=>(enthalpy_jet G e).continuousAt.continuousWithinAt
    · exact fun r e=>(enthalpy_jet G (interior_subset e)).differentiableAt.differentiableWithinAt
    · intro r e;rw [(enthalpy_jet G (interior_subset e)).deriv];exact (dp r (interior_subset e)).le
  intro r er
  have h:0<R^2*k/2:=div_pos (mul_pos (sq_pos_of_pos G.radius) kp) (by norm_num)
  apply h.trans_le
  apply le_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsGT er] with t et using mono et.1 er et.2.le

theorem positive_quadratic {a b c : ℝ} (A : 0<a) (B : 0<b) (C : 0<c) {z : ℂ} (half : 0≤z.re) :
    (a:ℂ)*z^2+(b:ℂ)*z+(c:ℂ)≠0 :=by
  intro h
  have i:=congrArg Complex.im h;have rr:=congrArg Complex.re h
  simp only [pow_two,Complex.add_im,Complex.mul_im,Complex.mul_re,ofReal_re,ofReal_im,zero_im,zero_mul,add_zero] at i
  have im:z.im=0:=by
    apply (mul_eq_zero.mp (show (2*a*z.re+b)*z.im=0 from by linear_combination (norm:=ring) i)).resolve_left
    exact (add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (by norm_num) A.le) half) B).ne'
  simp only [pow_two,Complex.add_re,Complex.mul_re,Complex.mul_im,ofReal_re,ofReal_im,zero_re,im,zero_mul,mul_zero,sub_zero,add_zero] at rr
  nlinarith [mul_nonneg A.le (sq_nonneg z.re),mul_nonneg B.le half]

theorem gap_positive_sector {r d s Z p γ lam : ℝ} (rp : 0<r) (dp : 0<d) (sp : 0<s)
    (energy : 0<r^2*Z/2-r*s) (gp : 0≤γ) (lp : 0<lam) {z : ℂ} (hz : 0≤z.re) :
    0<Z ∧ gap r d s Z p γ lam z≠0 :=by
  have Zp:0<Z:=by by_contra! n;nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) n,mul_pos rp sp]
  let a:=2/r;let b:=(r*Z-2*s+lam*d)/r^2+2*γ*s*p^2;let c:=lam*d*Z/(2*r^2)
  have e:r*Z-2*s>0:=by
    apply pos_of_mul_pos_right (a:=r) _ rp.le
    nlinarith
  have b₀:0<(r*Z-2*s+lam*d)/r^2:=div_pos (add_pos e (mul_pos lp dp)) (sq_pos_of_pos rp)
  have bp:0<b:=add_pos_of_pos_of_nonneg b₀ (by positivity)
  have cp:0<c:=div_pos (mul_pos (mul_pos lp dp) Zp) (mul_pos (by norm_num) (sq_pos_of_pos rp))
  refine ⟨Zp,?_⟩
  have eq:gap r d s Z p γ lam z=(a:ℂ)*z^2+(b:ℂ)*z+(c:ℂ):=by
    dsimp [gap,a,b,c];push_cast;field_simp [ofReal_ne_zero.mpr rp.ne'] <;> ring
  rw [eq];exact positive_quadratic (div_pos (by norm_num) rp) bp cp hz

#print axioms enthalpy_from_horizon
#print axioms gap_positive_sector
end AdS4CFT3.Scalar.Thermal.Polar.Flux.ConstraintLift
