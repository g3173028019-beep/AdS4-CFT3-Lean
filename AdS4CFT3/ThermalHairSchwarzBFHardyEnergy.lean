import AdS4CFT3.ThermalHairSchwarzBFHardyShift

/-!
# Modified canonical current and physical endpoint control

The correction is Re(z) C |u|², with C=(f/r)h. No modified endpoint
condition is imposed: C itself vanishes at the actual nonextremal
horizon and at the conformal boundary. The modified current derivative
is the sum of two strictly weighted squares for λ≥1/2. This is the
growth-exponent identity rather than a positivity argument at real ω.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz.BF.Hardy
open Set Filter Complex
open scoped Topology ComplexConjugate

theorem compact_speed {x : ℝ} (xn : x≠0) (xe : x≠1) (k : ℝ) :
    dimC k x=x⁻¹^2*(1/3-x⁻¹^2-k*x⁻¹^3)/(2*(1-x⁻¹)) :=by
  have n:x-1≠0:=sub_ne_zero.mpr xe
  have y:1-x⁻¹=(x-1)/x:=by field_simp [xn]
  rw [y];dsimp [dimC,dimF];field_simp [xn,n] <;> ring

theorem correction_boundary {e R : ℝ} (ep : 0<e) (crit : 3*e^2=1) (hot : e<R) :
    Tendsto (coeff e R) (𝓝[>]R) (𝓝 0) ∧ Tendsto (coeff e R) atTop (𝓝 0) :=by
  let k:=mass R/e
  have rp:=ep.trans hot
  have fr:f R R=0:=by dsimp [f,mass];field_simp [rp.ne'] <;> ring
  have lo:coeff e R R=0:=by
    dsimp only [coeff,dimC];rw [←scale_speed ep crit,fr,zero_div,zero_div]
  have c:ContinuousAt (coeff e R) R:=(coefficients_jet ep hot R).continuousAt
  refine ⟨lo ▸ c.continuousWithinAt.tendsto,?_⟩
  let y:=fun r : ℝ=>(r/e)⁻¹
  have Y:Tendsto y atTop (𝓝 0):=(tendsto_inv_atTop_zero (𝕜:=ℝ)).comp (tendsto_id.atTop_div_const ep)
  have m:=((tendsto_const_nhds (x:=(1/3:ℝ))).sub (Y.pow 2)).sub ((Y.pow 3).const_mul k)
  have n:=((tendsto_const_nhds (x:=(1:ℝ))).sub Y).const_mul 2
  have N:=((Y.pow 2).mul m).div n (by norm_num)
  have B:=N.div_const (e^2);norm_num at B
  apply B.congr'
  filter_upwards [eventually_gt_atTop e] with r er
  have h:1<r/e:=(one_lt_div ep).mpr er
  exact congrArg (fun v : ℝ=>v/e^2) (compact_speed (zero_lt_one.trans h).ne' h.ne' k).symm

def current (e R : ℝ) (z : ℂ) (u p : ℝ→ℂ) (r : ℝ) :=
  (conj z*(p r*conj (u r))).re+z.re*coeff e R r*normSq (u r)
def squares (e R lam r : ℝ) (z u p : ℂ) :=
  z.re*(r/f R r*normSq (p+(coeff e R r:ℂ)*u)+
    (1/(r*f R r)*normSq z+corrected e R lam r)*normSq u)

theorem norm_jet {a : ℝ→ℂ} {r : ℝ} {dp : ℂ} (j : HasDerivAt a dp r) :
    HasDerivAt (fun t=>normSq (a t)) (2*(dp*conj (a r)).re) r :=by
  have R:HasDerivAt (fun t=>(a t).re) dp.re r:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt r j
  have I:HasDerivAt (fun t=>(a t).im) dp.im r:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt r j
  apply ((R.fun_mul R).fun_add (I.fun_mul I)).congr_deriv
  simp only [Complex.mul_re,Complex.conj_im,Complex.conj_re];ring

theorem completed (a b d c χ : ℝ) (u p : ℂ) :
    a*normSq p+(χ+b)*normSq u + d*normSq u+c*2*(((a:ℂ)*p)*conj u).re =
      a*normSq (p+(c:ℂ)*u)+(χ+(b+d-a*c^2))*normSq u :=by
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im];ring

theorem modified_jet {e R lam r : ℝ} (ep : 0<e) (crit : 3*e^2=1) (hot : e<R) (er : R<r)
    (sp : 0<f R r) {z : ℂ} {u p : ℝ→ℂ} (H : Canonical R (mass R) lam (f R) z u p) :
    HasDerivAt (current e R z u p) (squares e R lam r z (u r) (p r)) r :=by
  have a:=current_jet H er
  have b:=((coefficients_jet ep (hot.trans er) R).const_mul z.re).fun_mul (norm_jet (H.scalar r er))
  apply (a.fun_add b).congr_deriv
  have D:=physical_deformation ep crit (hot.trans er) sp.ne' lam
  have q:=completed (r/f R r) (effective R lam r/r^3) (coeffD e R r) (coeff e R r) (1/(r*f R r)*normSq z) (u r) (p r)
  rw [D] at q
  dsimp [density,weightV,squares];push_cast at q
  linear_combination (norm:=ring) z.re*q

theorem modified_ends {e R : ℝ} (ep : 0<e) (crit : 3*e^2=1) (hot : e<R)
    {z β : ℂ} {u p : ℝ→ℂ} (ui : Tendsto u (𝓝[>]R) (𝓝 0)) (pi : Tendsto p (𝓝[>]R) (𝓝 0))
    (uv : Tendsto u atTop (𝓝 β)) (pu : Tendsto p atTop (𝓝 0)) :
    Tendsto (current e R z u p) (𝓝[>]R) (𝓝 0) ∧ Tendsto (current e R z u p) atTop (𝓝 0) :=by
  obtain ⟨ir,J⟩:=correction_boundary ep crit hot
  have h {l : Filter ℝ} {U P : ℂ} (A : Tendsto u l (𝓝 U)) (B : Tendsto p l (𝓝 P))
      (C : Tendsto (coeff e R) l (𝓝 0)) :
      Tendsto (current e R z u p) l (𝓝 ((conj z*(P*conj U)).re)) :=by
    have k:=(C.const_mul z.re).mul (Complex.continuous_normSq.continuousAt.tendsto.comp A)
    change Tendsto (fun r=>(conj z*(p r*conj (u r))).re+z.re*coeff e R r*normSq (u r)) l _
    simpa only [Function.comp_def,mul_zero,zero_mul,add_zero] using (Power.multiplier_limit A B (conj z)).add k
  exact ⟨by simpa using h ui pi ir,by simpa using h uv pu J⟩

#print axioms modified_jet
#print axioms correction_boundary
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz.BF.Hardy
