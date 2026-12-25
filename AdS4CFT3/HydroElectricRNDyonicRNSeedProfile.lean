import AdS4CFT3.HydroElectricRNDyonicCentralSeedMoment
/-!
# Instantiating the odd RN seed and its actual radial moment

The normalized scalar is constructed by integration, not given by an
unrealized regularity structure. It solves the full central axial equation
over the entire closed reciprocal-radius interval; the tortoise exists
and is differentiated only on the exterior. A seed comparison also
fixes the sign of the antisymmetric even Robin slope.
-/
noncomputable section
open Real Set MeasureTheory
open scoped Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.SeedMoment
open AdS4CFT3.Planar

def alpha :ℝ:=3/5
def ratio (u:ℝ):ℝ:=h u/g u
def integrand (u:ℝ):ℝ:=ratio (DC.clip u)
def seed (u:ℝ):ℝ:=Real.exp (∫v in (1:ℝ)..u,integrand v)

lemma ratio_cont {u:ℝ} (hx:u∈Icc (0:ℝ) 1):ContinuousAt ratio u:=by
  have hc:Continuous h:=by unfold h;fun_prop
  have gc:Continuous g:=by unfold g;fun_prop
  exact hc.continuousAt.div gc.continuousAt (positive hx).1.ne'
lemma integrand_cont :Continuous integrand:=by
  apply continuous_iff_continuousAt.mpr;intro x
  exact (ratio_cont (DC.clip x).property).comp (f:=fun t:ℝ=>(DC.clip t:ℝ)) ((continuous_subtype_val.comp DC.clipC).continuousAt)
lemma actual_seed {u:ℝ} (hx:u∈Icc (0:ℝ) 1):
    HasDerivAt seed (ratio u*seed u) u:=by
  apply (((integrand_cont.integral_hasStrictDerivAt 1 u).hasDerivAt).exp).congr_deriv
  simp [seed,integrand,DC.clip,projIcc_of_mem zero_le_one hx,mul_comm]

def actual :Data where
  φ:=seed
  depth:=DC.depth alpha
  pos:=fun _ _=>Real.exp_pos _
  seed:=fun _ hu=>actual_seed hu
  depthD:=by
    intro x hx;apply (DC.depthD (a:=alpha) (by norm_num [alpha]) hx.1 hx.2).congr_deriv
    rw [one_div];congr 1;unfold Planar.f f g alpha;ring
  normalized:=by simp [seed]
  zeroDepth:=by simp [DC.depth]

def gp (u:ℝ):ℝ:=1+2*u-9/5*u^2
def hp (u:ℝ):ℝ:=2/5-6/5*u
def ratioPrime (u:ℝ):ℝ:=(hp u*g u-h u*gp u)/g u^2
lemma gD (u:ℝ):HasDerivAt g (gp u) u:=by
  apply ((((hasDerivAt_const u (1:ℝ)).fun_add (hasDerivAt_id' u)).fun_add (hasDerivAt_pow 2 u)).fun_sub
    ((hasDerivAt_pow 3 u).const_mul (3/5:ℝ))).congr_deriv
  unfold gp;ring
lemma hD (u:ℝ):HasDerivAt h (hp u) u:=by
  apply (((hasDerivAt_const u (7/5:ℝ)).fun_add ((hasDerivAt_id' u).const_mul (2/5:ℝ))).fun_sub
    ((hasDerivAt_pow 2 u).const_mul (3/5:ℝ))).congr_deriv
  unfold hp;ring
lemma ratioD {u:ℝ} (hu:u∈Icc (0:ℝ) 1):HasDerivAt ratio (ratioPrime u) u:=
  (hD u).fun_div (gD u) (positive hu).1.ne'

theorem solves_central {u:ℝ} (hu:u∈Icc (0:ℝ) 1):
    HasDerivAt seed (ratio u*seed u) u ∧
    HasDerivAt (fun v=>ratio v*seed v) ((ratioPrime u+ratio u^2)*seed u) u ∧
    f u*((ratioPrime u+ratio u^2)*seed u)+
      (((1-u)*gp u-g u)-χ)*(ratio u*seed u)-
      (-χ-χ*u+4*alpha*u^2)*seed u=0:=by
  refine ⟨actual_seed hu,((ratioD hu).fun_mul (actual_seed hu)).congr_deriv (by ring),?_⟩
  have nz:g u≠0:=(positive hu).1.ne'
  unfold ratioPrime ratio f;field_simp [nz];unfold g h hp gp χ alpha;ring

/-- A comparison using the stronger inequality h/g ≥ 1/(1+u) fixes
the previously uncontrolled sign of the central Robin coefficient. -/
lemma relative_increasing (a:Data):
    StrictMonoOn (fun u:ℝ=>a.φ u/(1+u)) (Icc (0:ℝ) 1):=by
  have d (u:ℝ) (hu:u∈Icc (0:ℝ) 1):HasDerivAt (fun t=>a.φ t/(1+t))
      (a.φ u*((1+u)*(h u/g u)-1)/(1+u)^2) u:=by
    apply ((a.seed u hu).fun_div ((hasDerivAt_id' u).const_add 1) (by linarith [hu.1])).congr_deriv
    ring
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) (fun u hu=>(d u hu).continuousAt.continuousWithinAt)
  intro u hu;rw [interior_Icc] at hu
  have huc:u∈Icc (0:ℝ) 1:=⟨hu.1.le,hu.2.le⟩
  have pos:0<(1+u)*(h u/g u)-1:=by
    rw [←mul_div_assoc,sub_pos,lt_div_iff₀ (positive huc).1,one_mul]
    have e:(1+u)*h u-g u=2/5*(1-u)*(1+3*u):=by unfold h g;ring
    nlinarith only [e,mul_pos (sub_pos.mpr hu.2) (show 0<1+3*u by linarith [hu.1])]
  rw [(d u huc).deriv];exact div_pos (mul_pos (a.pos u huc) pos) (sq_pos_of_pos (by linarith [hu.1]))

lemma bound_seed (a:Data) {u:ℝ} (hu:u∈Icc (0:ℝ) 1):a.φ u≤(1+u)/2:=by
  have bound:= (relative_increasing a).monotoneOn hu (by norm_num : (1:ℝ)∈Icc 0 1) hu.2
  rw [a.normalized] at bound
  have p:0<1+u:=by linarith [hu.1]
  exact (div_le_iff₀ p).mp bound |>.trans_eq (by ring)

def Data.oddRobin (a:Data):ℝ:=χ^2/2*(1-a.φ 0/2-(∫u in (0:ℝ)..1,a.φ u))
theorem positive_robin (a:Data):0<a.oddRobin:=by
  have m:=intervalIntegral.integral_mono_on (μ:=volume) (a:=(0:ℝ)) (b:=1) zero_le_one
    (a.continuous.intervalIntegrable_of_Icc zero_le_one)
    ((show Continuous (fun u:ℝ=>(1+u)/2) by fun_prop).intervalIntegrable ..)
  have slope (u:ℝ):HasDerivAt (fun x:ℝ=>x/2+x^2/4) ((1+u)/2) u:=by
    apply (((hasDerivAt_id' u).div_const 2).fun_add ((hasDerivAt_pow 2 u).div_const 4)).congr_deriv;ring
  have int:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (fun u _=>slope u) ((show Continuous (fun u:ℝ=>(1+u)/2) by fun_prop).intervalIntegrable ..)
  have u:=m (fun x hx=>bound_seed a hx)
  rw [int] at u;norm_num at u
  have strict:=relative_increasing a (by norm_num : (0:ℝ)∈Icc 0 1)
    (by norm_num : (1:ℝ)∈Icc 0 1) zero_lt_one
  change a.φ 0/(1+(0:ℝ))<a.φ 1/(1+(1:ℝ)) at strict
  rw [a.normalized] at strict;norm_num at strict
  unfold Data.oddRobin χ;linarith

theorem physical_signs:
    actual.electricSlope<0 ∧ actual.oddValue<0 ∧ 0<actual.oddRobin:=by
  exact ⟨actual.axial_negative.trans_lt (by norm_num),actual.oddValue_negative,positive_robin actual⟩

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.SeedMoment
