import AdS4CFT3.HydroDensityRNHorizonCurrent

/-!
# Real polar Robin traces and the exact finite-frequency optical theorem

The project polar master is the ratio of two *different* linear
combinations of axial Dirichlet and normal traces. Their real determinant
is fixed by the Darboux parameter relation; this transports the ingoing
horizon current to the polar correlator without a positivity ansatz.
-/
noncomputable section
set_option maxHeartbeats 650000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.Optical
open Sound

/-- A complex root of the RN master quadratic is real for any nonnegative
real k on the physical charge branch. No assumption about the sign of
the branch or a choice of a square-root sheet is needed. -/
theorem real_mixing {a k : ℝ} (ap : 0<a) {t : ℂ} (K0 : K a t=(k:ℂ)) (kp : 0≤k) :
    mix a t=((mix a t).re:ℂ) := by
  let M := mix a t
  have eq := spectral ap t
  rw [K0] at eq
  change M^2=c0 a*M+4*(a:ℂ)*(k:ℂ) at eq
  have ei := congrArg Complex.im eq
  have er := congrArg Complex.re eq
  simp [pow_two,c0,Complex.mul_re,Complex.mul_im] at er ei
  have zero : ((2*M.re-3*(1+a))*M.im)=0 := by linear_combination (norm:=ring) ei
  have hz : M.im=0 := by
    rcases mul_eq_zero.mp zero with h|h
    · have e' := congrArg (fun x:ℝ => x*M.re) h
      have A : M.re^2+M.im^2+4*a*k=0 := by linear_combination (norm:=ring) e' - er
      nlinarith only [A,sq_nonneg M.re,sq_nonneg M.im,mul_nonneg (show 0≤4*a by positivity) kp,
        sq_nonneg (M.im+1),sq_nonneg (M.im-1),sq_nonneg (M.re-1)]
    · exact h
  exact Complex.ext rfl (by simpa only [Complex.ofReal_im] using hz)

/-- The real coefficient appearing in the Chandrasekhar/Darboux map.
It can have either sign; the optical factor uses its square. -/
def B (k m : ℝ) := k^2/(2*m)

theorem beta_real {a k m ω : ℝ} {p : E} (R : RealData a p k m ω) :
    beta a p=(B k m:ℂ) := by unfold beta B; rw [R.momentum,R.mixing]; push_cast; rfl

theorem beta_identity {k m : ℝ} (mn : m≠0) : 2*m*B k m=k^2 := by
  unfold B; field_simp [mn]

theorem lap_sq (ω : ℝ) : (lap ω)^2=(-(ω^2):ℝ) := by
  unfold lap; push_cast; rw [mul_pow,neg_sq,Complex.I_sq]; ring

/-- The ordered pair (source, response numerator) is a real 2×2 map of
the independently obtained axial data. Contacts remain in its real part. -/
theorem polar_traces {a k m ω : ℝ} (ha : a<3) {p : E}
    (R : RealData a p k m ω) (unit : IsUnit (S ha p)) :
    ev ha p=((-(ω^2)+k/2:ℝ):ℂ)*src ha p+((-B k m:ℝ):ℂ)*Double.Jsrc ha p ∧
    W ha p 0=((-(B k m*k+m):ℝ):ℂ)*src ha p+(k:ℂ)*Double.Jsrc ha p := by
  constructor
  · rw [ev,R.freq,lap_sq,R.momentum,beta_real R]; push_cast; ring
  · rw [W0 ha unit,R.momentum,beta_real R,R.mixing]; push_cast; ring

theorem wedge_transform (r s t u : ℝ) (X J : ℂ) :
    wedge ((r:ℂ)*X+(s:ℂ)*J) ((t:ℂ)*X+(u:ℂ)*J)=(r*u-s*t)*wedge X J := by
  unfold wedge; simp [Complex.mul_re,Complex.mul_im]; ring

theorem polar_flux {a k m ω : ℝ} (ha : a<3) {p : E}
    (R : RealData a p k m ω) (unit : IsUnit (S ha p)) (mn : m≠0) :
    wedge (ev ha p) (W ha p 0)= -k*(ω^2+(B k m)^2)*ω := by
  obtain ⟨e,n⟩ := polar_traces ha R unit
  rw [e,n,wedge_transform,boundary_current ha R unit]
  linear_combination (norm:=ring) -(ω/2)*(beta_identity (k:=k) mn)

/-- An actual driven polar master has no real pole and its imaginary
part cannot vanish at nonzero real momentum and frequency, on either
regular radial sheet. The pole exclusion comes before division. -/
theorem regular_polar {a k m ω : ℝ} (ha : a<3) {p : E}
    (R : RealData a p k m ω) (unit : IsUnit (S ha p)) (mn : m≠0)
    (kp : 0<k) (wn : ω≠0) : ev ha p≠0 ∧ W ha p 0≠0 := by
  have H := polar_flux ha R unit mn
  have nz := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr kp.ne')
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero wn) (sq_nonneg (B k m))).ne') wn
  constructor
  · intro z; rw [z,wedge_zero_left] at H; exact nz H.symm
  · intro z; rw [z,wedge_zero_right] at H; exact nz H.symm

theorem polar_optical {a k m ω : ℝ} (ha : a<3) {p : E}
    (R : RealData a p k m ω) (unit : IsUnit (S ha p)) (mn : m≠0) :
    (mode ha p).im= -k*(ω^2+(B k m)^2)*ω/Complex.normSq (ev ha p) := by
  rw [mode,wedge_quotient,polar_flux ha R unit mn]

/-- Positive spectral normalization for the *negative* polar response;
its sign is consumed by the boundary source pairing. -/
def modalWeight {a : ℝ} (ha : a<3) (p : E) (k m ω : ℝ) :=
  k*(ω^2+(B k m)^2)/Complex.normSq (ev ha p)

theorem positive_weight {a k m ω : ℝ} (ha : a<3) {p : E}
    (R : RealData a p k m ω) (unit : IsUnit (S ha p)) (mn : m≠0)
    (kp : 0<k) (wn : ω≠0) : 0<modalWeight ha p k m ω := by
  exact div_pos (mul_pos kp (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero wn) (sq_nonneg _)))
    (Complex.normSq_pos.mpr (regular_polar ha R unit mn kp wn).1)

theorem modal_slope {a k m ω : ℝ} (ha : a<3) {p : E}
    (R : RealData a p k m ω) (unit : IsUnit (S ha p)) (mn : m≠0) :
    (mode ha p).im= -ω*modalWeight ha p k m ω := by
  rw [polar_optical ha R unit mn]; unfold modalWeight; ring

/-- The two real mixing coefficients add to the neutral trace and have
strictly negative product at k>0. This rules out degeneracy of both
source vertices without privileging a square-root branch. -/
theorem companion {a k m ω : ℝ} (ap : 0<a) {p : E} (R : RealData a p k m ω) :
    RealData a (Double.other a p) k (3*(1+a)-m) ω ∧
    m*(3*(1+a)-m)= -(4*a*k) := by
  have hm : mix a (Double.other a p).1=((3*(1+a)-m:ℝ):ℂ) := by
    rw [Double.othermix]; push_cast; rw [←R.mixing]; unfold mix c0; ring
  refine ⟨⟨(Double.sameK a p).trans R.momentum,hm,R.freq⟩,?_⟩
  have prod := Mixed.mixing_product ap p
  change mix a p.1*mix a (Double.other a p).1= -(4*(a:ℂ)*K a p.1) at prod
  rw [R.momentum,R.mixing,hm] at prod
  exact_mod_cast prod

end AdS4CFT3.Planar.Hydro.Spectral.Optical
