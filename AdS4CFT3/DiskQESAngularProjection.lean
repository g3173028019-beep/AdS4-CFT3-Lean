import AdS4CFT3.DiskQESQuadraticVariation

/-!
# Exact angular projection of the *geometric* disk Hessian

Both sine and cosine quadratures are retained. Integrating the true
hemisphere quadratic area density over the physical azimuth determines
the normalization π (not 2π) in the response of a nonzero Fourier
mode to a projected entropy source. The radial and azimuthal jets are
actual derivatives of the shape, with the second quadrature's sign
fixed by the angular momentum operator.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Harmonic

def wave (n c s x : ℝ) := c*cos (n*x)+s*sin (n*x)
def waveFlux (n c s x : ℝ) := wave n (n*s) (-n*c) x

theorem periodic {n : ℕ} (c s x : ℝ) : wave n c s (x+2*π)=wave n c s x := by
  unfold wave; rw [mul_add,cos_add_nat_mul_two_pi,sin_add_nat_mul_two_pi]

theorem angular_deriv (n c s x : ℝ) : HasDerivAt (wave n c s) (waveFlux n c s x) x := by
  have D:=(hasDerivAt_id' x).const_mul n
  apply ((D.cos.const_mul c).fun_add (D.sin.const_mul s)).congr_deriv
  unfold waveFlux wave; ring

theorem radial_deriv {c s : ℝ→ℝ} {t u v : ℝ} (C : HasDerivAt c u t) (S : HasDerivAt s v t) (n x : ℝ) :
    HasDerivAt (fun r=>wave n (c r) (s r) x) (wave n u v x) t :=
  (C.mul_const (cos (n*x))).fun_add (S.mul_const (sin (n*x)))

theorem wave_cont (n c s : ℝ) : Continuous (wave n c s) :=
  continuous_iff_continuousAt.mpr (fun x=>(angular_deriv n c s x).continuousAt)

theorem product_decomposition (n a b c d x : ℝ) :
    wave n a b x*wave n c d x=(a*c+b*d)/2+(a*c-b*d)/2*cos (2*n*x)+(a*d+b*c)/2*sin (2*n*x) := by
  unfold wave; rw [mul_assoc (2:ℝ) n x,cos_two_mul,sin_two_mul]
  linear_combination (b*d)*(sin_sq_add_cos_sq (n*x))

def productPrimitive (n a b c d x : ℝ) :=
  (a*c+b*d)/2*x+(a*c-b*d)/(4*n)*sin (2*n*x)-(a*d+b*c)/(4*n)*cos (2*n*x)

theorem product_primitive {n : ℝ} (hn : n≠0) (a b c d x : ℝ) :
    HasDerivAt (productPrimitive n a b c d) (wave n a b x*wave n c d x) x := by
  have L:=(hasDerivAt_id' x).const_mul (2*n)
  apply ((((hasDerivAt_id' x).const_mul ((a*c+b*d)/2)).fun_add (L.sin.const_mul ((a*c-b*d)/(4*n)))).fun_sub
    (L.cos.const_mul ((a*d+b*c)/(4*n)))).congr_deriv
  rw [product_decomposition]; field_simp [hn] <;> ring

theorem product_integral {n : ℕ} (hn : 0<n) (a b c d : ℝ) :
    (∫x in (0:ℝ)..2*π,wave n a b x*wave n c d x)=π*(a*c+b*d) := by
  have n0 : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=productPrimitive n a b c d)
    (fun x _=>product_primitive n0 a b c d x) (((wave_cont n a b).mul (wave_cont n c d)).intervalIntegrable _ _)]
  have eq : 2*(n:ℝ)*(2*π)=((2*n:ℕ):ℝ)*(2*π) := by push_cast; ring
  have sn : sin (((2*n:ℕ):ℝ)*(2*π))=0 := by simpa only [zero_add,sin_zero] using sin_add_nat_mul_two_pi 0 (2*n)
  unfold productPrimitive; rw [eq,sn,cos_nat_mul_two_pi]; simp; ring

theorem square_integral {n : ℕ} (hn : 0<n) (a b : ℝ) :
    (∫x in (0:ℝ)..2*π,(wave n a b x)^2)=π*(a^2+b^2) := by
  simpa only [pow_two] using product_integral hn a b a b

def pairHessian (n t c s dc ds : ℝ) :=
  π/2*(radialWeight t*(dc^2+ds^2)+n^2*angularWeight t*(c^2+s^2))

theorem actual_hessian {n : ℕ} (hn : 0<n) (t c s dc ds : ℝ) :
    (∫x in (0:ℝ)..2*π,quadratic t (wave n dc ds x) (waveFlux n c s x))=pairHessian n t c s dc ds := by
  have A : Continuous (fun x=>radialWeight t*(wave n dc ds x)^2) := ((wave_cont n dc ds).pow 2).const_mul (radialWeight t)
  have B : Continuous (fun x=>angularWeight t*(wave n (n*s) (-n*c) x)^2) := ((wave_cont n (n*s) (-n*c)).pow 2).const_mul (angularWeight t)
  unfold quadratic waveFlux; rw [intervalIntegral.integral_div,intervalIntegral.integral_add (A.intervalIntegrable _ _) (B.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,square_integral hn,square_integral hn]
  unfold pairHessian; ring

theorem actual_source {n : ℕ} (hn : 0<n) (j k c s : ℝ) :
    (∫x in (0:ℝ)..2*π,wave n j k x*wave n c s x)=π*(j*c+k*s) := product_integral hn j k c s

#print axioms actual_hessian
end AdS4CFT3.DiskQES.Harmonic
