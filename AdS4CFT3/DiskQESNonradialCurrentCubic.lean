import AdS4CFT3.DiskQESNonradialAreaQuartic

/-!
# Both actual transverse area momenta and their cubic response

For a genuine two-dimensional spatial normal graph, differentiate the
actual embedded Gram density with respect to both derivatives. The
radial and angular currents acquire the common nonlinear factor
1/sqrt(1+K). Their cubic Taylor coefficient on a fixed normal graph
is exactly minus one half the linear current times K. This is the
geometric source of higher harmonic mixing in quantum extremality.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES
open AnnularRT

def radialMomentum (t p q : ℝ) := radialWeight t*p/gramRoot t p q
def angularMomentum (t p q : ℝ) := angularWeight t*q/gramRoot t p q

theorem actual_radial_momentum {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (p q : ℝ) :
    HasDerivAt (fun x=>density t x q) (radialMomentum t p q) p := by
  have A:=(hasDerivAt_id' p).fun_pow 2
  have D:=((A.const_mul (ang t)).add_const (q^2/ang t)).const_add 1
  have P : 0<1+K t p q := add_pos_of_pos_of_nonneg zero_lt_one (K_nonneg T p q)
  have Q : HasDerivAt (fun x=>1+K t x q) (2*ang t*p) p := by
    convert D using 1 <;> simp [K] <;> ring
  unfold density gramRoot radialMomentum radialWeight
  apply ((Q.sqrt P.ne').div_const (t^2)).congr_deriv
  have Z:=root_pos T p q
  change 2*ang t*p/(2*sqrt (1+K t p q))/t^2=ang t/t^2*p/sqrt (1+K t p q)
  field_simp [T.1.ne',Z.ne']

theorem actual_angular_momentum {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (p q : ℝ) :
    HasDerivAt (fun x=>density t p x) (angularMomentum t p q) q := by
  have A:=(hasDerivAt_id' q).fun_pow 2
  have D:=((A.div_const (ang t)).const_add (ang t*p^2)).const_add 1
  have P : 0<1+K t p q:=add_pos_of_pos_of_nonneg zero_lt_one (K_nonneg T p q)
  have Q : HasDerivAt (fun x=>1+K t p x) (2*q/ang t) q := by
    convert D using 1 <;> simp [K] <;> ring
  unfold density gramRoot angularMomentum angularWeight
  apply ((Q.sqrt P.ne').div_const (t^2)).congr_deriv
  have Z:=root_pos T p q
  change (2*q/ang t)/(2*sqrt (1+K t p q))/t^2=1/(t^2*ang t)*q/sqrt (1+K t p q)
  field_simp [T.1.ne',(ang_pos T).ne',Z.ne']

theorem generic_current_cubic {k : ℝ} (K0 : 0≤k) (v : ℝ) :
    Tendsto (fun eps:ℝ=>(eps*v/sqrt (1+eps^2*k)-eps*v)/eps^3)
      (𝓝[≠] (0:ℝ)) (𝓝 (-(v*k)/2)) := by
  let F:=fun eps:ℝ=> -v*k/(sqrt (1+eps^2*k)*(1+sqrt (1+eps^2*k)))
  have C0 : Continuous (fun eps:ℝ=>sqrt (1+eps^2*k)):=by fun_prop
  have C : Continuous F := continuous_const.div (C0.mul (continuous_const.add C0)) fun eps=>by
    have X : 0<sqrt (1+eps^2*k):=sqrt_pos.mpr (by positivity)
    exact (mul_pos X (add_pos_of_pos_of_nonneg one_pos (sqrt_nonneg _))).ne'
  have E : F 0= -(v*k)/2 := by unfold F; norm_num <;> ring
  have H:=C.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:={0}ᶜ)
  rw [E] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with eps Q
  have Z : eps≠0:=by simpa using Q
  let d:=sqrt (1+eps^2*k)
  have A : 0<d:=sqrt_pos.mpr (by positivity)
  have B : d^2=1+eps^2*k:=sq_sqrt (by positivity)
  change -v*k/(d*(1+d))=(eps*v/d-eps*v)/eps^3
  field_simp [Z,A.ne',(by positivity : 1+d≠0)]
  linear_combination v*B

theorem radial_current_cubic {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (p q : ℝ) :
    Tendsto (fun eps:ℝ=>(radialMomentum t (eps*p) (eps*q)-eps*(radialWeight t*p))/eps^3)
      (𝓝[≠] (0:ℝ)) (𝓝 (-(radialWeight t*p*K t p q)/2)) := by
  have H:=generic_current_cubic (K_nonneg T p q) (radialWeight t*p)
  apply H.congr
  intro eps
  have E : K t (eps*p) (eps*q)=eps^2*K t p q := by unfold K; ring
  unfold radialMomentum gramRoot; rw [E]; ring

theorem angular_current_cubic {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (p q : ℝ) :
    Tendsto (fun eps:ℝ=>(angularMomentum t (eps*p) (eps*q)-eps*(angularWeight t*q))/eps^3)
      (𝓝[≠] (0:ℝ)) (𝓝 (-(angularWeight t*q*K t p q)/2)) := by
  have H:=generic_current_cubic (K_nonneg T p q) (angularWeight t*q)
  apply H.congr
  intro eps
  have E : K t (eps*p) (eps*q)=eps^2*K t p q := by unfold K; ring
  unfold angularMomentum gramRoot; rw [E]; ring

#print axioms actual_radial_momentum
#print axioms actual_angular_momentum
#print axioms radial_current_cubic
#print axioms angular_current_cubic
end AdS4CFT3.DiskQES
