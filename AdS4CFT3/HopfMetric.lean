import AdS4CFT3.HopfReduction
/-! Direct Fubini--Study and circle metric separation for the ABJM
Hopf reduction. The fiber radius R/k is fixed by a genuine period-2π
geometric orbit on the lens and the norm of its differentiated lift,
not by a postulated factor in a line element. -/
noncomputable section
namespace AdS4CFT3.HopfMetric
open Gravity LensCover HopfReduction Complex
open scoped Topology Interval
local instance : MulAction Circle SevenSphere :=
  inferInstanceAs (MulAction (Metric.sphere (0:ℂ) 1) (Metric.sphere (0:Transverse) 1))
def coeff (z v:Transverse):ℂ:=inner ℂ z v/(‖z‖:ℂ)^2
def hor (z v:Transverse):Transverse:=v-coeff z v • z
theorem perpendicular {z:Transverse} (hz:z≠0) (v:Transverse):inner ℂ z (hor z v)=0:=by
  rw [hor,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,coeff]
  change inner ℂ z v-inner ℂ z v/(‖z‖:ℂ)^2*(‖z‖:ℂ)^2=0
  field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)] <;> ring
theorem split (z v:Transverse) (hz:z≠0):‖v‖^2=‖hor z v‖^2+‖coeff z v‖^2*‖z‖^2:=by
  have h:inner ℂ (hor z v) z=0:=by rw [←inner_conj_symm,perpendicular hz,map_zero]
  calc ‖v‖^2=‖hor z v+coeff z v • z‖^2:=by simp [hor]
       _=_:=by rw [@norm_add_sq ℂ,inner_smul_right,h,mul_zero,norm_smul,mul_pow];simp
/-- Projectively invariant squared length, in standard homogeneous coordinates. -/
def fs (z v:Transverse):ℝ:=‖v‖^2/‖z‖^2-‖inner ℂ z v‖^2/‖z‖^4
theorem fs_horizontal {z:Transverse} (hz:z≠0) (v:Transverse):fs z v=‖hor z v‖^2/‖z‖^2:=by
  rw [fs,split z v hz];unfold coeff;rw [norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  field_simp [norm_ne_zero_iff.mpr hz];ring
theorem horizontal_shift {z:Transverse} (hz:z≠0) (v:Transverse) (a:ℂ):hor z (v+a • z)=hor z v:=by
  have hn:(‖z‖:ℂ)^2≠0:=pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
  have h:coeff z (v+a • z)=coeff z v+a:=by
    rw [coeff,coeff,inner_add_right,inner_smul_right,inner_self_eq_norm_sq_to_K]
    change (inner ℂ z v+a*(‖z‖:ℂ)^2)/(‖z‖:ℂ)^2=inner ℂ z v/(‖z‖:ℂ)^2+a
    field_simp [hn]
  rw [hor,h,add_smul,hor];abel
theorem horizontal_scale {z:Transverse} (hz:z≠0) (v:Transverse) {a:ℂ} (ha:a≠0):
    hor (a • z) (a • v)=a • hor z v:=by
  have h:coeff (a • z) (a • v)=coeff z v:=by
    unfold coeff;rw [inner_smul_left,inner_smul_right,norm_smul];push_cast
    have c:(‖a‖:ℂ)^2=(starRingEnd ℂ) a*a:=(Complex.conj_mul' a).symm
    rw [mul_pow,c];field_simp [ha,(map_ne_zero (starRingEnd ℂ)).mpr ha,show (‖z‖:ℂ)≠0 by exact_mod_cast (norm_ne_zero_iff.mpr hz)] <;> ring
  simp only [hor,h,smul_sub];rw [smul_comm (coeff z v) a]
theorem coordinate_invariant {z:Transverse} (hz:z≠0) (v:Transverse) {a:ℂ} (ha:a≠0) (b:ℂ):
    fs (a • z) (a • (v+b • z))=fs z v:=by
  rw [fs_horizontal (smul_ne_zero ha hz),fs_horizontal hz,horizontal_scale hz _ ha,horizontal_shift hz,norm_smul,norm_smul,mul_pow,mul_pow]
  field_simp [norm_ne_zero_iff.mpr ha,norm_ne_zero_iff.mpr hz]
def connection (z v:Transverse):ℝ:=(inner ℂ z v).im
theorem metric (u:SevenSphere) (v:Transverse) (tan:(inner ℂ u.val v).re=0) (R:ℝ) (k:ℕ) [NeZero k]:
    R^2*‖v‖^2=(R/k)^2*((k:ℝ)*connection u.val v)^2+R^2*fs u.val v:=by
  have h:inner ℂ u.val v=(connection u.val v:ℂ)*I:=by apply Complex.ext <;> simp [tan,connection]
  rw [fs,norm_one,h,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,mul_one,sq_abs]
  field_simp [show (k:ℝ)≠0 by exact_mod_cast NeZero.ne k];ring

def expz (a:ℝ):ℂ:=(Circle.exp a:Circle)
theorem expz_deriv (a:ℝ):HasDerivAt expz (I*expz a) a:=by
  have h:=((hasDerivAt_id (a:ℂ)).mul_const I).cexp
  change HasDerivAt (fun y:ℝ=>Complex.exp ((y:ℂ)*I)) _ a
  simpa [expz,Circle.coe_exp,mul_comm] using h.comp_ofReal
theorem period_step (k:ℕ) [NeZero k] (φ:ℝ):(Circle.exp (φ/(k:ℝ)))^k=Circle.exp φ:=by
  rw [←Circle.exp_nsmul,nsmul_eq_mul];congr 1;field_simp [show (k:ℝ)≠0 by exact_mod_cast NeZero.ne k]
theorem orbit (k:ℕ) [NeZero k] (u:SevenSphere) (φ:ℝ):
    action k (Circle.exp φ) (projection k u)=projection k (Circle.exp (φ/(k:ℝ)) • u):=by
  conv_lhs=>rw [←period_step k φ,action_pow]
  rfl
theorem period_exact (k:ℕ) [NeZero k] (x:Lens k) (φ:ℝ):action k (Circle.exp φ) x=x ↔ ∃n:ℤ,φ=n*(2*Real.pi):=by
  rw [←Circle.exp_eq_one]
  have h:=effective k (root k (Circle.exp φ)) 1 x
  simpa only [turn_one,root_pow,one_pow,action] using h
def velocity (k:ℕ) (u:SevenSphere) (φ:ℝ):Transverse:=((k:ℂ)⁻¹*I*expz (φ/k)) • u.val
theorem lifted_deriv (k:ℕ) (u:SevenSphere) (φ:ℝ):HasDerivAt (fun t:ℝ=>expz (t/k) • u.val) (velocity k u φ) φ:=by
  have d:=((expz_deriv (φ/k)).scomp φ ((hasDerivAt_id φ).div_const (k:ℝ))).smul_const u.val
  convert d using 1
  · rfl
  change ((k:ℂ)⁻¹*I*expz (φ/k)) • u.val=((1/(k:ℝ):ℝ) • (I*expz (φ/k))) • u.val
  rw [Complex.real_smul];push_cast;rw [one_div,mul_assoc]
theorem lifted_speed (k:ℕ) (u:SevenSphere) (φ:ℝ):‖velocity k u φ‖=(k:ℝ)⁻¹:=by
  have h:‖expz (φ/k)‖=1:=Circle.norm_coe _
  rw [velocity,norm_smul,norm_one,norm_mul,norm_mul,norm_inv,Complex.norm_I,h];simp
theorem circumference (k:ℕ) (u:SevenSphere) (R:ℝ):
    (∫φ in (0:ℝ)..2*Real.pi,R*‖velocity k u φ‖)=2*Real.pi*(R/k):=by
  simp_rw [lifted_speed];rw [intervalIntegral.integral_const];simp;ring
end AdS4CFT3.HopfMetric
#print axioms AdS4CFT3.HopfMetric.coordinate_invariant
#print axioms AdS4CFT3.HopfMetric.metric
#print axioms AdS4CFT3.HopfMetric.lifted_deriv
#print axioms AdS4CFT3.HopfMetric.circumference
