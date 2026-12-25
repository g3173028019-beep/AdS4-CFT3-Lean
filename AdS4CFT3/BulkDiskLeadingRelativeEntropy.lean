import AdS4CFT3.BulkDiskRTRemovedCutoff
import AdS4CFT3.BulkDiskEinsteinConstraint
import AdS4CFT3.BulkDiskScalarModularEnergy

/-!
# A leading relative-entropy identity checked on an actual scalar slice

Time-symmetric homogeneous canonical scalar data, standard quantization
Δ>3/2, flat boundary and no scalar source. The spatial FG coefficient
b z³ is independent normalizable graviton data. The boundary Ward
trace gives g^(3)_tt=2b; the standard AdS₄ Brown--York normalization
is used together with the vacuum CFT₃ disk modular generator. The
resulting boundary modular variation minus the classically extremized
area variation equals the separately integrated coherent bulk energy.
It is not necessary to postulate this equality. This check is at
leading nontrivial order in displacement amplitude squared, not an
all-orders or full-code-subspace proof of JLMS.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.BulkDiskModular

def regularFG (R b G d A t : ℝ) :=
  b*R^3*t-2*π*G*A^2*R^(2*d)*t^(2*d-2)
def CFTDensity (L G b : ℝ) := 3*L^2*(2*b)/(16*π*G)
def boundaryModular (R E : ℝ) := 2*π*∫ρ in (0:ℝ)..R,(π/R*E)*(ρ*(R^2-ρ^2))
def areaEntropyShift (L G R d A b η : ℝ) := (2*π*L^2/(4*G))*responseArea (regularFG R b G d A) η

theorem FG_profile {R d t : ℝ} (rp : 0<R) (T : 0<t) (b G A : ℝ) :
    t^2*regularFG R b G d A t=perturbMetric b G d A (R*t) := by
  unfold regularFG perturbMetric
  rw [mul_rpow rp.le T.le,rpow_sub T (2*d) 2,rpow_two]; field_simp [T.ne'] <;> ring

theorem FG_profile_cont {d : ℝ} (D : 3/2<d) (R b G A : ℝ) : Continuous (regularFG R b G d A) :=
  (continuous_const.mul continuous_id).sub (continuous_const.mul (Real.continuous_rpow_const (by linarith : 0≤2*d-2)))

theorem stress_FG_limit {d : ℝ} (D : 3/2<d) (b G A : ℝ) :
    Tendsto (fun z:ℝ=>perturbMetric b G d A z/z^3) (𝓝[>] (0:ℝ)) (𝓝 b) := by
  have E : 0<2*d-3 := by linarith
  have C : Continuous (fun z:ℝ=>b-2*π*G*A^2*z^(2*d-3)) := continuous_const.sub (continuous_const.mul (Real.continuous_rpow_const E.le))
  have Z : b-2*π*G*A^2*(0:ℝ)^(2*d-3)=b := by rw [zero_rpow E.ne']; ring
  have H := (C.continuousAt (x:=(0:ℝ))).continuousWithinAt (s:=Ioi (0:ℝ))
  have H0 : Tendsto (fun z:ℝ=>b-2*π*G*A^2*z^(2*d-3)) (𝓝[>] (0:ℝ)) (𝓝 (b-2*π*G*A^2*0^(2*d-3))) := H.tendsto
  rw [Z] at H0; apply H0.congr'
  filter_upwards [self_mem_nhdsWithin] with z zp
  change 0<z at zp
  unfold perturbMetric; rw [rpow_sub zp (2*d) 3]; norm_num; field_simp [zp.ne'] <;> ring

theorem traceless_dictionary {tt b : ℝ} (Ward : -tt+b+b=0) : tt=2*b := by linarith only [Ward]

theorem boundary_value {R : ℝ} (rp : 0<R) (E : ℝ) : boundaryModular R E=π^2*E*R^3/2 := by
  have F:=transverse_integral (R:=R) (z:=(0:ℝ)) (by simpa using sq_nonneg R)
  have B : crossRadius R 0=R := by simp [crossRadius,sqrt_sq rp.le]
  rw [B] at F; simp only [zero_pow (by decide : 2≠0),sub_zero] at F
  unfold boundaryModular; rw [intervalIntegral.integral_const_mul,F]; field_simp [rp.ne']; ring

theorem disk_moment {p : ℝ} (P : -1<p) :
    (∫t in (0:ℝ)..1,(1+t^2)*t^p)=1/(p+1)+1/(p+3) := by
  have I := intervalIntegral.intervalIntegrable_rpow' (a:=(0:ℝ)) (b:=1) P
  have J := intervalIntegral.intervalIntegrable_rpow' (a:=(0:ℝ)) (b:=1) (by linarith : -1<p+2)
  calc
    _=∫t in (0:ℝ)..1,t^p+t^(p+2) := by
      apply intervalIntegral.integral_congr_uIoo; intro t T; rw [uIoo_of_le zero_le_one] at T
      dsimp only []; rw [rpow_add T.1,rpow_two]; ring
    _=_ := by rw [intervalIntegral.integral_add I J,power_moment P,power_moment (p:=p+2) (by linarith)]
              simp; ring_nf

theorem response_closed {d : ℝ} (D : 3/2<d) (R b G A : ℝ) :
    responseValue (regularFG R b G d A)=3*b*R^3/8-π*G*A^2*R^(2*d)*(4*d)/((2*d-1)*(2*d+1)) := by
  let c:=b*R^3/2
  let k:=π*G*A^2*R^(2*d)
  let P:=2*d-2
  have pp : 0<P := by dsimp [P]; linarith
  have I (n:ℝ) (N : 0≤n) : IntervalIntegrable (fun t:ℝ=>(1+t^2)*t^n) volume 0 1 :=
    ((continuous_const.add (continuous_id.pow 2)).mul (Real.continuous_rpow_const N)).intervalIntegrable _ _
  have F : responseValue (regularFG R b G d A)=c*(1/(1+1)+1/(1+3))-k*(1/(P+1)+1/(P+3)) := by
    calc
      _=∫t in (0:ℝ)..1,c*((1+t^2)*t^(1:ℝ))-k*((1+t^2)*t^P) := by
        apply intervalIntegral.integral_congr; intro t _; dsimp [regularFG,c,k,P]; rw [rpow_one]; ring
      _=_ := by rw [intervalIntegral.integral_sub ((I 1 zero_le_one).const_mul _) ((I P pp.le).const_mul _),
                      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
                      disk_moment (p:=1) (by norm_num),disk_moment (p:=P) (by linarith)]
  rw [F]; unfold c k P
  have a : 2*d-1≠0 := by linarith
  have e : 2*d+1≠0 := by linarith
  rw [show 2*d-2+1=2*d-1 by ring,show 2*d-2+3=2*d+1 by ring]
  field_simp [a,e]; ring

theorem first_law_with_matter {L G R d : ℝ} (lp : 0<L) (gp : 0<G) (rp : 0<R) (D : 3/2<d) (b A : ℝ) :
    HasDerivAt (areaEntropyShift L G R d A b)
      (boundaryModular R (CFTDensity L G b)-energyIntegral L R d A) 0 := by
  apply ((actual_response (FG_profile_cont D R b G A)).const_mul (2*π*L^2/(4*G))).congr_deriv
  rw [boundary_value rp,wedge_energy lp rp D,response_closed D]
  unfold closedEnergy CFTDensity
  field_simp [gp.ne',pi_ne_zero,(by linarith : 2*d-1≠0),(by linarith : 2*d+1≠0)] <;> ring

theorem relative_entropy_at_leading_order {L G R d : ℝ} (lp : 0<L) (gp : 0<G) (rp : 0<R) (D : 3/2<d) (b A : ℝ) :
    HasDerivAt (fun η:ℝ=>η*boundaryModular R (CFTDensity L G b)-areaEntropyShift L G R d A b η)
      (closedEnergy L R d A) 0 := by
  apply (((hasDerivAt_id' (0:ℝ)).mul_const (boundaryModular R (CFTDensity L G b))).fun_sub
    (first_law_with_matter lp gp rp D b A)).congr_deriv
  rw [wedge_energy lp rp D]; ring

theorem monotone_nested_regions {L d A R₁ R₂ : ℝ} (lp : 0<L) (D : 3/2<d) (nz : A≠0)
    (T : 0<R₁) (S : R₁<R₂) : closedEnergy L R₁ d A<closedEnergy L R₂ d A := by
  have powlt:=Real.rpow_lt_rpow T.le S (by linarith : 0<2*d)
  have a:=sq_pos_of_ne_zero nz
  have e : 0<2*d-1 := by linarith
  have k : 0<2*d+1 := by linarith
  have dp : 0<d := by linarith
  unfold closedEnergy
  apply div_lt_div_of_pos_right _ (mul_pos e k)
  exact mul_lt_mul_of_pos_left powlt (by positivity)

#print axioms first_law_with_matter
#print axioms relative_entropy_at_leading_order
end AdS4CFT3.BulkDiskModular
