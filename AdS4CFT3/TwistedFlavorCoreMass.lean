import AdS4CFT3.TwistedFlavorPositiveCore
import AdS4CFT3.TwistedFlavorEmpiricalMesh
/-! # Testing through collapsed density walls
The coercive core exhausts the continuum probability even though
the optimal density or its interaction cost may jump at endpoint walls. -/
noncomputable section
namespace AdS4CFT3.Twisted.FlavorCertificate
open Real Set Filter MeasureTheory
open scoped Topology
def guard (D:Charges)(k t:ℝ):ℝ:=min 1 (max 0 (min (t-start D k) (stop D k-t)))
def core (D:Charges)(k t:ℝ):ℝ:=guard D k t*P D (phaseLevel D k t)
def clip (D:Charges)(k:ℝ)(n:ℕ)(t:ℝ):ℝ:=min 1 ((n:ℝ)*core D k t)
theorem guard_range (D:Charges)(k t:ℝ):guard D k t∈Icc 0 1:=⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩
theorem core_range {D:Charges}(H:D.positive)(ho:D.ordered){k:ℝ}(hk:0<k)(t:ℝ):
    core D k t∈Icc 0 (P D (phaseLevel D k t)):=by
  have Pn:=P_nonneg H ho (level_point H hk t).angle;have g:=guard_range D k t
  exact ⟨mul_nonneg g.1 Pn,(mul_le_mul_of_nonneg_right g.2 Pn).trans_eq (one_mul _)⟩
theorem clip_range {D:Charges}(H:D.positive)(ho:D.ordered){k:ℝ}(hk:0<k)(n:ℕ)(t:ℝ):clip D k n t∈Icc 0 1:=
  ⟨le_min zero_le_one (mul_nonneg (Nat.cast_nonneg n) (core_range H ho hk t).1),min_le_left ..⟩
theorem clip_sq {D:Charges}(H:D.positive)(ho:D.ordered){k:ℝ}(hk:0<k)(n:ℕ)(t:ℝ):(clip D k n t)^2≤(n:ℝ)*P D (phaseLevel D k t):=by
  have l:=clip_range H ho hk n t
  calc
    _≤clip D k n t:=by nlinarith only [mul_nonneg l.1 (sub_nonneg.mpr l.2)]
    _≤(n:ℝ)*core D k t:=min_le_right .. 
    _≤_:=mul_le_mul_of_nonneg_left (core_range H ho hk t).2 (Nat.cast_nonneg n)
theorem clip_cont {D:Charges}(H:D.positive)(ho:D.ordered)(k:ℝ)(n:ℕ):Continuous (clip D k n):=by
  have V:=voltage_cont (k:=k) H ho;unfold clip core guard P;fun_prop
theorem clip_out {D:Charges}{k t:ℝ}(z:t<start D k ∨ stop D k≤t)(n:ℕ):clip D k n t=0:=by
  have o:min (t-start D k) (stop D k-t)≤0:=by rcases z with l|r;exact (min_le_left ..).trans (sub_nonpos.mpr l.le);exact (min_le_right ..).trans (sub_nonpos.mpr r)
  simp [clip,core,guard,max_eq_left o]
theorem core_mass {D:Charges}(H:D.positive)(ho:D.ordered){k:ℝ}(hk:0<k):
    Tendsto (fun n:ℕ=>average D k (clip D k n)) atTop (𝓝 1):=by
  let r:=rhoLevel D k;have R:Integrable r:=level_rho_int H ho hk;have rn(t:ℝ):0≤r t:=(level_point H hk t).density
  let f:=fun n t=>clip D k n t*r t
  have c(n:ℕ):AEStronglyMeasurable (f n) volume:=(clip_cont H ho k n).aestronglyMeasurable.mul R.aestronglyMeasurable
  have b(n:ℕ):∀ᵐ t:ℝ,‖f n t‖≤r t:=ae_of_all _ (fun t=>by
    have z:=clip_range H ho hk n t
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤f n t from mul_nonneg z.1 (rn t))]
    exact (mul_le_mul_of_nonneg_right z.2 (rn t)).trans_eq (one_mul _))
  have L:∀ᵐ t:ℝ,Tendsto (fun n=>f n t) atTop (𝓝 (r t)):=by
    filter_upwards [almost_positive H ho hk,volume.ae_ne (start D k)] with t pos ne
    by_cases z:r t=0
    · simp [f,z]
    · have pp:0<P D (phaseLevel D k t):=pos.resolve_left z
      have o:¬(t<start D k ∨ stop D k≤t):=fun h=>z (outside_zero H ho hk h)
      have l:start D k<t:=lt_of_le_of_ne (le_of_not_gt (fun e=>o (Or.inl e))) (Ne.symm ne)
      have h:t<stop D k:=lt_of_not_ge (fun e=>o (Or.inr e))
      have G:0<guard D k t:=lt_min (by norm_num) ((lt_min (sub_pos.mpr l) (sub_pos.mpr h)).trans_le (le_max_right ..))
      have CP:0<core D k t:=mul_pos G pp
      have T:Tendsto (fun n:ℕ=>(n:ℝ)*core D k t) atTop atTop:=tendsto_natCast_atTop_atTop.atTop_mul_const CP
      apply tendsto_const_nhds.congr';filter_upwards [T.eventually_ge_atTop 1] with n nb;simp [f,clip,min_eq_left nb]
  simpa only [average,f,r,level_normalized H ho hk] using (tendsto_integral_of_dominated_convergence r c R b L)
#print axioms core_mass
end AdS4CFT3.Twisted.FlavorCertificate
