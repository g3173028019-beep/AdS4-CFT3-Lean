import AdS4CFT3.TwistedFlavorPhysicalIndexCoefficient
import AdS4CFT3.TwistedFlavorTrueBarycenter
/-! # Absolute (not relative) selected CS flux insertion in original holonomies
The signed integer direction (+m,+m,−m,−m) has the on-shell
Chern--Simons holonomy observable below. This file evaluates that
observable times the actual genus-three handle, not just a ratio.
An identification of other magnetic directions is not inferred.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent Baryonic FlavorCertificate Physical
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

def originalCSInsertion {N:ℕ} (k:ℕ) (z:Point N):ℂ :=
  (-1:ℂ)^(N^2)*∏i:Fin N,(hol z (low i))^k

def csWeightedHandle {N:ℕ} (k:ℕ) (p:Region) (η:ℝ) (w:Point N) (m:ℤ) :=
  physicalHandle k p η w*(originalCSInsertion k (physicalPoint k η w))^m

theorem cs_insertion_nonzero {N:ℕ} (k:ℕ) (z:Point N):originalCSInsertion k z≠0:=by
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (prod_ne_zero_iff.mpr fun _ _=>pow_ne_zero _ (Complex.exp_ne_zero _))

theorem cs_insertion_log {N:ℕ} (k:ℕ) (z:Point N) :
    Real.log ‖originalCSInsertion k z‖=(k:ℝ)*∑i,(z (low i)).re := by
  simp only [originalCSInsertion,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_prod,hol,Complex.norm_exp]
  rw [Real.log_prod (fun i _=>(pow_pos (Real.exp_pos _) k).ne')]
  simp only [Real.log_pow,Real.log_exp,←Finset.mul_sum]

theorem true_weighted_flux_scale {N k:ℕ} (kp:0<k) (hn:0<N) {p:Region} {η:ℝ} {w:Point N}
    (S:State p (levelTime k kp) η w) (m:ℤ) :
    Real.log ‖csWeightedHandle k p η w m‖/sizeScale N=
      Real.log ‖physicalHandle k p η w‖/sizeScale N-(m:ℝ)*centerMoment k w:=by
  obtain ⟨r,rp,rh⟩:=Baryonic.positiveHandle kp S
  have nz:physicalHandle k p η w≠0:=by unfold physicalHandle;rw [rh];exact Complex.ofReal_ne_zero.mpr rp.ne'
  have cn:=cs_insertion_nonzero k (physicalPoint k η w)
  rw [csWeightedHandle,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr nz) (norm_ne_zero_iff.mpr (zpow_ne_zero m cn)),
    norm_zpow,Real.log_zpow,cs_insertion_log,add_div]
  have sum:(∑i,((physicalPoint k η w) (low i)).re)= -(sqrt N*(∑i,position w i)):=by
    rw [mul_sum,←sum_neg_distrib];apply sum_congr rfl;intro i _
    have eq:=physical_radius (k:=k) η w i
    change ((physicalPoint k η w) (low i)).re=rpart w i at eq;rw [eq,physical_scale hn,neg_neg]
  rw [sum];unfold centerMoment sizeScale
  have hN:0<(N:ℝ):=by exact_mod_cast hn
  field_simp [hN.ne',(sqrt_pos.mpr hN).ne'] <;>ring

theorem genuine_absolute_flux_handle {k:ℕ} (hk:0<k) {p:Region} {η:ℝ}
    (ha:0<p.α) (hb:0<p.β) (h:Independent.allowed p η) (m:ℤ)
    (w:∀n,Point n) (S:∀n,State p (levelTime k hk) η (w n)) :
    let D:=sortedD p η
    Tendsto (fun n=>Real.log ‖csWeightedHandle k p η (w n) m‖/sizeScale n)
      atTop (𝓝 (predictedHandleCoefficient D k-(m:ℝ)*response D k)) := by
  have base:=exact_original_selected_handle hk ha hb h w S
  have flux:=center_moment_limit hk h w S
  apply (base.sub (flux.const_mul (m:ℝ))).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (true_weighted_flux_scale hk hn (S n) m).symm

#print axioms genuine_absolute_flux_handle
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
