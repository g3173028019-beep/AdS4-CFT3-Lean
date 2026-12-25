import AdS4CFT3.DiskBlackBraneHorizonUpper
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Horizon entropy density from nonlinear disks at large radius

For any branch of regular rotational exterior disks, the fully
renormalized area excess divided by m^(2/3) tends to 1/2.
At fixed physical black-brane mass M, the renormalized RT entropy
per boundary disk area then tends to L² M^(2/3)/(4G), the areal
density of the planar horizon. Global existence of such a branch
is not claimed. No smoothness of the branch in m is assumed.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

theorem normalized_remainder {m : ℝ} (hm : 512≤m) {u p : ℝ→ℝ} (s : Extremal m u p) :
    1/2-8/m^(2/9:ℝ) ≤ excessArea m u p/m^(2/3:ℝ) ∧
      excessArea m u p/m^(2/3:ℝ) ≤ 1/2+4/m^(1/9:ℝ) := by
  let r := m^(1/9:ℝ)
  have mp : 0<m := by linarith
  have rp : 0<r := rpow_pos_of_pos mp _
  have r2 : 2≤r := by
    calc
      (2:ℝ) = ((2:ℝ)^9)^(1/9:ℝ) := by rw [←rpow_natCast_mul (show (0:ℝ)≤2 by norm_num)]; norm_num
      _ ≤ _ := rpow_le_rpow (by norm_num) (by norm_num; exact hm) (by norm_num)
  have mass : (r^3)^3=m := by
    calc
      _ = r^9 := by ring
      _ = m^((1/9:ℝ)*(9:ℕ)) := (rpow_mul_natCast mp.le _ 9).symm
      _ = m := by norm_num
  have D : r^6=m^(2/3:ℝ) := by
    change (m^(1/9:ℝ))^6=_
    rw [←rpow_mul_natCast mp.le]; norm_num
  have T : r^2=m^(2/9:ℝ) := by
    change (m^(1/9:ℝ))^2=_
    rw [←rpow_mul_natCast mp.le]; norm_num
  have S : Extremal ((r^3)^3) u p := mass.symm ▸ s
  have L := horizon_coefficient_lower r2 S
  have H := horizon_coefficient_upper r2 S
  rw [mass] at L H
  rw [←D,←T]
  constructor
  · apply (le_div_iff₀ (pow_pos rp 6)).mpr
    calc
      _ = r^6/2-8*r^4 := by field_simp [rp.ne'] <;> ring
      _ ≤ _ := L
  · apply (div_le_iff₀ (pow_pos rp 6)).mpr
    calc
      _ ≤ r^6/2+4*r^5 := H
      _ = (1/2+4/r)*r^6 := by field_simp [rp.ne'] <;> ring

theorem horizon_area_ratio {ι : Type*} {l : Filter ι} {m : ι→ℝ} {u p : ι→ℝ→ℝ}
    (large : Tendsto m l atTop) (solutions : ∀ᶠ x in l, Extremal (m x) (u x) (p x)) :
    Tendsto (fun x=>excessArea (m x) (u x) (p x)/(m x)^(2/3:ℝ)) l (𝓝 (1/2:ℝ)) := by
  have lerr : Tendsto (fun x=>8/(m x)^(2/9:ℝ)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/9)).comp large)
  have herr : Tendsto (fun x=>4/(m x)^(1/9:ℝ)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/9)).comp large)
  have cut := large.eventually_ge_atTop 512
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g:=fun x=>1/2-8/(m x)^(2/9:ℝ)) (h:=fun x=>1/2+4/(m x)^(1/9:ℝ))
  · simpa only [sub_zero] using tendsto_const_nhds.sub lerr
  · simpa only [add_zero] using tendsto_const_nhds.add herr
  · filter_upwards [cut,solutions] with x h H; exact (normalized_remainder h H).1
  · filter_upwards [cut,solutions] with x h H; exact (normalized_remainder h H).2

theorem renormalized_horizon_ratio {ι : Type*} {l : Filter ι} {m : ι→ℝ} {u p : ι→ℝ→ℝ}
    (large : Tendsto m l atTop) (sol : ∀ᶠ x in l, Extremal (m x) (u x) (p x)) :
    Tendsto (fun x=>(excessArea (m x) (u x) (p x)-1)/(m x)^(2/3:ℝ)) l (𝓝 (1/2:ℝ)) := by
  have z : Tendsto (fun x=>1/(m x)^(2/3:ℝ)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3)).comp large)
  have D := (horizon_area_ratio large sol).sub z
  simpa only [sub_zero,sub_div] using D

/-- RT area divided by 4G with angular integral restored and physical
cutoff already removed (the finite vacuum term is retained). -/
def renEntropy (L G m : ℝ) (u p : ℝ→ℝ) : ℝ :=
  2*Real.pi*L^2/(4*G)*(excessArea m u p-1)

theorem horizon_entropy_density {L G M : ℝ} (hM : 0<M) (hG : 0<G)
    {u p : ℝ→ℝ→ℝ} (sol : ∀ᶠ R in atTop, Extremal (M*R^3) (u R) (p R)) :
    Tendsto (fun R=>renEntropy L G (M*R^3) (u R) (p R)/(Real.pi*R^2)) atTop (𝓝 (L^2*M^(2/3:ℝ)/(4*G))) := by
  have large : Tendsto (fun R:ℝ=>M*R^3) atTop atTop := (tendsto_pow_atTop (by decide : 3≠0)).const_mul_atTop hM
  let C := 2*L^2*M^(2/3:ℝ)/(4*G)
  have H := (renormalized_horizon_ratio large sol).const_mul C
  have Lmt : C*(1/2)=L^2*M^(2/3:ℝ)/(4*G) := by unfold C; ring
  rw [Lmt] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  have powR : (M*R^3)^(2/3:ℝ) = M^(2/3:ℝ)*R^2 := by
    rw [mul_rpow hM.le (pow_nonneg hR.le _),←rpow_natCast_mul hR.le]
    norm_num
  unfold C renEntropy
  rw [powR]
  field_simp [hG.ne',Real.pi_ne_zero,hR.ne',(rpow_pos_of_pos hM (2/3:ℝ)).ne'] <;> ring

#print axioms normalized_remainder
#print axioms horizon_area_ratio
#print axioms horizon_entropy_density
end AdS4CFT3.DiskThermal.BlackBrane
