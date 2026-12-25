import AdS4CFT3.MABJMPotential
import Mathlib.Analysis.MeanInequalities
/-! Independent boundary free-energy extremization and bulk vacuum
calculation. The restricted large-N localization functional and
mABJM mass superpotential R-charge constraint are named physical
inputs from Jafferis et al. arXiv:1103.1181 and Bobev et al.
arXiv:1812.01026. The ratio is a consequence, not supplied as input. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real

def boundaryRatio (a b c d:ℝ):ℝ:=4*sqrt (a*b*c*d)
def bulkRatio (t X:ℝ):ℝ:=6/(-potential t X)

theorem product_bound_three {a b c:ℝ}(ha:0≤a)(hb:0≤b)(hc:0≤c)(h:a+b+c=1):
    a*b*c≤1/27:=by
  have L:=Real.geom_mean_le_arith_mean3_weighted
      (w₁:=1/3) (w₂:=1/3) (w₃:=1/3) (by norm_num) (by norm_num) (by norm_num) ha hb hc (by norm_num)
  rw [←Real.mul_rpow ha hb,←Real.mul_rpow (mul_nonneg ha hb) hc] at L
  have h1:(a*b*c)^(1/3:ℝ)≤1/3:=by linarith
  have e:=pow_le_pow_left₀ (Real.rpow_nonneg (mul_nonneg (mul_nonneg ha hb) hc) _) h1 3
  rw [←Real.rpow_mul_natCast (mul_nonneg (mul_nonneg ha hb) hc)] at e
  norm_num at e
  exact e

theorem product_bound_four {a b c d:ℝ}(ha:0≤a)(hb:0≤b)(hc:0≤c)(hd:0≤d)(h:a+b+c+d=2):
    a*b*c*d≤1/16:=by
  have L:=Real.geom_mean_le_arith_mean4_weighted
      (w₁:=1/4) (w₂:=1/4) (w₃:=1/4) (w₄:=1/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ha hb hc hd (by norm_num)
  rw [←Real.mul_rpow ha hb,←Real.mul_rpow (mul_nonneg ha hb) hc,
    ←Real.mul_rpow (mul_nonneg (mul_nonneg ha hb) hc) hd] at L
  have h1:(a*b*c*d)^(1/4:ℝ)≤1/2:=by linarith
  have e:=pow_le_pow_left₀ (Real.rpow_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha hb) hc) hd) _) h1 4
  rw [←Real.rpow_mul_natCast (mul_nonneg (mul_nonneg (mul_nonneg ha hb) hc) hd)] at e
  norm_num at e
  exact e

theorem UV_extremization {a b c d:ℝ}(ha:0≤a)(hb:0≤b)(hc:0≤c)(hd:0≤d)(h:a+b+c+d=2):
    boundaryRatio a b c d≤boundaryRatio (1/2) (1/2) (1/2) (1/2):=by
  have e:=sqrt_le_sqrt (product_bound_four ha hb hc hd h)
  unfold boundaryRatio
  norm_num only [show (1/2:ℝ)*(1/2)*(1/2)*(1/2)=1/16 by norm_num]
  linarith

theorem IR_extremization {a b c:ℝ}(ha:0≤a)(hb:0≤b)(hc:0≤c)(h:a+b+c=1):
    boundaryRatio 1 a b c≤boundaryRatio 1 (1/3) (1/3) (1/3):=by
  have e:=sqrt_le_sqrt (product_bound_three ha hb hc h)
  unfold boundaryRatio
  norm_num only [one_mul,show (1/3:ℝ)*(1/3)*(1/3)=1/27 by norm_num]
  linarith

theorem UV_boundary_value:boundaryRatio (1/2) (1/2) (1/2) (1/2)=1:=by
  unfold boundaryRatio
  have e:sqrt ((1/2:ℝ)*(1/2)*(1/2)*(1/2))=1/4:=by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by norm_num)).mp
    rw [sq_sqrt (by norm_num)];norm_num
  rw [e];norm_num

theorem IR_boundary_value:boundaryRatio 1 (1/3) (1/3) (1/3)=4/(3*sqrt 3):=by
  unfold boundaryRatio
  have e:sqrt (1*(1/3:ℝ)*(1/3)*(1/3))=1/(3*sqrt 3):=by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (by norm_num),div_pow,mul_pow,sq_sqrt (by norm_num)]
    norm_num
  rw [e];ring

theorem UV_bulk_value:bulkRatio 0 0=1:=by rw [bulkRatio,UV_potential];norm_num
theorem IR_bulk_value:bulkRatio warner (1/3)=4/(3*sqrt 3):=by
  rw [bulkRatio,IR_potential]
  have n:sqrt (3:ℝ)≠0:=(sqrt_pos.mpr (by norm_num)).ne'
  field_simp [n];ring

theorem two_sided_matching:
    boundaryRatio (1/2) (1/2) (1/2) (1/2)=bulkRatio 0 0 ∧
    boundaryRatio 1 (1/3) (1/3) (1/3)=bulkRatio warner (1/3) ∧
    bulkRatio warner (1/3)<bulkRatio 0 0:=by
  rw [UV_boundary_value,UV_bulk_value,IR_boundary_value,IR_bulk_value]
  refine ⟨rfl,rfl,?_⟩
  apply (div_lt_one (by positivity)).mpr
  have h:=sq_sqrt (by norm_num : (0:ℝ)≤3)
  nlinarith [sqrt_nonneg (3:ℝ)]

#print axioms UV_extremization
#print axioms IR_extremization
#print axioms two_sided_matching
end AdS4CFT3.MABJM
