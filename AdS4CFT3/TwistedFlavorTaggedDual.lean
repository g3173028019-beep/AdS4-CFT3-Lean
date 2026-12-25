import AdS4CFT3.TwistedFlavorContinuumLevel
import Mathlib.MeasureTheory.Integral.Average
/-! # A sampled dual certificate which loses no quadrature mass
Choose a tag in each cell where the actual dual background is no larger
than its integral average. This works even for collapsed saturated
tails and requires no unproved regularity of a minimizer. -/
noncomputable section
namespace AdS4CFT3.Twisted.FlavorCertificate
open Finset Charges Set MeasureTheory Filter
def bg (D:Charges)(k t:ℝ):ℝ:=P D (phaseLevel D k t)*(rhoLevel D k t)^2
def μk (D:Charges)(k:ℝ):ℝ:=Real.sqrt k*price D
theorem bg_identity {D:Charges}(H:D.positive){k:ℝ}(hk:0<k)(t:ℝ):
    bg D k t=μk D k*rhoLevel D k t-loss D (k*t) (rhoLevel D k t) (phaseLevel D k t):=by
  have E:=(level_point H hk t).vacuum;unfold bg μk loss slope at *;linear_combination E
theorem bg_nonneg {D:Charges}(H:D.positive)(ho:D.ordered){k:ℝ}(hk:0<k)(t:ℝ):0≤bg D k t:=
  mul_nonneg (P_nonneg H ho (level_point H hk t).angle) (sq_nonneg _)
theorem bg_int {D:Charges}(H:D.positive)(ho:D.ordered){k:ℝ}(hk:0<k):Integrable (bg D k):=by
  have E:(bg D k)=(fun t=>μk D k*rhoLevel D k t-loss D (k*t) (rhoLevel D k t) (phaseLevel D k t)):=funext (bg_identity H hk)
  rw [E];exact ((level_rho_int H ho hk).const_mul _).sub (level_saddle_int H ho hk)
theorem bg_integral {D:Charges}(H:D.positive)(ho:D.ordered){k:ℝ}(hk:0<k):(∫t:ℝ,bg D k t)=μk D k/3:=by
  simp only [bg_identity H hk]
  rw [integral_sub (f:=fun t=>μk D k*rhoLevel D k t) (g:=fun t=>loss D (k*t) (rhoLevel D k t) (phaseLevel D k t)) ((level_rho_int H ho hk).const_mul _) (level_saddle_int H ho hk),integral_const_mul,level_normalized H ho hk,
    show (∫t:ℝ,loss D (k*t) (rhoLevel D k t) (phaseLevel D k t))=_ from level_saddle_value H ho hk]
  unfold μk;ring
theorem cell_dual {D:Charges}(H:D.positive)(ho:D.ordered){k δ ν:ℝ}(hk:0<k)(hd:0<δ)(hν:0≤ν)(c:ℝ):
    μk D k*ν-δ*bg D k c≤k*c*ν*phaseLevel D k c+P D (phaseLevel D k c)*ν^2/δ:=by
  let v:=phaseLevel D k c;let r:=rhoLevel D k c
  have K:=level_point H hk c
  have A:μk D k≤k*c*v+2*P D v*r:=K.price
  have B:=mul_nonneg (P_nonneg H ho K.angle) (sq_nonneg (ν-δ*r))
  change μk D k*ν-δ*(P D v*r^2)≤k*c*ν*v+P D v*ν^2/δ
  rw [add_comm (k*c*ν*v) _,←sub_le_iff_le_add,le_div_iff₀ hd]
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right A hν) hd.le,B]
theorem tagged_background {D:Charges}(H:D.positive)(ho:D.ordered){k δ:ℝ}(hk:0<k)(hd:0<δ)(a:ℝ):
    ∃c∈Ico a (a+δ),δ*bg D k c≤∫t in Ico a (a+δ),bg D k t:=by
  have ne:volume (Ico a (a+δ))≠0:=by rw [Real.volume_Ico,ENNReal.ofReal_ne_zero_iff];linarith
  obtain ⟨c,hc,lc⟩:=exists_le_setAverage (μ:=volume) ne (measure_Ico_lt_top.ne) (bg_int H ho hk).integrableOn
  refine ⟨c,hc,?_⟩;rw [setAverage_eq,Real.volume_real_Ico,add_sub_cancel_left,max_eq_left hd.le,smul_eq_mul] at lc
  exact (mul_le_mul_of_nonneg_left lc hd.le).trans_eq (by field_simp)
theorem dual_tags {M:ℕ}{D:Charges}(H:D.positive)(ho:D.ordered){k δ:ℝ}(hk:0<k)(hd:0<δ)(a:Fin M→ℝ)
    (sep:Pairwise fun i j=>Disjoint (Ico (a i) (a i+δ)) (Ico (a j) (a j+δ))):
    ∃c:Fin M→ℝ,(∀i,c i∈Ico (a i) (a i+δ)) ∧ (∑i,δ*bg D k (c i))≤μk D k/3:=by
  choose c m g using (fun i:Fin M=>tagged_background H ho hk hd (a i))
  refine ⟨c,m,(sum_le_sum (s:=univ) fun i _=>g i).trans ?_⟩
  let U:=fun i:Fin M=>Ico (a i) (a i+δ)
  have I:=bg_int H ho hk
  have eq:(∫t in ⋃i,U i,bg D k t)=∑i,∫t in U i,bg D k t:=integral_iUnion_fintype (fun _=>measurableSet_Ico) sep (fun _=>I.integrableOn)
  rw [←bg_integral H ho hk,←eq]
  exact setIntegral_le_integral I (Eventually.of_forall (bg_nonneg H ho hk))
theorem voltage_abs {D:Charges}{v:ℝ}(h:volt D v):|v|≤max D.c D.a:=abs_le.mpr ⟨by linarith [h.1,le_max_left D.c D.a],h.2.trans (le_max_right ..)⟩
#print axioms cell_dual
#print axioms dual_tags
end AdS4CFT3.Twisted.FlavorCertificate
