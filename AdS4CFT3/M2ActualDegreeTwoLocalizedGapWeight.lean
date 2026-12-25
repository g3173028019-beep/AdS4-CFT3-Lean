import AdS4CFT3.M2ActualDegreeTwoTraceSelfFeature
import AdS4CFT3.M2AllRankProtectedTraceLocalizedGram

/-! # Actual localized degree-two diagonal edge weight deficit

At two equal-color loop edges the physical forward/2 kernel
has weight 1/4. At a two-cycle crossing of two colors it
has weight (1-tanh²(gap/2))/4. Their difference is nonnegative
and strictly positive for distinct Cartan coordinates. Its
original positive normalized Fermi-minor average is strictly
positive for distinct color labels: exhibit the actual
separated Cartan point with positive minor and use the
integration theorem for continuous nonnegative functions.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2ActualDegreeTwoLocalizedGapWeight
open Finset Real MeasureTheory QuantumGas
open M2AllRankOrdered (forward)
open Oscillatory (Vec)
open M2AllRankTraceGram (TraceType Coloring edgeWord edgeWeight averagedEdgeWeight vacuumMinorMass
  vacuum_minor_mass_pos separated_minor_positive real_edge_minor_integrable edge_weight_tame)
variable {N:ℕ}

def twoCycle:TraceType 2:=Equiv.swap 0 1

def gap (x:Vec N) (u:Coloring N 2):ℝ:=(x (u 0)-x (u 1))/2

theorem identity_edge_weight (x:Vec N) (u:Coloring N 2):
    edgeWeight x (edgeWord (1:TraceType 2) u)=1/4:=by
  unfold edgeWeight
  rw [Fin.prod_univ_two]
  norm_num [edgeWord,forward]

theorem cycle_edge_weight (x:Vec N) (u:Coloring N 2):
    edgeWeight x (edgeWord twoCycle u)=(1-tanh (gap x u)^2)/4:=by
  unfold edgeWeight
  rw [Fin.prod_univ_two]
  simp only [edgeWord,twoCycle,Equiv.swap_apply_left,Equiv.swap_apply_right,forward,gap]
  rw [show (x (u 1)-x (u 0))/2= -((x (u 0)-x (u 1))/2) by ring,tanh_neg]
  ring

def deficit (x:Vec N) (u:Coloring N 2):ℝ:=1/4-edgeWeight x (edgeWord twoCycle u)

theorem exact_deficit (x:Vec N) (u:Coloring N 2):deficit x u=tanh (gap x u)^2/4:=by
  rw [deficit,cycle_edge_weight]
  ring

theorem deficit_nonneg (x:Vec N) (u:Coloring N 2):0≤deficit x u:=by
  rw [exact_deficit]
  positivity

theorem separated_deficit_positive (u:Coloring N 2) (U:u 0≠u 1):
    0<deficit (fun i:Fin N=>(i:ℝ)) u:=by
  rw [exact_deficit]
  apply div_pos _ (by norm_num)
  apply sq_pos_of_ne_zero
  rw [tanh_eq_sinh_div_cosh]
  apply div_ne_zero _ (cosh_pos _).ne'
  apply sinh_ne_zero.mpr
  unfold gap
  have G:((u 0).val:ℝ)≠((u 1).val:ℝ):=by exact_mod_cast Fin.val_ne_of_ne U
  exact div_ne_zero (sub_ne_zero.mpr G) (by norm_num)

def averagedDeficit (u:Coloring N 2):ℝ:=1/4-averagedEdgeWeight (edgeWord twoCycle u)

theorem actual_deficit_integrable (u:Coloring N 2):
    Integrable (fun x:Vec N=>minor 1 x*deficit x u):=by
  have E:(fun x:Vec N=>minor 1 x*deficit x u)=
      (fun x:Vec N=>minor 1 x*(1/4)-minor 1 x*edgeWeight x (edgeWord twoCycle u)):=by
    funext x
    rw [deficit,mul_sub]
  rw [E]
  exact ((minor_integrable (k:=1) (by decide)).mul_const _).sub (real_edge_minor_integrable _)

theorem actual_identity_averaged_weight (u:Coloring N 2):
    averagedEdgeWeight (edgeWord (1:TraceType 2) u)=1/4:=by
  unfold averagedEdgeWeight
  simp_rw [identity_edge_weight]
  rw [integral_mul_const]
  change (vacuumMinorMass N*(1/4))/vacuumMinorMass N=1/4
  field_simp [(vacuum_minor_mass_pos N).ne']

theorem actual_deficit_integral (u:Coloring N 2):
    averagedDeficit u=(∫x:Vec N,minor 1 x*deficit x u)/vacuumMinorMass N:=by
  unfold averagedDeficit averagedEdgeWeight
  have E:(fun x:Vec N=>minor 1 x*deficit x u)=
      (fun x:Vec N=>minor 1 x*(1/4)-minor 1 x*edgeWeight x (edgeWord twoCycle u)):=by
    funext x
    rw [deficit,mul_sub]
  rw [E,integral_sub ((minor_integrable (k:=1) (by decide)).mul_const _)
    (real_edge_minor_integrable _),integral_mul_const]
  change 1/4-(∫x:Vec N,minor 1 x*edgeWeight x (edgeWord twoCycle u))/vacuumMinorMass N=
    (vacuumMinorMass N*(1/4)-(∫x:Vec N,minor 1 x*edgeWeight x (edgeWord twoCycle u)))/vacuumMinorMass N
  field_simp [(vacuum_minor_mass_pos N).ne']

theorem actual_deficit_average_nonneg (u:Coloring N 2):0≤averagedDeficit u:=by
  rw [actual_deficit_integral]
  apply div_nonneg _ (vacuum_minor_mass_pos N).le
  apply integral_nonneg
  intro x
  exact mul_nonneg (minor_bounds (k:=1) (by decide) x).1 (deficit_nonneg x u)

theorem actual_deficit_average_pos (u:Coloring N 2) (U:u 0≠u 1):0<averagedDeficit u:=by
  rw [actual_deficit_integral]
  apply div_pos _ (vacuum_minor_mass_pos N)
  have W:Continuous (fun x:Vec N=>edgeWeight x (edgeWord twoCycle u)):=by
    have C:=Complex.continuous_re.comp (edge_weight_tame (edgeWord twoCycle u)).cont
    simpa only [Function.comp_def,Complex.ofReal_re] using C
  have C:Continuous (fun x:Vec N=>minor 1 x*deficit x u):=
    (continuous_minor (k:=1) (by decide)).mul (continuous_const.sub W)
  apply integral_pos_of_integrable_nonneg_ne_zero C (actual_deficit_integrable u)
    (fun x=>mul_nonneg (minor_bounds (k:=1) (by decide) x).1 (deficit_nonneg x u))
    (x:=fun i:Fin N=>(i:ℝ))
  exact (mul_pos (separated_minor_positive N) (separated_deficit_positive u U)).ne'

end M2ActualDegreeTwoLocalizedGapWeight
#print axioms AdS4CFT3.M2ActualDegreeTwoLocalizedGapWeight.actual_deficit_average_pos
