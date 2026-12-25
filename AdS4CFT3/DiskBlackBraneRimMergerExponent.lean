import AdS4CFT3.DiskBlackBraneDeepestRimPoint
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# A square-root merger of off-center RT intersection curves

At any last tangency strictly above the smaller tip, the Heron
discriminant has a simple zero. At an internal contact the slope
difference controls the zero; at an external contact the slope sum
controls it. This yields a positive, computable square-root opening
coefficient for the pair of actual bulk branches. No analyticity or
near-vacuum expansion of either physical extremal is used.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

def thermalHeron (M r R d t : ℝ) :=
  chordDiscriminant (transverseExtent M r t) (transverseExtent M R t) d
def heronRate (a b u v d : ℝ) :=
  (2*(a+b)*(u+v))*(d^2-(b-a)^2)-((a+b)^2-d^2)*(2*(b-a)*(v-u))
def physicalHeronRate (M r R d t : ℝ) :=
  heronRate (transverseExtent M r t) (transverseExtent M R t) (transverseSlope M r t) (transverseSlope M R t) d

theorem thermalHeron_derivative {M r R d t : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R)
    (I : t∈Ioo (0:ℝ) (capDepth M r)) :
    HasDerivAt (thermalHeron M r R d) (physicalHeronRate M r R d t) t := by
  have a := fixedDepth_dimension_derivative hM hr I
  have b := fixedDepth_dimension_derivative hM (hr.trans rR) ⟨I.1,I.2.trans (capDepth_strict hM hr rR)⟩
  have H := (((a.fun_add b).fun_pow 2).sub_const (d^2)).fun_mul
    ((hasDerivAt_const t (d^2)).fun_sub ((b.fun_sub a).fun_pow 2))
  convert H using 1
  · rfl
  · unfold physicalHeronRate heronRate; ring

theorem internal_heron_rate {a b u v : ℝ} :
    heronRate a b u v (b-a)= -(8*a*b*(b-a)*(v-u)) := by unfold heronRate; ring

theorem external_heron_rate {a b u v : ℝ} :
    heronRate a b u v (a+b)=8*a*b*(a+b)*(u+v) := by unfold heronRate; ring

theorem simple_thermal_contact_zero {M r R d t : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R)
    (I : t∈Ioo (0:ℝ) (capDepth M r)) (tan : contactGap M r R t=d ∨ contactSum M r R t=d) :
    thermalHeron M r R d t=0 ∧ physicalHeronRate M r R d t<0 := by
  let a := transverseExtent M r t
  let b := transverseExtent M R t
  let u := transverseSlope M r t
  let v := transverseSlope M R t
  have A : 0<a := transverseExtent_pos hM hr I
  have AB : a<b := transverse_extent_order hM hr rR (Ioo_subset_Ioc_self I)
  have B : 0<b := A.trans AB
  have U : u<0 := transverseSlope_neg hM hr I
  have V : v<0 := transverseSlope_neg hM (hr.trans rR) ⟨I.1,I.2.trans (capDepth_strict hM hr rR)⟩
  have UV : u<v := thermal_tilt_order hM hr rR I
  change chordDiscriminant a b d=0 ∧ heronRate a b u v d<0
  rcases tan with g|s
  · have e : b-a=d := g; rw [←e,internal_heron_rate]
    exact ⟨by simp [chordDiscriminant],neg_lt_zero.mpr (by positivity)⟩
  · have e : a+b=d := (add_comm a b).trans s; rw [←e,external_heron_rate]
    exact ⟨by simp [chordDiscriminant],mul_neg_of_pos_of_neg (by positivity) (add_neg U V)⟩

/-- The squared chord is proportional to the signed discriminant on
the crossing side. Its linear-depth coefficient is strictly positive. -/
theorem thermalHeron_merger_limit {M r R d t : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R)
    (I : t∈Ioo (0:ℝ) (capDepth M r)) (tan : contactGap M r R t=d ∨ contactSum M r R t=d) :
    Tendsto (fun z=>thermalHeron M r R d z/(t-z)) (𝓝[<] t) (𝓝 (-(physicalHeronRate M r R d t))) := by
  have H := ((hasDerivAt_iff_tendsto_slope_left_right.mp (thermalHeron_derivative (d:=d) hM hr rR I)).1).neg
  have Z := (simple_thermal_contact_zero hM hr rR I tan).1
  apply H.congr'
  apply Eventually.of_forall; intro z
  change -((z-t)⁻¹*(thermalHeron M r R d z-thermalHeron M r R d t))=thermalHeron M r R d z/(t-z)
  rw [Z,sub_zero,←neg_sub z t,div_neg,div_eq_mul_inv,mul_comm]

theorem thermalChord_square_root_merger {M r R d t : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R) (dp : 0<d)
    (I : t∈Ioo (0:ℝ) (capDepth M r)) (tan : contactGap M r R t=d ∨ contactSum M r R t=d) :
    0<sqrt (-(physicalHeronRate M r R d t))/(2*d) ∧
      Tendsto (fun z=>thermalChordY M r R d z/sqrt (t-z)) (𝓝[<] t) (𝓝 (sqrt (-(physicalHeronRate M r R d t))/(2*d))) := by
  have G := (simple_thermal_contact_zero hM hr rR I tan).2
  refine ⟨div_pos (sqrt_pos.mpr (neg_pos.mpr G)) (by positivity),?_⟩
  have H := (thermalHeron_merger_limit hM hr rR I tan).sqrt.div_const (2*d)
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with z (p : z<t)
  change sqrt (thermalHeron M r R d z/(t-z))/(2*d)=sqrt (thermalHeron M r R d z)/(2*d)/sqrt (t-z)
  rw [Real.sqrt_div' _ (sub_nonneg.mpr p.le)]
  ring

#print axioms simple_thermal_contact_zero
#print axioms thermalChord_square_root_merger
end AdS4CFT3.DiskThermal.BlackBrane
