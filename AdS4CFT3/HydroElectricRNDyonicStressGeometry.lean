import AdS4CFT3.HydroElectricRNDyonicEquilibriumPressure
import AdS4CFT3.PlanarRNBackground
/-!
# Checking the dyonic stress against the actual four-index Einstein equations

The magnetic term is a real F_xy=B, not an imaginary electric charge.
The Maxwell invariant changes its sign between E² and B² whereas the
energy-momentum source of the diagonal radial metric depends on their
sum. We compute both contractions and identify the exterior solution.
-/
noncomputable section
set_option maxHeartbeats 500000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium
open AdS4CFT3.Renyi.Shape.Tensor AdS4CFT3.Graviton

def field (n b r:ℝ) (i j:I4):ℝ:=
  BG.electric n r i j+(if i=2 ∧ j=3 then b else if i=3 ∧ j=2 then -b else 0)
def invariant (g:I4→AdS4CFT3.Renyi.Shape.Tensor.J) (n b r:ℝ):ℝ:=∑i:I4,∑j:I4,(field n b r i j)^2/((g i).x*(g j).x)
def einsteinSource (g:I4→AdS4CFT3.Renyi.Shape.Tensor.J) (n b r:ℝ) (i j:I4):ℝ:=
  (∑l:I4,field n b r i l*field n b r j l/(g l).x)/2-
    (if i=j then (g i).x else 0)*(3+invariant g n b r/8)

theorem signed_invariant {r f:ℝ} (rn:r≠0) (fn:f≠0) (p d n b:ℝ):
    invariant (BG.jet r f p d) n b r=2*(b^2-n^2)/r^4:=by
  norm_num [invariant,field,BG.electric,BG.jet,radial,Fin.sum_univ_four]
  field_simp [rn,fn] <;>ring

theorem rotated_stress {r f:ℝ} (rn:r≠0) (fn:f≠0) (p d n b:ℝ) (i j:I4):
    einsteinSource (BG.jet r f p d) n b r i j=BG.matter (BG.jet r f p d) (normCharge n b) r i j:=by
  rw [BG.stress rn fn];unfold einsteinSource;rw [signed_invariant rn fn]
  simp only [normCharge,Real.sq_sqrt (add_nonneg (sq_nonneg n) (sq_nonneg b))]
  fin_cases i <;>fin_cases j <;>norm_num [field,BG.electric,BG.jet,radial,Fin.sum_univ_four] <;>field_simp [rn,fn] <;>ring

theorem dyonic_einstein {a n b:ℝ} (charge:n^2+b^2=4*a) (hot:a<3) {x:Point} (hr:1<x.r) (i j:I4):
    coordinateRic (BG.fields a) x i j=einsteinSource (rows (BG.fields a) x) n b x.r i j:=by
  have e:=BG.einstein_maxwell (μ:=normCharge n b) (by rw [normCharge,Real.sq_sqrt (by positivity),charge]) hot hr i j
  rw [e];exact (rotated_stress (zero_lt_one.trans hr).ne' (BG.exterior hot hr).ne' _ _ n b i j).symm

theorem constant_fluxes {r:ℝ} (rp:0<r) (n b:ℝ):
    r^2*field n b r 0 1=n ∧ field n b r 2 3=b ∧
    HasDerivAt (fun t=>t^2*field n b t 0 1) 0 r ∧
    HasDerivAt (fun t=>field n b t 2 3) 0 r:=by
  have e (x:ℝ) (xp:0<x):x^2*field n b x 0 1=n:=by norm_num [field,BG.electric];field_simp [xp.ne']
  have m (x:ℝ):field n b x 2 3=b:=by norm_num [field,BG.electric]
  refine ⟨e r rp,m r,(hasDerivAt_const r n).congr_of_eventuallyEq ?_,(hasDerivAt_const r b).congr_of_eventuallyEq ?_⟩
  · filter_upwards [Ioi_mem_nhds rp] with x xp using e x xp
  · filter_upwards with x using m x

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium
