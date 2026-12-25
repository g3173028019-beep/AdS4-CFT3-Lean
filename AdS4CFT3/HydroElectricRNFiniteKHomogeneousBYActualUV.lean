import AdS4CFT3.HydroElectricRNHomogeneousEFQuasilocalMomentum
import AdS4CFT3.HydroElectricRNHomogeneousEFOpticalSolution
import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialEnergy
/-!
# Genuine quasilocal Brown–York limit of the actual optical vector fields

The homogeneous EF metric profile B_i is reconstructed from
the same actual optical Maxwell field L_i. Its ordinary
derivative is 4u² L_i. The full covariant cutoff
connection formula from HomogeneousBY therefore gives
the true mixed momentum −4L_i/√f, and its actual UV
limit is −4L_i(0). This holds independently for both
source directions at every nonzero causal frequency
(and for every actual strong field at zero).
-/
noncomputable section
set_option maxHeartbeats 300000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
open Polar.ComponentCompat.Homogeneous ExtremalAxial Polar.Extremal

def actualBYMomentumX (a:ℝ) (s Bx By:ℂ) (Lx Ly:ℝ→ℂ) (u:ℝ):ℂ:=
  HomogeneousBY.momentumX (u:ℂ) (f a u:ℂ) (fp a u:ℂ) (Real.sqrt (f a u):ℂ)
    s (vectorB Lx Bx u) (vectorB Ly By u) (vectorBd Lx u) (vectorBd Ly u)
def actualBYMomentumY (a:ℝ) (s Bx By:ℂ) (Lx Ly:ℝ→ℂ) (u:ℝ):ℂ:=
  HomogeneousBY.momentumY (u:ℂ) (f a u:ℂ) (fp a u:ℂ) (Real.sqrt (f a u):ℂ)
    s (vectorB Lx Bx u) (vectorB Ly By u) (vectorBd Lx u) (vectorBd Ly u)

lemma actual_BY_exterior_lapse {a:ℝ} (ha:0≤a) (h3:a≤3) {u:ℝ} (U:u∈Ioo 0 1):0<f a u:=by
  rcases h3.lt_or_eq with H|H
  · exact exterior_positive ha H ⟨U.1.le,U.2⟩
  · subst a
    exact ext_f_pos ⟨U.1.le,U.2⟩

theorem actual_optical_vector_BY_local {a:ℝ} (ha:0≤a) (h3:a≤3) {s:ℂ}
    {Lx Dx Ly Dy:ℝ→ℂ} (X:RegularEF a 0 0 s Lx Dx) (Y:RegularEF a 0 0 s Ly Dy)
    (Bx By:ℂ) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (vectorB Lx Bx) (vectorBd Lx u) u∧
    HasDerivAt (vectorB Ly By) (vectorBd Ly u) u∧
    actualBYMomentumX a s Bx By Lx Ly u= -4*Lx u/(Real.sqrt (f a u):ℂ)∧
    actualBYMomentumY a s Bx By Lx Ly u= -4*Ly u/(Real.sqrt (f a u):ℂ):=by
  have F:=actual_BY_exterior_lapse ha h3 U
  have u0:(u:ℂ)≠0:=ofReal_ne_zero.mpr U.1.ne'
  have f0:(f a u:ℂ)≠0:=ofReal_ne_zero.mpr F.ne'
  have r0:(Real.sqrt (f a u):ℂ)≠0:=ofReal_ne_zero.mpr (Real.sqrt_pos.mpr F).ne'
  obtain ⟨_,DX,_,_⟩:=X.equation u U
  obtain ⟨_,DY,_,_⟩:=Y.equation u U
  obtain ⟨P,Q⟩:=HomogeneousBY.genuine_mixed_momentum u0 f0 r0 (fp a u:ℂ)
    s (vectorB Lx Bx u) (vectorB Ly By u) (vectorBd Lx u) (vectorBd Ly u)
  refine ⟨vectorB_deriv Bx X.fieldC U DX,vectorB_deriv By Y.fieldC U DY,?_,?_⟩
  · unfold actualBYMomentumX
    rw [P]
    unfold vectorBd
    field_simp [u0,r0] <;>ring
  · unfold actualBYMomentumY
    rw [Q]
    unfold vectorBd
    field_simp [u0,r0] <;>ring

theorem actual_optical_vector_BY_UV {a:ℝ} (ha:0≤a) (h3:a≤3) {s:ℂ}
    {Lx Dx Ly Dy:ℝ→ℂ} (X:RegularEF a 0 0 s Lx Dx) (Y:RegularEF a 0 0 s Ly Dy) (Bx By:ℂ):
    Tendsto (actualBYMomentumX a s Bx By Lx Ly) (𝓝[>](0:ℝ)) (𝓝 (-4*Lx 0))∧
    Tendsto (actualBYMomentumY a s Bx By Lx Ly) (𝓝[>](0:ℝ)) (𝓝 (-4*Ly 0)):=by
  have F:Tendsto (f a) (𝓝[>](0:ℝ)) (𝓝 1):=by
    simpa [f] using (fp_is_deriv a 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have R:Tendsto (fun u:ℝ=>(Real.sqrt (f a u):ℂ)) (𝓝[>](0:ℝ)) (𝓝 1):=by
    have C:=Complex.continuous_ofReal.continuousAt.tendsto.comp (Real.continuous_sqrt.continuousAt.tendsto.comp F)
    simpa [Function.comp_def] using C
  have P:=((end_left X.fieldC).const_mul (-4)).div R one_ne_zero
  have Q:=((end_left Y.fieldC).const_mul (-4)).div R one_ne_zero
  simp only [div_one] at P Q
  constructor
  · apply P.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
    exact (actual_optical_vector_BY_local ha h3 X Y Bx By U).2.2.1.symm
  · apply Q.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
    exact (actual_optical_vector_BY_local ha h3 X Y Bx By U).2.2.2.symm

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
