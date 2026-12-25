import AdS4CFT3.HydroElectricRNFiniteKExtremalTransverseEFGauge
import AdS4CFT3.HydroElectricRNFiniteKPolarEFCovariantPhysicalJet
/-!
# Actual covariant Maxwell density in the extremal transverse gauge

The canonical mixed master A is not itself the scaled polar
gauge convention F=μF_original. For signed charge n²=12,
the corresponding one-form coordinate in the common covariant
Einstein-Maxwell convention is B=n A/4. This normalization
is derived from the actual two radial equations: the electric
density divergence contains the full varied metric inverse and
the physical background field F_vu=3.
-/
noncomputable section
set_option maxHeartbeats 500000
open Real Complex Set
open BigOperators
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.ComponentCompat

structure AxialEFComponents where
  vy:ℂ
  uy:ℂ
  gaugeY:ℂ

def axialOddMetric (e:AxialEFComponents) (i j:Fin 4):ℂ:=
  if (i=0∧j=3)∨(i=3∧j=0) then e.vy else
  if (i=1∧j=3)∨(i=3∧j=1) then e.uy else 0

def axialOddGauge (e:AxialEFComponents) (i:Fin 4):ℂ:=
  if i=3 then e.gaugeY else 0
def axialOddInverseVar (f:ℂ) (e:AxialEFComponents) (i j:Fin 4):ℂ:=
  -efMatMul (efMatMul (barredEFInverse f) (axialOddMetric e)) (barredEFInverse f) i j
def axialOddVolume (f:ℂ) (e:AxialEFComponents):ℂ:=
  (∑i:Fin 4,efMatMul (barredEFInverse f) (axialOddMetric e) i i)/2

def axialOddPartial (s k:ℂ) (e d:AxialEFComponents) (i j:Fin 4):ℂ:=
  if i=1 then axialOddGauge d j else efWave s k i*axialOddGauge e j
def axialOddField (s k:ℂ) (e d:AxialEFComponents) (i j:Fin 4):ℂ:=
  axialOddPartial s k e d i j-axialOddPartial s k e d j i

def axialOddDensity (a f s k:ℂ) (e d:AxialEFComponents) (i j:Fin 4):ℂ:=
  let W:=barredEFInverse f
  let V:=axialOddInverseVar f e
  let F:=efFieldBackground a
  efMatMul (efMatMul W (axialOddField s k e d)) W i j+
  efMatMul (efMatMul V F) W i j+
  efMatMul (efMatMul W F) V i j+
  axialOddVolume f e*efMatMul (efMatMul W F) W i j

def axialOddDensityMatrix (p q r:ℂ) (i j:Fin 4):ℂ:=
  if i=0∧j=3 then p else if i=3∧j=0 then -p else
  if i=1∧j=3 then q else if i=3∧j=1 then -q else
  if i=2∧j=3 then r else if i=3∧j=2 then -r else 0

lemma axial_odd_volume_zero (f:ℂ) (e:AxialEFComponents):
    axialOddVolume f e=0:=by
  simp [axialOddVolume,axialOddMetric,efMatMul,barredEFInverse,Fin.sum_univ_four]

theorem axial_odd_density_components (a f s k:ℂ) (e d:AxialEFComponents) (i j:Fin 4):
    axialOddDensity a f s k e d i j=
      axialOddDensityMatrix (-d.gaugeY+a*e.uy)
        (f*d.gaugeY-s*e.gaugeY-a*e.vy) (k*e.gaugeY) i j:=by
  fin_cases i <;> fin_cases j <;>
    simp [axialOddDensity,axialOddVolume,axialOddInverseVar,axialOddMetric,axialOddGauge,
      axialOddField,axialOddPartial,axialOddDensityMatrix,barredEFInverse,
      efMatMul,efWave,efFieldBackground,Fin.sum_univ_four] <;>ring

def axialPhysicalEF (k n:ℝ) (s:ℂ) (Y DY A:ℝ→ℂ) (u:ℝ):AxialEFComponents:=
  ⟨axialEFVy k s Y DY u,axialEFUy k Y DY u,(n:ℂ)/4*A u⟩

def axialPhysicalEFSlope (k n:ℝ) (s:ℂ) (Y DY A:ℂ) (Z DA:ℂ) (u:ℝ):AxialEFComponents:=
  ⟨(((fp 3 u:ℂ)+s)*Y+(s-(fp 3 u:ℂ))*(u:ℂ)*DY-
      (u:ℂ)*(f 3 u:ℂ)*Z)/(k:ℂ),
    -(u:ℂ)*Z/(k:ℂ),(n:ℂ)/4*DA⟩

lemma axial_ef_Vy_slope {k:ℝ} {s:ℂ} {Y DY:ℝ→ℂ} {u:ℝ} {Z:ℂ}
    (YD:HasDerivAt Y (DY u) u) (D:HasDerivAt DY Z u):
    HasDerivAt (axialEFVy k s Y DY)
      (axialPhysicalEFSlope k 0 s (Y u) (DY u) 0 Z 0 u).vy u:=by
  have U:HasDerivAt (fun v:ℝ=>(v:ℂ)) 1 u:=(hasDerivAt_id' u).ofReal_comp
  have F:HasDerivAt (fun v:ℝ=>(f 3 v:ℂ)) (fp 3 u:ℂ) u:=(fp_is_deriv 3 u).ofReal_comp
  apply ((((F.fun_add (U.const_mul s)).fun_mul YD).fun_sub ((U.fun_mul F).fun_mul D)).div_const _).congr_deriv
  unfold axialPhysicalEFSlope
  ring

lemma axial_ef_Uy_slope {k:ℝ} {Y DY:ℝ→ℂ} {u:ℝ} {Z:ℂ}
    (YD:HasDerivAt Y (DY u) u) (D:HasDerivAt DY Z u):
    HasDerivAt (axialEFUy k Y DY) (-(u:ℂ)*Z/(k:ℂ)) u:=by
  have U:HasDerivAt (fun v:ℝ=>(v:ℂ)) 1 u:=(hasDerivAt_id' u).ofReal_comp
  apply ((YD.fun_sub (U.fun_mul D)).div_const _).congr_deriv
  ring

lemma axial_ef_shear_identity {k n:ℝ} {s Y D Z A:ℂ} {u:ℝ}
    (hk:k≠0) (E:(f 3 u:ℂ)*Z+((fp 3 u:ℂ)-2*s)*D-
      (mixY 3 (k^2) u:ℂ)*Y+((k*n)*u:ℝ)*A=0):
    let e:=axialPhysicalEF k n s (fun _=>Y) (fun _=>D) (fun _=>A) u
    let d:=axialPhysicalEFSlope k n s Y D A Z 0 u
    d.vy-s*e.uy= -(k:ℂ)*(u:ℂ)*Y+(n:ℂ)*(u:ℂ)^2*A:=by
  have k0:(k:ℂ)≠0:=ofReal_ne_zero.mpr hk
  dsimp [axialPhysicalEF,axialPhysicalEFSlope,axialEFUy]
  unfold mixY V c0 fp f at E
  unfold fp f
  push_cast at E ⊢
  field_simp [k0]
  linear_combination (norm:=ring) -(u:ℂ)*E

/-- The three potentially nonzero entries of the true odd
Maxwell displacement, with their actual radial derivative in
the divergence, satisfy the original covariant Maxwell row. -/
theorem actual_axial_EF_Maxwell {k n:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (hk:k≠0) (charge:n^2=12) (M:MixedEF 3 (k^2) (k*n) s Y DY A DA)
    {u:ℝ} (U:u∈Ioo 0 1):
    let e:=axialPhysicalEF k n s Y DY A u
    ∃d:AxialEFComponents,∃D:ℂ,
      (∀i j:Fin 4,HasDerivAt (fun v=>axialOddMetric (axialPhysicalEF k n s Y DY A v) i j)
        (axialOddMetric d i j) u) ∧
      (∀i:Fin 4,HasDerivAt (fun v=>axialOddGauge (axialPhysicalEF k n s Y DY A v) i)
        (axialOddGauge d i) u) ∧
      HasDerivAt (fun v=>(f 3 v:ℂ)*((n:ℂ)/4*DA v)-s*((n:ℂ)/4*A v)-3*axialEFVy k s Y DY v) D u ∧
      s*axialOddDensity 3 (f 3 u:ℂ) s (I*(k:ℂ)) e d 0 3+
        D+I*(k:ℂ)*axialOddDensity 3 (f 3 u:ℂ) s (I*(k:ℂ)) e d 2 3=0:=by
  obtain ⟨Z,R,YD,AD,ZD,RD,E,F⟩:=M.equation u U
  let d:=axialPhysicalEFSlope k n s (Y u) (DY u) (A u) Z (DA u) u
  have V:=axial_ef_Vy_slope (k:=k) (s:=s) YD ZD
  have W:=axial_ef_Uy_slope (k:=k) YD ZD
  have P:HasDerivAt (fun v=> (n:ℂ)/4*A v) ((n:ℂ)/4*DA u) u:=AD.const_mul _
  have PD:=RD.const_mul ((n:ℂ)/4)
  have fD:HasDerivAt (fun v:ℝ=>(f 3 v:ℂ)) (fp 3 u:ℂ) u:=(fp_is_deriv 3 u).ofReal_comp
  let J:=(fp 3 u:ℂ)*((n:ℂ)/4*DA u)+(f 3 u:ℂ)*((n:ℂ)/4*R)-
    s*((n:ℂ)/4*DA u)-3*d.vy
  refine ⟨d,J,?_,?_,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [axialOddMetric,axialPhysicalEF,axialPhysicalEFSlope,d] at * <;>
      first | exact V | exact W | exact hasDerivAt_const _ _
  · intro i
    fin_cases i <;> simp [axialOddGauge,axialPhysicalEF,axialPhysicalEFSlope,d] <;>
      first | exact P | exact hasDerivAt_const _ _
  · exact ((fD.fun_mul PD).fun_sub (P.const_mul s)).fun_sub (V.const_mul 3)
  · rw [axial_odd_density_components,axial_odd_density_components]
    have H:=axial_ef_shear_identity hk E
    have N:((n:ℂ)^2)=12:=by exact_mod_cast charge
    simp only [axialOddDensityMatrix]
    norm_num
    dsimp [axialPhysicalEF,axialPhysicalEFSlope,d,J] at H ⊢
    unfold axialEFUy at H ⊢
    unfold mixA AdS4CFT3.Planar.Hydro.FiniteKStability.V at F
    push_cast at F ⊢
    linear_combination (norm:=ring) (n:ℂ)/4*F-3*H-
      ((k:ℂ)*(u:ℂ)*Y u/4)*N+(k:ℂ)^2*((n:ℂ)/4*A u)*I_sq

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
