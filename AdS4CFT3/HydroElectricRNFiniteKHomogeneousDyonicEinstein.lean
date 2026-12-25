import AdS4CFT3.HydroElectricRNFiniteKHomogeneousDyonicPair
import AdS4CFT3.HydroElectricRNFiniteKCovariantIndexRelabel
/-!
# Actual homogeneous two-vector covariant Einstein equations under duality

At k=0 the x and y regular vector polarizations are index
exchanges of the same actual covariant solution. Combine
all their genuine metric and field jets on the single
physical EF background. The full direct stress tangent
Hodge invariance then rotates actual F/J to arbitrary
charge angle without changing the metric tangent.
-/
noncomputable section
set_option maxHeartbeats 500000
open Set Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
open AdS4CFT3.Planar.Dyon
open Polar Polar.ComponentCompat Polar.EFCovariant Polar.ComponentCompat.Homogeneous ExtremalAxial DyonicBulk

def xyExchange:Equiv.Perm (Fin 4):=Equiv.swap 2 3
lemma xy_eq_zero (i:Fin 4):xyExchange i=0↔i=0:=by fin_cases i <;>decide
lemma xy_eq_one (i:Fin 4):xyExchange i=1↔i=1:=by fin_cases i <;>decide
lemma xy_bar (b:Background) (i j:Fin 4):barEF b (xyExchange i) (xyExchange j)=barEF b i j:=by
  fin_cases i <;>fin_cases j <;>rfl
lemma xy_barD (b:Background) (i j:Fin 4):barEFD b (xyExchange i) (xyExchange j)=barEFD b i j:=by
  fin_cases i <;>fin_cases j <;>rfl
lemma xy_barDD (b:Background) (i j:Fin 4):barEFDD b (xyExchange i) (xyExchange j)=barEFDD b i j:=by
  fin_cases i <;>fin_cases j <;>rfl
lemma xy_inverse (f:ℂ) (i j:Fin 4):barredEFInverse f (xyExchange i) (xyExchange j)=barredEFInverse f i j:=by
  fin_cases i <;>fin_cases j <;>rfl
lemma xy_background_field (a:ℂ):permTensor xyExchange (efFieldBackground a)=efFieldBackground a:=by
  funext i j
  fin_cases i <;>fin_cases j <;>rfl
lemma xy_background_metric (b:Background):permMetric xyExchange (efPhysicalMetricJet b)=efPhysicalMetricJet b:=by
  unfold permMetric
  congr 1
  · funext i j;simp [permTensor,efPhysicalMetricJet,xy_bar]
  · funext i j;simp [permTensor,efPhysicalMetricJet,xy_inverse]
  · funext a i j;simp [permD1,permTensor,efPhysicalMetricJet,xy_eq_one,xy_bar,xy_barD]
  · funext a c i j;simp [permD2,permD1,permTensor,efPhysicalMetricJet,xy_eq_one,xy_bar,xy_barD,xy_barDD]

def homogeneousXYVariation (u s:ℂ) (x dx ddx y dy ddy:AxialEFComponents):VariationJet:=
  variationPlus (permVariation xyExchange (axialOddVariation u s 0 x dx ddx)) (axialOddVariation u s 0 y dy ddy)
lemma homogeneous_xy_field (a f s:ℂ) (x dx y dy:AxialEFComponents):
    entry (homogeneousXYPair a f s x dx y dy).F=
      tensorPlus (permTensor xyExchange (axialOddField s 0 x dx)) (axialOddField s 0 y dy):=by
  funext i j
  fin_cases i <;>fin_cases j <;>simp [homogeneousXYPair,entry,tensorPlus,permTensor,xyExchange,Equiv.swap_apply_def,
    axialOddField,axialOddPartial,axialOddGauge,efWave] <;>ring
lemma homogeneous_xy_variation_value (u s:ℂ) (x dx ddx y dy ddy:AxialEFComponents) (X:x.uy=0) (Y:y.uy=0):
    (homogeneousXYVariation u s x dx ddx y dy ddy).h=(actualPhysicalTangentJet u (homogeneousXYMetric x y)).h:=by
  funext i j
  fin_cases i <;>fin_cases j <;>simp [homogeneousXYVariation,variationPlus,tensorPlus,permVariation,permTensor,
    xyExchange,Equiv.swap_apply_def,axialOddVariation,axialOddUnscaledH,axialOddMetric,
    actualPhysicalTangentJet,actualBarredTangentJet,homogeneousXYMetric,EFMetricTangent.entry,X,Y] <;>ring

theorem actual_homogeneous_rotated_Einstein {a:ℝ} (apos:0<a) (s c b Bx By:ℂ) (angle:c^2+b^2=1)
    (Lx Dx Ly Dy:ℝ→ℂ) {u:ℝ} (U:u∈Ioo 0 1):
    let G:=efPhysicalMetricJet (homogeneousBackground a u)
    let x:=homogeneousV Lx Bx u
    let y:=homogeneousV Ly By u
    let H:=homogeneousXYVariation (u:ℂ) s x (homogeneousVD Lx Dx u) (homogeneousVDD a s Lx Dx u)
      y (homogeneousVD Ly Dy u) (homogeneousVDD a s Ly Dy u)
    let Q:=rotate c b (homogeneousOpticalPair a s Bx By Lx Dx Ly Dy u)
    ∀i j:Fin 4,EinsteinVar (a:ℂ) G H (entry (chargeTwo (c*(a:ℂ)) (b*(a:ℂ)))) (entry Q.F) i j=0:=by
  let B:=homogeneousBackground a u
  let G:=efPhysicalMetricJet B
  let x:=homogeneousV Lx Bx u
  let y:=homogeneousV Ly By u
  let dx:=homogeneousVD Lx Dx u
  let dy:=homogeneousVD Ly Dy u
  let ddx:=homogeneousVDD a s Lx Dx u
  let ddy:=homogeneousVDD a s Ly Dy u
  let Hx:=axialOddVariation (u:ℂ) s 0 x dx ddx
  let Hy:=axialOddVariation (u:ℂ) s 0 y dy ddy
  let H:=variationPlus (permVariation xyExchange Hx) Hy
  let P:=homogeneousXYPair (a:ℂ) (f a u:ℂ) s x dx y dy
  let Q:=rotate c b P
  have Fx:∀i j:Fin 4,EinsteinVar (a:ℂ) G (permVariation xyExchange Hx) (efFieldBackground (a:ℂ))
      (permTensor xyExchange (axialOddField s 0 x dx)) i j=0:=by
    intro i j
    have Gsym:permMetric xyExchange G=G:=xy_background_metric B
    rw [←Gsym,←xy_background_field (a:ℂ),EinsteinVar_perm]
    exact homogeneous_optical_odd_Einstein apos s Bx Lx Dx U (xyExchange i) (xyExchange j)
  have Fy:∀i j:Fin 4,EinsteinVar (a:ℂ) G Hy (efFieldBackground (a:ℂ)) (axialOddField s 0 y dy) i j=0:=
    homogeneous_optical_odd_Einstein apos s By Ly Dy U
  have F0:entry (chargeTwo (a:ℂ) 0)=efFieldBackground (a:ℂ):=by
    funext i j;fin_cases i <;>fin_cases j <;>simp [entry,chargeTwo,efFieldBackground]
  have F1:entry P.F=tensorPlus (permTensor xyExchange (axialOddField s 0 x dx)) (axialOddField s 0 y dy):=
    homogeneous_xy_field (a:ℂ) (f a u:ℂ) s x dx y dy
  have E:∀i j:Fin 4,EinsteinVar (a:ℂ) G H (entry (chargeTwo (a:ℂ) 0)) (entry P.F) i j=0:=by
    intro i j
    unfold H
    rw [F0,F1,EinsteinVar_plus,Fx i j,Fy i j,add_zero]
  have J:P.J=actualDensityTangent (f a u:ℂ) (a:ℂ) 0 (homogeneousXYMetric x y) P.F:=homogeneous_density_exact (a:ℂ) (f a u:ℂ) s x dx y dy
  have Qeq:actualFieldTangentPair (f a u:ℂ) (a:ℂ) 0 (homogeneousXYMetric x y) P.F=P:=by unfold actualFieldTangentPair;rw [←J]
  have u0:(u:ℂ)≠0:=ofReal_ne_zero.mpr U.1.ne'
  obtain ⟨GG,GW⟩:=polar_background_value B
  have HH:H.h=(actualPhysicalTangentJet (u:ℂ) (homogeneousXYMetric x y)).h:=
    homogeneous_xy_variation_value (u:ℂ) s x dx ddx y dy ddy rfl rfl
  change ∀i j:Fin 4,EinsteinVar (a:ℂ) G H (entry (chargeTwo (c*(a:ℂ)) (b*(a:ℂ)))) (entry Q.F) i j=0
  intro i j
  have T:=actual_covariant_stress_duality u0 (f a u:ℂ) (a:ℂ) c b (homogeneousXYMetric x y) P.F angle i j
  rw [Qeq] at T
  have S:stressVar G H (entry (chargeTwo (c*(a:ℂ)) (b*(a:ℂ)))) (entry Q.F) i j=
      stressVar G H (entry (chargeTwo (a:ℂ) 0)) (entry P.F) i j:=by
    rw [stress_value_jet_congr GG GW HH,stress_value_jet_congr GG GW HH]
    exact T
  change EinsteinVar (a:ℂ) G H _ (entry Q.F) i j=0
  have V:=E i j
  unfold EinsteinVar at V ⊢
  rw [S]
  exact V

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
