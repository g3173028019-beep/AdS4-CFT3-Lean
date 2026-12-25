import AdS4CFT3.HydroElectricRNFiniteKDyonicBulkHodgeTangent
import AdS4CFT3.HydroElectricRNFiniteKPolarEFCovariantJet
/-!
# True density stress variation under electromagnetic rotation

The exact bilinear Maxwell stress identity holds for every
pair of lower two-form and raised density. Differentiating
the polynomial amplitude ray gives precisely the first
variation of the mixed density stress. Since both background
and tangent stresses rotate together, lowering with the same
physical metric and dividing the varied density preserves
the covariant Einstein source. The conformal u² factor is
kept separately for the physical RN EF coordinates.
-/
noncomputable section
set_option maxHeartbeats 600000
open BigOperators Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
open AdS4CFT3.Planar.Dyon
open Polar.ComponentCompat Polar.EFCovariant

def pairRay (a b:ℂ) (P D:Pair):Pair:=⟨lin a b P.F D.F,lin a b P.J D.J⟩
def densityCross (J F:Two) (i j:Fin 4):ℂ:=
  (∑l:Fin 4,entry J i l*entry F j l)-
    (if i=j then (∑k:Fin 4,∑l:Fin 4,entry J k l*entry F k l)/4 else 0)
def densityStressTangent (P D:Pair) (i j:Fin 4):ℂ:=
  densityCross D.J P.F i j+densityCross P.J D.F i j

lemma stress_ray_exact (a b:ℂ) (P D:Pair) (i j:Fin 4):
    AdS4CFT3.Planar.Dyon.stress (pairRay a b P D) i j=
      a^2*AdS4CFT3.Planar.Dyon.stress P i j+
      a*b*densityStressTangent P D i j+b^2*AdS4CFT3.Planar.Dyon.stress D i j:=by
  by_cases e:i=j
  all_goals
    simp only [AdS4CFT3.Planar.Dyon.stress,pairRay,densityStressTangent,densityCross,entry_lin,e,
      Fin.sum_univ_four,ite_true,ite_false]
    ring

lemma rotate_pair_ray (c s a b:ℂ) (P D:Pair):
    rotate c s (pairRay a b P D)=pairRay a b (rotate c s P) (rotate c s D):=by
  simp only [rotate,pairRay,lin,swap]
  congr 1 <;> congr 1 <;>ring

theorem true_density_stress_derivative (P D:Pair) (i j:Fin 4):
    HasDerivAt (fun ε:ℝ=>AdS4CFT3.Planar.Dyon.stress (pairRay 1 (ε:ℂ) P D) i j)
      (densityStressTangent P D i j) 0:=by
  simp_rw [stress_ray_exact]
  have x:HasDerivAt (fun ε:ℝ=>(ε:ℂ)) 1 0:=(hasDerivAt_id' (0:ℝ)).ofReal_comp
  have y:=((hasDerivAt_const (0:ℝ) (AdS4CFT3.Planar.Dyon.stress P i j)).fun_add
    (x.mul_const (densityStressTangent P D i j))).fun_add
    ((x.fun_pow 2).mul_const (AdS4CFT3.Planar.Dyon.stress D i j))
  simpa using y

theorem density_stress_tangent_rotation (c b:ℂ) (P D:Pair) (i j:Fin 4):
    densityStressTangent (rotate c b P) (rotate c b D) i j=(c^2+b^2)*densityStressTangent P D i j:=by
  have R:=stress_rotation c b (pairRay 1 1 P D) i j
  rw [rotate_pair_ray,stress_ray_exact,stress_ray_exact,
    stress_rotation c b P i j,stress_rotation c b D i j] at R
  linear_combination (norm:=ring) R

def barredMetricCovar (f:ℂ):Tensor:=fun i j=>down f 0 0 i j

def covariantDensityTangent (f:ℂ) (h:EFMetricTangent) (P D:Pair) (i j:Fin 4):ℂ:=
  ∑l:Fin 4,(h.entry i l*AdS4CFT3.Planar.Dyon.stress P l j+
    barredMetricCovar f i l*densityStressTangent P D l j-
    tangentVolume f h*barredMetricCovar f i l*AdS4CFT3.Planar.Dyon.stress P l j)

theorem covariant_density_tangent_rotation (f c b:ℂ) (h:EFMetricTangent)
    (P D:Pair) (i j:Fin 4) (a:c^2+b^2=1):
    covariantDensityTangent f h (rotate c b P) (rotate c b D) i j=
      covariantDensityTangent f h P D i j:=by
  unfold covariantDensityTangent
  apply Finset.sum_congr rfl
  intro l _
  rw [unchanged a P l j,density_stress_tangent_rotation,a,one_mul]

def actualBarredStressJet (f:ℂ):MetricJet:=
  ⟨barredMetricCovar f,barredEFInverse f,fun _ _ _=>0,fun _ _ _ _=>0⟩
def actualBarredTangentJet (h:EFMetricTangent):VariationJet:=
  ⟨h.entry,fun _ _ _=>0,fun _ _ _ _=>0⟩

def actualPhysicalStressJet (u f:ℂ):MetricJet:=
  ⟨fun i j=>barredMetricCovar f i j/u^2,fun i j=>u^2*barredEFInverse f i j,
    fun _ _ _=>0,fun _ _ _ _=>0⟩
def actualPhysicalTangentJet (u:ℂ) (h:EFMetricTangent):VariationJet:=
  ⟨fun i j=>h.entry i j/u^2,fun _ _ _=>0,fun _ _ _ _=>0⟩

def tensorScale (a:ℂ) (A:Tensor):Tensor:=fun i j=>a*A i j

lemma mm_scale_left (a:ℂ) (A B:Tensor):mm (tensorScale a A) B=tensorScale a (mm A B):=by
  funext i j
  unfold mm tensorScale
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

lemma mm_scale_right (a:ℂ) (A B:Tensor):mm A (tensorScale a B)=tensorScale a (mm A B):=by
  funext i j
  unfold mm tensorScale
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

lemma trace_scale (a:ℂ) (A:Tensor):trace (tensorScale a A)=a*trace A:=by
  simp [trace,tensorScale,Finset.mul_sum]

lemma physical_density_stress_scale {u:ℂ} (u0:u≠0) (f:ℂ) (h:EFMetricTangent)
    (F D:Tensor) (i j:Fin 4):
    stressVar (actualPhysicalStressJet u f) (actualPhysicalTangentJet u h) F D i j=
      u^2*stressVar (actualBarredStressJet f) (actualBarredTangentJet h) F D i j:=by
  let G:=actualPhysicalStressJet u f
  let B:=actualBarredStressJet f
  let H:=actualPhysicalTangentJet u h
  let V:=actualBarredTangentJet h
  have w:G.W=tensorScale (u^2) B.W:=rfl
  have g:G.g=tensorScale (1/u^2) B.g:=by
    funext i j
    unfold G B actualPhysicalStressJet actualBarredStressJet tensorScale
    dsimp only
    ring
  have q:H.h=tensorScale (1/u^2) V.h:=by
    funext i j
    unfold H V actualPhysicalTangentJet actualBarredTangentJet tensorScale
    dsimp only
    ring
  have v:inverseVar G H=tensorScale (u^2) (inverseVar B V):=by
    funext i j
    unfold inverseVar
    rw [w,q]
    simp only [mm_scale_left,mm_scale_right,tensorScale]
    field_simp [u0]
  change stressVar G H F D i j=u^2*stressVar B V F D i j
  unfold stressVar squareFVar squareF
  rw [w,g,q,v]
  simp only [mm_scale_left,mm_scale_right,trace_scale,tensorScale]
  field_simp [u0]

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
