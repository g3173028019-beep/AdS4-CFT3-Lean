import AdS4CFT3.HydroElectricRNFiniteKDyonicBulkStressBridgeCore
import AdS4CFT3.HydroElectricRNFiniteKDyonicCombinedEinsteinLinearity
/-!
# Matrix identity for covariant stress versus mixed density stress

Avoid a large repeated coordinate expansion. The background
matrix identity g W=1 and its first variation
g δW=−h W imply g J=F W and
h J+g δJ−δvolume g J=δF W+F δW. These are exactly the
two metric contractions needed when lowering the physical
mixed density stress. The trace part follows from the
same three-index matrix associativity. This proves the
covariant variation relation in arbitrary coordinates.
-/
noncomputable section
set_option maxHeartbeats 400000
open BigOperators
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
open AdS4CFT3.Planar.Dyon
open Polar.EFCovariant

def tensorOne :Tensor:=fun i j=>if i=j then 1 else 0

lemma mm_tensorOne_left (A:Tensor):mm tensorOne A=A:=by
  funext i j
  simp [mm,tensorOne,ite_mul]
lemma mm_assoc_tensor (A B C:Tensor):mm (mm A B) C=mm A (mm B C):=by
  funext i j
  exact mm_assoc A B C i j

lemma tensorScale_neg (A:Tensor):tensorScale (-1) A=fun i j=> -A i j:=by
  funext i j
  simp [tensorScale]
lemma mm_inverseVar_left {g:MetricJet} (h:VariationJet) (G:mm g.g g.W=tensorOne):
    mm g.g (inverseVar g h)=tensorScale (-1) (mm h.h g.W):=by
  have E:inverseVar g h=tensorScale (-1) (mm (mm g.W h.h) g.W):=by
    unfold inverseVar
    exact (tensorScale_neg _).symm
  rw [E,mm_scale_right,←mm_assoc_tensor,←mm_assoc_tensor,G,mm_tensorOne_left]

def matrixFieldDensity (W F:Tensor):Tensor:=mm (mm W F) W

def matrixFieldDensityVar (W U F D:Tensor) (η:ℂ):Tensor:=
  tensorPlus (tensorPlus (mm (mm U F) W) (mm (mm W D) W))
    (tensorPlus (mm (mm W F) U) (tensorScale η (matrixFieldDensity W F)))

lemma matrix_cross_trace (J F:Two):
    (∑k:Fin 4,∑l:Fin 4,entry J k l*entry F k l)=trace (mm (trans (entry F)) (entry J)):=by
  unfold trace mm Polar.EFCovariant.trans
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma densityCross_matrix (J F:Two) (i j:Fin 4):
    densityCross J F i j=mm (entry J) (trans (entry F)) i j-
      (if i=j then trace (mm (trans (entry F)) (entry J))/4 else 0):=by
  unfold densityCross
  rw [matrix_cross_trace]
  rfl

lemma sum_metric_delta (A:Tensor) (i j:Fin 4) (a:ℂ):
    (∑l:Fin 4,A i l*(if l=j then a else 0))=A i j*a:=by
  simp [mul_ite]

lemma density_stress_lowering (G H:Tensor) (η:ℂ) (P D:Pair) (i j:Fin 4):
    (∑l:Fin 4,(H i l*AdS4CFT3.Planar.Dyon.stress P l j+
      G i l*densityStressTangent P D l j-η*G i l*AdS4CFT3.Planar.Dyon.stress P l j))=
      mm (mm H (entry P.J)) (trans (entry P.F)) i j+
      mm (mm G (entry D.J)) (trans (entry P.F)) i j+
      mm (mm G (entry P.J)) (trans (entry D.F)) i j-
      η*mm (mm G (entry P.J)) (trans (entry P.F)) i j-
      H i j*trace (mm (trans (entry P.F)) (entry P.J))/4-
      G i j*(trace (mm (trans (entry D.F)) (entry P.J))+
        trace (mm (trans (entry P.F)) (entry D.J)))/4+
      η*G i j*trace (mm (trans (entry P.F)) (entry P.J))/4:=by
  have E:∀l k:Fin 4,AdS4CFT3.Planar.Dyon.stress P l k=densityCross P.J P.F l k:=fun l k=>rfl
  simp only [E,densityStressTangent,densityCross_matrix,mul_add,mul_sub,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have A:∀X Y:Tensor,(∑l:Fin 4,G i l*mm X Y l j)=mm (mm G X) Y i j:=by
    intro X Y
    exact (mm_assoc G X Y i j).symm
  have B:(∑l:Fin 4,H i l*mm (entry P.J) (trans (entry P.F)) l j)=
      mm (mm H (entry P.J)) (trans (entry P.F)) i j:=(mm_assoc H _ _ i j).symm
  have C:∀T:Fin 4→ℂ,(∑l:Fin 4,η*G i l*T l)=η*(∑l:Fin 4,G i l*T l):=by
    intro T
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [B,C,C]
  simp only [A,sum_metric_delta]
  ring

lemma matrix_trace_assoc (A B C D:Tensor):
    trace (mm A (mm (mm B C) D))=trace (mm (mm (mm A B) C) D):=by
  simp only [mm_assoc_tensor]

lemma matrix_density_var_trace (W U F D:Tensor) (η:ℂ):
    trace (mm (trans D) (matrixFieldDensity W F))+
      trace (mm (trans F) (matrixFieldDensityVar W U F D η))-
      η*trace (mm (trans F) (matrixFieldDensity W F))=
        trace (mm (mm (mm (trans D) W) F) W)+
        trace (mm (mm (mm (trans F) U) F) W)+
        trace (mm (mm (mm (trans F) W) D) W)+
        trace (mm (mm (mm (trans F) W) F) U):=by
  unfold matrixFieldDensityVar matrixFieldDensity
  simp only [mm_plus_right,trace_plus,mm_scale_right,trace_scale,matrix_trace_assoc]
  ring

lemma lower_matrix_density {g:MetricJet} (G:mm g.g g.W=tensorOne) (F:Tensor):
    mm g.g (matrixFieldDensity g.W F)=mm F g.W:=by
  unfold matrixFieldDensity
  rw [←mm_assoc_tensor,←mm_assoc_tensor,G,mm_tensorOne_left]

lemma lower_matrix_density_var {g:MetricJet} (h:VariationJet)
    (G:mm g.g g.W=tensorOne) (F D:Tensor) (η:ℂ):
    mm g.g (matrixFieldDensityVar g.W (inverseVar g h) F D η)=
      tensorPlus (tensorPlus (tensorScale (-1) (mm h.h (matrixFieldDensity g.W F)))
        (mm D g.W)) (tensorPlus (mm F (inverseVar g h)) (tensorScale η (mm F g.W))):=by
  unfold matrixFieldDensityVar
  rw [mm_plus_right,mm_plus_right,mm_plus_right,mm_scale_right,lower_matrix_density G]
  have E:mm g.g (mm (mm (inverseVar g h) F) g.W)=
      tensorScale (-1) (mm h.h (matrixFieldDensity g.W F)):=by
    rw [←mm_assoc_tensor,←mm_assoc_tensor,mm_inverseVar_left h G,mm_scale_left,mm_scale_left]
    unfold matrixFieldDensity
    simp only [mm_assoc_tensor]
  have A:mm g.g (mm (mm g.W D) g.W)=mm D g.W:=by exact lower_matrix_density G D
  have B:mm g.g (mm (mm g.W F) (inverseVar g h))=mm F (inverseVar g h):=by
    rw [←mm_assoc_tensor,←mm_assoc_tensor,G,mm_tensorOne_left]
  rw [E,A,B]

theorem matrix_density_to_covariant {g:MetricJet} (h:VariationJet)
    (G:mm g.g g.W=tensorOne) (P D:Pair) (η:ℂ)
    (J:entry P.J=matrixFieldDensity g.W (entry P.F))
    (JD:entry D.J=matrixFieldDensityVar g.W (inverseVar g h) (entry P.F) (entry D.F) η)
    (i j:Fin 4):
    (∑l:Fin 4,(h.h i l*AdS4CFT3.Planar.Dyon.stress P l j+
      g.g i l*densityStressTangent P D l j-η*g.g i l*AdS4CFT3.Planar.Dyon.stress P l j))=
        stressVar g h (entry P.F) (entry D.F) i j:=by
  rw [density_stress_lowering,J,JD,lower_matrix_density G,lower_matrix_density_var h G]
  simp only [mm_plus_left,mm_scale_left]
  have T:=matrix_density_var_trace g.W (inverseVar g h) (entry P.F) (entry D.F) η
  have E:trace (mm (trans (entry P.F)) (matrixFieldDensity g.W (entry P.F)))=
    squareF g.W (entry P.F):=by unfold matrixFieldDensity squareF;rw [matrix_trace_assoc]
  have T':trace (mm (trans (entry D.F)) (matrixFieldDensity g.W (entry P.F)))+
    trace (mm (trans (entry P.F)) (matrixFieldDensityVar g.W (inverseVar g h) (entry P.F) (entry D.F) η))-
      η*squareF g.W (entry P.F)=squareFVar g h (entry P.F) (entry D.F):=by
    rw [←E]
    exact T
  rw [E]
  unfold stressVar
  simp only [tensorPlus,tensorScale]
  linear_combination (norm:=ring) -(g.g i j)/4*T'

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
