import AdS4CFT3.HydroElectricRNFiniteKPolarEFCovariantJet
/-!
# Linear combination of actual electric metric and photon tangents

The full direct curvature variation of the same background
is linear in the arbitrary metric tangent and its first
and second coordinate derivatives. Its Maxwell stress
variation is jointly linear in the metric and field tangents.
This exact general kernel identity is what justifies
combining the physical polar and axial solutions before
the genuinely covariant electromagnetic rotation.
-/
noncomputable section
set_option maxHeartbeats 300000
open BigOperators
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.EFCovariant

def tensorPlus (A B:Tensor):Tensor:=fun i j=>A i j+B i j
def variationPlus (A B:VariationJet):VariationJet:=
  ⟨tensorPlus A.h B.h,fun i=>tensorPlus (A.d i) (B.d i),
    fun i j=>tensorPlus (A.dd i j) (B.dd i j)⟩

lemma mm_plus_left (A B C:Tensor):mm (tensorPlus A B) C=tensorPlus (mm A C) (mm B C):=by
  funext i j
  simp [mm,tensorPlus,add_mul,Finset.sum_add_distrib]
lemma mm_plus_right (A B C:Tensor):mm A (tensorPlus B C)=tensorPlus (mm A B) (mm A C):=by
  funext i j
  simp [mm,tensorPlus,mul_add,Finset.sum_add_distrib]
lemma trans_plus (A B:Tensor):trans (tensorPlus A B)=tensorPlus (trans A) (trans B):=rfl
lemma trace_plus (A B:Tensor):trace (tensorPlus A B)=trace A+trace B:=by
  simp [trace,tensorPlus,Finset.sum_add_distrib]

lemma inverseVar_plus (g:MetricJet) (A B:VariationJet):
    inverseVar g (variationPlus A B)=tensorPlus (inverseVar g A) (inverseVar g B):=by
  funext i j
  unfold inverseVar variationPlus
  simp [mm_plus_left,mm_plus_right,tensorPlus]
  ring

lemma inverseVarD_plus (g:MetricJet) (A B:VariationJet) (a:I):
    inverseVarD g (variationPlus A B) a=tensorPlus (inverseVarD g A a) (inverseVarD g B a):=by
  funext i j
  unfold inverseVarD
  rw [inverseVar_plus]
  simp [variationPlus,mm_plus_left,mm_plus_right,tensorPlus]
  ring

lemma lower_plus (A B:VariationJet) (i j k:I):
    lower (variationPlus A B).d i j k=lower A.d i j k+lower B.d i j k:=by
  unfold lower variationPlus tensorPlus
  ring

lemma lowerD_plus (A B:VariationJet) (a i j k:I):
    lowerD (variationPlus A B).dd a i j k=lowerD A.dd a i j k+lowerD B.dd a i j k:=by
  unfold lowerD variationPlus tensorPlus
  ring

lemma gammaVar_plus (g:MetricJet) (A B:VariationJet) (i j k:I):
    gammaVar g (variationPlus A B) i j k=gammaVar g A i j k+gammaVar g B i j k:=by
  unfold gammaVar
  simp_rw [inverseVar_plus,tensorPlus,lower_plus,add_mul,mul_add,Finset.sum_add_distrib]
  ring

lemma gammaVarD_plus (g:MetricJet) (A B:VariationJet) (a i j k:I):
    gammaVarD g (variationPlus A B) a i j k=gammaVarD g A a i j k+gammaVarD g B a i j k:=by
  unfold gammaVarD
  simp_rw [inverseVarD_plus,inverseVar_plus,tensorPlus,lower_plus,lowerD_plus,
    add_mul,mul_add,Finset.sum_add_distrib]
  ring

lemma RicVar_plus (g:MetricJet) (A B:VariationJet) (i j:I):
    RicVar g (variationPlus A B) i j=RicVar g A i j+RicVar g B i j:=by
  unfold RicVar
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [gammaVarD_plus,gammaVarD_plus]
  have E:(∑m:I,((gammaVar g (variationPlus A B) l l m*gamma g m i j+
      gamma g l l m*gammaVar g (variationPlus A B) m i j)-
      (gammaVar g (variationPlus A B) l j m*gamma g m i l+
        gamma g l j m*gammaVar g (variationPlus A B) m i l)))=
      (∑m:I,((gammaVar g A l l m*gamma g m i j+gamma g l l m*gammaVar g A m i j)-
        (gammaVar g A l j m*gamma g m i l+gamma g l j m*gammaVar g A m i l)))+
      (∑m:I,((gammaVar g B l l m*gamma g m i j+gamma g l l m*gammaVar g B m i j)-
        (gammaVar g B l j m*gamma g m i l+gamma g l j m*gammaVar g B m i l))):=by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    simp only [gammaVar_plus]
    ring
  rw [E]
  ring

lemma squareFVar_plus (g:MetricJet) (A B:VariationJet) (F D E:Tensor):
    squareFVar g (variationPlus A B) F (tensorPlus D E)=
      squareFVar g A F D+squareFVar g B F E:=by
  unfold squareFVar
  simp only [inverseVar_plus,trans_plus,mm_plus_right,mm_plus_left,trace_plus]
  ring

theorem stressVar_plus (g:MetricJet) (A B:VariationJet) (F D E:Tensor) (i j:I):
    stressVar g (variationPlus A B) F (tensorPlus D E) i j=
      stressVar g A F D i j+stressVar g B F E i j:=by
  unfold stressVar
  rw [squareFVar_plus,inverseVar_plus,trans_plus]
  simp only [mm_plus_left,mm_plus_right,variationPlus,tensorPlus]
  ring

theorem EinsteinVar_plus (a:ℂ) (g:MetricJet) (A B:VariationJet) (F D E:Tensor) (i j:I):
    EinsteinVar a g (variationPlus A B) F (tensorPlus D E) i j=
      EinsteinVar a g A F D i j+EinsteinVar a g B F E i j:=by
  unfold EinsteinVar
  rw [RicVar_plus,stressVar_plus]
  simp only [variationPlus,tensorPlus]
  ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.EFCovariant
