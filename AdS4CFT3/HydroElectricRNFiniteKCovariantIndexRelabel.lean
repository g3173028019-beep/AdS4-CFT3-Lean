import AdS4CFT3.HydroElectricRNFiniteKDyonicCombinedEinsteinLinearity
/-!
# Exact finite-index relabelling of the full Einstein–Maxwell kernel

At homogeneous momentum the two spatial polarizations are
related by an ordinary index exchange. Rather than repeat
sixteen dense Ricci contractions, prove the actual arbitrary
metric-jet kernel is equivariant under every finite coordinate
permutation. The metric inverse, derivative slots, connection,
curvature and Maxwell stress transform simultaneously.
-/
noncomputable section
set_option maxHeartbeats 500000
open BigOperators
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.EFCovariant

def permTensor (σ:Equiv.Perm I) (T:Tensor):Tensor:=fun i j=>T (σ i) (σ j)
def permD1 (σ:Equiv.Perm I) (D:D1):D1:=fun a=>permTensor σ (D (σ a))
def permD2 (σ:Equiv.Perm I) (D:D2):D2:=fun a=>permD1 σ (D (σ a))
def permMetric (σ:Equiv.Perm I) (G:MetricJet):MetricJet:=
  ⟨permTensor σ G.g,permTensor σ G.W,permD1 σ G.d,permD2 σ G.dd⟩
def permVariation (σ:Equiv.Perm I) (H:VariationJet):VariationJet:=
  ⟨permTensor σ H.h,permD1 σ H.d,permD2 σ H.dd⟩

lemma permMetric_g (σ:Equiv.Perm I) (G:MetricJet):(permMetric σ G).g=permTensor σ G.g:=rfl
lemma permMetric_W (σ:Equiv.Perm I) (G:MetricJet):(permMetric σ G).W=permTensor σ G.W:=rfl
lemma permMetric_d (σ:Equiv.Perm I) (G:MetricJet):(permMetric σ G).d=permD1 σ G.d:=rfl
lemma permMetric_dd (σ:Equiv.Perm I) (G:MetricJet):(permMetric σ G).dd=permD2 σ G.dd:=rfl
lemma permVariation_h (σ:Equiv.Perm I) (H:VariationJet):(permVariation σ H).h=permTensor σ H.h:=rfl
lemma permVariation_d (σ:Equiv.Perm I) (H:VariationJet):(permVariation σ H).d=permD1 σ H.d:=rfl
lemma permVariation_dd (σ:Equiv.Perm I) (H:VariationJet):(permVariation σ H).dd=permD2 σ H.dd:=rfl

lemma mm_perm (σ:Equiv.Perm I) (A B:Tensor):mm (permTensor σ A) (permTensor σ B)=permTensor σ (mm A B):=by
  funext i j
  exact Equiv.sum_comp σ (fun k=>A (σ i) k*B k (σ j))
lemma trans_perm (σ:Equiv.Perm I) (A:Tensor):trans (permTensor σ A)=permTensor σ (trans A):=rfl
lemma trace_perm (σ:Equiv.Perm I) (A:Tensor):trace (permTensor σ A)=trace A:=
  Equiv.sum_comp σ (fun i=>A i i)
lemma inverseVar_perm (σ:Equiv.Perm I) (G:MetricJet) (H:VariationJet):
    inverseVar (permMetric σ G) (permVariation σ H)=permTensor σ (inverseVar G H):=by
  funext i j
  simp [inverseVar,permMetric,permVariation,mm_perm,permTensor]
lemma inverseD_perm (σ:Equiv.Perm I) (G:MetricJet) (a:I):
    inverseD (permMetric σ G) a=permTensor σ (inverseD G (σ a)):=by
  funext i j
  simp [inverseD,permMetric,permD1,mm_perm,permTensor]
lemma inverseVarD_perm (σ:Equiv.Perm I) (G:MetricJet) (H:VariationJet) (a:I):
    inverseVarD (permMetric σ G) (permVariation σ H) a=permTensor σ (inverseVarD G H (σ a)):=by
  funext i j
  unfold inverseVarD
  dsimp only
  rw [inverseVar_perm]
  simp only [permMetric_W,permMetric_d,permVariation_d,permD1,mm_perm,permTensor]
lemma lower_perm (σ:Equiv.Perm I) (D:D1) (i j k:I):
    lower (permD1 σ D) i j k=lower D (σ i) (σ j) (σ k):=rfl
lemma lowerD_perm (σ:Equiv.Perm I) (D:D2) (a i j k:I):
    lowerD (permD2 σ D) a i j k=lowerD D (σ a) (σ i) (σ j) (σ k):=rfl
lemma gamma_perm (σ:Equiv.Perm I) (G:MetricJet) (i j k:I):
    gamma (permMetric σ G) i j k=gamma G (σ i) (σ j) (σ k):=
  Equiv.sum_comp σ (fun l=>G.W (σ i) l*lower G.d l (σ j) (σ k))
lemma gammaVar_perm (σ:Equiv.Perm I) (G:MetricJet) (H:VariationJet) (i j k:I):
    gammaVar (permMetric σ G) (permVariation σ H) i j k=gammaVar G H (σ i) (σ j) (σ k):=by
  unfold gammaVar
  simp only [inverseVar_perm,permMetric_W,permMetric_d,permVariation_d,permTensor,lower_perm]
  exact Equiv.sum_comp σ (fun l=>inverseVar G H (σ i) l*lower G.d l (σ j) (σ k)+
    G.W (σ i) l*lower H.d l (σ j) (σ k))
lemma gammaVarD_perm (σ:Equiv.Perm I) (G:MetricJet) (H:VariationJet) (a i j k:I):
    gammaVarD (permMetric σ G) (permVariation σ H) a i j k=gammaVarD G H (σ a) (σ i) (σ j) (σ k):=by
  unfold gammaVarD
  simp only [inverseVarD_perm,inverseVar_perm,inverseD_perm,permMetric_W,permMetric_d,permMetric_dd,permVariation_d,permVariation_dd,permTensor,lower_perm,lowerD_perm]
  exact Equiv.sum_comp σ (fun l=>inverseVarD G H (σ a) (σ i) l*lower G.d l (σ j) (σ k)+
    inverseVar G H (σ i) l*lowerD G.dd (σ a) l (σ j) (σ k)+
    inverseD G (σ a) (σ i) l*lower H.d l (σ j) (σ k)+G.W (σ i) l*lowerD H.dd (σ a) l (σ j) (σ k))
lemma ricVar_perm (σ:Equiv.Perm I) (G:MetricJet) (H:VariationJet) (i j:I):
    RicVar (permMetric σ G) (permVariation σ H) i j=RicVar G H (σ i) (σ j):=by
  unfold RicVar
  simp only [gammaVarD_perm,gammaVar_perm,gamma_perm]
  let B:=fun l m=>gammaVar G H l l m*gamma G m (σ i) (σ j)+gamma G l l m*gammaVar G H m (σ i) (σ j)-
    (gammaVar G H l (σ j) m*gamma G m (σ i) l+gamma G l (σ j) m*gammaVar G H m (σ i) l)
  let C:=fun l=>gammaVarD G H l l (σ i) (σ j)-gammaVarD G H (σ j) l (σ i) l
  change (∑ l : I, (C (σ l)+(∑ m : I, B (σ l) (σ m))))=(∑ l : I, (C l+(∑ m : I, B l m)))
  have E:∀l:I,(∑ m:I,B (σ l) (σ m))=(∑ m:I,B (σ l) m):=fun l=>Equiv.sum_comp σ (B (σ l))
  simp_rw [E]
  exact Equiv.sum_comp σ (fun l=>C l+(∑ m : I,B l m))
lemma squareF_perm (σ:Equiv.Perm I) (W F:Tensor):squareF (permTensor σ W) (permTensor σ F)=squareF W F:=by
  simp only [squareF,trans_perm,mm_perm,trace_perm]
lemma squareFVar_perm (σ:Equiv.Perm I) (G:MetricJet) (H:VariationJet) (F D:Tensor):
    squareFVar (permMetric σ G) (permVariation σ H) (permTensor σ F) (permTensor σ D)=squareFVar G H F D:=by
  unfold squareFVar
  dsimp only
  rw [inverseVar_perm]
  simp only [permMetric_W,trans_perm,mm_perm,trace_perm]
lemma stressVar_perm (σ:Equiv.Perm I) (G:MetricJet) (H:VariationJet) (F D:Tensor) (i j:I):
    stressVar (permMetric σ G) (permVariation σ H) (permTensor σ F) (permTensor σ D) i j=
      stressVar G H F D (σ i) (σ j):=by
  unfold stressVar
  rw [squareFVar_perm,inverseVar_perm]
  simp only [permMetric_g,permMetric_W,permVariation_h,squareF_perm,trans_perm,mm_perm,permTensor]

theorem EinsteinVar_perm (σ:Equiv.Perm I) (a:ℂ) (G:MetricJet) (H:VariationJet) (F D:Tensor) (i j:I):
    EinsteinVar a (permMetric σ G) (permVariation σ H) (permTensor σ F) (permTensor σ D) i j=
      EinsteinVar a G H F D (σ i) (σ j):=by
  unfold EinsteinVar
  rw [ricVar_perm,stressVar_perm]
  rfl

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.EFCovariant
