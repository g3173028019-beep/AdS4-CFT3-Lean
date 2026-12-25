import AdS4CFT3.D4FluxActualCurvatureBianchiProjection
import AdS4CFT3.D4FluxActualCurvatureRawRank
import AdS4CFT3.D4FluxActualAlgebraicCurvatureRicci
import AdS4CFT3.D4FluxActualTensorWeylConverse
import AdS4CFT3.D4FluxActualWeakTensorTTCompleteness

/-! # Exact 300-dimensional lowest physical TT harmonic layer

The actual 406 raw pair coefficients, the split 70 alternating
Bianchi output, and the split 36 symmetric Ricci output
determine the rank 300 of the genuine ambient Weyl kernel.
The verified quadratic wave and its second-jet inverse
identify this kernel linearly with the actual Haar TT layer
at degree two. Thus the first scalar TT KK multiplet's
multiplicity is derived from the real differential tensor
constraints and not given by a group representation table. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualQuadraticTTPhysicalRank
set_option backward.isDefEq.respectTransparency false
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualTensorWeylConstruction
open D4FluxActualTensorWeylConverse
open D4FluxActualAlgebraicCurvatureRicci
open D4FluxActualRawCurvaturePairIso
open D4FluxActualOrderedPairLinearAlgebra (sym)
open D4FluxActualCurvatureRawRank
open D4FluxActualCurvatureBianchiProjection
open D4FluxActualWeakTensorTTCompleteness (physical physical_mem_iff)
open D4FluxActualTensorHaarHarmonicLayers (tensorRep tensor_coordinate scalarRep_injective_hom)
open D4FluxActualTensorPolynomialTT (tensorTT Field)
open MvPolynomial

theorem algebraic_rank:Module.finrank ℂ algebraicSpace=336:=by
  have E:=bianchi_rank_nullity
  rw [raw_rank] at E
  omega
theorem algebraic_val (W:algebraicSpace):algebraic W.1.1:=
  ⟨W.1.2.1,W.1.2.2.1,W.1.2.2.2,(algebraic_mem W.1).mp W.2⟩
def algebraicOf (W:Curv) (h:algebraic W):algebraicSpace:=
  ⟨⟨W,⟨h.1,h.2.1,h.2.2.1⟩⟩,(algebraic_mem _).mpr h.2.2.2⟩
def ricciMap:algebraicSpace→ₗ[ℂ]sym Axis where
  toFun W:=⟨ricci W.1.1,ricci_symmetric (algebraic_val W)⟩
  map_add' W V:=by
    apply Subtype.ext
    funext i j
    simp [ricci,Finset.sum_add_distrib]
  map_smul' r W:=by
    apply Subtype.ext
    funext i j
    simp [ricci,Finset.mul_sum]
theorem ricciMap_surj:Function.Surjective ricciMap:=by
  intro U
  refine ⟨algebraicOf (kulkarni (sectionMatrix U.1)) (kulkarni_curvature (section_sym U.2)),?_⟩
  apply Subtype.ext
  funext i j
  exact section_ricci U.1 i j
def WeylSpace:=LinearMap.ker ricciMap
theorem Weyl_val (W:WeylSpace):Weyl W.1.1.1:=by
  have H:=algebraic_val W.1
  refine ⟨H.1,H.2.1,H.2.2.1,H.2.2.2,?_⟩
  intro i j
  have E:=LinearMap.mem_ker.mp W.2
  exact congrArg (fun S:sym Axis=>S.1 i j) E
def WeylOf (W:Curv) (h:Weyl W):WeylSpace:=by
  let V:=algebraicOf W ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
  refine ⟨V,LinearMap.mem_ker.mpr ?_⟩
  apply Subtype.ext
  funext i j
  exact h.2.2.2.2 i j
theorem Weyl_rank:Module.finrank ℂ WeylSpace=300:=by
  have E:=LinearMap.finrank_range_add_finrank_ker ricciMap
  rw [LinearMap.range_eq_top.mpr ricciMap_surj,finrank_top,symmetric_rank] at E
  change 36+Module.finrank ℂ WeylSpace=Module.finrank ℂ algebraicSpace at E
  rw [algebraic_rank] at E
  omega
def waveLin:Curv→ₗ[ℂ]Field where
  toFun:=wave
  map_add' W V:=by
    funext ij
    simp only [wave,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' r W:=by
    funext ij
    simp only [wave,Pi.smul_apply,smul_eq_mul,map_mul,smul_eq_C_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
def physicalWave:WeylSpace→ₗ[ℂ]physical 2 where
  toFun W:=⟨tensorRep (wave W.1.1.1),(physical_mem_iff 2 _).mpr
      ⟨wave W.1.1.1,actual_Weyl_TT (Weyl_val W),rfl⟩⟩
  map_add' W V:=by
    apply Subtype.ext
    change tensorRep (waveLin (W.1.1.1+V.1.1.1))=_
    rw [map_add,map_add]
    rfl
  map_smul' r W:=by
    apply Subtype.ext
    change tensorRep (waveLin (r • W.1.1.1))=_
    rw [map_smul,map_smul]
    rfl
theorem physicalWave_inj:Function.Injective physicalWave:=by
  intro W V h
  have E:tensorRep (wave W.1.1.1)=tensorRep (wave V.1.1.1):=congrArg Subtype.val h
  have T:wave W.1.1.1=wave V.1.1.1:=by
    funext i
    apply scalarRep_injective_hom (n:=2) ((actual_Weyl_TT (Weyl_val W)).1 i).1
    · exact ((actual_Weyl_TT (Weyl_val V)).1 i).1
    · have F:=congrArg (fun w=>D4FluxActualTensorHaarHarmonicLayers.coords w i) E
      simpa only [tensor_coordinate] using F
  exact Subtype.ext (Subtype.ext (Subtype.ext (wave_injective (Weyl_val W) (Weyl_val V) T)))
theorem physicalWave_surj:Function.Surjective physicalWave:=by
  intro w
  obtain ⟨T,hT,E⟩:=(physical_mem_iff 2 w.1).mp w.2
  refine ⟨WeylOf (recover T) (recovered_Weyl hT),?_⟩
  apply Subtype.ext
  change tensorRep (wave (recover T))=w.1
  rw [wave_recovered hT,E]
def physicalEquiv:WeylSpace≃ₗ[ℂ]physical 2:=
  LinearEquiv.ofBijective physicalWave ⟨physicalWave_inj,physicalWave_surj⟩
theorem actual_first_TT_rank:Module.finrank ℂ (physical 2)=300:=by
  rw [←physicalEquiv.finrank_eq,Weyl_rank]
end D4FluxActualQuadraticTTPhysicalRank
#print axioms AdS4CFT3.D4FluxActualQuadraticTTPhysicalRank.actual_first_TT_rank
