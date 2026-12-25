import AdS4CFT3.D4FluxActualTensorRankMaps
import AdS4CFT3.D4FluxActualTensorWeakMassSpectrum

/-! # All-degree dimension of the genuine weak internal TT tower

The verified trace, tensor divergence and tensor normal maps
are onto their indicated actual harmonic spaces. Exact
rank-nullity, including the vector divergence sequence,
therefore gives
  rank(TT_ℓ)+8h_(ℓ−1)+8h_(ℓ+1)=36h_ℓ.
Here h_j is the true scalar coefficient harmonic dimension.
The actual Haar layer is isomorphic to this kernel, by the
verified homogeneous restriction injectivity and the genuine
weak TT spectral closure, not an asserted representation.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCompleteRank
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualTensorPolynomialTT
open D4FluxActualTensorVectorHarmonic
open D4FluxActualTensorHarmonicCoordinates
open D4FluxActualTensorRankMaps
open D4FluxActualTensorSymmetricGradient (Good)
open D4FluxActualTensorHaarHarmonicLayers
open D4FluxActualWeakTensorTTCompleteness (physical physical_mem_iff)
open D4FluxActualTensorWeakMassSpectrum (physical_finite)
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 450000
set_option maxRecDepth 3000
private theorem rankNullityComplex {U W:Type*} [AddCommGroup U] [Module ℂ U]
    [Module.Finite ℂ U] [AddCommGroup W] [Module ℂ W] (L:U→ₗ[ℂ]W):
    Module.finrank ℂ (LinearMap.range L)+Module.finrank ℂ (LinearMap.ker L)=Module.finrank ℂ U:=
  LinearMap.finrank_range_add_finrank_ker L

theorem STF_rank_add (n:ℕ):
    Module.finrank ℂ (STF n)+hdim n=36*hdim n:=by
  have E:=LinearMap.finrank_range_add_finrank_ker (traceMap n)
  rw [LinearMap.range_eq_top.mpr (trace_surj n),finrank_top,SH_rank] at E
  simpa [STF,hdim,add_comm] using E
theorem SD_rank_add (n:ℕ):
    Module.finrank ℂ (SD n)+8*hdim (n+1)=Module.finrank ℂ (STF (n+2)):=by
  have E:=rankNullityComplex (U:=↥(STF (n+2))) (W:=↥(V (n+1))) (tensorDivMap n)
  rw [LinearMap.range_eq_top.mpr (tensorDiv_surj n),finrank_top,vector_rank] at E
  simpa [SD,add_comm] using E
theorem VD_rank_add (n:ℕ):Module.finrank ℂ (VD n)+hdim n=8*hdim (n+1):=by
  have E:=LinearMap.finrank_range_add_finrank_ker (vecDivMap n)
  rw [LinearMap.range_eq_top.mpr (vecDiv_surj n),finrank_top,vector_rank] at E
  simpa [VD,hdim,add_comm] using E
theorem TT_rank_add_aux (n:ℕ):Module.finrank ℂ (TTKer n)+Module.finrank ℂ (VD (n+2))=
    Module.finrank ℂ (SD n):=by
  letI : AddCommGroup ↥(SH (n+2)) := Submodule.addCommGroup (SH (n+2))
  letI : AddCommGroup ↥(STF (n+2)) := Submodule.addCommGroup (STF (n+2))
  letI : AddCommGroup ↥(SD n) := Submodule.addCommGroup (SD n)
  have E:=rankNullityComplex (U:=↥(SD n)) (W:=↥(VD (n+2))) (normalMap n)
  rw [LinearMap.range_eq_top.mpr (normalMap_surj n),finrank_top] at E
  simpa [TTKer,add_comm] using E
theorem exact_kernel_rank (n:ℕ):
    Module.finrank ℂ (TTKer n)+8*hdim (n+1)+8*hdim (n+3)=36*hdim (n+2):=by
  have T:=STF_rank_add (n+2)
  have S:=SD_rank_add n
  have V:Module.finrank ℂ (VD (n+2))+hdim (n+2)=8*hdim (n+3):=VD_rank_add (n+2)
  have E:=TT_rank_add_aux n
  omega

theorem TT_on_kernel (n:ℕ) (T:TTKer n):tensorTT (n+2) (SDField n T.1):=
  (TTKer_physical n T.1).mp T.2
def repr (n:ℕ):TTKer n→ₗ[ℂ]physical (n+2) where
  toFun T:=⟨tensorRep (SDField n T.1),(physical_mem_iff _ _).mpr ⟨_,TT_on_kernel n T,rfl⟩⟩
  map_add' T U:=Subtype.ext (map_add tensorRep (SDField n T.1) (SDField n U.1))
  map_smul' a T:=Subtype.ext (map_smul tensorRep a (SDField n T.1))
theorem repr_inj (n:ℕ):Function.Injective (repr n):=by
  intro T U E
  have F:tensorRep (SDField n T.1)=tensorRep (SDField n U.1):=congrArg Subtype.val E
  have G:SDField n T.1=SDField n U.1:=by
    funext i
    apply scalarRep_injective_hom ((TT_on_kernel n T).1 i).1 ((TT_on_kernel n U).1 i).1
    exact congrArg (fun v=>coords v i) F
  exact Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext G)))
theorem repr_surj (n:ℕ):Function.Surjective (repr n):=by
  intro v
  obtain ⟨T,hT,E⟩:=(physical_mem_iff _ _).mp v.2
  have G:Good (n+2) T:=⟨hT.1,hT.2.1,hT.2.2.1,harmonic_divergence hT.1 hT.2.2.2⟩
  let U:SD n:=SDof n T G
  have HU:U∈TTKer n:=(TTKer_physical n U).mpr hT
  exact ⟨⟨U,HU⟩,Subtype.ext E⟩
def physicalEquiv (n:ℕ):TTKer n≃ₗ[ℂ]physical (n+2):=
  LinearEquiv.ofBijective (repr n) ⟨repr_inj n,repr_surj n⟩
theorem exact_physical_rank (n:ℕ):
    Module.finrank ℂ (physical (n+2))+8*hdim (n+1)+8*hdim (n+3)=36*hdim (n+2):=by
  rw [←(physicalEquiv n).finrank_eq]
  exact exact_kernel_rank n
theorem first_physical_rank:Module.finrank ℂ (physical 2)=300:=by
  have E:=exact_physical_rank 0
  simp only [hdim_formula] at E
  norm_num [Nat.choose] at E
  omega
end D4FluxActualTensorCompleteRank
#print axioms AdS4CFT3.D4FluxActualTensorCompleteRank.exact_physical_rank
