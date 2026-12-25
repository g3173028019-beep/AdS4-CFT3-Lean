import AdS4CFT3.D4FluxActualCubicSpinorRank
import AdS4CFT3.D4FluxActualAllDegreeRaritaHaarProjection

/-! # Genuine all-level transverse RS rank from actual scalar Fischer dimensions

The actual monogenic eight-vector source maps by the
true ambient tangency contraction into the genuine
fixed-Weyl cubic Dirac kernel. Its explicit previously
verified tangency lift is monogenic, preserves the
actual Fock chirality, and recovers every cubic target.
Use finite rank-nullity with the new independent true
scalar-derived ordinary and cubic spinor ranks.

The resulting actual kernel is precisely the finite
coexact harmonic vector × constant-Fock transverse
source already constructed, by its actual component
recovery and unique assembly theorem. Transfer the
rank through that linear equivalence and genuine
Haar sphere polynomial restriction. This yields the
complete genuine finite physical degree-p transverse
angular image rank
  p(p+2)(p+3)(p+4)(p+5)(p+7)/18, p≥1,
without assuming the previous ordinary spinor or
transverse multiplicity or rebuilding their original
historical dependency chain.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTransverseRankFromScalarFischer
open D4FluxActualCubicSpinorRank (Cube cube_mem scalar_a_ne scalar8_ne)
open D4FluxActualCubicSpinorRank (cube_rank_exact cube_finite)
open D4FluxActualCubicChiralSupport (support_sum support_X lift_support)
open D4FluxActualOrdinaryRankFromScalarFischer (MS MS_mem actual_monogenic_rank)
open D4FluxActualVectorSpinFiniteSource (transverseSource assemble assemble_inj assembled_chirality assembled_tangency source_constraint_iff actual_transverse_preimage vectorSource)
open D4FluxActualAllDegreeRaritaHaarProjection (TTlayer TTrank_exact)
open D4FluxActualFermionLevelArithmetic (ordinaryPolynomial transversePolynomial)
open D4FluxRaritaActualPolynomialOps (F actual)
open D4FluxRaritaWeylCliffordAlgebra (Axis D tangency)
open D4FluxRaritaPolynomialGrades (mono hom_tangent D3_tangent)
open D4FluxRaritaCubicFischerSplit (lift lift_is_mono lift_tangent)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

abbrev MonoVector (b:Bool) (p:ℕ):=Axis→MS b p
def values (b:Bool) (p:ℕ) (w:MonoVector b p):Axis→F:=fun i=>(w i).1

theorem tangent_mem_cube (b:Bool) (p:ℕ) (w:MonoVector b p):tangency actual (values b p w)∈Cube b p:=by
  have E (i:Axis):= (MS_mem b p _).mp (w i).2
  apply (cube_mem b p _).mpr
  refine ⟨hom_tangent (fun i=>(E i).1.1),D3_tangent actual _ (fun i=>(E i).1.2),?_⟩
  unfold tangency
  exact support_sum b _ (fun i=>support_X (E i).2 i)

def tangentMap (b:Bool) (p:ℕ):MonoVector b p→ₗ[ℂ]Cube b p where
  toFun w:=⟨tangency actual (values b p w),tangent_mem_cube b p w⟩
  map_add' u v:=by
    apply Subtype.ext
    simp only [tangency,values,Pi.add_apply,Submodule.coe_add,map_add,Finset.sum_add_distrib]
  map_smul' r u:=by
    apply Subtype.ext
    simp only [tangency,values,Pi.smul_apply,Submodule.coe_smul,map_smul,Finset.smul_sum,RingHom.id_apply]

theorem tangent_surj (b:Bool) (p:ℕ):Function.Surjective (tangentMap b p):=by
  intro f
  have H:=(cube_mem b p _).mp f.2
  let w:MonoVector b p:=fun i=>⟨lift actual (p:ℂ) f.1 i,
    (MS_mem b p _).mpr ⟨lift_is_mono actual (p:ℂ) f.1 H.1 H.2.1
      (scalar_a_ne p) (scalar8_ne p) i,lift_support (p:ℂ) H.2.2 i⟩⟩
  have h1:(p:ℂ)+1≠0:=by exact_mod_cast (by omega:p+1≠0)
  have h6:(p:ℂ)+6≠0:=by exact_mod_cast (by omega:p+6≠0)
  exact ⟨w,Subtype.ext (lift_tangent actual (p:ℂ) f.1 H.1 H.2.1 (scalar_a_ne p) (scalar8_ne p) h1 h6)⟩

abbrev Kernel (b:Bool) (p:ℕ):=LinearMap.ker (tangentMap b p)
theorem kernel_rank_add (b:Bool) (p:ℕ) (hp:0<p):
    Module.finrank ℂ (Kernel b p)+Module.finrank ℂ (Cube b p)=
      8*Module.finrank ℂ (MS b p):=by
  letI:Module.Finite ℂ (Cube b p):=cube_finite b p hp
  have E:=(tangentMap b p).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (tangent_surj b p),finrank_top,Module.finrank_pi_fintype] at E
  simpa [Finset.sum_const,Fintype.card_fin,add_comm] using E

theorem polynomial_identity (p:ℚ):
    8*ordinaryPolynomial p-ordinaryPolynomial (p+1)-ordinaryPolynomial p-ordinaryPolynomial (p-1)=transversePolynomial p:=by
  unfold ordinaryPolynomial transversePolynomial
  ring

theorem actual_kernel_rank (b:Bool) (p:ℕ) (hp:0<p):
    (Module.finrank ℂ (Kernel b p):ℚ)=transversePolynomial p:=by
  have E:=congrArg (fun n:ℕ=>(n:ℚ)) (kernel_rank_add b p hp)
  rw [cube_rank_exact b p hp] at E
  push_cast at E
  simp only [actual_monogenic_rank,Nat.cast_succ,Nat.cast_sub (by omega:1≤p),Nat.cast_one] at E
  simp only [Nat.cast_zero,zero_add] at E
  have P:=polynomial_identity (p:ℚ)
  linarith

def fromCoexact (b:Bool) (p:ℕ):transverseSource b p→ₗ[ℂ]Kernel b p where
  toFun u:=⟨fun i=>⟨assemble b p u.1 i,
    (MS_mem b p _).mpr ⟨(source_constraint_iff b p u.1).mp u.2 i,assembled_chirality b p u.1 i⟩⟩,
      Subtype.ext (assembled_tangency b p u.1)⟩
  map_add' u v:=by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    exact congrFun (map_add (assemble b p) u.1 v.1) i
  map_smul' r u:=by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    exact congrFun (map_smul (assemble b p) r u.1) i

theorem fromCoexact_inj (b:Bool) (p:ℕ):Function.Injective (fromCoexact b p):=by
  intro u v E
  apply Subtype.ext
  apply assemble_inj b p
  funext i
  exact congrArg Subtype.val (congrFun (congrArg Subtype.val E) i)

theorem fromCoexact_surj (b:Bool) (p:ℕ):Function.Surjective (fromCoexact b p):=by
  intro w
  have H (i:Axis):=(MS_mem b p _).mp (w.1 i).2
  have T:tangency actual (values b p w.1)=0:=congrArg Subtype.val w.2
  obtain ⟨v,V,_⟩:=actual_transverse_preimage b p (values b p w.1) (fun i=>(H i).1) T (fun i=>(H i).2)
  refine ⟨⟨v,V.1⟩,?_⟩
  apply Subtype.ext
  funext i
  apply Subtype.ext
  exact congrFun V.2 i

def coexactEquiv (b:Bool) (p:ℕ):transverseSource b p≃ₗ[ℂ]Kernel b p:=
  LinearEquiv.ofBijective (fromCoexact b p) ⟨fromCoexact_inj b p,fromCoexact_surj b p⟩

theorem actual_Haar_transverse_rank (b:Bool) (p:ℕ) (hp:0<p):
    (Module.finrank ℂ (TTlayer b p):ℚ)=transversePolynomial p:=by
  rw [TTrank_exact,(coexactEquiv b p).finrank_eq,actual_kernel_rank b p hp]

end D4FluxActualTransverseRankFromScalarFischer
#print axioms AdS4CFT3.D4FluxActualTransverseRankFromScalarFischer.actual_Haar_transverse_rank
