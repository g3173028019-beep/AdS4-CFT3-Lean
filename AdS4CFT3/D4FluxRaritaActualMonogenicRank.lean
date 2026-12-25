import AdS4CFT3.D4FluxRaritaActualShellRank
import AdS4CFT3.D4FluxRaritaMonogenicPrimitive

/-! # The ordinary monogenic ranks in the exact same transverse realization

The ambient Dirac is onto the degree-lowered shell. Projecting its
explicit finite primitive to the desired opposite chirality leaves
its image unchanged. Thus rank-nullity of the actual chiral shell
provides 8*choose(d+6,6), now in the precise coefficient realization
used for the new transverse Fischer decomposition. -/
noncomputable section
namespace AdS4CFT3.D4FluxRaritaActualMonogenicRank
open D4FluxRaritaActualPolynomialOps
open D4FluxRaritaActualChiralParity
open D4FluxRaritaActualEulerHomogeneity
open D4FluxRaritaActualShellRank (shell shell_mem)
open D4FluxRaritaWeylCliffordAlgebra (Axis D D_apply)
open D4FluxRaritaPolynomialGrades (hom mono hom_D)
open D4FluxRaritaPolynomialChirality (chiral chiral_D)
open D4FluxRaritaChiralKernelRank (CM CM_mem)
open D4FluxRaritaPolynomialKernelRank (grade grade_mem M M_mem)
def keep (b:Bool) (f:F):F:=fun c s=>if c=b then f c s else 0
theorem keep_hom (b:Bool) (d:ℕ) (f:F) (h:hom actual (d:ℂ) f):
    hom actual (d:ℂ) (keep b f):=by
  apply (actual_hom_iff _ _).mpr
  intro c s
  by_cases H:c=b
  · subst c
    simpa [keep] using (actual_hom_iff _ _).mp h b s
  · simp [keep,H,MvPolynomial.isHomogeneous_zero]
theorem keep_chiral (b:Bool) (f:F):chiral grading b (keep b f):=by
  apply (actual_chiral_iff _ _).mpr
  intro c h s;simp [keep,h]
theorem keep_fixed (b:Bool) (f:F) (h:chiral grading b f):keep b f=f:=by
  funext c s
  by_cases H:c=b
  · simp [keep,H]
  · simp [keep,H,(actual_chiral_iff _ _).mp h c H s]
theorem D_keep (b:Bool) (f:F):D actual (keep b f)=keep (!b) (D actual f):=by
  funext c s
  cases b <;>cases c <;>simp [D_apply,Finset.sum_apply,actual,gp_apply,dp_apply,keep]
theorem actual_onto (d:ℕ) (b:Bool) (f:F) (h:hom actual (d:ℂ) f) (hc:chiral grading b f):
    ∃u:F,hom actual ((d:ℂ)+1) u ∧chiral grading (!b) u ∧D actual u=f:=by
  obtain ⟨u,hu,hd⟩:=D4FluxRaritaMonogenicPrimitive.onto_hom actual actual_negative_zero d f h
  have H:hom actual ((d+1:ℕ):ℂ) u:=by simpa using hu
  have K:=keep_hom (!b) (d+1) u H
  refine ⟨keep (!b) u,by simpa using K,keep_chiral (!b) u,?_⟩
  rw [D_keep,Bool.not_not,hd,keep_fixed b f hc]
def cut (d:ℕ) (b:Bool):shell d b→ₗ[ℂ] F:=(D actual).comp (shell d b).subtype
theorem cut_succ_range (d:ℕ) (b:Bool):LinearMap.range (cut (d+1) b)=shell d (!b):=by
  apply le_antisymm
  · rintro _ ⟨f,rfl⟩
    have h:=(shell_mem (d+1) b _).mp f.2
    have H:=hom_D h.1
    rw [show ((d+1:ℕ):ℂ)-1=(d:ℂ) by push_cast;ring] at H
    exact (shell_mem d (!b) _).mpr ⟨H,chiral_D h.2⟩
  · intro f hf
    have h:=(shell_mem d (!b) _).mp hf
    obtain ⟨u,hu,hc,hd⟩:=actual_onto d (!b) f h.1 h.2
    have H:hom actual ((d+1:ℕ):ℂ) u:=by simpa using hu
    have P:chiral grading b u:=by simpa using hc
    exact ⟨⟨u,(shell_mem (d+1) b _).mpr ⟨H,P⟩⟩,hd⟩
theorem cut_zero_range (b:Bool):LinearMap.range (cut 0 b)=⊥:=by
  apply le_antisymm _ bot_le
  rintro _ ⟨f,rfl⟩
  have H:=hom_D ((shell_mem 0 b _).mp f.2).1
  have h:D actual f.1=0:=actual_negative_zero _ (by simpa using H)
  exact (Submodule.mem_bot ℂ).mpr h
def modeEquiv (d:ℕ) (b:Bool):LinearMap.ker (cut d b)≃ₗ[ℂ] CM grading b (d:ℂ) where
  toFun w:=⟨w.1.1,(CM_mem grading b _ _).mpr
    ⟨⟨((shell_mem d b _).mp w.1.2).1,w.2⟩,((shell_mem d b _).mp w.1.2).2⟩⟩
  invFun w:=⟨⟨w.1,(shell_mem d b _).mpr
    ⟨((CM_mem grading b _ _).mp w.2).1.1,((CM_mem grading b _ _).mp w.2).2⟩⟩,
    ((CM_mem grading b _ _).mp w.2).1.2⟩
  left_inv w:=rfl
  right_inv w:=rfl
  map_add' w v:=rfl
  map_smul' r w:=rfl
instance (d:ℕ) (b:Bool):Module.Finite ℂ (CM grading b (d:ℂ)):=
  Module.Finite.equiv (modeEquiv d b)
theorem monogenic_rank (d:ℕ) (b:Bool):Module.finrank ℂ (CM grading b (d:ℂ))=8*(d+6).choose 6:=by
  rw [←(modeEquiv d b).finrank_eq]
  have E:=(cut d b).finrank_range_add_finrank_ker
  cases d with
  | zero=>
    rw [cut_zero_range,finrank_bot,zero_add,D4FluxRaritaActualShellRank.dimension] at E
    simpa using E
  | succ d=>
    rw [cut_succ_range,D4FluxRaritaActualShellRank.dimension,D4FluxRaritaActualShellRank.dimension] at E
    have H:(d+1+7).choose 7=(d+7).choose 6+(d+7).choose 7:=by
      rw [show d+1+7=d+7+1 by omega,Nat.choose_succ_succ']
    rw [H,Nat.mul_add] at E
    rw [show d+1+6=d+7 by omega]
    omega
end AdS4CFT3.D4FluxRaritaActualMonogenicRank
#print axioms AdS4CFT3.D4FluxRaritaActualMonogenicRank.monogenic_rank
