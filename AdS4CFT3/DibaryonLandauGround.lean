import AdS4CFT3.ProjectiveLandauBasis
import AdS4CFT3.DibaryonFlavor
/-! The analytic space of holomorphic sections of O(N) is exactly the
lowest magnetic block. The map is restriction to unit frames, not an
identification picked from equality of dimensions. -/
noncomputable section
set_option maxHeartbeats 1100000
namespace AdS4CFT3.DibaryonLandauGround
open ABJM MvPolynomial ProjectiveLandauBasis DibaryonSections SpherePolynomialDensity
open scoped BigOperators
abbrev P (N:ℕ):=homogeneousSubmodule (Fin 4) ℂ N
local instance (N:ℕ):Module.Finite ℂ (P N):=Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin 4) ℂ N)
theorem exponent (e:Fin 4→₀ℕ):
    Finsupp.weight biWeight (e.mapDomain (Sum.inl:Fin 4→MixedIndex))=(e.degree,0):=by
  rw [biWeight_eq]
  have l:(splitExponent (e.mapDomain (Sum.inl:Fin 4→MixedIndex))).1=e:=by
    ext i;exact Finsupp.mapDomain_apply_of_injective Sum.inl_injective _ _
  have r:(splitExponent (e.mapDomain (Sum.inl:Fin 4→MixedIndex))).2=0:=by
    ext i;exact Finsupp.mapDomain_of_notMem_range e (Sum.inr i) (by simp)
  rw [l,r];simp
theorem bidegree {N:ℕ} {p:MvPolynomial (Fin 4) ℂ} (h:p.IsHomogeneous N):
    rename (Sum.inl:Fin 4→MixedIndex) p∈biSpace N 0:=by
  change IsWeightedHomogeneous (fun _=>1) p N at h
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero];exact (biSpace _ _).zero_mem
  | add p q _ _ hp hq => rw [map_add];exact (biSpace _ _).add_mem hp hq
  | monomial e c he =>
    rw [rename_monomial];apply isWeightedHomogeneous_monomial
    simpa only [exponent,Finsupp.degree_eq_weight_one,Pi.one_def,he] 
def injectHol (N:ℕ):P N→ₗ[ℂ]harmonicBiforms (N+0) 0 where
  toFun p:=⟨⟨rename Sum.inl p.val,bidegree p.property⟩,mixed_axis_trace_zero (bidegree p.property) (Or.inr rfl)⟩
  map_add' p q:=by apply Subtype.ext;apply Subtype.ext;exact (rename Sum.inl).map_add _ _
  map_smul' c p:=by apply Subtype.ext;apply Subtype.ext;exact (rename Sum.inl).toLinearMap.map_smul _ _
theorem inj (N:ℕ):Function.Injective (injectHol N):=by
  intro p q h;apply Subtype.ext;apply MvPolynomial.rename_injective (Sum.inl:Fin 4→MixedIndex) Sum.inl_injective
  exact congrArg (fun w:harmonicBiforms (N+0) 0=>w.val.val) h
theorem descend {N:ℕ} {p:MixedPolynomial} (h:p∈biSpace N 0):
    ∃q:MvPolynomial (Fin 4) ℂ,q.IsHomogeneous N ∧ rename Sum.inl q=p:=by
  change IsWeightedHomogeneous biWeight p (N,0) at h
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => exact ⟨0,isHomogeneous_zero _ _ _,map_zero _⟩
  | add p q hp hq iP iQ =>
    obtain ⟨v,hv,rfl⟩:=iP;obtain ⟨w,hw,rfl⟩:=iQ;exact ⟨v+w,hv.add hw,map_add _ _ _⟩
  | monomial e c he =>
    rw [biWeight_eq] at he
    let l:Fin 4→₀ℕ:=(splitExponent e).1
    let r:Fin 4→₀ℕ:=(splitExponent e).2
    have rl:r.degree=0:=congrArg Prod.snd he
    have er:r=0:=(Finsupp.degree_eq_zero_iff r).mp rl
    have ll:l.degree=N:=congrArg Prod.fst he
    have E:Finsupp.mapDomain (Sum.inl:Fin 4→MixedIndex) l=e:=by
      ext i;cases i with
      | inl j => exact Finsupp.mapDomain_apply_of_injective Sum.inl_injective _ _
      | inr j =>
        have Z:=congrArg (fun f:Fin 4→₀ℕ=>f j) er
        change e (Sum.inr j)=0 at Z;rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp),Z]
    refine ⟨monomial l c,isWeightedHomogeneous_monomial _ _ _ ?_,?_⟩
    · simpa only [Finsupp.degree_eq_weight_one,Pi.one_def] using ll
    · rw [rename_monomial,E]
theorem onto (N:ℕ):Function.Surjective (injectHol N):=by
  intro x;obtain ⟨p,hp,e⟩:=descend x.val.property
  exact ⟨⟨p,hp⟩,Subtype.ext (Subtype.ext e)⟩
def pure (N:ℕ):P N≃ₗ[ℂ]harmonicBiforms (N+0) 0:=LinearEquiv.ofBijective _ ⟨inj N,onto N⟩
def restriction (N:ℕ):sectionSpace N≃ₗ[ℂ]level N 0:=
  ((equivalence N).symm.trans (pure N)).trans (LinearEquiv.ofInjective _ (mapBlock_inj N 0))
theorem actual (N:ℕ) (f:sectionSpace N) (u:Gravity.SevenSphere) (hu:(fun i=>u.val i)≠0):
    spherePoly ((pure N ((equivalence N).symm f)).val.val) u = f.val ⟨_,hu⟩:=by
  let p: P N:=(equivalence N).symm f
  have e:realization N p=f:=(equivalence N).apply_symm_apply _
  have v:=congrArg (fun s:sectionSpace N=>s.val ⟨_,hu⟩) e
  rw [spherePoly_apply];change aeval (Sum.elim (fun i=>u.val i) (fun i=>star (u.val i))) (rename Sum.inl p.val)=_
  rw [aeval_rename];exact v
def boundary (N:ℕ):Module.Dual ℂ (level N 0)≃ₗ[ℂ]DibaryonDeterminant.sector N:=
  (restriction N).dualMap.trans (DibaryonFlavor.dictionary N)
theorem ground_count (N:ℕ):Module.finrank ℂ (level N 0)=(N+3).choose 3:=by rw [level_dim];simp [mult]
end AdS4CFT3.DibaryonLandauGround
#print axioms AdS4CFT3.DibaryonLandauGround.restriction
#print axioms AdS4CFT3.DibaryonLandauGround.actual
#print axioms AdS4CFT3.DibaryonLandauGround.boundary
