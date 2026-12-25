import AdS4CFT3.MonopoleWeakCharge
import AdS4CFT3.LensOrthogonality
/-! The genuine strongly U(1)-equivariant L² sector for CP³ magnetic
sections. Restriction is imposed for the continuous Hopf group, not as
a finite lens-congruence or a definition by completing selected modes. -/
noncomputable section
namespace AdS4CFT3.ProjectiveChargedHilbert
open MeasureTheory Gravity ABJM SphereInvariance SpherePolynomialDensity LensFischer HopfWeightedDensity Complex
open scoped ComplexConjugate BigOperators
abbrev H:=L2HopfProjection.H
abbrev embed:=L2HopfProjection.embed
local instance : IsFiniteMeasure sphereAngular:=inferInstanceAs (IsFiniteMeasure (volume:Measure Transverse).toSphere)
local instance : sphereAngular.IsOpenPosMeasure:=inferInstanceAs ((volume:Measure Transverse).toSphere.IsOpenPosMeasure)
local instance : MulAction Circle SevenSphere:=inferInstanceAs (MulAction (Metric.sphere (0:ℂ) 1) (Metric.sphere (0:Transverse) 1))
def rot (g:Circle):SevenSphere≃ₜSevenSphere:=onSphere (HarmonicNorm.torusRotation (fun _=>g))
theorem rot_eq (g:Circle) (x:SevenSphere):rot g x=g • x:=by apply Subtype.ext;apply PiLp.ext;intro i;rfl
theorem preserves (g:Circle):MeasurePreserving (rot g) sphereAngular sphereAngular:=angular_preserving _
def U (g:Circle):H→ₗᵢ[ℂ]H:=Lp.compMeasurePreservingₗᵢ ℂ (rot g) (preserves g)
def orbit (g:Circle) (f:SFun):SFun:=f.comp (rot g).toContinuousMap
theorem embed_U (g:Circle) (f:SFun):U g (embed f)=embed (orbit g f):=by
  apply Lp.ext
  have h:=(preserves g).quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) sphereAngular f)
  exact (Lp.coeFn_compMeasurePreserving (embed f) (preserves g)).trans (h.trans (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) sphereAngular (orbit g f)).symm)
def sector (q:ℤ):Submodule ℂ H where
  carrier:={v|∀g:Circle,U g v=(g:ℂ)^q • v}
  zero_mem':=by simp
  add_mem':=by intro x y X Y g;rw [map_add,X g,Y g,smul_add]
  smul_mem':=by intro c x X g;rw [map_smul,X g,smul_comm]
theorem closed (q:ℤ):IsClosed (sector q:Set H):=by
  have e:(sector q:Set H)=⋂g:Circle,{v:H|U g v=(g:ℂ)^q •v}:=by ext v;rw [Set.mem_iInter];rfl
  rw [e];apply isClosed_iInter;intro g;exact isClosed_eq (U g).continuous (continuous_const_smul _)
instance (q:ℤ):CompleteSpace (sector q):=(closed q).completeSpace_coe
def poly:MixedPolynomial→ₗ[ℂ]H:=embed.toLinearMap.comp spherePoly.toLinearMap
def block (a b:ℕ):harmonicBiforms a b→ₗ[ℂ]H:=poly.comp ((biSpace a b).subtype.comp (harmonicBiforms a b).subtype)
theorem charged {a b:ℕ} {p:MixedPolynomial} (h:p∈biSpace a b):poly p∈sector ((a:ℤ)-b):=by
  intro g;rw [show poly p=embed (spherePoly p) from rfl,embed_U,←map_smul];congr 1;ext u
  change spherePoly p (rot g u)=(g:ℂ)^((a:ℤ)-b)*spherePoly p u
  rw [rot_eq,spherePoly_apply,spherePoly_apply];exact mixed_hopf_transform h g _
theorem charge_orthogonal {r s:ℤ} (hm:r≠s) {x y:H} (hx:x∈sector r) (hy:y∈sector s):inner ℂ x y=0:=by
  obtain ⟨g,ng⟩:=MonopoleWeakCharge.separate (sub_ne_zero.mpr hm.symm)
  have E:=(U g).inner_map_map x y;rw [hx g,hy g,inner_smul_left,inner_smul_right] at E
  have C:conj ((g:ℂ)^r)*(g:ℂ)^s=(g:ℂ)^(s-r):=by rw [map_zpow₀,←Circle.coe_inv_eq_conj,Circle.coe_inv,inv_zpow,zpow_sub₀ (Circle.coe_ne_zero _),div_eq_mul_inv,mul_comm]
  have z:((g:ℂ)^(s-r)-1)*inner ℂ x y=0:=by rw [←C];linear_combination E
  exact (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr ng)
theorem block_inj (a b:ℕ):Function.Injective (block a b):=by
  intro p q h
  have e:spherePoly p.val.val=spherePoly q.val.val:=ContinuousMap.toLp_injective sphereAngular h
  apply Subtype.ext;apply Subtype.ext;apply mixedEval_injective;funext x
  obtain ⟨r,u,R⟩:=transverse_ray (WithLp.toLp 2 x)
  have x':x=r • (fun j=>u.val j):=congrArg (fun w:Transverse=>fun j=>w j) R
  have H:=congrArg (fun v:SFun=>v u) e
  change mixedEval x p.val.val=mixedEval x q.val.val
  rw [x',mixedEval_smul p.val.property,mixedEval_smul q.val.property];congr 1;simpa only [spherePoly_apply] using H
theorem grade_orthogonal {a b c d:ℕ} (h:a+b≠c+d) (p:harmonicBiforms a b) (q:harmonicBiforms c d):
    inner ℂ (block a b p) (block c d q)=0:=by
  change SphereHilbertCasimir.cPair sphereAngular (spherePoly p.val.val) (spherePoly q.val.val)=0
  have cas {a b:ℕ} (v:harmonicBiforms a b):AngularCasimir.sphereCasimir (mixedLift v.val.val)=(angularEigenvalue (a+b):ℂ) • mixedLift v.val.val:=by
    change sphereCasimir (mixedLift v.val.val)=_
    rw [(mixed_sphere_harmonic v.val.property v.property).2,MvPolynomial.smul_eq_C_mul];congr 1;simp [angularEigenvalue];left;exact (map_ofNat (MvPolynomial.C : ℂ →+* AmbientPolynomial) 6).symm
  rw [LensOrthogonality.same_sphere_pair];exact SphereHilbertCasimir.eigen_orthogonal _ _ _ _ (LensOrthogonality.eigenvalue_strictMono.injective.ne h) (cas p) (cas q)
theorem all_tests (x:H) (h:∀a b (v:harmonicBiforms a b),inner ℂ x (block a b v)=0):x=0:=by
  have B (a b:ℕ) (p:MixedPolynomial) (hp:p∈biSpace a b):inner ℂ x (poly p)=0:=by
    induction a generalizing b p with
    | zero => exact h 0 b ⟨⟨p,hp⟩,mixed_axis_trace_zero hp (Or.inl rfl)⟩
    | succ a ih =>
      cases b with
      | zero => exact h (a+1) 0 ⟨⟨p,hp⟩,mixed_axis_trace_zero hp (Or.inr rfl)⟩
      | succ b =>
        obtain ⟨v,hv,z⟩:=fischer_split hp
        have u:=h (a+1) (b+1) ⟨⟨_,(biSpace _ _).sub_mem hp (mixed_raise_mem hv)⟩,z⟩
        change inner ℂ x (poly (p-mixedRadius*v))=0 at u
        have rv:poly (mixedRadius*v)=poly v:=by change embed (spherePoly (mixedRadius*v))=embed (spherePoly v);rw [map_mul,sphere_radius_one,one_mul]
        rw [map_sub,rv,inner_sub_right,ih b v hv,sub_zero] at u;exact u
  have P (p:MixedPolynomial):inner ℂ x (poly p)=0:=by
    induction p using MvPolynomial.induction_on' with
    | monomial e c => exact B _ _ _ (MvPolynomial.isWeightedHomogeneous_monomial biWeight e c rfl)
    | add p q hp hq => rw [map_add,inner_add_right,hp,hq,add_zero]
  have d:DenseRange poly:=L2HopfProjection.embed_dense.comp dense_sphere_polynomials embed.continuous
  exact inner_self_eq_zero.mp (d.induction_on (p:=fun y=>inner ℂ x y=0) x (isClosed_eq (continuous_const.inner continuous_id) continuous_const) P)
theorem exact_tests (N:ℕ) (x:H) (hx:x∈sector N) (h:∀j (v:harmonicBiforms (N+j) j),inner ℂ x (block (N+j) j v)=0):x=0:=by
  apply all_tests x;intro a b v;by_cases e:(N:ℤ)=a-b
  · have eq:a=N+b:=by omega
    subst a;exact h b v
  · exact charge_orthogonal e hx (charged v.val.property)
end AdS4CFT3.ProjectiveChargedHilbert
#print axioms AdS4CFT3.ProjectiveChargedHilbert.closed
#print axioms AdS4CFT3.ProjectiveChargedHilbert.grade_orthogonal
#print axioms AdS4CFT3.ProjectiveChargedHilbert.exact_tests
