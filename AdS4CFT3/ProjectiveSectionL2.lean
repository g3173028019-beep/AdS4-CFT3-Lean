import AdS4CFT3.ProjectiveSphere
import AdS4CFT3.MonopoleWeakCharge
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Function.ContinuousMapDense
/-! Genuine charge-q Hilbert spaces on the unit Hopf bundle of CPⁿ.
The angular L² space and the entire group action are defined before the
polynomials; completeness then follows by Fischer and Stone–Weierstrass. -/
noncomputable section
namespace AdS4CFT3.ProjectiveSectionL2
open ProjectiveSphere ProjectiveRealForm ProjectiveBiform ProjectiveBochner MeasureTheory SphereInvariance Complex
open scoped ComplexConjugate BigOperators
variable (n:ℕ)
abbrev H:=Lp ℂ 2 (angularMeasure n)
abbrev SFun:=C(Sphere n,ℂ)
def embed:SFun n→L[ℂ]H n:=ContinuousMap.toLp 2 (angularMeasure n) ℂ
theorem embed_dense:DenseRange (embed n):=ContinuousMap.toLp_denseRange ℂ (angularMeasure n) ℂ (by norm_num)
local instance : MulAction Circle (Sphere n):=inferInstanceAs (MulAction (Metric.sphere (0:ℂ) 1) (Metric.sphere (0:(ToricLift.E n)) 1))
def rot (g:Circle):(Sphere n)≃ₜ(Sphere n):=onSphere (LinearIsometryEquiv.piLpCongrRight 2 fun _ : Fin (n+1)=>rotation g)
theorem rot_eq (g:Circle) (x:(Sphere n)):(rot n) g x=g • x:=by apply Subtype.ext;apply PiLp.ext;intro i;rfl
theorem preserves (g:Circle):MeasurePreserving ((rot n) g) (angularMeasure n) (angularMeasure n):=angular_preserving _
def U (g:Circle):(H n)→ₗᵢ[ℂ](H n):=Lp.compMeasurePreservingₗᵢ ℂ ((rot n) g) ((preserves n) g)
def orbit (g:Circle) (f:(SFun n)):(SFun n):=f.comp ((rot n) g).toContinuousMap
theorem embed_U (g:Circle) (f:(SFun n)):(U n) g ((embed n) f)=(embed n) ((orbit n) g f):=by
  apply Lp.ext
  have h:=((preserves n) g).quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (angularMeasure n) f)
  exact (Lp.coeFn_compMeasurePreserving ((embed n) f) ((preserves n) g)).trans (h.trans (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (angularMeasure n) ((orbit n) g f)).symm)
def sector (q:ℤ):Submodule ℂ (H n) where
  carrier:={v|∀g:Circle,(U n) g v=(g:ℂ)^q • v}
  zero_mem':=by simp
  add_mem':=by intro x y X Y g;rw [map_add,X g,Y g,smul_add]
  smul_mem':=by intro c x X g;rw [map_smul,X g,smul_comm]
theorem closed (q:ℤ):IsClosed ((sector n) q:Set (H n)):=by
  have e:((sector n) q:Set (H n))=⋂g:Circle,{v:(H n)|(U n) g v=(g:ℂ)^q •v}:=by ext v;rw [Set.mem_iInter];rfl
  rw [e];apply isClosed_iInter;intro g;exact isClosed_eq ((U n) g).continuous (continuous_const_smul _)
instance (q:ℤ):CompleteSpace ((sector n) q):=((closed n) q).completeSpace_coe
def poly:(MixedPolynomial n)→ₗ[ℂ](H n):=(embed n).toLinearMap.comp (spherePoly n).toLinearMap
def block (a b:ℕ):(harmonicBiforms n) a b→ₗ[ℂ](H n):=(poly n).comp (((biSpace n) a b).subtype.comp ((harmonicBiforms n) a b).subtype)
theorem charged {a b:ℕ} {p:(MixedPolynomial n)} (h:p∈(biSpace n) a b):(poly n) p∈(sector n) ((a:ℤ)-b):=by
  intro g;rw [show (poly n) p=(embed n) ((spherePoly n) p) from rfl,(embed_U n),←map_smul];congr 1;ext u
  change (spherePoly n) p ((rot n) g u)=(g:ℂ)^((a:ℤ)-b)*(spherePoly n) p u
  rw [(rot_eq n),(spherePoly_apply n),(spherePoly_apply n)];exact (mixed_hopf_transform n) h g _
theorem charge_orthogonal {r s:ℤ} (hm:r≠s) {x y:(H n)} (hx:x∈(sector n) r) (hy:y∈(sector n) s):inner ℂ x y=0:=by
  obtain ⟨g,ng⟩:=MonopoleWeakCharge.separate (sub_ne_zero.mpr hm.symm)
  have E:=((U n) g).inner_map_map x y;rw [hx g,hy g,inner_smul_left,inner_smul_right] at E
  have C:conj ((g:ℂ)^r)*(g:ℂ)^s=(g:ℂ)^(s-r):=by rw [map_zpow₀,←Circle.coe_inv_eq_conj,Circle.coe_inv,inv_zpow,zpow_sub₀ (Circle.coe_ne_zero _),div_eq_mul_inv,mul_comm]
  have z:((g:ℂ)^(s-r)-1)*inner ℂ x y=0:=by rw [←C];linear_combination E
  exact (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr ng)
theorem block_inj (a b:ℕ):Function.Injective ((block n) a b):=by
  intro p q h
  have e:(spherePoly n) p.val.val=(spherePoly n) q.val.val:=ContinuousMap.toLp_injective (angularMeasure n) h
  apply Subtype.ext;apply Subtype.ext;apply (mixedEval_injective n);funext x
  obtain ⟨r,u,R⟩:=(transverse_ray n) (WithLp.toLp 2 x)
  have x':x=r • (fun j=>u.val j):=congrArg (fun w:(ToricLift.E n)=>fun j=>w j) R
  have proofEq:=congrArg (fun v:(SFun n)=>v u) e
  change (mixedEval n) x p.val.val=(mixedEval n) x q.val.val
  rw [x',(mixedEval_smul n) p.val.property,(mixedEval_smul n) q.val.property];congr 1;simpa only [(spherePoly_apply n)] using proofEq
def eig (n d:ℕ):ℝ:=(d:ℝ)*(d+2*n)
theorem eig_mono (n:ℕ):StrictMono (eig n):=by
  intro a b h;have A:(a:ℝ)<b:=by exact_mod_cast h
  have hb:0<(b:ℝ):=lt_of_le_of_lt (Nat.cast_nonneg a) A
  have B:0<(b:ℝ)+(a:ℝ)+2*n:=by positivity
  have C:=mul_pos (sub_pos.mpr A) B;unfold eig;nlinarith
theorem grade_orthogonal {a b c d:ℕ} (h:a+b≠c+d) (p:(harmonicBiforms n) a b) (q:(harmonicBiforms n) c d):
    inner ℂ ((block n) a b p) ((block n) c d q)=0:=by
  change SphereHilbertCasimir.cPair (angularMeasure n) ((spherePoly n) p.val.val) ((spherePoly n) q.val.val)=0
  have cas {a b:ℕ} (v:(harmonicBiforms n) a b):AngularCasimir.sphereCasimir ((mixedLift n) v.val.val)=(eig n (a+b):ℂ) • (mixedLift n) v.val.val:=by
    rw [ProjectiveRealForm.angular n];simp [eig]
  rw [(same_sphere_pair n)];exact SphereHilbertCasimir.eigen_orthogonal _ _ _ _ ((eig_mono n).injective.ne h) (cas p) (cas q)
theorem all_tests (x:(H n)) (h:∀a b (v:(harmonicBiforms n) a b),inner ℂ x ((block n) a b v)=0):x=0:=by
  have B (a b:ℕ) (p:(MixedPolynomial n)) (hp:p∈(biSpace n) a b):inner ℂ x ((poly n) p)=0:=by
    induction a generalizing b p with
    | zero => exact h 0 b ⟨⟨p,hp⟩,(mixed_axis_trace_zero n) hp (Or.inl rfl)⟩
    | succ a ih =>
      cases b with
      | zero => exact h (a+1) 0 ⟨⟨p,hp⟩,(mixed_axis_trace_zero n) hp (Or.inr rfl)⟩
      | succ b =>
        obtain ⟨v,hv,z⟩:=(fischer_split n) hp
        have u:=h (a+1) (b+1) ⟨⟨_,((biSpace n) _ _).sub_mem hp ((mixed_raise_mem n) hv)⟩,z⟩
        change inner ℂ x ((poly n) (p-(mixedRadius n)*v))=0 at u
        have rv:(poly n) ((mixedRadius n)*v)=(poly n) v:=by change (embed n) ((spherePoly n) ((mixedRadius n)*v))=(embed n) ((spherePoly n) v);rw [map_mul,(sphere_radius_one n),one_mul]
        rw [map_sub,rv,inner_sub_right,ih b v hv,sub_zero] at u;exact u
  have P (p:(MixedPolynomial n)):inner ℂ x ((poly n) p)=0:=by
    induction p using MvPolynomial.induction_on' with
    | monomial e c => exact B _ _ _ (MvPolynomial.isWeightedHomogeneous_monomial (biWeight n) e c rfl)
    | add p q hp hq => rw [map_add,inner_add_right,hp,hq,add_zero]
  have d:DenseRange (poly n):=(embed_dense n).comp (dense_sphere_polynomials n) (embed n).continuous
  exact inner_self_eq_zero.mp (d.induction_on (p:=fun y=>inner ℂ x y=0) x (isClosed_eq (continuous_const.inner continuous_id) continuous_const) P)
theorem exact_tests (N:ℕ) (x:(H n)) (hx:x∈(sector n) N) (h:∀j (v:(harmonicBiforms n) (N+j) j),inner ℂ x ((block n) (N+j) j v)=0):x=0:=by
  apply (all_tests n) x;intro a b v;by_cases e:(N:ℤ)=a-b
  · have eq:a=N+b:=by omega
    subst a;exact h b v
  · exact (charge_orthogonal n) e hx ((charged n) v.val.property)
end AdS4CFT3.ProjectiveSectionL2
#print axioms AdS4CFT3.ProjectiveSectionL2.exact_tests
#print axioms AdS4CFT3.ProjectiveSectionL2.grade_orthogonal
