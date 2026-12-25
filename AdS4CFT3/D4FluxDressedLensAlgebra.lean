import AdS4CFT3.D4FluxPolarizedAngularFusion

/-! # Faithful multiplicative realization of the compact rank-one dressed ring

The existing ABJM source algebra has *actual* nonnegative matter
exponents and a signed Laurent dual-photon exponent. Its two-node
Gauss constraints are not replaced by a handpicked space of BPS
labels. Here this algebra is mapped multiplicatively into honest
functions on S⁷/Zₖ. The round-lens overlap recovers every source
coefficient separately, so no relation is introduced by restricting
to the unit sphere or by summing distinct homogeneous degrees. -/
noncomputable section
namespace AdS4CFT3.D4FluxDressedLensAlgebra
open MeasureTheory Gravity
open scoped ComplexConjugate
open ABJM.Hilbert (Row chiralCharge plusDegree minusDegree neutralDressedMonoid allowedChiralMonoid forgetDressing dressingAlgebraEquiv dressing_on_monomials)
open D4FluxPolarizedLensRing (Word fuse P allowed angular charge pos neg eval_P multiplication)
open D4FluxPolarizedAngularFusion (size pos_size gram raw_wave hol anti permitted)
def word (x:Row):Word:=⟨x 0,x 1,x 2,x 3⟩
theorem word_injective:Function.Injective word := by
  intro x y e;funext i;fin_cases i
  · exact congrArg Word.a e
  · exact congrArg Word.b e
  · exact congrArg Word.c e
  · exact congrArg Word.d e
theorem signed (x:Row):charge (word x)=chiralCharge x := by
  simp [word,charge,pos,neg,chiralCharge,plusDegree,minusDegree,Fin.sum_univ_two]
abbrev AllowedRows (k:ℕ):=↥(allowedChiralMonoid k)
abbrev DressedRows (k:ℕ):=↥(neutralDressedMonoid k)
theorem legal {k:ℕ} (x:AllowedRows k):allowed k (word x.val):=by
  unfold allowed;rw [signed];exact x.property
def basis {k:ℕ} [NeZero k] (x:AllowedRows k):Lens k→ℂ:=angular k (word x.val) (legal x)
def monoid (k:ℕ) [NeZero k]:Multiplicative (AllowedRows k)→*(Lens k→ℂ) where
  toFun u:=basis u.toAdd
  map_one':=by
    funext x;induction x using Quotient.inductionOn with | _ p=>
      change ABJM.mixedEval (fun i=>p.val i) (P (word (0:Row)))=1
      simp [eval_P,word]
  map_mul' u v:=by
    funext x
    exact multiplication (legal u.toAdd) (legal v.toAdd) x
def realize (k:ℕ) [NeZero k]:AddMonoidAlgebra ℂ (AllowedRows k)→ₐ[ℂ](Lens k→ℂ):=AddMonoidAlgebra.lift ℂ _ _ (monoid k)
theorem formula {k:ℕ} [NeZero k] (F:AddMonoidAlgebra ℂ (AllowedRows k)) (x:Lens k):
    realize k F x=∑u∈F.coeff.support,F.coeff u*basis u x := by
  rw [realize,AddMonoidAlgebra.lift_apply];simp [Finsupp.sum,Finset.sum_apply,monoid]
theorem basis_gram {k:ℕ} [NeZero k] (u v:AllowedRows k):
    (∫x,basis u x*conj (basis v x) ∂HarmonicNorm.lensProbability k)=if u=v then (size (word u.val):ℂ) else 0 := by
  rw [basis,basis,gram]
  by_cases e:u=v
  · subst v;simp
  · have q:word u.val≠word v.val:=fun h=>e (Subtype.ext (word_injective h))
    simp [q,e]
theorem bound {k:ℕ} [NeZero k] (u:AllowedRows k) (x:Lens k):‖basis u x‖≤1 := by
  rw [basis,raw_wave];induction x using Quotient.inductionOn with | _ s=>
    rw [HarmonicNorm.mixedMon_mk,HarmonicNorm.overlap,norm_mul,Complex.norm_conj]
    exact mul_le_one₀ (D4FluxMultiKKMetric.mon_bound _ _) (norm_nonneg _) (D4FluxMultiKKMetric.mon_bound _ _)
theorem measurable_basis {k:ℕ} [NeZero k] (u:AllowedRows k):Measurable (basis u) := by
  rw [basis,raw_wave];exact HarmonicNorm.mixedMon_measurable _ _ _
theorem integrable {k:ℕ} [NeZero k] (u v:AllowedRows k):
    Integrable (fun x=>basis u x*conj (basis v x)) (HarmonicNorm.lensProbability k) := by
  apply (integrable_const (1:ℝ)).mono'
  · exact ((measurable_basis _).mul (Complex.continuous_conj.measurable.comp (measurable_basis _))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun x=>by rw [norm_mul,Complex.norm_conj];exact mul_le_one₀ (bound _ _) (norm_nonneg _) (bound _ _))
theorem coefficient {k:ℕ} [NeZero k] (F:AddMonoidAlgebra ℂ (AllowedRows k)) (u:AllowedRows k):
    (∫x,realize k F x*conj (basis u x) ∂HarmonicNorm.lensProbability k)=F.coeff u*(size (word u.val):ℂ) := by
  classical
  simp_rw [formula,Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun v _=>(integrable v u).const_mul _)]
  simp_rw [integral_const_mul,basis_gram,mul_ite,mul_zero]
  by_cases h:u∈F.coeff.support
  · simp [h]
  · have z:F.coeff u=0:=Finsupp.notMem_support_iff.mp h;simp [h,z]
theorem faithful (k:ℕ) [NeZero k]:Function.Injective (realize k) := by
  intro F G H;ext u
  have E:F.coeff u*(size (word u.val):ℂ)=G.coeff u*(size (word u.val):ℂ):=by rw [←coefficient F u,←coefficient G u,H]
  exact mul_right_cancel₀ (show (size (word u.val):ℂ)≠0 by exact_mod_cast (pos_size _).ne') E
def dressed (k:ℕ) [NeZero k]:AddMonoidAlgebra ℂ (DressedRows k)→ₐ[ℂ](Lens k→ℂ):=
  (realize k).comp (dressingAlgebraEquiv k).toAlgHom
theorem dressed_faithful (k:ℕ) [NeZero k]:Function.Injective (dressed k):=(faithful k).comp (dressingAlgebraEquiv k).injective
theorem monopole (k:ℕ) [NeZero k] (u:DressedRows k) (c:ℂ):
    dressed k (AddMonoidAlgebra.single u c)=c • basis (forgetDressing k u) := by
  change realize k (dressingAlgebraEquiv k (AddMonoidAlgebra.single u c))=_
  rw [dressing_on_monomials,realize,AddMonoidAlgebra.lift_single];rfl
end AdS4CFT3.D4FluxDressedLensAlgebra
#print axioms AdS4CFT3.D4FluxDressedLensAlgebra.dressed_faithful
#print axioms AdS4CFT3.D4FluxDressedLensAlgebra.coefficient
