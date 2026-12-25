import AdS4CFT3.D4FluxActualNullFormGradedShell

/-! # Actual Hopf charge projections commute with all equivariant ambient maps

The genuine null tensor basis has actual integer generator
eigenvalues. Filter that basis at one fixed charge. This
projection preserves exactly the corresponding actual
eigenspace and kills every other character. By linear
extension on the basis, it commutes with every linear map
intertwining the total generator. In particular the actual
differential, Laplace, normal, Euler/grade and mixed radial
lifting operators all commute with the charge filter;
ordinary polynomial rank splittings can therefore be
restricted to the exact charge spaces. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualFormChargeProjection
open D4FluxAmbientFormOscillator (End degree euler exterior codiff radial wedgeRadial lap)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxActualNullCoframeTransform (nullTensorBasis)
open D4FluxActualNullFormBasisCharge (tensorWeight null_basis_charge)
open D4FluxActualNullFormGradedShell (Index coeff_generator diagCoeff)
open D4FluxActualFormHopfGenerator (charge charge_mem generator hopf_d hopf_c hopf_radial hopf_wedge
  hopf_degree hopf_euler hopf_lap hopf_radius hopf_mixed)
open D4FluxAmbientDualRadialOscillator (radiusSquare)
open D4FluxAmbientMixedHarmonicLift (mixed)

def project (q:ℤ):End Form:=nullTensorBasis.constr ℂ fun i=>
  if tensorWeight i.1 i.2=q then nullTensorBasis i else 0
theorem project_basis (q:ℤ) (i:Index):project q (nullTensorBasis i)=
    if tensorWeight i.1 i.2=q then nullTensorBasis i else 0:=
  Module.Basis.constr_basis _ _ _ _
theorem project_coeff (q:ℤ) (T:Form) (i:Index):
    nullTensorBasis.repr (project q T) i=
      if tensorWeight i.1 i.2=q then nullTensorBasis.repr T i else 0:=by
  have H:∀i:Index,project q (nullTensorBasis i)=(if tensorWeight i.1 i.2=q then (1:ℂ) else 0) • nullTensorBasis i:=by
    intro i;rw [project_basis];split_ifs <;>simp
  rw [diagCoeff _ _ H]
  split_ifs <;>simp
theorem charged_support {q:ℤ} {T:Form} (h:T∈charge q) {i:Index}
    (hn:tensorWeight i.1 i.2≠q):nullTensorBasis.repr T i=0:=by
  by_contra H
  have E:=congrArg (fun x:Form=>nullTensorBasis.repr x i) ((charge_mem _ _).mp h)
  change nullTensorBasis.repr (generator T) i=nullTensorBasis.repr ((Complex.I*(q:ℂ)) • T) i at E
  rw [coeff_generator,map_smul,Finsupp.smul_apply,smul_eq_mul] at E
  exact hn (by exact_mod_cast (mul_left_cancel₀ Complex.I_ne_zero (mul_right_cancel₀ H E)))

theorem project_charge (q:ℤ) (T:Form):project q T∈charge q:=by
  apply (charge_mem _ _).mpr
  have E:generator.comp (project q)=(Complex.I*(q:ℂ)) • project q:=by
    apply nullTensorBasis.ext
    intro i
    simp only [LinearMap.comp_apply,LinearMap.smul_apply,project_basis]
    by_cases H:tensorWeight i.1 i.2=q
    · rw [if_pos H]
      have E:=(charge_mem _ _).mp (null_basis_charge i.1 i.2)
      rwa [H] at E
    · simp [H]
  exact DFunLike.congr_fun E T
theorem project_same {q:ℤ} {T:Form} (h:T∈charge q):project q T=T:=by
  apply nullTensorBasis.repr.injective
  ext i
  rw [project_coeff]
  by_cases H:tensorWeight i.1 i.2=q
  · rw [if_pos H]
  · rw [if_neg H,charged_support h H]
theorem project_other {r q:ℤ} {T:Form} (h:T∈charge r) (hne:r≠q):project q T=0:=by
  apply nullTensorBasis.repr.injective
  ext i
  rw [project_coeff,map_zero,Finsupp.zero_apply]
  by_cases H:tensorWeight i.1 i.2=q
  · rw [if_pos H]
    apply charged_support h
    rw [H]
    exact Ne.symm hne
  · rw [if_neg H]

theorem charge_map {L:End Form} (hL:∀T,generator (L T)=L (generator T))
    {q:ℤ} {T:Form} (h:T∈charge q):L T∈charge q:=by
  apply (charge_mem _ _).mpr
  rw [hL,((charge_mem _ _).mp h),map_smul]
theorem project_commute (q:ℤ) (L:End Form) (hL:∀T,generator (L T)=L (generator T)) (T:Form):
    project q (L T)=L (project q T):=by
  have E:(project q).comp L=L.comp (project q):=by
    apply nullTensorBasis.ext
    intro i
    simp only [LinearMap.comp_apply,project_basis]
    have H:=charge_map hL (null_basis_charge i.1 i.2)
    by_cases B:tensorWeight i.1 i.2=q
    · rw [if_pos B,project_same (B ▸ H)]
    · rw [if_neg B,project_other H B,map_zero]
  exact DFunLike.congr_fun E T
theorem project_d (q:ℤ) (T:Form):project q (exterior actual T)=exterior actual (project q T):=
  project_commute q _ hopf_d T
theorem project_c (q:ℤ) (T:Form):project q (codiff actual T)=codiff actual (project q T):=
  project_commute q _ hopf_c T
theorem project_radial (q:ℤ) (T:Form):project q (radial actual T)=radial actual (project q T):=
  project_commute q _ hopf_radial T
theorem project_wedge (q:ℤ) (T:Form):project q (wedgeRadial actual T)=wedgeRadial actual (project q T):=
  project_commute q _ hopf_wedge T
theorem project_lap (q:ℤ) (T:Form):project q (lap actual T)=lap actual (project q T):=
  project_commute q _ hopf_lap T
theorem project_euler (q:ℤ) (T:Form):project q (euler actual T)=euler actual (project q T):=
  project_commute q _ hopf_euler T
theorem project_degree (q:ℤ) (T:Form):project q (degree actual T)=degree actual (project q T):=
  project_commute q _ hopf_degree T
theorem project_radius (q:ℤ) (T:Form):project q (radiusSquare actual T)=radiusSquare actual (project q T):=
  project_commute q _ hopf_radius T
theorem project_mixed (q:ℤ) (m p:ℂ) (T:Form):project q (mixed actual m p T)=mixed actual m p (project q T):=
  project_commute q _ (hopf_mixed m p) T
end D4FluxActualFormChargeProjection
#print axioms AdS4CFT3.D4FluxActualFormChargeProjection.project_charge
#print axioms AdS4CFT3.D4FluxActualFormChargeProjection.project_commute
