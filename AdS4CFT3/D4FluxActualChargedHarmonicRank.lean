import AdS4CFT3.D4FluxActualFormChargeProjection
import AdS4CFT3.D4FluxActualFormHarmonicRank

/-! # Actual fixed-Hopf-charge harmonic rank by equivariant Laplace surjectivity

No weight multiplicity formula for the joint kernel is assumed.
The actual projection onto a single Hopf eigencharacter
commutes with both degree operators and the Laplacian.
Consequently a preimage furnished by exact ordinary Laplacian
surjectivity has a preimage at the same fixed charge. The
charged harmonic rank is the difference of the actual two
finite charged monomial/exterior shell ranks. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualChargedHarmonicRank
open D4FluxAmbientFormOscillator (End lap degree euler)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxAmbientTangentialHarmonicFormLift (homogeneous homogeneous_mem)
open D4FluxAmbientHarmonicFormSpaces (harmonic harmonic_mem)
open D4FluxActualFormHopfGenerator (charge hopf_lap)
open D4FluxActualFormChargeProjection (project project_charge project_same project_euler project_degree project_lap charge_map)
open D4FluxActualNullFormGradedShell (shell shell_rank ShellLabel)
open D4FluxActualFormLaplacianSurjectivity (lapMap lap_lower lap_surjective)
open D4FluxActualFormHarmonicRank (small_harmonic_eq harmonic_finite)
def charged (M:Submodule ℂ Form) (q:ℤ):Submodule ℂ Form:=M⊓charge q
theorem charged_mem (M:Submodule ℂ Form) (q:ℤ) (T:Form):
    T∈charged M q↔T∈M∧T∈charge q:=Iff.rfl
theorem project_hom {n p:ℂ} {T:Form} (H:T∈homogeneous actual n p) (q:ℤ):
    project q T∈homogeneous actual n p:=by
  have E:=(homogeneous_mem actual _ _ _).mp H
  apply (homogeneous_mem actual _ _ _).mpr
  constructor
  · rw [←project_euler,E.1,map_smul]
  · rw [←project_degree,E.2,map_smul]
def harmon (n p:ℕ) (q:ℤ):Submodule ℂ Form:=charged (harmonic actual (n:ℂ) (p:ℂ)) q
instance charged_finite (M:Submodule ℂ Form) [Module.Finite ℂ M] (q:ℤ):
    Module.Finite ℂ (charged M q):=Submodule.finiteDimensional_of_le inf_le_left
instance harmon_finite (n p:ℕ) (q:ℤ):Module.Finite ℂ (harmon n p q):=
  charged_finite _ _
def chargedLap (n p:ℕ) (q:ℤ):shell (n+2) p q→ₗ[ℂ] shell n p q where
  toFun T:=⟨lap actual T.1,⟨by
    have H:=lap_lower T.2.1
    push_cast at H
    simpa using H,charge_map hopf_lap T.2.2⟩⟩
  map_add' T U:=Subtype.ext (map_add _ _ _)
  map_smul' r T:=Subtype.ext (map_smul _ _ _)
theorem chargedLap_surjective (n p:ℕ) (q:ℤ):Function.Surjective (chargedLap n p q):=by
  intro T
  obtain ⟨U,EU⟩:=lap_surjective n p ⟨T.1,T.2.1⟩
  have H:U.1∈homogeneous actual ((n+2:ℕ):ℂ) (p:ℂ):=by push_cast;exact U.2
  refine ⟨⟨project q U.1,⟨project_hom H q,project_charge q _⟩⟩,?_⟩
  apply Subtype.ext
  change lap actual (project q U.1)=T.1
  rw [←project_lap,show lap actual U.1=T.1 from congrArg Subtype.val EU,project_same T.2.2]
def chargedLapKernel (n p:ℕ) (q:ℤ):
    LinearMap.ker (chargedLap n p q)≃ₗ[ℂ] harmon (n+2) p q where
  toFun T:=⟨T.1.1,⟨(harmonic_mem actual _ _ _).mpr
    ⟨(homogeneous_mem actual _ _ _).mp T.1.2.1,congrArg Subtype.val T.2⟩,T.1.2.2⟩⟩
  invFun T:=⟨⟨T.1,⟨(homogeneous_mem actual _ _ _).mpr
    ((harmonic_mem actual _ _ _).mp T.2.1).1,T.2.2⟩⟩,Subtype.ext
    ((harmonic_mem actual _ _ _).mp T.2.1).2⟩
  left_inv T:=Subtype.ext (Subtype.ext rfl)
  right_inv T:=Subtype.ext rfl
  map_add' T U:=Subtype.ext rfl
  map_smul' r T:=Subtype.ext rfl
private theorem rankNullityComplex {U W:Type*} [AddCommGroup U] [Module ℂ U]
    [Module.Finite ℂ U] [AddCommGroup W] [Module ℂ W] (L:U→ₗ[ℂ] W):
    Module.finrank ℂ (LinearMap.range L)+Module.finrank ℂ (LinearMap.ker L)=Module.finrank ℂ U:=
  LinearMap.finrank_range_add_finrank_ker L
set_option backward.isDefEq.respectTransparency false in
theorem harmonic_charge_rank_add (n p:ℕ) (q:ℤ):
    Module.finrank ℂ (harmon (n+2) p q)+Fintype.card (ShellLabel n p q)=
      Fintype.card (ShellLabel (n+2) p q):=by
  have E:=rankNullityComplex (U:=↥(shell (n+2) p q)) (W:=↥(shell n p q)) (chargedLap n p q)
  rw [LinearMap.range_eq_top.mpr (chargedLap_surjective n p q),finrank_top,
    (chargedLapKernel n p q).finrank_eq,shell_rank,shell_rank] at E
  omega
theorem harmonic_charge_small (n p:ℕ) (q:ℤ) (hn:n < 2):
    Module.finrank ℂ (harmon n p q)=Fintype.card (ShellLabel n p q):=by
  unfold harmon charged
  rw [small_harmonic_eq n p hn]
  exact shell_rank n p q
theorem harmonic_charge_rank (n p:ℕ) (q:ℤ):
    Module.finrank ℂ (harmon n p q)=Fintype.card (ShellLabel n p q)-
      if n < 2 then 0 else Fintype.card (ShellLabel (n-2) p q):=by
  split_ifs with H
  · rw [harmonic_charge_small n p q H,Nat.sub_zero]
  · obtain ⟨m,rfl⟩:∃m,n=m+2:=⟨n-2,by omega⟩
    have E:=harmonic_charge_rank_add m p q
    rw [Nat.add_sub_cancel]
    omega
end D4FluxActualChargedHarmonicRank
#print axioms AdS4CFT3.D4FluxActualChargedHarmonicRank.chargedLap_surjective
#print axioms AdS4CFT3.D4FluxActualChargedHarmonicRank.harmonic_charge_rank
