import AdS4CFT3.D4FluxActualChargedHodgeShellTrace
import AdS4CFT3.D4FluxActualSignedChargedDoubleFischer

/-! # Genuine fixed-charge signed homogeneous and harmonic shell multiplicities

Compute the rank of the actual half(1±star) projection by its
trace, not by assuming the two Hodge signs are balanced at
a specified charge. The trace is the finite null tensor
basis diagonal already identified with the actual exterior
Hodge matrix. Exact Laplace surjectivity restricts to each
of the two Hodge signs: project a same-charge preimage onto
the desired sign, using the checked star-Laplace commutator.
The signed harmonic multiplicity is therefore again an exact
difference of two signed homogeneous multiplicities. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualSignedShellMultiplicity
set_option backward.isDefEq.respectTransparency false
open D4FluxAmbientFormOscillator (lap)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxActualAmbientHodgeStar (hodge)
open D4FluxActualClosedMiddleFormSplit (eps eps_square)
open D4FluxActualNullFormGradedShell (shell shell_mem shell_rank ShellLabel)
open D4FluxActualChargedHodgeShellTrace (shellStar shellStar_involution exteriorDiagonal actual_shell_trace)
open D4FluxActualChargedHarmonicRank (charged charged_finite chargedLap chargedLap_surjective
  harmon)
open D4FluxActualFormHarmonicRank (small_harmonic_eq)
open D4FluxAmbientHarmonicFormSpaces (harmonic harmonic_mem)
open D4FluxAmbientTangentialHarmonicFormLift (homogeneous homogeneous_mem)
open D4FluxActualMiddleHodgeFischerParity (star_lap)
open D4FluxActualSignedChargedFischer (eigen eigen_mem SHarm)
abbrev SShell (n:ℕ) (h:Bool) (q:ℤ):=eigen (shell n 4 q) h
def eigensub (n:ℕ) (h:Bool) (q:ℤ):Submodule ℂ (shell n 4 q) where
  carrier:={v|shellStar n q v=eps h • v}
  zero_mem':=by simp
  add_mem' {x y} hx hy:=by
    change shellStar n q x=eps h • x at hx
    change shellStar n q y=eps h • y at hy
    change shellStar n q (x+y)=eps h • (x+y)
    rw [map_add,hx,hy,smul_add]
  smul_mem' r x hx:=by
    change shellStar n q x=eps h • x at hx
    change shellStar n q (r • x)=eps h • (r • x)
    rw [map_smul,hx,smul_comm]
theorem eigensub_mem (n:ℕ) (h:Bool) (q:ℤ) (v:shell n 4 q):
    v∈eigensub n h q↔shellStar n q v=eps h • v:=Iff.rfl
def eigensubEquiv (n:ℕ) (h:Bool) (q:ℤ):eigensub n h q≃ₗ[ℂ] SShell n h q where
  toFun T:=⟨T.1.1,(eigen_mem _ _ _).mpr ⟨T.1.2,congrArg Subtype.val ((eigensub_mem _ _ _ _).mp T.2)⟩⟩
  invFun T:=⟨⟨T.1,T.2.1⟩,(eigensub_mem _ _ _ _).mpr (Subtype.ext ((eigen_mem _ _ _).mp T.2).2)⟩
  left_inv T:=Subtype.ext (Subtype.ext rfl)
  right_inv T:=Subtype.ext rfl
  map_add' T U:=Subtype.ext rfl
  map_smul' r T:=Subtype.ext rfl
def halfProject (n:ℕ) (h:Bool) (q:ℤ):shell n 4 q→ₗ[ℂ] shell n 4 q:=
  (1/2:ℂ) • (LinearMap.id+eps h • shellStar n q)
theorem halfProject_apply (n:ℕ) (h:Bool) (q:ℤ) (v:shell n 4 q):
    halfProject n h q v=(1/2:ℂ) • (v+eps h • shellStar n q v):=rfl
theorem halfProject_mem (n:ℕ) (h:Bool) (q:ℤ) (v:shell n 4 q):
    halfProject n h q v∈eigensub n h q:=by
  apply (eigensub_mem _ _ _ _).mpr
  rw [halfProject_apply,map_smul,map_add,map_smul,shellStar_involution]
  simp only [smul_add,smul_smul]
  rw [show eps h*((1/2:ℂ)*eps h)=(1/2:ℂ) by
    rw [←mul_assoc,mul_comm (eps h) (1/2),mul_assoc,eps_square,mul_one]]
  rw [mul_comm (eps h) (1/2),add_comm]
theorem halfProject_same (n:ℕ) (h:Bool) (q:ℤ) {v:shell n 4 q} (hv:v∈eigensub n h q):
    halfProject n h q v=v:=by
  rw [halfProject_apply,((eigensub_mem _ _ _ _).mp hv),smul_smul,eps_square,one_smul]
  module
theorem halfProject_isProj (n:ℕ) (h:Bool) (q:ℤ):LinearMap.IsProj (eigensub n h q) (halfProject n h q):=
  ⟨halfProject_mem n h q,fun _=>halfProject_same n h q⟩
private theorem traceProjectionComplex {V:Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] [Module.Free ℂ V] (M:Submodule ℂ V) (F:V→ₗ[ℂ] V)
    (h:LinearMap.IsProj M F):
    LinearMap.trace ℂ V F=(Module.finrank ℂ M:ℂ):=h.trace
theorem actual_signed_shell_trace (n:ℕ) (h:Bool) (q:ℤ):
    (Module.finrank ℂ (SShell n h q):ℂ)=(1/2:ℂ)*
      ((Fintype.card (ShellLabel n 4 q):ℂ)+eps h*∑i:ShellLabel n 4 q,exteriorDiagonal i.1.2.1):=by
  letI:Module.Free ℂ (↥(shell n 4 q)):=Module.Free.of_divisionRing ℂ (↥(shell n 4 q))
  have E:=traceProjectionComplex (V:=↥(shell n 4 q)) (eigensub n h q) (halfProject n h q) (halfProject_isProj n h q)
  rw [(eigensubEquiv n h q).finrank_eq] at E
  rw [←E,halfProject,map_smul,map_add,map_smul,LinearMap.trace_id ℂ (M:=↥(shell n 4 q)),shell_rank,actual_shell_trace]
  simp only [smul_eq_mul]
def signedLap (n:ℕ) (h:Bool) (q:ℤ):SShell (n+2) h q→ₗ[ℂ] SShell n h q where
  toFun T:=⟨lap actual T.1,(eigen_mem _ _ _).mpr ⟨(chargedLap n 4 q ⟨T.1,T.2.1⟩).2,by
    rw [star_lap,((eigen_mem _ _ _).mp T.2).2,map_smul]⟩⟩
  map_add' T U:=Subtype.ext (map_add _ _ _)
  map_smul' r T:=Subtype.ext (map_smul _ _ _)
theorem lap_project_commute (n:ℕ) (h:Bool) (q:ℤ) (T:shell (n+2) 4 q):
    chargedLap n 4 q (halfProject (n+2) h q T)=halfProject n h q (chargedLap n 4 q T):=by
  apply Subtype.ext
  change lap actual ((1/2:ℂ) • (T.1+eps h • hodge T.1))=
    (1/2:ℂ) • (lap actual T.1+eps h • hodge (lap actual T.1))
  rw [map_smul,map_add,map_smul,star_lap]
theorem signedLap_surjective (n:ℕ) (h:Bool) (q:ℤ):Function.Surjective (signedLap n h q):=by
  intro T
  obtain ⟨U,EU⟩:=chargedLap_surjective n 4 q ⟨T.1,T.2.1⟩
  let P:=halfProject (n+2) h q U
  have H:P∈eigensub (n+2) h q:=halfProject_mem _ _ _ _
  refine ⟨eigensubEquiv (n+2) h q ⟨P,H⟩,?_⟩
  apply Subtype.ext
  have E:=lap_project_commute n h q U
  let W:shell n 4 q:=⟨T.1,T.2.1⟩
  have HW:W∈eigensub n h q:=by
    apply (eigensub_mem _ _ _ _).mpr
    apply Subtype.ext
    change hodge T.1=eps h • T.1
    exact ((eigen_mem _ _ _).mp T.2).2
  rw [show chargedLap n 4 q U=W from EU,halfProject_same n h q HW] at E
  exact congrArg (fun x:shell n 4 q=>x.1) E
def signedLapKer (n:ℕ) (h:Bool) (q:ℤ):
    LinearMap.ker (signedLap n h q)≃ₗ[ℂ] SHarm ((n+2:ℕ):ℂ) h q where
  toFun T:=⟨T.1.1,⟨⟨(harmonic_mem actual _ _ _).mpr
    ⟨(homogeneous_mem actual _ _ _).mp T.1.2.1.1,congrArg Subtype.val T.2⟩,T.1.2.1.2⟩,T.1.2.2⟩⟩
  invFun T:=⟨⟨T.1,⟨⟨(homogeneous_mem actual _ _ _).mpr
    ((harmonic_mem actual _ _ _).mp T.2.1.1).1,T.2.1.2⟩,T.2.2⟩⟩,
    Subtype.ext ((harmonic_mem actual _ _ _).mp T.2.1.1).2⟩
  left_inv T:=Subtype.ext (Subtype.ext rfl)
  right_inv T:=Subtype.ext rfl
  map_add' T U:=Subtype.ext rfl
  map_smul' r T:=Subtype.ext rfl
instance signed_shell_finite (n:ℕ) (h:Bool) (q:ℤ):Module.Finite ℂ (SShell n h q):=
  Submodule.finiteDimensional_of_le inf_le_left
private theorem rankNullityComplex {U W:Type*} [AddCommGroup U] [Module ℂ U]
    [Module.Finite ℂ U] [AddCommGroup W] [Module ℂ W] (L:U→ₗ[ℂ] W):
    Module.finrank ℂ (LinearMap.range L)+Module.finrank ℂ (LinearMap.ker L)=Module.finrank ℂ U:=
  LinearMap.finrank_range_add_finrank_ker L
theorem signed_harmonic_rank_add (n:ℕ) (h:Bool) (q:ℤ):
    Module.finrank ℂ (SHarm ((n+2:ℕ):ℂ) h q)+Module.finrank ℂ (SShell n h q)=
      Module.finrank ℂ (SShell (n+2) h q):=by
  have E:=rankNullityComplex (U:=↥(SShell (n+2) h q)) (W:=↥(SShell n h q)) (signedLap n h q)
  rw [LinearMap.range_eq_top.mpr (signedLap_surjective n h q),finrank_top,(signedLapKer n h q).finrank_eq] at E
  omega
theorem signed_harmonic_small (n:ℕ) (h:Bool) (q:ℤ) (hn:n < 2):
    Module.finrank ℂ (SHarm (n:ℂ) h q)=Module.finrank ℂ (SShell n h q):=by
  change Module.finrank ℂ (eigen (charged (harmonic actual (n:ℂ) 4) q) h)=
    Module.finrank ℂ (eigen (charged (homogeneous actual (n:ℂ) 4) q) h)
  have E:=small_harmonic_eq n 4 hn
  norm_num at E
  rw [E]
end D4FluxActualSignedShellMultiplicity
#print axioms AdS4CFT3.D4FluxActualSignedShellMultiplicity.actual_signed_shell_trace
#print axioms AdS4CFT3.D4FluxActualSignedShellMultiplicity.signed_harmonic_rank_add
