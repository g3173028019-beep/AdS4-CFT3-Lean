import AdS4CFT3.D4FluxActualFormPhysicalHelicityRank

/-! # Exact complete polynomial round three-form mass multiplets

Apply the standard local Freund–Rubin linearized angle residual
(curl²+6 curl)/4 (AdS radius half the sphere radius) to the
entire now-constructed genuine tangent harmonic angular layer.
The two actual signed curl spaces are the complete two
independent helicity sectors, with the derived exact all-level
ranks; masses are (n+4)(n−2)/4 and (n+4)(n+10)/4.
This combines the verified differential eigenvectors and
multiplicities with the explicit standard physics residual,
not a new proof of nonlinear interacting supergravity. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualRoundThreeFormMassLayerComplete
open D4FluxAmbientFormOscillator (End)
open D4FluxActualAmbientExteriorForms (Form)
open D4FluxActualTangentThreeCurlConverse (tangent curlPoly curlEigenspace curl_eigen_mem weight all_tangent_modes)
open D4FluxActualClosedMiddleFormSplit (eps)
open D4FluxActualFormPhysicalHelicityRank (sphereMultiplicity true_curl_rank)

def massOp:End Form:=(1/4:ℂ) • (curlPoly.comp curlPoly+(6:ℂ) • curlPoly)
def mass (n:ℕ) (heavy:Bool):ℂ:=
  if heavy then ((n:ℂ)+4)*((n:ℂ)+10)/4 else ((n:ℂ)+4)*((n:ℂ)-2)/4
theorem shifted_mass (n:ℕ) (heavy:Bool):
    (1/4:ℂ)*((eps heavy*weight n)^2+6*(eps heavy*weight n))=mass n heavy:=by
  cases heavy <;>simp [eps,weight,mass] <;>ring
theorem signed_mass {n:ℕ} {heavy:Bool} {Y:Form} (h:Y∈curlEigenspace n heavy):
    massOp Y=mass n heavy • Y:=by
  have E:=((curl_eigen_mem _ _ _).mp h).2
  change (1/4:ℂ) • (curlPoly (curlPoly Y)+(6:ℂ) • curlPoly Y)=_
  rw [E,map_smul,E,smul_smul,smul_smul,←add_smul,smul_smul,←pow_two,shifted_mass]
theorem every_layer_mass_split {n:ℕ} {Y:Form} (h:Y∈tangent n):
    ∃Ym∈curlEigenspace n false,∃Yp∈curlEigenspace n true,
      Y=Ym+Yp∧massOp Y=mass n false • Ym+mass n true • Yp:=by
  obtain ⟨Ym,hm,Yp,hp,E⟩:=all_tangent_modes h
  exact ⟨Ym,hm,Yp,hp,E,by rw [E,map_add,signed_mass hm,signed_mass hp]⟩
theorem actual_multiplet_rank (n:ℕ) (heavy:Bool):
    (Module.finrank ℂ (curlEigenspace n heavy):ℚ)=sphereMultiplicity n:=
  true_curl_rank n heavy
theorem light_heavy_mass_collision (n:ℕ):mass (n+6) false=mass n true:=by
  simp [mass];push_cast;ring
theorem ground_masses:mass 0 false= -2∧mass 0 true=10∧mass 2 false=0:=by
  norm_num [mass]
end D4FluxActualRoundThreeFormMassLayerComplete
#print axioms AdS4CFT3.D4FluxActualRoundThreeFormMassLayerComplete.every_layer_mass_split
#print axioms AdS4CFT3.D4FluxActualRoundThreeFormMassLayerComplete.actual_multiplet_rank
