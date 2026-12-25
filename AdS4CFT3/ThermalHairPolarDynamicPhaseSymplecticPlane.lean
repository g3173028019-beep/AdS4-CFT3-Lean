import AdS4CFT3.ThermalHairPolarDynamicIncomingSkew
import AdS4CFT3.ThermalHairPolarDynamicCanonicalInverse
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! Nondegenerate finite-dimensional alternating phase pairing and two-dimensional maximal isotropy. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Set Filter Complex
open scoped Topology

def stateCell (u:Canonical):PhaseCell:=phasePack u.x u.y u.p u.q

def phaseSkew (u v:PhaseCell):ℂ:=u 0*v 2-u 2*v 0+(u 1*v 3-u 3*v 1)

theorem phaseSkew_state (u v:Canonical):phaseSkew (stateCell u) (stateCell v)=canonicalSkew u v:=rfl

def phaseForm:LinearMap.BilinForm ℂ PhaseCell:=
  LinearMap.mk₂ ℂ phaseSkew
    (by intro u v w;dsimp [phaseSkew];ring)
    (by intro a u v;dsimp [phaseSkew];ring)
    (by intro u v w;dsimp [phaseSkew];ring)
    (by intro a u v;dsimp [phaseSkew];ring)

theorem phaseForm_apply (u v:PhaseCell):phaseForm u v=phaseSkew u v:=rfl

theorem phaseForm_alternating:phaseForm.IsAlt:=by
  intro u
  change phaseSkew u u=0
  unfold phaseSkew;ring

theorem phaseForm_left_separating (u:PhaseCell) (h:∀v,phaseForm u v=0):u=0:=by
  have x:=h (phasePack 0 0 1 0)
  have y:=h (phasePack 0 0 0 1)
  have p:=h (phasePack 1 0 0 0)
  have q:=h (phasePack 0 1 0 0)
  simp [phaseForm_apply,phaseSkew,phasePack] at x y p q
  funext i;fin_cases i
  · exact x
  · exact y
  · exact p
  · exact q

theorem phaseForm_nondegenerate:phaseForm.Nondegenerate:=by
  refine ⟨phaseForm_left_separating,?_⟩
  intro u H
  apply phaseForm_left_separating u
  intro v
  have e : phaseForm u v = -phaseForm v u := by
    simp only [phaseForm_apply,phaseSkew];ring
  simpa only [H v,neg_zero] using e

theorem phaseForm_orthogonal_of_generators {b:Fin 2→PhaseCell} {v:PhaseCell}
    (H:∀i,phaseForm (b i) v=0):
    v∈phaseForm.orthogonal (Submodule.span ℂ (range b)):=by
  apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
  intro w hw
  obtain ⟨c,rfl⟩:=(Submodule.mem_span_range_iff_exists_fun ℂ).mp hw
  rw [map_sum,LinearMap.sum_apply]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,H,mul_zero,Finset.sum_const_zero]

theorem phaseForm_lagrangian_plane {b:Fin 2→PhaseCell}
    (ind:LinearIndependent ℂ b) (iso:∀i j,phaseForm (b i) (b j)=0):
    Submodule.span ℂ (range b)=phaseForm.orthogonal (Submodule.span ℂ (range b)):=by
  let W:=Submodule.span ℂ (range b)
  have le:W≤phaseForm.orthogonal W:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact phaseForm_orthogonal_of_generators (fun j=>iso j i)
  have wd:Module.finrank ℂ W=2:=by
    simpa only [W,Fintype.card_fin] using finrank_span_eq_card ind
  have dim:Module.finrank ℂ PhaseCell=4:=by simp [PhaseCell]
  have od:Module.finrank ℂ (phaseForm.orthogonal W)=2:=by
    rw [LinearMap.BilinForm.finrank_orthogonal phaseForm_nondegenerate,dim,wd]
  exact Submodule.eq_of_le_of_finrank_le le (by rw [wd,od])

#print axioms phaseForm_lagrangian_plane

end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
