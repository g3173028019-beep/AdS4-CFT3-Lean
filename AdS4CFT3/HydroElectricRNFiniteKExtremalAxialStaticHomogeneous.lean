import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialEnergy
/-!
# Exact homogeneous static extremal axial modes

At K=s=0 the root discriminant and both physical solutions
simplify. The large root c=12 has the true normalizable
static Dirichlet-zero momentum mode Y=u, the small root c=0
has the horizon-decaying optical mode Y=1-u. These exact
static equations distinguish the exceptional conserved
zero-frequency momentum mode from the nonzero-frequency
causal no-pole statement.
-/
noncomputable section
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial

lemma extremal_homogeneous_roots:
    rootP 3 0=12∧rootM 3 0=0:=by
  have t:Real.sqrt (144:ℝ)=12:=by
    rw [show (144:ℝ)=12^2 by norm_num,Real.sqrt_sq (by norm_num:0≤(12:ℝ))]
  norm_num [rootP,rootM,c0,t]

def extremalMomentumMode (u:ℝ):ℂ:=u
def extremalOpticalStaticMode (u:ℝ):ℂ:=1-(u:ℂ)

theorem extremal_static_momentum_mode:
    Wave 3 0 (rootP 3 0) 0 extremalMomentumMode (fun _=>1) (fun u=>(f 3 u:ℂ))∧
    extremalMomentumMode 0=0∧extremalMomentumMode 1=1:=by
  rw [extremal_homogeneous_roots.1]
  refine ⟨?_,by norm_num [extremalMomentumMode],by norm_num [extremalMomentumMode]⟩
  constructor
  · intro u U;exact Complex.ofRealCLM.hasDerivAt
  · intro u U;ring
  · intro u U
    apply ((fp_is_deriv 3 u).ofReal_comp).congr_deriv
    unfold extremalMomentumMode fp V
    push_cast
    ring

theorem extremal_static_optical_mode:
    Wave 3 0 (rootM 3 0) 0 extremalOpticalStaticMode (fun _=>-1) (fun u=> -(f 3 u:ℂ))∧
    extremalOpticalStaticMode 0=1∧extremalOpticalStaticMode 1=0:=by
  rw [extremal_homogeneous_roots.2]
  refine ⟨?_,by norm_num [extremalOpticalStaticMode],by norm_num [extremalOpticalStaticMode]⟩
  constructor
  · intro u U;exact Complex.ofRealCLM.hasDerivAt.const_sub 1
  · intro u U;ring
  · intro u U
    apply ((fp_is_deriv 3 u).ofReal_comp.neg).congr_deriv
    unfold extremalOpticalStaticMode fp V
    push_cast
    ring

lemma extremal_static_momentum_normalizable:
    HasDerivAt extremalMomentumMode 1 0 ∧
    HasDerivAt extremalMomentumMode 1 1 ∧
    (∀u∈Ioc (0:ℝ) 1,shift u (extremalMomentumMode u) 1=0):=by
  refine ⟨Complex.ofRealCLM.hasDerivAt,Complex.ofRealCLM.hasDerivAt,?_⟩
  intro u U
  unfold shift extremalMomentumMode
  push_cast
  field_simp [ofReal_ne_zero.mpr U.1.ne'] <;>norm_num

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
