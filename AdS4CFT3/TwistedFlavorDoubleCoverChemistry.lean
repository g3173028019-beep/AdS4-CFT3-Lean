import AdS4CFT3.TwistedFlavorDoubleCoverRows
import AdS4CFT3.TwistedFlavorPhysicalAntiEdges
/-! # Which physical chemical-potential chamber is inherited under the cover?
The original phases have positive lifts summing to 2π. Their squares
are always balanced, but this does not mean the doubled principal
logarithms still sum to 2π. The one-crossing chamber and no-crossing
chamber are kept explicitly separate. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
open Complex Finset Abelian Physical
def twicePrincipal (D:Fin 4→ℝ)(i:Fin 4):ℝ:=if Real.pi<D i then 2*D i-2*Real.pi else 2*D i

theorem square_physical_phase {Y:Four}(h:PhysicalPhase Y):PhysicalPhase (squareY Y):=by
  constructor
  · intro j;unfold squareY;rw [map_pow,←mul_pow,h.circle,one_pow]
  · unfold squareY;rw [←mul_pow,←mul_pow,←mul_pow,h.balanced,one_pow]

theorem square_phase_labels (D:Fin 4→ℝ):expFour (twicePrincipal D)=squareY (expFour D):=by
  funext i;unfold twicePrincipal squareY expFour
  dsimp only
  split_ifs
  · push_cast;rw [sub_mul,Complex.exp_sub,Complex.exp_two_pi_mul_I,div_one,show 2*(D i:ℂ)*I=(D i*I)+(D i*I) by ring,Complex.exp_add,pow_two]
  · push_cast;rw [show 2*(D i:ℂ)*I=(D i*I)+(D i*I) by ring,Complex.exp_add,pow_two]

theorem no_crossing_is_four_pi {D:Fin 4→ℝ}(sum:∑i,D i=2*Real.pi)(h:∀i,D i≤Real.pi):
    (∑i,twicePrincipal D i)=4*Real.pi ∧ (∑i,twicePrincipal D i)≠2*Real.pi:=by
  have e(i:Fin 4):twicePrincipal D i=2*D i:=if_neg (not_lt.mpr (h i))
  have E:(∑i,twicePrincipal D i)=4*Real.pi:=by simp_rw [e];rw [←mul_sum,sum];ring
  exact ⟨E,by rw [E];linarith only [Real.pi_pos]⟩

theorem one_crossing_is_two_pi {D:Fin 4→ℝ}(pos:∀i,0<D i)(sum:∑i,D i=2*Real.pi)
    (a:Fin 4)(h:Real.pi<D a)(o:∀i,i≠a→D i<Real.pi):
    (∀i,0<twicePrincipal D i) ∧ (∑i,twicePrincipal D i)=2*Real.pi:=by
  have E(i:Fin 4):twicePrincipal D i=2*D i-(if i=a then 2*Real.pi else 0):=by
    by_cases e:i=a
    · subst i;simp [twicePrincipal,h]
    · simp [twicePrincipal,e,not_lt.mpr (o i e).le]
  constructor
  · intro i;rw [E];by_cases e:i=a
    · subst i;rw [if_pos rfl];linarith only [h]
    · rw [if_neg e,sub_zero];linarith only [pos i]
  · simp_rw [E];rw [sum_sub_distrib,←mul_sum,sum];simp;ring

/-- No principal-branch singularity is silently passed in the actual
near-wall family. The original and reduced label splittings needed by
the archived split-flavor continuum theorem also hold away from one
isolated lower-node equality. -/
def nearWall (ε:ℝ):Fin 4→ℝ:=![Real.pi+ε,(Real.pi-ε)/6,(Real.pi-ε)/3,(Real.pi-ε)/2]
def nearWallReduced (ε:ℝ):Fin 4→ℝ:=![2*ε,(Real.pi-ε)/3,2*(Real.pi-ε)/3,Real.pi-ε]
theorem near_wall_physical {ε:ℝ}(e:0<ε)(small:ε<Real.pi/7):
    (∀i,0<nearWall ε i) ∧ (∑i,nearWall ε i)=2*Real.pi ∧
    nearWall ε 0≠nearWall ε 1 ∧ nearWall ε 2≠nearWall ε 3 ∧
    twicePrincipal (nearWall ε)=nearWallReduced ε ∧
    (∀i,0<nearWallReduced ε i) ∧ (∑i,nearWallReduced ε i)=2*Real.pi ∧
    nearWallReduced ε 0≠nearWallReduced ε 1 ∧ nearWallReduced ε 2≠nearWallReduced ε 3:=by
  have l:ε<Real.pi:=by linarith only [small,Real.pi_pos]
  have w:twicePrincipal (nearWall ε)=nearWallReduced ε:=by
    have a:Real.pi<Real.pi+ε:=by linarith only [e]
    have b:¬Real.pi<(Real.pi-ε)/6:=by linarith only [e,Real.pi_pos]
    have c:¬Real.pi<(Real.pi-ε)/3:=by linarith only [e,Real.pi_pos]
    have d:¬Real.pi<(Real.pi-ε)/2:=by linarith only [e,Real.pi_pos]
    funext i;fin_cases i <;>simp [twicePrincipal,nearWall,nearWallReduced,a,b,c,d] <;>ring
  refine ⟨?_,?_,?_,?_,w,?_,?_,?_,?_⟩
  · intro i;fin_cases i <;>simp [nearWall] <;>linarith only [e,l,Real.pi_pos]
  · simp [Fin.sum_univ_four,nearWall];ring
  · simp [nearWall];linarith only [e,Real.pi_pos]
  · simp [nearWall];linarith only [l]
  · intro i;fin_cases i <;>simp [nearWallReduced] <;>linarith only [e,l]
  · simp [Fin.sum_univ_four,nearWallReduced];ring
  · simp [nearWallReduced];linarith only [small]
  · simp [nearWallReduced];linarith only [l]

#print axioms square_phase_labels
#print axioms near_wall_physical
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover

