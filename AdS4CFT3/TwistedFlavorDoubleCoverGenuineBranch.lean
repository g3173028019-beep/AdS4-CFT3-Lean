import AdS4CFT3.TwistedFlavorDoubleCoverGenuineControls
import AdS4CFT3.TwistedFlavorDoubleCoverPhysicalPoles
import AdS4CFT3.TwistedFlavorDoubleCoverHandleRate
import AdS4CFT3.TwistedFlavorPhysicalDiagonalMeasure
import AdS4CFT3.TwistedPhysicalFlavorSimplex
/-! # Canonical reduced saddle → a genuinely different sector of the original equations
The reduced solution is not arbitrary input data: it satisfies the
actual four-flavor state equations on its own physical chamber, with
arbitrary within-pair label order. Its double cover retains the full
original genus-three weight, regardless of whether an odd mode vanishes.
The odd determinant needs no unproved spectral gap or growth assumption. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
open Complex Real Finset Filter Abelian Physical FourPotential Chamber Chamber.Homotopy Independent Baryonic
open scoped Topology Matrix
private theorem reassign_score {Y Z:Four}(e:PairPerm Y Z)(r:ℂ):score Y r=score Z r:=by
  rcases e.1 with ⟨a,b⟩|⟨a,b⟩ <;>rcases e.2 with ⟨c,d⟩|⟨c,d⟩ <;>
    simp only [score,logPrime,a,b,c,d] <;>ring

theorem true_cover_inputs {k:ℕ}(hk:0<k){Y:Four}{F:Fin 4→ℝ}
    (h:PhysicalPhase Y)(fit:squareY Y=expFour F)
    (fp:∀j,0<F j)(total:∑j,F j=2*Real.pi)(splitL:F 0≠F 1)(splitR:F 2≠F 3)
    (w z:(n:ℕ)→Point n)
    (S:∀n,State (physicalRegion F fp total) (levelTime k hk) (physicalMean F) (w n))
    (squares:∀n,squarePoint (z n)=hol (physicalPoint k (physicalMean F) (w n))):
    (∀n,∀u,z n u≠0) ∧ (∀n,regularFour (squareY Y) (squarePoint (z n))) ∧
    (∀n u,fourRows k 1 (squareY Y) (squarePoint (z n)) u=1) ∧
    (∀n,fourHandle k 1 (squareY Y) (squarePoint (z n))≠0) ∧
    (∀ε:ℝ,0<ε→∀ᶠ n:ℕ in atTop,‖detRatio k Y (z n)‖≤Real.exp (ε*rankScale n)):=by
  let p:=physicalRegion F fp total
  let η:=physicalMean F
  have A:0<p.α:=div_pos (abs_pos.mpr (sub_ne_zero.mpr splitL)) (by norm_num)
  have B:0<p.β:=div_pos (abs_pos.mpr (sub_ne_zero.mpr splitR)) (by norm_num)
  obtain ⟨allowed,perm⟩:=physical_relabel F fp total
  have f:squareY Y=physicalY F:=fit
  have pdata(n:ℕ):pairScore (squareY Y) (squarePoint (z n))=fun i j=>coeff p (dif (w n) i j):=by
    rw [squares,f,←dressed_pair_score k (S n)]
    funext i j;exact (reassign_score perm _).symm
  have nz(n:ℕ)(u:Cartan n):z n u≠0:=by
    have t:=congrFun (squares n) u;change z n u^2=Complex.exp _ at t
    intro e;apply Complex.exp_ne_zero _;rw [←t,e,zero_pow (by decide:2≠0)]
  have root(n:ℕ)(u:Cartan n):fourRows k 1 (squareY Y) (squarePoint (z n)) u=1:=by
    rw [f,squares,←permRows perm];exact physical_equations hk (S n) u
  have active(n:ℕ):fourHandle k 1 (squareY Y) (squarePoint (z n))≠0:=by
    obtain ⟨t,tp,eq⟩:=positiveHandle hk (S n)
    rw [f,squares,←permHandle perm,eq];exact Complex.ofReal_ne_zero.mpr tp.ne'
  have reg(n:ℕ):regularFour (squareY Y) (squarePoint (z n)):=
    (activeConsequences (fun j=>pow_ne_zero _ (phase_nz h j)) (fun u=>pow_ne_zero _ (nz n u)) (active n) (root n)).1
  obtain ⟨δ,dp,clear⟩:=exists_uniform_pole_clear (no_antipodes_of_reduced_chamber h fit fp total splitL splitR)
  obtain ⟨c,L,cp,lp,floor,off,nd,lg,red⟩:=canonical_score_controls hk A B allowed w S
  refine ⟨nz,reg,root,active,odd_ratio_subexponential z h dp clear cp L lp reg ?_ ?_ ?_ lg ?_⟩
  · simpa only [pdata] using floor
  · simpa only [pdata] using off
  · simpa only [pdata] using nd
  · simpa only [pdata] using red

/-- As soon as the true reduced state's coefficient is inserted, the
entire genuine rank-doubled branch obeys its normalized upper bound.
The previous archive determines that reduced coefficient independently. -/
theorem true_cover_coefficient_upper {k:ℕ}(hk:0<k){Y:Four}{F:Fin 4→ℝ}
    (h:PhysicalPhase Y)(fit:squareY Y=expFour F)
    (fp:∀j,0<F j)(total:∑j,F j=2*Real.pi)(splitL:F 0≠F 1)(splitR:F 2≠F 3)
    (w z:(n:ℕ)→Point n)
    (S:∀n,State (physicalRegion F fp total) (levelTime k hk) (physicalMean F) (w n))
    (squares:∀n,squarePoint (z n)=hol (physicalPoint k (physicalMean F) (w n)))
    {C:ℝ}(co:Tendsto (fun n:ℕ=>Real.log ‖fourHandle k 1 (squareY Y) (squarePoint (z n))‖/rankScale n) atTop (𝓝 C)):
    ∀ε:ℝ,0<ε→∀ᶠ n:ℕ in atTop,‖fourHandle (2*k) 1 Y (liftPoint (z n))‖≤
      Real.exp ((C/Real.sqrt 2+ε)*rankScale (n+n)):=by
  obtain ⟨nz,r,sol,ac,o⟩:=true_cover_inputs hk h fit fp total splitL splitR w z S squares
  exact physical_cover_rate_upper z nz r sol ac co o

#print axioms true_cover_inputs
#print axioms true_cover_coefficient_upper
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover

