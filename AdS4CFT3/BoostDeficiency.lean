import AdS4CFT3.BoostGroup
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # No deficiency vectors for noncompact conformal boosts
An adjoint eigenvector of nonzero real eigenvalue would acquire a real
exponential factor under an actual *unitary* finite boost.  This computes
both deficiency spaces of the symmetric observable iT as zero. -/
namespace AdS4CFT3.BoostDeficiency
open HilbertPackets BoostAnalytic BoostUnitary BoostGroup Filter Set
open scoped Topology BigOperators InnerProductSpace
noncomputable section

def j (d : Dimension) : Boundary d →ₗ[ℂ] H d :=
  (UniformSpace.Completion.toComplₗᵢ : Boundary d →ₗᵢ[ℂ] H d).toLinearMap

def shifted (d : Dimension) (i : Fin 3) (a : ℂ) (r : ℝ) : Boundary d →ₗ[ℂ] H d :=
  (j d).comp (T d i a)-(r:ℂ) • j d

/-- Vanishing of every adjoint eigenvector with nonzero real eigenvalue. -/
theorem no_defect (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1) {r : ℝ} (hr : r≠0)
    (y : H d) (hy : ∀ p : Boundary d,inner ℂ y (j d (T d i a p))=(r:ℂ)*inner ℂ y (j d p)) : y=0 := by
  have hpw (p : Boundary d) (n : ℕ) : inner ℂ y (j d ((T d i a^n) p))=(r:ℂ)^n*inner ℂ y (j d p) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_apply_eq_comp,hy,ih,pow_succ];ring
  let t : ℝ := 1/4
  have ht : small t := by norm_num [t,small]
  let U := boost d i ha t
  let e := Real.exp (t*r)
  have he : e≠1 := fun he=>hr ((mul_eq_zero.mp ((Real.exp_eq_one_iff (t*r)).mp he)).resolve_left (by norm_num [t]))
  have hh (p : Boundary d) : inner ℂ y (U (↑p:H d))=(e:ℂ)*inner ℂ y (↑p:H d) := by
    change inner ℂ y (boost d i ha t (↑p:H d))=_
    rw [boost_core d i ha ht]
    change (innerSL ℂ y) (∑' n,v d i a t p n)=_
    rw [(innerSL ℂ y).map_tsum (abs_v d i ha ht p).of_norm]
    have hcoeff (n : ℕ) : (innerSL ℂ y) (v d i a t p n)=
        (((t*r:ℝ):ℂ)^n/n.factorial)*inner ℂ y (↑p:H d) := by
      change inner ℂ y ((coeff t n) • j d ((T d i a^n) p))=_
      rw [inner_smul_right,hpw,Complex.ofReal_mul,mul_pow,coeff];change _=_*inner ℂ y (j d p)
      ring
    simp_rw [hcoeff];rw [tsum_mul_right]
    congr 1
    change _=(Real.exp (t*r):ℂ)
    rw [Complex.ofReal_exp,Complex.exp_eq_exp_ℂ,NormedSpace.exp_eq_tsum_div]
  have hvec : U.symm y=(e:ℂ) • y := by
    apply UniformSpace.Completion.denseRange_coe.eq_of_inner_left ℂ
    intro p
    rw [U.symm.inner_map_eq_flip,inner_smul_left,Complex.conj_ofReal]
    exact hh p
  have hn := congrArg norm hvec
  rw [U.symm.norm_map,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at hn
  apply norm_eq_zero.mp
  rcases mul_eq_zero.mp (show (e-1)*‖y‖=0 by nlinarith only [hn]) with h|h
  · exact (he (sub_eq_zero.mp h)).elim
  · exact h

theorem dense_shift (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1) {r : ℝ} (hr : r≠0) :
    DenseRange (shifted d i a r) := by
  change Dense ((LinearMap.range (shifted d i a r)):Set (H d))
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  apply (Submodule.eq_bot_iff _).mpr;intro y hy
  apply no_defect d i ha hr y;intro p
  have hh := (Submodule.mem_orthogonal' _ _).mp hy (shifted d i a r p) ⟨p,rfl⟩
  change inner ℂ y (j d (T d i a p)-(r:ℂ) • j d p)=0 at hh
  rwa [inner_sub_right,inner_smul_right,sub_eq_zero] at hh

#print axioms dense_shift
end
end AdS4CFT3.BoostDeficiency
