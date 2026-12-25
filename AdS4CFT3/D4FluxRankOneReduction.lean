import AdS4CFT3.D4FluxTopologicalIndexCoefficient
import AdS4CFT3.D4FluxAbelianIndexGauss

/-! # Rank-one consistency between the nonabelian and lens-orbifold index

Starting from the full finite-rank integrand, at N=1 the root
oscillators are genuinely empty, the Weyl divisor is one and the
matter determinant depends only on the relative color angle.
Both compact Gauss constraints then reduce to electric charge kQ.
The resulting fixed-Q trace is exactly the earlier abelian cyclic
projection, with fermionic signs, all derivatives and both SU(2)
weights unaltered. -/
noncomputable section
namespace AdS4CFT3.D4FluxRankOneReduction
open MeasureTheory
open D4FluxNonabelianOrdinaryIndexShell (Flux loop entry cost singletPhase maxOcc letter)
open D4FluxNonabelianHolonomyShell (division projected stabilizer)
open D4FluxAnyRankResidualWeylIntegral (Color Root)
open D4FluxIndexHaarProjection (Weight Holonomy edge atom at_edge character char_add probability finite_terms)
open D4FluxAbelianAllOrderFock (State Local includeAtom electric sign spin)
open D4FluxAbelianIndexOneLoop (unitTerm line determinant coefficient)
open D4FluxAbelianIndexGauss (index weight)
def flux (m:ℤ):Flux 1:=fun _=>m
theorem unique_label (m:Flux 1):flux (m 0)=m:=by funext i;rw [Subsingleton.elim i 0];rfl
theorem no_roots:IsEmpty (Root 1):=⟨fun a=>a.property (Subsingleton.elim _ _)⟩
theorem determinant_relative (d:ℕ) (m:ℤ) (r s:ℂ) (x:Holonomy (Color 1)):
    loop d (flux m) (flux m) r s x=determinant d r s (x (true,0)-x (false,0)) := by
  letI:=no_roots
  unfold loop determinant;simp only [Fintype.prod_sum_type,Fintype.prod_empty,mul_one]
  rw [Fintype.prod_prod_type,Fin.prod_univ_one,Fintype.prod_prod_type,Fin.prod_univ_one]
  apply Finset.prod_congr rfl;intro u _;unfold line
  apply Finset.sum_congr rfl;intro a _
  simp only [entry,unitTerm,letter,D4FluxAbelianIndexOneLoop.amp,D4FluxNonabelianOrdinaryIndexShell.gauge,at_edge,cost,flux,
    sub_self,Int.natAbs_zero,mul_zero,add_zero]
theorem trivial_divisor (m:ℤ):division (flux m) (flux m)=1:=by simp [division,stabilizer,flux]
theorem constraint (k:ℕ) (m e:ℤ):
    singletPhase k (flux m) (flux m)+edge (true,0) (false,0) e=0 ↔ e=(k:ℤ)*m := by
  constructor
  · intro h;have a:=congrFun h (false,0)
    simp [singletPhase,flux,edge,atom,Pi.single_apply] at a;omega
  · intro h;subst e;funext c;rcases c with ⟨b,i⟩;rw [Subsingleton.elim i 0]
    cases b <;>simp [singletPhase,flux,edge,atom,Pi.single_apply] <;>ring
theorem fixed (d k:ℕ) (m:ℤ) (r s:ℂ):projected d k (flux m) (flux m) r s=index d k m r s := by
  have E (x:Holonomy (Color 1)):
      character (singletPhase k (flux m) (flux m)) x*(loop d (flux m) (flux m) r s x).coeff d=
        ∑v∈D4FluxAbelianIndexOneLoop.shell d,weight r s v*character (singletPhase k (flux m) (flux m)+edge (true,0) (false,0) (electric v)) x:=by
    rw [determinant_relative,coefficient,Finset.mul_sum];apply Finset.sum_congr rfl;intro v _
    rw [char_add,at_edge,weight];ring
  unfold projected;rw [trivial_divisor,one_mul];simp_rw [E];rw [finite_terms];simp only [constraint,index]
theorem total (m:Flux 1):D4FluxTopologicalIndexCoefficient.charge m=m 0:=by simp [D4FluxTopologicalIndexCoefficient.charge,Fin.sum_univ_one]
theorem independent (D k:ℕ) [NeZero k] (m t:Flux 1) (r s:ℂ):
    D4FluxCompleteIndexFiniteSum.atDegree D k m t r s=if m 0=t 0 then index D k (m 0) r s else 0 := by
  by_cases h:m 0=t 0
  · have e:m=t:=(unique_label m).symm.trans (by rw [h,unique_label]);subst t
    rw [if_pos rfl,D4FluxIndexPerturbativeWindow.diagonal,←unique_label m,fixed];rfl
  · rw [if_neg h];by_contra A
    have p:=D4FluxCompleteIndexFiniteSum.center D k m t r s A;simp only [Fin.sum_univ_one] at p;exact h p
open D4FluxCompleteIndexFiniteSum (exactBox summand)
theorem coefficient_one (D k:ℕ) [NeZero k] (r s:ℂ) (Q:ℤ):
    D4FluxTopologicalIndexCoefficient.refined 1 k D r s Q=index D k Q r s := by
  classical
  let z:D4FluxCompleteIndexFiniteSum.Sector 1:=(flux Q,flux Q)
  have ord (m:Flux 1):Antitone m:=by intro i j _;rw [Subsingleton.elim i j]
  have val (u:D4FluxCompleteIndexFiniteSum.Sector 1):summand D k r s u=if u.1 0=u.2 0 then index D k (u.1 0) r s else 0:=by
    simp only [summand,ord,and_self,ite_true,independent]
  rw [D4FluxTopologicalIndexCoefficient.coefficient,Finset.sum_eq_single z]
  · simp [z,total,val,flux]
  · intro b _ ne;rw [total,val];split_ifs with l e
    · exact (ne (Prod.ext ((unique_label _).symm.trans (congrArg flux l)) ((unique_label _).symm.trans (congrArg flux (e.symm.trans l))))).elim
    · rfl
    · rfl
  · intro nz
    have Z:D4FluxCompleteIndexFiniteSum.atDegree D k (flux Q) (flux Q) r s=0:=by
      by_contra H;exact nz (Finset.mem_product.mpr (D4FluxCompleteIndexFiniteSum.bounded D k _ _ r s H))
    rw [independent] at Z;simp only [flux,ite_true] at Z
    simp [z,total,val,flux,Z]
end AdS4CFT3.D4FluxRankOneReduction
#print axioms AdS4CFT3.D4FluxRankOneReduction.coefficient_one
