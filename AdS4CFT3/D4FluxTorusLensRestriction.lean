import AdS4CFT3.D4FluxDressedLensAlgebra

/-! # No polynomial information is lost on a product of physical unit spheres

For any number of branes, put all four complex coordinates of
each brane on the radius-1/2 circle. Their Euclidean norm is
exactly one. The two conjugated entries of the chiral polarization
preserve this coordinate torus, whose separate infinite sets
determine a multivariable complex polynomial. Consequently *any*
two regular chiral coordinate polynomials, even inhomogeneous
and not invariant, are determined by their restrictions to the
actual multi-sphere. This is not true for unrestricted real mixed
polynomials; the chiral polarization matters. -/
noncomputable section
namespace AdS4CFT3.D4FluxTorusLensRestriction
open Gravity ABJM
open ABJM.Hilbert (Slot Polys chiralCoords physicalChiralCoords chiralCoords_involutive)
open scoped ComplexConjugate
def circleSet:Set ℂ:={z|‖z‖=(1/2:ℝ)}
theorem many:circleSet.Infinite := by
  let f:ℝ→ℂ:=fun t=>(Circle.exp t:ℂ)/2
  have C:Set.InjOn f (Set.Icc 0 Real.pi):=by
    intro a A b B E
    have e:(Circle.exp a:ℂ)=(Circle.exp b:ℂ):=by change (Circle.exp a:ℂ)/2=(Circle.exp b:ℂ)/2 at E;linear_combination 2*E
    apply ((Circle.exp_injOn_Icc (a:=0) (b:=Real.pi) (by linarith [Real.pi_pos]))) A B
    exact Subtype.ext e
  apply ((Set.Icc_infinite Real.pi_pos).image C).mono
  rintro _ ⟨t,_,rfl⟩
  change ‖(Circle.exp t:ℂ)/2‖=(1/2:ℝ)
  rw [norm_div,Circle.norm_coe];norm_num
def values {n:ℕ} (x:Fin n→SevenSphere):Slot n→ℂ:=physicalChiralCoords (fun i j=>(x i).val j)
def sample {n:ℕ} (x:Slot n→ℂ) (H:∀i,x i∈circleSet) (j:Fin n):SevenSphere:=
  ⟨WithLp.toLp 2 (chiralCoords (fun t=>x (j,t))),by
    apply mem_sphere_zero_iff_norm.mpr
    let z:Transverse:=WithLp.toLp 2 (chiralCoords (fun t=>x (j,t)))
    have A (i:Fin 4):‖z i‖=(1/2:ℝ):=by
      change ‖chiralCoords (fun t=>x (j,t)) i‖=_
      have a:‖x (j,i)‖=(1/2:ℝ):=H (j,i)
      by_cases b:i.val<2 <;>simpa [chiralCoords,b] using a
    have S:‖z‖^2=1:=by rw [EuclideanSpace.norm_sq_eq];simp [A,Fin.sum_univ_four];norm_num
    change ‖z‖=1;nlinarith [norm_nonneg z]⟩
theorem recovers {n:ℕ} (x:Slot n→ℂ) (H:∀i,x i∈circleSet):values (sample x H)=x := by
  funext u;rcases u with ⟨j,a⟩;exact congrFun (chiralCoords_involutive (fun t=>x (j,t))) a
theorem separates {n:ℕ} {p q:Polys n} (h:∀s:Fin n→SevenSphere,
    MvPolynomial.eval (values s) p=MvPolynomial.eval (values s) q):p=q := by
  apply MvPolynomial.funext_set (fun _:Slot n=>circleSet) (fun _=>many)
  intro x X;have H:∀i,x i∈circleSet:=fun i=>X i (Set.mem_univ i)
  simpa [recovers] using h (sample x H)
local instance : MulAction Circle SevenSphere:=inferInstanceAs (MulAction (Metric.sphere (0:ℂ) 1) (Metric.sphere (0:Transverse) 1))
def includeLens (k:ℕ):Lens k→Orbifold k:=Quotient.map (fun s:SevenSphere=>fun i:Fin 4=>s.val i) (by
  rintro x y ⟨g,h⟩;refine ⟨g,?_⟩
  exact congrArg (fun s:SevenSphere=>fun i:Fin 4=>s.val i) h)
def unordered {n:ℕ} (k:ℕ) (s:Fin n→SevenSphere):Sym (Lens k) n:=forgetOrdering (fun i=>Quotient.mk'' (s i))
theorem diagonal {n:ℕ} (k:ℕ) (s:Fin n→SevenSphere):
    (unordered k s).map (includeLens k)=diagonalSpectrum k (fun i j=>(s i).val j) := by
  apply Subtype.ext;simp [unordered,forgetOrdering,diagonalSpectrum,Multiset.map_map,Function.comp_def];rfl
end AdS4CFT3.D4FluxTorusLensRestriction
#print axioms AdS4CFT3.D4FluxTorusLensRestriction.separates
