import AdS4CFT3.TwistedABJMQuotientPolynomialPerturbation
import AdS4CFT3.TwistedPureBox
/-! # Finiteness of every active original four-flavor quotient spectrum
On any finite collection of distinct active coefficient zeros,
the nonsingular actual quotient derivatives allow a common small
pure-leading perturbation. The perturbed roots remain distinct.
The finite interpolation theorem for x_i^D=P_i(x), deg P_i<D,
then bounds the number of original active points by D^(2N).
Since the coefficient polynomials are literal finite-degree
objects, the whole active quotient type, hence the genuine
original active Weyl orbit type, is finite. Singular or spurious
algebraic zeros are not counted or assumed to be isolated. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {N:ℕ}

theorem finite_active_coefficient_list_bound {A:Type*}[Fintype A]{k:ℕ}{τ:ℂ}{Y:Flavors}
    (x:A→CoeffPoint N)(inj:Function.Injective x)
    (Z:∀a,quotientRows k τ Y (x a)=0)
    (H:∀a,(quotientJacobian k τ Y (x a)).det≠0):
    Fintype.card A≤(quotientDegreeBox N k τ Y)^(2*N):=by
  let D:=quotientDegreeBox N k τ Y
  choose v lim row using fun a=>active_quotient_pureleading_perturbation (D:=D) (x a) (Z a) (H a)
  have separated:∀ᶠt:ℂ in 𝓝 0,Function.Injective (fun a=>v a t):=by
    have pair:∀ᶠt:ℂ in 𝓝 0,∀a b:A,a≠b→v a t≠v b t:=by
      apply eventually_all.mpr;intro a
      apply eventually_all.mpr;intro b
      by_cases eq:a=b
      · exact .of_forall (fun _ H=>False.elim (H eq))
      · have T:Tendsto (fun t=>v a t-v b t) (𝓝 0) (𝓝 (x a-x b)):=(lim a).sub (lim b)
        exact (T.eventually_ne (sub_ne_zero.mpr (fun P=>eq (inj P)))).mono
          (fun t h _ e=>h (sub_eq_zero.mpr e))
    filter_upwards [pair] with t E
    intro a b h
    by_contra Q;exact E a b Q h
  have allrow:∀ᶠt:ℂ in 𝓝 0,∀a u,quotientRows k τ Y (v a t) u+t*(v a t u)^D=0:=
    eventually_all.mpr row
  have all:∀ᶠt:ℂ in 𝓝[≠] 0,Function.Injective (fun a=>v a t)∧
      (∀a u,quotientRows k τ Y (v a t) u+t*(v a t u)^D=0)∧t≠0:=
    (separated.filter_mono nhdsWithin_le_nhds).and
      ((allrow.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)
  obtain ⟨t,vi,eq,tn⟩:=all.exists
  let P(u:CoeffIndex N):MvPolynomial (CoeffIndex N) ℂ:=
    MvPolynomial.C (-t⁻¹)*quotientRowPolynomial k τ Y u
  have deg(u:CoeffIndex N):(P u).totalDegree<D:=by
    unfold P
    have T:=MvPolynomial.totalDegree_mul (MvPolynomial.C (-t⁻¹):MvPolynomial (CoeffIndex N) ℂ)
      (quotientRowPolynomial k τ Y u)
    exact T.trans_lt (by simpa using quotientRowPolynomial_degree_lt k τ Y u)
  have trueRow(a:A)(u:CoeffIndex N):(v a t u)^D=MvPolynomial.eval (v a t) (P u):=by
    unfold P
    rw [map_mul,MvPolynomial.eval_C,quotientRowPolynomial_eval]
    field_simp [tn]
    linear_combination eq a u
  have C:=TwistedPureBox.cardinality (fun a=>v a t) vi P deg trueRow
  simpa [D,Fintype.card_sum,Fintype.card_fin,two_mul] using C

theorem finite_active_quotient_spectrum (N k:ℕ)(τ:ℂ)(Y:Flavors):
    Finite (ActiveQuotientPoint N k τ Y):=by
  classical
  by_contra h
  letI:Infinite (ActiveQuotientPoint N k τ Y):=⟨h⟩
  let D:=(quotientDegreeBox N k τ Y)^(2*N)
  let f:Fin (D+1)→ActiveQuotientPoint N k τ Y:=fun i=>Infinite.natEmbedding _ i.val
  have fi:Function.Injective f:=fun a b E=>Fin.ext ((Infinite.natEmbedding _).injective E)
  let x(i:Fin (D+1)):CoeffPoint N:=(f i).val
  have xi:Function.Injective x:=fun i j E=>fi (Subtype.ext E)
  have C:=finite_active_coefficient_list_bound x xi
    (fun i=>(f i).property.1.2) (fun i=>(f i).property.2)
  change Fintype.card (Fin (D+1))≤D at C
  rw [Fintype.card_fin] at C
  omega

theorem finite_original_active_Weyl_spectrum (N k:ℕ)(τ:ℂ){Y:Flavors}
    (ny:∀a,Y a≠0)(B:balanced Y):Finite (Quotient (activeWeylSetoid N k τ Y)):=by
  letI:Finite (ActiveQuotientPoint N k τ Y):=finite_active_quotient_spectrum N k τ Y
  exact Finite.of_injective (actualActiveWeylQuotientEquiv ny B) (actualActiveWeylQuotientEquiv ny B).injective

#print axioms finite_active_quotient_spectrum
#print axioms finite_original_active_Weyl_spectrum
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
