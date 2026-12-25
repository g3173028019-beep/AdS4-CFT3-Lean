import AdS4CFT3.TwistedPureBox
import AdS4CFT3.TwistedBethePerturbation
import AdS4CFT3.TwistedPairedWeight
import AdS4CFT3.TwistedSaddleCount
/-! # All physical nonzero genus-three summands have subextensive multiplicity
No affine Bézout premise is needed. Perturb each row by the same small
nonzero multiple of a strictly higher pure coordinate power; the implicit
function theorem retains every finite list of regular nondenerate Bethe
roots and all Weyl copies. Interpolation bounds its ambient coordinate box.
Neither positivity nor a largest-weight claim about the other orbits is assumed.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe
open Complex Filter Finset Set
open scoped Topology
theorem solution_domain {N k:ℕ}(hk:0<k){z:Point N}(sol:z∈solutionSet N k):regular z ∧ noScatteringZero z:=by
  have nz(u:Cartan N):z u≠0:=by
    intro e;have H:=sol u;unfold multiplicative at H;rw [e,zero_pow hk.ne',zero_mul] at H;exact zero_ne_one H
  have hy(i j:Fin N):FiniteBethe.hyper (z (high j)/z (low i))≠0:=by
    intro e;have g: (∏j,FiniteBethe.hyper (z (high j)/z (low i)))=0:=Finset.prod_eq_zero (mem_univ j) e
    have H:=sol (low i);change z (low i)^k*(∏j,FiniteBethe.hyper (z (high j)/z (low i)))=1 at H;rw [g,mul_zero] at H;exact zero_ne_one H
  have rg:noScatteringZero z:=by
    intro i j;constructor
    · intro h;apply hy i j;simp [FiniteBethe.hyper,h]
    · intro h;apply hy i j;simp [FiniteBethe.hyper,h]
  refine ⟨⟨nz,?_⟩,rg⟩;intro i j
  have id:pair true z i j=z (low i)*(1+I*(z (high j)/z (low i))):=by simp only [pair,ite_true];field_simp [nz]
  rw [id];exact mul_ne_zero (nz _) (rg i j).2
theorem weight_nonsingular {N k:ℕ}{z:Point N}(wt:handleAt k z≠0):(ordinaryAt k z).det≠0:=by
  intro e;apply wt;simp [handleAt,e]
theorem weight_separated {N k:ℕ}{z:Point N}(wt:handleAt k z≠0)(nz:∀u,z u≠0):separated z:=by
  have ps:∀i j:Fin N,vectorAt z i j≠0:=by
    intro i j e;apply wt;have r:(∏j:Fin N,vectorAt z i j)=0:=Finset.prod_eq_zero (mem_univ j) e
    have p:(∏i:Fin N,∏j:Fin N,vectorAt z i j)=0:=Finset.prod_eq_zero (mem_univ i) r
    simp [handleAt,p]
  constructor
  · intro i j h;by_contra e;apply ps i j
    change z (low i)=z (low j) at h;simp [vectorAt,e,←h,nz]
  · intro i j h;by_contra e;apply ps i j
    change z (high i)=z (high j) at h;simp [vectorAt,e,←h,nz]
private theorem common_nonzero {A:Type*}[Fintype A]{N:ℕ}(x:A→Point N)(inj:Function.Injective x)
    (y:A→ℂ→Point N)(loc:∀a,Tendsto (y a) (𝓝 0) (𝓝 (x a)))(P:ℂ→Prop)(hp:∀ᶠ t in 𝓝 (0:ℂ),P t):
    ∃t:ℂ,t≠0 ∧ P t ∧ Function.Injective (fun a=>y a t):=by
  have sep:∀ᶠ t in 𝓝 (0:ℂ),∀a b:A,a≠b→y a t≠y b t:=by
    apply Filter.eventually_all.mpr;intro a;apply Filter.eventually_all.mpr;intro b
    by_cases e:a=b
    · exact .of_forall (fun _ h=>(h e).elim)
    · have d:x a-x b≠0:=sub_ne_zero.mpr (fun eq=>e (inj eq))
      exact (((loc a).sub (loc b)).eventually_ne d).mono (fun t h _=>sub_ne_zero.mp h)
  have full:∀ᶠ t in 𝓝[≠] (0:ℂ),t≠0 ∧ P t ∧ ∀a b:A,a≠b→y a t≠y b t:=by
    filter_upwards [self_mem_nhdsWithin,(hp.and sep).filter_mono nhdsWithin_le_nhds] with t h f;exact ⟨h,f⟩
  obtain ⟨t,h0,p,j⟩:=full.exists;exact ⟨t,h0,p,fun a b e=>by_contra (fun h=>j a b h e)⟩
theorem all_orbit_box_bound {N k:ℕ}(hk:0<k){A:Type*}[Fintype A](x:A→Point N)
    (sol:∀a,x a∈solutionSet N k)(wt:∀a,handleAt k (x a)≠0)
    (different:∀a b,∀g h:Weyl N,act g (x a)=act h (x b)→a=b):
    Fintype.card A*N.factorial^2≤(2*N+(k+1))^(2*N):=by
  classical
  let D:=2*N+(k+1)
  have domain:=fun a=>solution_domain hk (sol a)
  have sep:=fun a=>weight_separated (wt a) (domain a).1.1
  choose y yc yr using fun a=>polynomial_persistence D (domain a).1 (domain a).2 (sol a) (weight_nonsingular (wt a))
  let x':=fun p:A×Weyl N=>act p.2 (x p.1)
  let y':=fun (p:A×Weyl N)(t:ℂ)=>act p.2 (y p.1 t)
  have fi:Function.Injective x':=by
    rintro ⟨a,g⟩ ⟨b,h⟩ e;obtain rfl:=different a b g h e;exact Prod.ext rfl (weyl_free (sep a) e)
  have y'c(p:A×Weyl N):Tendsto (y' p) (𝓝 0) (𝓝 (x' p)):=(act_continuous p.2).continuousAt.tendsto.comp (yc p.1)
  obtain ⟨t,nz,r,inj⟩:=common_nonzero x' fi y' y'c _ (Filter.eventually_all.mpr yr)
  let Q:=fun u:Cartan N=>MvPolynomial.C (-t⁻¹)*equation N k u
  have deg(u): (Q u).totalDegree<D:=by
    have e:=MvPolynomial.totalDegree_mul (MvPolynomial.C (-t⁻¹)) (equation N k u)
    simp only [MvPolynomial.totalDegree_C,zero_add] at e
    exact lt_of_le_of_lt (e.trans (degree_system N k u)) (by dsimp [D];omega)
  have row(p:A×Weyl N)(u:Cartan N):(y' p t u)^D=MvPolynomial.eval (y' p t) (Q u):=by
    have h:=r p.1 (wCoord p.2 u)
    have e:MvPolynomial.eval (y' p t) (equation N k u)=MvPolynomial.eval (y p.1 t) (equation N k (wCoord p.2 u)):=by
      dsimp only [y'];rw [eval_eq,eval_eq,arm_act,arm_act];rfl
    simp only [Q,map_mul,MvPolynomial.eval_C,e]
    change y p.1 t (wCoord p.2 u)^D=_;field_simp [nz];linear_combination h
  have H:=TwistedPureBox.cardinality (fun p=>y' p t) inj Q deg row
  simpa only [D,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_perm,Cartan,Weyl,pow_two,two_mul] using H
theorem all_orbit_entropy {N k:ℕ}(hN:0<N)(hk:0<k){A:Type*}[Fintype A](x:A→Point N)
    (sol:∀a,x a∈solutionSet N k)(wt:∀a,handleAt k (x a)≠0)
    (different:∀a b,∀g h:Weyl N,act g (x a)=act h (x b)→a=b):
    (Fintype.card A:ℝ)≤Real.exp (entropicCost (k+1)*N):=exp_count hN (all_orbit_box_bound hk x sol wt different)
#print axioms all_orbit_box_bound
#print axioms all_orbit_entropy
end AdS4CFT3.Twisted.AlgebraicBethe
