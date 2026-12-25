import AdS4CFT3.TwistedFlavorFullPersistence
import AdS4CFT3.TwistedPureBox
import AdS4CFT3.TwistedSaddleCount
/-! # All four-fugacity regular Weyl orbits have subextensive entropy
The bound counts *every* nonzero summand of the original genus-three
Bethe sum, not only the distinguished log chart or its center copies.
The statement holds uniformly over nonzero fugacities and arbitrary
topological parameter. Positive-dimensional extra components and
spurious solutions on cleared-denominator divisors are harmless,
because regular physical solutions persist under the common perturbation. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua
open Complex Filter Finset Set Abelian Physical
open scoped Topology

theorem true_domain {N k:ℕ}(hk:0<k){τ:ℂ}{Y:Four}(yn:∀a,Y a≠0){z:Point N}
    (sol:∀u,fourRows k τ Y z u=1)(nzH:fourHandle k τ Y z≠0):
    (∀u,z u≠0) ∧ regularFour Y z ∧ separated z ∧ (ordinaryFour k τ Y z).det≠0:=by
  have nz(u:Cartan N):z u≠0:=by
    intro e;have h:=sol u;cases u <;>simp [fourRows,e,zero_pow hk.ne',low,high] at h
  have rg:regularFour Y z:=by
    intro i j;apply (scattering_nz yn).mp
    have h:=sol (low i)
    change z (low i)^k*(∏l,scattering Y (z (high l)/z (low i)))=1 at h
    have prod:(∏l,scattering Y (z (high l)/z (low i)))≠0:=by intro q;rw [q,mul_zero] at h;exact zero_ne_one h
    exact prod_ne_zero_iff.mp prod j (mem_univ j)
  have det:(ordinaryFour k τ Y z).det≠0:=by intro d;apply nzH;simp [fourHandle,d]
  have dn:denominator z≠0:=by intro d;apply nzH;simp [fourHandle,d]
  have V(i j:Fin N):vectorAt z i j≠0:=(prod_ne_zero_iff.mp
    ((prod_ne_zero_iff.mp (right_ne_zero_of_mul dn)) i (mem_univ i))) j (mem_univ j)
  refine ⟨nz,rg,⟨?_,?_⟩,det⟩
  · intro i j e;by_contra h
    have a:=V i j;rw [vectorAt,if_neg h] at a
    change z (low i)=z (low j) at e;rw [←e,div_self (nz _),sub_self,zero_mul] at a;exact a rfl
  · intro i j e;by_contra h
    have a:=V i j;rw [vectorAt,if_neg h] at a
    change z (high i)=z (high j) at e;rw [←e,div_self (nz _),sub_self,mul_zero] at a;exact a rfl

theorem edge_arm_weyl {N:ℕ}(g:Weyl N)(f:ℂ→ℂ→ℂ)(z:Point N)(u:Cartan N):
    edgeArm f (act g z) u=edgeArm f z (wCoord g u):=by
  cases u with
  | inl i=>exact Equiv.prod_comp g.2 (fun j=>f (z (low (g.1 i))) (z (high j)))
  | inr j=>exact Equiv.prod_comp g.1 (fun i=>f (z (low i)) (z (high (g.2 j))))

theorem field_row_weyl {N:ℕ}(k:ℕ)(τ:ℂ)(Y:Four)(g:Weyl N)(z:Point N)(u:Cartan N):
    MvPolynomial.eval (act g z) (fieldRow N k τ Y u)=
    MvPolynomial.eval z (fieldRow N k τ Y (wCoord g u)):=by
  rw [cleared_eval,cleared_eval,edge_arm_weyl,edge_arm_weyl];cases u <;>rfl

/-- The small complex perturbation may depend on the finite list but
is shared by all members and their two Weyl orbits. -/
private theorem common_time {A:Type*}[Fintype A]{N:ℕ}(x:A→Point N)(inj:Function.Injective x)
    (v:A→ℂ→Point N)(lim:∀a,Tendsto (v a) (𝓝 0) (𝓝 (x a)))(P:ℂ→Prop)(hp:∀ᶠ t in 𝓝 (0:ℂ),P t):
    ∃t:ℂ,t≠0 ∧ P t ∧ Function.Injective (fun a=>v a t):=by
  have sep:∀ᶠ t in 𝓝 (0:ℂ),∀a b:A,a≠b→v a t≠v b t:=by
    apply Filter.eventually_all.mpr;intro a;apply Filter.eventually_all.mpr;intro b
    by_cases e:a=b
    · exact .of_forall (fun _ h=>(h e).elim)
    · exact (((lim a).sub (lim b)).eventually_ne (sub_ne_zero.mpr (fun h=>e (inj h)))).mono
        (fun t h _=>sub_ne_zero.mp h)
  have both:∀ᶠ t in 𝓝[≠] (0:ℂ),t≠0 ∧ P t ∧ ∀a b:A,a≠b→v a t≠v b t:=by
    filter_upwards [self_mem_nhdsWithin,(hp.and sep).filter_mono nhdsWithin_le_nhds] with t h hh;exact ⟨h,hh⟩
  obtain ⟨t,nt,p,i⟩:=both.exists;exact ⟨t,nt,p,fun a b e=>by_contra fun h=>i a b h e⟩

theorem full_orbit_box {N k:ℕ}(hk:0<k){τ:ℂ}{Y:Four}(yn:∀a,Y a≠0){A:Type*}[Fintype A]
    (x:A→Point N)(sol:∀a u,fourRows k τ Y (x a) u=1)(nz:∀a,fourHandle k τ Y (x a)≠0)
    (separate:∀a b,∀g h:Weyl N,act g (x a)=act h (x b)→a=b):
    Fintype.card A*N.factorial^2≤(2*N+(k+1))^(2*N):=by
  classical
  let D:=2*N+(k+1)
  have dom:=fun a=>true_domain hk yn (sol a) (nz a)
  choose v lim eq using fun a=>physical_root_persistence D (dom a).1 (dom a).2.1 (sol a) (dom a).2.2.2
  let x':=fun q:A×Weyl N=>act q.2 (x q.1)
  let v':=fun (q:A×Weyl N)(t:ℂ)=>act q.2 (v q.1 t)
  have inj:Function.Injective x':=by
    rintro ⟨a,g⟩ ⟨b,j⟩ e;obtain rfl:=separate a b g j e;exact Prod.ext rfl (weyl_free (dom a).2.2.1 e)
  have cont(q:A×Weyl N):Tendsto (v' q) (𝓝 0) (𝓝 (x' q)):=(act_continuous q.2).continuousAt.tendsto.comp (lim q.1)
  obtain ⟨t,tn,all,vi⟩:=common_time x' inj v' cont _ (Filter.eventually_all.mpr eq)
  let Q:=fun u:Cartan N=>MvPolynomial.C (-t⁻¹)*fieldRow N k τ Y u
  have deg(u):(Q u).totalDegree<D:=by
    apply lt_of_le_of_lt (MvPolynomial.totalDegree_mul _ _);rw [MvPolynomial.totalDegree_C,zero_add]
    have cc:=physical_total_degree N k τ Y u;dsimp [D];omega
  have row(q:A×Weyl N)(u:Cartan N):(v' q t u)^D=MvPolynomial.eval (v' q t) (Q u):=by
    have h:=all q.1 (wCoord q.2 u)
    simp only [Q,map_mul,MvPolynomial.eval_C,neg_mul]
    change _= -(t⁻¹*MvPolynomial.eval (act q.2 (v q.1 t)) _)
    rw [field_row_weyl];change v q.1 t (wCoord q.2 u)^D=_;field_simp [tn];linear_combination h
  have b:=TwistedPureBox.cardinality (fun q=>v' q t) vi Q deg row
  simpa only [D,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_perm,Cartan,Weyl,pow_two,two_mul] using b

theorem full_orbit_entropy {N k:ℕ}(hn:0<N)(hk:0<k){τ:ℂ}{Y:Four}(yn:∀a,Y a≠0){A:Type*}[Fintype A]
    (x:A→Point N)(sol:∀a u,fourRows k τ Y (x a) u=1)(nz:∀a,fourHandle k τ Y (x a)≠0)
    (separate:∀a b,∀g h:Weyl N,act g (x a)=act h (x b)→a=b):
    (Fintype.card A:ℝ)≤Real.exp (entropicCost (k+1)*N):=
  exp_count hn (full_orbit_box hk yn x sol nz separate)

#print axioms full_orbit_entropy
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua
