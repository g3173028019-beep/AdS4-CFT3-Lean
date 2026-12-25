import AdS4CFT3.TwistedPhysicalOrbitCount
/-! # Weyl invariance of the actual handle and its finite nonzero orbit support
Independent color permutations act on both rational Bethe equations,
the full ordinary Jacobian, the matter product and the two Vandermondes.
The resulting physical sum is genuinely finite without a Bézout premise. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe
open Complex Finset Set
def orbit {N:ℕ}(z:Point N):Set (Point N):=Set.range (fun g:Weyl N=>act g z)
private theorem act_trans {N:ℕ}(g h:Weyl N)(x:Point N):
    act h (act g x)=act (h.1.trans g.1,h.2.trans g.2) x:=by funext u;cases u <;>rfl
theorem orbit_act {N:ℕ}(g:Weyl N)(x:Point N):orbit (act g x)=orbit x:=by
  have inc (a:Weyl N)(z:Point N):orbit (act a z)⊆orbit z:=by
    rintro _ ⟨h,rfl⟩;exact ⟨_,(act_trans a h z).symm⟩
  apply Subset.antisymm (inc g x)
  have h:=inc (rev g) (act g x);rw [(act_inverse g x).1] at h;exact h
theorem mult_permute {N k:ℕ}(g:Weyl N)(z:Point N)(u:Cartan N):
    multiplicative k (act g z) u=multiplicative k z (wCoord g u):=by
  cases u with
  | inl i=>exact congrArg (fun a=>z (low (g.1 i))^k*a) (Equiv.prod_comp g.2 (fun j=>FiniteBethe.hyper (z (high j)/z (low (g.1 i)))))
  | inr j=>exact congrArg (fun a=>z (high (g.2 j))^k*a) (Equiv.prod_comp g.1 (fun i=>FiniteBethe.hyper (z (high (g.2 j))/z (low i))))
attribute [local irreducible] G scatter in
theorem j_permute {N:ℕ}(k:ℕ)(g:Weyl N)(z:Point N)(u v:Cartan N):
    jMatrix k (G (act g z)) u v=jMatrix k (G z) (wCoord g u) (wCoord g v):=by
  have J(i j:Fin N):G (act g z) i j=G z (g.1 i) (g.2 j):=by unfold G;rfl
  cases u with
  | inl i=>
    cases v with
    | inl j=>
      change (if i=j then (k:ℂ)-∑l,G (act g z) i l else 0)=if g.1 i=g.1 j then (k:ℂ)-∑l,G z (g.1 i) l else 0
      simp only [Equiv.apply_eq_iff_eq,J];rw [Equiv.sum_comp g.2 (fun j=>G z (g.1 i) j)]
    | inr j=>exact J i j
  | inr j=>
    cases v with
    | inl i=>exact congrArg Neg.neg (J i j)
    | inr h=>
      change (if j=h then (k:ℂ)+∑i,G (act g z) i j else 0)=if g.2 j=g.2 h then (k:ℂ)+∑i,G z i (g.2 j) else 0
      simp only [Equiv.apply_eq_iff_eq,J];rw [Equiv.sum_comp g.1 (fun i=>G z i (g.2 j))]
theorem det_permute {N k:ℕ}(g:Weyl N)(z:Point N):(ordinaryAt k (act g z)).det=(ordinaryAt k z).det:=by
  have M:ordinaryAt k (act g z)=(ordinaryAt k z).submatrix (wCoord g) (wCoord g):=by
    ext i j;simp only [ordinaryAt,Matrix.diagonal_mul,Matrix.submatrix_apply,mult_permute,j_permute]
  rw [M,Matrix.det_submatrix_equiv_self]
private theorem two_prod {N:ℕ}(g:Weyl N)(f:Fin N→Fin N→ℂ): (∏i,∏j,f (g.1 i) (g.2 j))=∏i,∏j,f i j:=by
  have e(i:Fin N):(∏j,f (g.1 i) (g.2 j))=∏j,f (g.1 i) j:=Equiv.prod_comp g.2 _
  simp_rw [e];exact Equiv.prod_comp g.1 (fun i=>∏j,f i j)
private theorem cart_permute {N:ℕ}(g:Weyl N)(z:Point N):cartanAt (act g z)=cartanAt z:=by
  unfold cartanAt;simp_rw [mul_pow,Finset.prod_mul_distrib]
  change (∏i,z (low (g.1 i))^N)*(∏i,z (high (g.2 i))^N)=_
  rw [Equiv.prod_comp g.1 (fun i=>z (low i)^N),Equiv.prod_comp g.2 (fun i=>z (high i)^N)]
private def oneVector {N:ℕ}(x:Fin N→ℂ)(i j:Fin N):ℂ:=if i=j then 1 else 1-x j/x i
private theorem v_split {N:ℕ}(z:Point N)(i j:Fin N):
    vectorAt z i j=oneVector (z∘low) i j*oneVector (z∘high) i j:=by by_cases h:i=j <;>simp [oneVector,vectorAt,h]
private theorem pv {N:ℕ}(g:Equiv.Perm (Fin N))(f:Fin N→ℂ):
    (∏i,∏j,oneVector (f∘g) i j)=∏i,∏j,oneVector f i j:=by
  have e(i j:Fin N):oneVector (f∘g) i j=oneVector f (g i) (g j):=by simp [oneVector]
  simp_rw [e];exact two_prod (g,g) _
theorem handle_permute {N k:ℕ}(g:Weyl N)(z:Point N):handleAt k (act g z)=handleAt k z:=by
  have M:(∏i,∏j,matterAt (act g z) i j)=∏i,∏j,matterAt z i j:=two_prod g (matterAt z)
  have V:(∏i,∏j,vectorAt (act g z) i j)=∏i,∏j,vectorAt z i j:=by
    simp_rw [v_split,Finset.prod_mul_distrib]
    change (∏i,∏j,oneVector ((z∘low)∘g.1) i j)*(∏i,∏j,oneVector ((z∘high)∘g.2) i j)=_
    rw [pv,pv]
  unfold handleAt;rw [det_permute,M,V,cart_permute]
def ActiveOrbit (N k:ℕ):= {O:Set (Point N)//∃z:Point N,z∈solutionSet N k ∧ handleAt k z≠0 ∧ O=orbit z}
def mkOrbit {N k:ℕ}(z:Point N)(h:z∈solutionSet N k)(a:handleAt k z≠0):ActiveOrbit N k:=⟨orbit z,z,h,a,rfl⟩
def chosen {N k:ℕ}(O:ActiveOrbit N k):Point N:=Classical.choose O.property
theorem chosen_spec {N k:ℕ}(O:ActiveOrbit N k):chosen O∈solutionSet N k ∧ handleAt k (chosen O)≠0 ∧ O.val=orbit (chosen O):=Classical.choose_spec O.property
theorem chosen_distinct {N k:ℕ}(O Q:ActiveOrbit N k)(g h:Weyl N)(e:act g (chosen O)=act h (chosen Q)):O=Q:=by
  apply Subtype.ext;rw [(chosen_spec _).2.2,(chosen_spec _).2.2,←orbit_act g,←orbit_act h (chosen Q),e]
theorem orbit_weight_mk {N k:ℕ}(z:Point N)(h:z∈solutionSet N k)(a:handleAt k z≠0):handleAt k (chosen (mkOrbit z h a))=handleAt k z:=by
  have e:= (chosen_spec (mkOrbit z h a)).2.2
  have own:chosen (mkOrbit z h a)∈orbit (chosen (mkOrbit z h a)):=⟨(Equiv.refl _,Equiv.refl _),by funext u;cases u <;>rfl⟩
  rw [←e] at own
  obtain ⟨g,eg⟩:=own;rw [←eg,handle_permute]
theorem active_finite {N k:ℕ}(hk:0<k):Finite (ActiveOrbit N k):=by
  classical
  by_contra no;letI:Infinite (ActiveOrbit N k):=⟨no⟩
  let D:=(2*N+(k+1))^(2*N)
  let f:Fin (D+1)→ActiveOrbit N k:=fun j=>Infinite.natEmbedding _ (j:ℕ)
  have inj:Function.Injective f:=fun a b e=>Fin.ext ((Infinite.natEmbedding _).injective e)
  have B:=all_orbit_box_bound hk (chosen∘f) (fun j=>(chosen_spec _).1) (fun j=>(chosen_spec _).2.1) (fun a b g h e=>inj (chosen_distinct _ _ g h e))
  have le:(D+1)*1≤(D+1)*N.factorial^2:=Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.factorial_ne_zero _)))
  simp only [Fintype.card_fin] at B;change (D+1)*N.factorial^2≤D at B;omega
def orbitTotal (N k:ℕ)(hk:0<k):ℂ:=by
  letI:Fintype (ActiveOrbit N k):=@Fintype.ofFinite _ (active_finite hk)
  exact ∑O:ActiveOrbit N k,handleAt k (chosen O)
def orbitAbs (N k:ℕ)(hk:0<k):ℝ:=by
  letI:Fintype (ActiveOrbit N k):=@Fintype.ofFinite _ (active_finite hk)
  exact ∑O:ActiveOrbit N k,‖handleAt k (chosen O)‖
#print axioms handle_permute
#print axioms active_finite
end AdS4CFT3.Twisted.AlgebraicBethe
