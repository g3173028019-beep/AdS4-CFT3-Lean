import AdS4CFT3.TwistedFlavorFullOrbitCount
/-! # Finite nonzero support of the four-flavor index
All independent lower- and upper-node color permutations are quotiented
before summing. The resulting finite type is defined by the original
four-flavor rational rows and the ordinary determinant, with no
positivity, asymptotics, or physical-chart hypotheses. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua
open Complex Finset Filter Set Abelian Physical
open scoped Topology Matrix

theorem rows_weyl {N:ℕ}(k:ℕ)(τ:ℂ)(Y:Four)(g:Weyl N)(z:Point N)(u:Cartan N):
    fourRows k τ Y (act g z) u=fourRows k τ Y z (wCoord g u):=by
  cases u with
  | inl i=>exact congrArg (fun a=>z (low (g.1 i))^k*a) (Equiv.prod_comp g.2 (fun j=>scattering Y (z (high j)/z (low (g.1 i)))))
  | inr j=>exact congrArg (fun a=>τ*(z (high (g.2 j))^k*a)) (Equiv.prod_comp g.1 (fun i=>scattering Y (z (high (g.2 j))/z (low i))))

attribute [local irreducible] pairScore score in
theorem log_matrix_weyl {N:ℕ}(k:ℕ)(Y:Four)(g:Weyl N)(z:Point N)(u v:Cartan N):
    jMatrix k (pairScore Y (act g z)) u v=jMatrix k (pairScore Y z) (wCoord g u) (wCoord g v):=by
  have e(i j:Fin N):pairScore Y (act g z) i j=pairScore Y z (g.1 i) (g.2 j):=by unfold pairScore;rfl
  cases u with
  | inl i=>
    cases v with
    | inl j=>
      change (if i=j then (k:ℂ)-∑l,pairScore Y (act g z) i l else 0)=
        if g.1 i=g.1 j then (k:ℂ)-∑l,pairScore Y z (g.1 i) l else 0
      simp only [Equiv.apply_eq_iff_eq,e];rw [Equiv.sum_comp g.2 (fun j=>pairScore Y z (g.1 i) j)]
    | inr j=>exact e i j
  | inr j=>
    cases v with
    | inl i=>exact congrArg Neg.neg (e i j)
    | inr h=>
      change (if j=h then (k:ℂ)+∑i,pairScore Y (act g z) i j else 0)=
        if g.2 j=g.2 h then (k:ℂ)+∑i,pairScore Y z i (g.2 j) else 0
      simp only [Equiv.apply_eq_iff_eq,e];rw [Equiv.sum_comp g.1 (fun i=>pairScore Y z i (g.2 j))]

theorem ordinary_weyl {N:ℕ}(k:ℕ)(τ:ℂ)(Y:Four)(g:Weyl N)(z:Point N):
    (ordinaryFour k τ Y (act g z)).det=(ordinaryFour k τ Y z).det:=by
  have J:ordinaryFour k τ Y (act g z)=(ordinaryFour k τ Y z).submatrix (wCoord g) (wCoord g):=by
    ext u v;simp only [ordinaryFour,Matrix.diagonal_mul,Matrix.submatrix_apply,rows_weyl,log_matrix_weyl]
  rw [J,Matrix.det_submatrix_equiv_self]

private theorem product_weyl {N:ℕ}(g:Weyl N)(f:Fin N→Fin N→ℂ):
    (∏i,∏j,f (g.1 i) (g.2 j))=∏i,∏j,f i j:=by
  have e(i:Fin N):(∏j,f (g.1 i) (g.2 j))=∏j,f (g.1 i) j:=Equiv.prod_comp g.2 _
  simp_rw [e];exact Equiv.prod_comp g.1 (fun i=>∏j,f i j)
private def vandFactor {N:ℕ}(x:Fin N→ℂ)(i j:Fin N):ℂ:=if i=j then 1 else 1-x j/x i
private theorem vector_factorization {N:ℕ}(z:Point N)(i j:Fin N):
    vectorAt z i j=vandFactor (z∘low) i j*vandFactor (z∘high) i j:=by
  by_cases h:i=j <;>simp [vectorAt,vandFactor,h]
private theorem vand_reindex {N:ℕ}(g:Equiv.Perm (Fin N))(x:Fin N→ℂ):
    (∏i,∏j,vandFactor (x∘g) i j)=∏i,∏j,vandFactor x i j:=by
  have e(i j:Fin N):vandFactor (x∘g) i j=vandFactor x (g i) (g j):=by simp [vandFactor]
  simp_rw [e];exact product_weyl (g,g) _

theorem denominator_weyl {N:ℕ}(g:Weyl N)(z:Point N):denominator (act g z)=denominator z:=by
  have C:cartanAt (act g z)=cartanAt z:=by
    unfold cartanAt;simp_rw [mul_pow,prod_mul_distrib]
    change (∏i,z (low (g.1 i))^N)*(∏i,z (high (g.2 i))^N)=_
    rw [Equiv.prod_comp g.1 (fun i=>z (low i)^N),Equiv.prod_comp g.2 (fun i=>z (high i)^N)]
  unfold denominator;rw [C];congr 1
  simp_rw [vector_factorization,prod_mul_distrib]
  change (∏i,∏j,vandFactor ((z∘low)∘g.1) i j)*(∏i,∏j,vandFactor ((z∘high)∘g.2) i j)=_
  rw [vand_reindex,vand_reindex]

theorem full_handle_weyl {N:ℕ}(k:ℕ)(τ:ℂ)(Y:Four)(g:Weyl N)(z:Point N):
    fourHandle k τ Y (act g z)=fourHandle k τ Y z:=by
  have M:(∏i,∏j,fourMatter Y (act g z) i j)=∏i,∏j,fourMatter Y z i j:=product_weyl g (fourMatter Y z)
  unfold fourHandle;rw [ordinary_weyl,M,denominator_weyl]

def supportOrbit {N:ℕ}(z:Point N):Set (Point N):=Set.range (fun g:Weyl N=>act g z)
theorem support_self {N:ℕ}(z:Point N):z∈supportOrbit z:=
  ⟨(Equiv.refl _,Equiv.refl _),by funext u;cases u <;>rfl⟩

theorem support_act {N:ℕ}(g:Weyl N)(z:Point N):supportOrbit (act g z)=supportOrbit z:=by
  have inc (a:Weyl N)(v:Point N):supportOrbit (act a v)⊆supportOrbit v:=by
    rintro _ ⟨h,rfl⟩;refine ⟨(h.1.trans a.1,h.2.trans a.2),?_⟩;funext u;cases u <;>rfl
  apply Subset.antisymm (inc g z);have a:=inc (rev g) (act g z);rw [(act_inverse g z).1] at a;exact a

def Orbit (N k:ℕ)(τ:ℂ)(Y:Four):={q:Set (Point N)//∃z,z∈fourSolutions N k τ Y ∧
  fourHandle k τ Y z≠0 ∧ q=supportOrbit z}
def rep {N k:ℕ}{τ:ℂ}{Y:Four}(O:Orbit N k τ Y):Point N:=O.property.choose
theorem rep_spec {N k:ℕ}{τ:ℂ}{Y:Four}(O:Orbit N k τ Y):
    rep O∈fourSolutions N k τ Y ∧ fourHandle k τ Y (rep O)≠0 ∧ O.val=supportOrbit (rep O):=O.property.choose_spec
def mk {N k:ℕ}{τ:ℂ}{Y:Four}(z:Point N)(s:z∈fourSolutions N k τ Y)(h:fourHandle k τ Y z≠0):Orbit N k τ Y:=
  ⟨supportOrbit z,z,s,h,rfl⟩
theorem reps_distinct {N k:ℕ}{τ:ℂ}{Y:Four}(O P:Orbit N k τ Y)(g h:Weyl N)(eq:act g (rep O)=act h (rep P)):O=P:=by
  apply Subtype.ext;rw [(rep_spec O).2.2,(rep_spec P).2.2,←support_act g,←support_act h (rep P),eq]
def weight {N k:ℕ}{τ:ℂ}{Y:Four}(O:Orbit N k τ Y):ℂ:=fourHandle k τ Y (rep O)
theorem weight_mk {N k:ℕ}{τ:ℂ}{Y:Four}(z:Point N)(s:z∈fourSolutions N k τ Y)(h:fourHandle k τ Y z≠0):
    weight (mk z s h)=fourHandle k τ Y z:=by
  have e: supportOrbit z=supportOrbit (rep (mk z s h)) :=(rep_spec (mk z s h)).2.2
  have own:=support_self (rep (mk z s h));rw [←e] at own;obtain ⟨g,he⟩:=own
  unfold weight;rw [←he,full_handle_weyl]

theorem finite_support {N k:ℕ}(hk:0<k){τ:ℂ}{Y:Four}(yn:∀a,Y a≠0):Finite (Orbit N k τ Y):=by
  classical
  by_contra h;letI:Infinite (Orbit N k τ Y):=⟨h⟩
  let D:=(2*N+(k+1))^(2*N)
  let f:Fin (D+1)→Orbit N k τ Y:=fun j=>Infinite.natEmbedding _ (j:ℕ)
  have fi:Function.Injective f:=fun a b e=>Fin.ext ((Infinite.natEmbedding _).injective e)
  have c:=full_orbit_box hk yn (rep∘f) (fun j=>(rep_spec _).1) (fun j=>(rep_spec _).2.1)
      (fun a b g h e=>fi (reps_distinct _ _ g h e))
  have lower:(D+1)*1≤(D+1)*N.factorial^2:=Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.factorial_ne_zero _)))
  simp only [Fintype.card_fin] at c;change (D+1)*N.factorial^2≤D at c;omega

theorem actual_ensemble_entropy {k:ℕ}(hk:0<k){τ:ℕ→ℂ}{Y:ℕ→Four}(yn:∀N a,Y N a≠0):
    Tendsto (fun N=>Real.log (Nat.card (Orbit N k (τ N) (Y N)))/((N:ℝ)*Real.sqrt N)) atTop (𝓝 0):=by
  apply subextensive_count (k:=k+1);apply Eventually.of_forall;intro N
  letI:Fintype (Orbit N k (τ N) (Y N)):=@Fintype.ofFinite _ (finite_support hk (yn N))
  simpa only [Nat.card_eq_fintype_card] using full_orbit_box (τ:=τ N) hk (yn N) rep
    (fun q=>(rep_spec q).1) (fun q=>(rep_spec q).2.1) reps_distinct

#print axioms actual_ensemble_entropy
#print axioms finite_support
#print axioms full_handle_weyl
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua
