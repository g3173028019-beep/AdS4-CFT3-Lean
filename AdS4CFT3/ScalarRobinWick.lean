import AdS4CFT3.ScalarRobinGaussian

/-! Every reflected cross-contraction between Wick monomials is included,
not just the powers of a single momentum packet. The resulting matrix is
a permanent of the mixed two-point covariance. We derive reflection
positivity by symmetrization of its tensor-product Gram matrices. -/
namespace AdS4CFT3.Scalar.RobinSpectral
open Real ComplexConjugate MeasureTheory Set Filter Matrix
open scoped Topology ComplexOrder ENNReal BigOperators
noncomputable section

variable {I J X P:Type*}[Fintype I][Fintype J][Fintype X]
private theorem entry_product_psd {M:I→Matrix J J ℂ}(h:∀a,(M a).PosSemidef):
    Matrix.PosSemidef (Matrix.of fun i j=>∏a,M a i j) := by
  classical
  have hi (u:Finset I):Matrix.PosSemidef (Matrix.of fun i j=> ∏a ∈ u,M a i j) := by
    induction u using Finset.induction_on with
    | empty => simpa using (wickPower_psd (A:=(0:Matrix J J ℂ)) Matrix.PosSemidef.zero 0)
    | insert a u ha ih =>
      simpa only[Finset.prod_insert ha,Matrix.hadamard,Matrix.of_apply] using (h a).hadamard ih
  exact hi Finset.univ

def wickPermanent (A:Matrix X X ℂ)(b:J→I→X):Matrix J J ℂ:=by
  classical exact Matrix.of fun i j=>∑ρ:Equiv.Perm I,∏m:I,A (b i m) (b j (ρ m))

/-- All pairings of two arbitrary (possibly nonidentical) Wick words of
the same degree; on each side Bose symmetrization accounts for all n!.
No diagonal/repeated-source restriction is made. -/
theorem wickPermanent_psd {A:Matrix X X ℂ}(hA:A.PosSemidef)(b:J→I→X):
    (wickPermanent A b).PosSemidef := by
  classical
  let G:=Equiv.Perm I
  let T:Matrix (J×G) (J×G) ℂ:=Matrix.of fun u v=>∏m:I,A (b u.1 (u.2 m)) (b v.1 (v.2 m))
  have hT:T.PosSemidef:=entry_product_psd (M:=fun m=>A.submatrix (fun u:J×G=>b u.1 (u.2 m)) (fun u:J×G=>b u.1 (u.2 m)))
    (fun m=>hA.submatrix (fun u:J×G=>b u.1 (u.2 m)))
  let S:Matrix (J×G) J ℂ:=Matrix.of fun v j=>if v.1=j then 1 else 0
  have hST: (Sᴴ*T*S).PosSemidef:=hT.conjTranspose_mul_mul_same S
  have row (i j:J)(σ:G): (∑τ:G,∏m:I,A (b i (σ m)) (b j (τ m)))=wickPermanent A b i j := by
    let F:=fun ρ:G=>∏m:I,A (b i m) (b j (ρ m))
    have reindex (τ:G):(∏m:I,A (b i (σ m)) (b j (τ m)))=F (τ*σ⁻¹) := by
      change _=∏m:I,A (b i m) (b j (τ (σ.symm m)))
      simpa only[Equiv.symm_apply_apply] using
        (Equiv.prod_comp σ (fun y=>A (b i y) (b j (τ (σ.symm y)))))
    simp_rw[reindex];exact (Equiv.sum_comp (Equiv.mulRight σ⁻¹) F)
  have pick (j:J)(F:J×G→ℂ):(∑v:J×G,if v.1=j then F v else 0)=∑τ:G,F (j,τ):=by
    rw[Fintype.sum_prod_type]
    have hp (k:J):(∑τ:G,if k=j then F (k,τ) else 0)=if k=j then ∑τ:G,F (k,τ) else 0:=by by_cases H:k=j <;> simp[H]
    simp_rw[hp];simp
  have column (i:J)(v:J×G):(Sᴴ*T) i v=∑σ:G,T (i,σ) v := by
    rw[Matrix.mul_apply];apply Eq.trans _ (pick i (fun w=>T w v))
    apply Finset.sum_congr rfl;intro w _;by_cases he:w.1=i <;> simp[Matrix.conjTranspose_apply,S,he]
  have entry (i j:J):(Sᴴ*T*S) i j=(Fintype.card G:ℂ)*wickPermanent A b i j := by
    rw[Matrix.mul_apply]
    have h1:(∑v:J×G,(Sᴴ*T) i v*S v j)=∑τ:G,(Sᴴ*T) i (j,τ):=by
      apply Eq.trans _ (pick j (fun w=>(Sᴴ*T) i w))
      apply Finset.sum_congr rfl;intro w _;by_cases he:w.1=j <;> simp[S,he]
    rw[h1];simp_rw[column];rw[Finset.sum_comm]
    change (∑σ:G,∑τ:G,∏m:I,A (b i (σ m)) (b j (τ m)))=_
    simp_rw[row];simp
  have hcard:0<(Fintype.card G:ℝ):=by exact_mod_cast Fintype.card_pos
  have H:=hST.smul (inv_nonneg.mpr hcard.le)
  have ee:wickPermanent A b=(Fintype.card G:ℝ)⁻¹ • (Sᴴ*T*S):=by
    ext i j;rw[Matrix.smul_apply,entry,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hcard.ne'),one_mul]
  rw[ee];exact H

theorem mixedWick_permanent_positive [MeasurableSpace P]{ν:Measure P}{s f c:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)
    {q:P→ℝ}(hq:Measurable q)(hn:∀p,0≤q p)(τ:X→ℝ)(hτ:∀i,0<τ i)
    (a:X→P→ℂ)(ha:∀i,MemLp (a i) 2 ν)(b:J→I→X):
    (wickPermanent (spatialPacketOS ν s f c q τ a) b).PosSemidef :=
  wickPermanent_psd (spatialPacketOS_psd hs ht hf hc hq hn τ hτ a ha) b

#print axioms mixedWick_permanent_positive
end
end AdS4CFT3.Scalar.RobinSpectral
