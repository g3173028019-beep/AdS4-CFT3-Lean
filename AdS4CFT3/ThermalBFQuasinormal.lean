import AdS4CFT3.ThermalBFLaurent

/-! Saturated thermal BF poles: ω=±k−i(2n+1). At k=0 the two
families coalesce to a *simple* pole with twice the residue, in contrast
to the double poles of the open-mass Gamma-product response. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology
noncomputable section

def bfPoleResidue (k:ℝ):ℂ:=if k=0 then 2*I else I
lemma bfPoleResidue_ne (k:ℝ):bfPoleResidue k≠0:=by unfold bfPoleResidue;split <;> simp [Complex.I_ne_zero]
lemma bfEven (k μ:ℝ): (fun w=>bfScheme (-k) w μ)=fun w=>bfScheme k w μ:=by
  funext w;unfold bfScheme bfResponse bfDatum;simp only[symmetric_b,neg_neg];ring
theorem bf_pole_residue (n:ℕ)(k μ:ℝ):Tendsto (fun z:ℂ=>(z-qnm n 0 k)*bfScheme k z μ)
    (𝓝[≠] (qnm n 0 k)) (𝓝 (bfPoleResidue k)):=by
  let p:=qnm n 0 k
  have W:Tendsto (fun z:ℂ=>z-p) (𝓝[≠]p) (𝓝 0):=by simpa only[sub_self] using (continuous_id.sub continuous_const).continuousAt.continuousWithinAt.tendsto (x:=p) (s:={p}ᶜ) (f:=fun z:ℂ=>z-p)
  have A:=bf_affine_residue n k
  have R:Tendsto (fun z:ℂ=>(z-p)*Complex.digamma (bMode 0 k z)) (𝓝[≠]p) (𝓝 (if k=0 then -(2*I) else 0)):=by
    by_cases K:k=0
    · subst k;simp only[if_true,symmetric_b,neg_zero];exact A
    · rw[if_neg K]
      have Q:∀m:ℕ,bMode 0 k p≠ -(m:ℂ):=by
        intro m E;have V:=(arguments_at_qnm n 0 k).2;change bMode 0 k p=_ at V
        have H:=congrArg Complex.im (V.symm.trans E);simp [Complex.mul_im] at H;exact K (by linarith)
      have B:AnalyticAt ℂ (bMode 0 k) p:=by unfold bMode gaussB horizonExp;fun_prop
      simpa only[zero_mul,Function.comp_def] using W.mul (((bfDigamma_away Q).comp (x:=p) B).continuousAt.continuousWithinAt.tendsto)
  have L:=((W.mul_const (Complex.digamma 1)).sub ((A.add R).div_const 2)).add (W.mul_const (Real.log μ:ℂ))
  have E:0*Complex.digamma 1-(-(2*I)+(if k=0 then -(2*I) else 0))/2+0*(Real.log μ:ℂ)=bfPoleResidue k:=by unfold bfPoleResidue;split <;> ring
  rw[E] at L;apply L.congr;intro z;unfold bfScheme bfResponse bfDatum;change _=(z-p)*_;ring
lemma pole_order_from_residue {f:ℂ→ℂ}{p r:ℂ}(F:MeromorphicAt f p)(R:r≠0)(T:Tendsto (fun z=>(z-p)*f z) (𝓝[≠]p) (𝓝 r)):
    meromorphicOrderAt f p= -1:=by
  have L:MeromorphicAt (fun z:ℂ=>z-p) p:=(analyticAt_id.sub analyticAt_const).meromorphicAt
  have H:meromorphicOrderAt ((fun z:ℂ=>z-p)*f) p=0:=(tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (L.mul F)).mp ⟨r,R,T⟩
  rw[meromorphicOrderAt_mul L F,meromorphicOrderAt_id_sub_const] at H
  have U:meromorphicOrderAt f p≠⊤:=by intro E;rw[E] at H;simpa using H
  lift meromorphicOrderAt f p to ℤ using U with n E
  have H':1+n=0:=by exact_mod_cast H
  have J:n= -1:=by omega
  rw[J];rfl
theorem bf_qnm_order (n:ℕ)(k μ:ℝ):
    meromorphicOrderAt (fun w=>bfScheme k w μ) (qnm n 0 k)= -1:=
  pole_order_from_residue (bfScheme_meromorphic k μ _) (bfPoleResidue_ne k) (bf_pole_residue n k μ)
theorem saturated_qnm_divisor (k μ:ℝ)(w:ℂ):
    meromorphicOrderAt (fun z=>bfScheme k z μ) w= -1 ↔ (∃n:ℕ,w=qnm n 0 k) ∨ ∃n:ℕ,w=qnm n 0 (-k):=by
  constructor
  · intro H;by_contra! N;have T:=(bfScheme_off (μ:=μ) N.1 N.2).meromorphicOrderAt_nonneg;rw[H] at T;have V:(0:ℤ)≤ -1:=WithTop.coe_le_coe.mp T;omega
  · rintro (⟨n,rfl⟩|⟨n,rfl⟩)
    · exact bf_qnm_order n k μ
    · rw[←bfEven k μ];exact bf_qnm_order n (-k) μ
#print axioms saturated_qnm_divisor
#print axioms bf_pole_residue
end
end AdS4CFT3.Scalar.Thermal
