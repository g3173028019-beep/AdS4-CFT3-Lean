import AdS4CFT3.TwistedFlavorMagneticShift
import AdS4CFT3.TwistedFlavorJointLaw
/-! # An exactly solvable non-universal flux deformation, for all four Δ
At an actual Bethe vacuum, changing all four background fluxes by
m·(+1,+1,-1,-1) preserves the twist and leaves the ordinary Jacobian/vector
prefactor unchanged. Its entire (complex) ratio is fixed by the low Cartan
Chern–Simons product. Its leading real logarithm is the independently
proved baryonic supergradient, with no microscopic wall-rate premise. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent FlavorCertificate Baryonic Physical RadialBethe
open scoped Topology
def shiftedHandle {N:ℕ}(k:ℕ)(F:Fin 4→ℝ)(m:ℤ)(z:Point N):ℂ:=
  fourHandle k 1 (physicalY F) (hol z)*(chirals F (fun _ _=>0) (bgShift (fun _=> -1) m) z/chirals F (fun _ _=>0) (fun _=> -1) z)
theorem shifted_over_universal {N k:ℕ}{F:Fin 4→ℝ}(total:∑i,F i=2*Real.pi){z:Point N}(R:regularFour (physicalY F) (hol z))
    (nz:fourHandle k 1 (physicalY F) (hol z)≠0)(sol:∀u,fourRows k 1 (physicalY F) (hol z) u=1)(m:ℤ):
    shiftedHandle k F m z/fourHandle k 1 (physicalY F) (hol z)=(csFlux k z)^m:=by
  unfold shiftedHandle;rw [flux_ratio total R sol,mul_comm, mul_div_cancel_right₀ _ nz]
theorem log_cs {N:ℕ}(k:ℕ)(z:Point N):Real.log ‖csFlux k z‖=(k:ℝ)*∑i,(z (low i)).re:=by
  simp only [csFlux,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_prod,hol,Complex.norm_exp]
  rw [Real.log_prod (fun i _=>(pow_pos (Real.exp_pos _) k).ne')]
  simp only [Real.log_pow,Real.log_exp,←Finset.mul_sum]
theorem scaled_cs {N k:ℕ}(hn:0<N)(η:ℝ)(w:Point N)(m:ℤ):
    Real.log ‖csFlux k (physicalPoint k η w)^m‖/((N:ℝ)*Real.sqrt N)= -(m:ℝ)*centerMoment k w:=by
  rw [norm_zpow,Real.log_zpow,log_cs]
  have sum:(∑i,((physicalPoint k η w) (low i)).re)= -(Real.sqrt N*(∑i,position w i)):=by
    rw [mul_sum,←sum_neg_distrib];apply sum_congr rfl;intro i _
    have q:=physical_radius (k:=k) η w i
    change ((physicalPoint k η w) (low i)).re=rpart w i at q;rw [q,physical_scale hn,neg_neg]
  rw [sum];unfold centerMoment;have np:0<(N:ℝ):=by exact_mod_cast hn
  field_simp [np.ne',(Real.sqrt_pos.mpr np).ne'] <;>ring
theorem full_simplex_flux_response (k:ℕ)(hk:0<k)(F:Fin 4→ℝ)(pos:∀i,0<F i)(total:∑i,F i=2*Real.pi):
    let p:=physicalRegion F pos total;let η:=physicalMean F;let D:=sortedD p η
    ∃z:∀N,Point N,(∀N, let Z:=hol (z N);(∀u,fourRows k 1 (physicalY F) Z u=1) ∧ regularFour (physicalY F) Z ∧
          (∃r:ℝ,0<r ∧ fourHandle k 1 (physicalY F) Z=r) ∧ fullActive k p η (z N)) ∧
      ∀m:ℤ,Tendsto (fun N=>Real.log ‖shiftedHandle k F m (z N)/fourHandle k 1 (physicalY F) (hol (z N))‖/((N:ℝ)*Real.sqrt N)) atTop
        (𝓝 (-(m:ℝ)*(μk D k/3*(1/D.a+1/D.b-1/D.c-1/D.d)))):=by
  intro p η D;obtain ⟨h,pe⟩:=physical_relabel F pos total;have h':Independent.allowed p η:=h
  obtain ⟨z,A,_⟩:=full_simplex_joint_law k hk F pos total
  have active(N:ℕ):(∀u,fourRows k 1 (physicalY F) (hol (z N)) u=1) ∧ regularFour (physicalY F) (hol (z N)) ∧
      (∃r:ℝ,0<r ∧ fourHandle k 1 (physicalY F) (hol (z N))=r) ∧ fullActive k p η (z N):=by
    obtain ⟨_,_,_,_,_,_,_,v,vp,vh⟩:=(A N).1
    have ph:fourHandle k 1 (physicalY F) (hol (z N))=(v:ℂ):=by rw [←permHandle pe];exact vh
    have nz:fourHandle k 1 (physicalY F) (hol (z N))≠0:=by rw [ph];exact Complex.ofReal_ne_zero.mpr vp.ne'
    exact ⟨(A N).2,(activeConsequences (fun i=>Complex.exp_ne_zero _) (fun _=>Complex.exp_ne_zero _) nz (A N).2).1,⟨v,vp,ph⟩,(A N).1⟩
  refine ⟨z,active,?_⟩;intro m
  let w:=fun N=>chosen N hk p η
  have S(N:ℕ):Baryonic.State p (levelTime k hk) η (w N):=chosen_state N hk h'
  have eq(N:ℕ):z N=physicalPoint k η (w N):=fullInj p (by exact_mod_cast hk.ne':(k:ℝ)≠0) η (A N).1.1 (physical_window k (S N)) (funext fun i=>((A N).1.2.1 i).trans (logPhysical hk (S N) i).symm)
  apply ((center_moment_limit hk h' w S).const_mul (-(m:ℝ))).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
  obtain ⟨v,vp,vh⟩:=(active N).2.2.1
  have nz:fourHandle k 1 (physicalY F) (hol (z N))≠0:=by rw [vh];exact Complex.ofReal_ne_zero.mpr vp.ne'
  rw [shifted_over_universal total (active N).2.1 nz (active N).1 m,eq,scaled_cs hn]
#print axioms full_simplex_flux_response
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
