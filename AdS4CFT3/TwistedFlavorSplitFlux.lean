import AdS4CFT3.TwistedFlavorSplitRamond
/-! # Non-universal SU(2)-flavor magnetic flux at the physical saddle
An independent SU(2) background shift in the original twisted one-loop
expression, not a derivative of an assumed limiting index formula. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent Baryonic Physical RadialBethe FlavorCertificate
open AdS4CFT3.TwistedChiralFactor AdS4CFT3.TwistedABJMMatter
open scoped Topology
def splitHandle {N:ℕ}(k:ℕ)(F:Fin 4→ℝ)(m:ℤ)(z:Point N):ℂ:=
  fourHandle k 1 (physicalY F) (hol z)*(chirals F (fun _ _=>0) (splitFlux (fun _=> -1) m) z/chirals F (fun _ _=>0) (fun _=> -1) z)
theorem split_scaled {N k:ℕ}{p:Region}{η:ℝ}{w:Point N}(hk:0<k)(S:Baryonic.State p (levelTime k hk) η w)(n:Fin 4→ℤ)(q:Fin N→Fin N→ℤ)(m:ℤ):
    let F:=physicalSplits p η;let z:=physicalPoint k η w
    Real.log ‖chirals F q (splitFlux n m) z/chirals F q n z‖/((N:ℝ)*Real.sqrt N)= -(m:ℝ)*alphaMoment p w:=by
  intro F z;have R:=split_state_reg hk S
  have reg(i j:Fin N):Reg (liftΔ F) (gaugeDif z i j):=matter_regular (by rw [inv_fug_gauge];exact R i j)
  have nn(i j:Fin N):flipRatio F (gaugeDif z i j)≠0:=div_ne_zero (off_poles (reg i j).2.1) (off_poles (reg i j).1)
  rw [split_ratio_eq R,norm_zpow,Real.log_zpow,norm_prod,Real.log_prod (fun i _=>norm_ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr (fun j _=>nn i j)))]
  simp_rw [norm_prod,Real.log_prod (fun j _=>norm_ne_zero_iff.mpr (nn _ j))]
  have l(i j:Fin N):Real.log ‖flipRatio F (gaugeDif z i j)‖= -alphaSlope p (orderedGap (rpart w) i j) (apart w i+apart w j):=flip_log hk S i j
  simp only [l,sum_neg_distrib,alphaMoment];ring
theorem split_relative_handle {k:ℕ}(hk:0<k){p:Region}(aa:0<p.α)(ab:p.α<p.β)(b:p.β≤π/2){η:ℝ}(h:Independent.allowed p η)
    (w:∀N,Point N)(S:∀N,Baryonic.State p (levelTime k hk) η (w N))(m:ℤ):
    let F:=physicalSplits p η;let z:=fun N=>physicalPoint k η (w N)
    Tendsto (fun N=>Real.log ‖splitHandle k F m (z N)/fourHandle k 1 (physicalY F) (hol (z N))‖/((N:ℝ)*Real.sqrt N)) atTop
      (𝓝 (-(m:ℝ)*(μk (sortedD p η) k/3*(1/(sortedD p η).b-1/(sortedD p η).a)))):=by
  intro F z;apply ((genuine_split_log_law hk aa ab b h w S).const_mul (-(m:ℝ))).congr
  intro N;obtain ⟨v,vp,vh⟩:=Baryonic.positiveHandle hk (S N)
  have nz:fourHandle k 1 (physicalY F) (hol (z N))≠0:=by rw [physicalSplits_y];change fourHandle k 1 _ (hol (physicalPoint k η (w N)))≠0;rw [vh];exact Complex.ofReal_ne_zero.mpr vp.ne'
  unfold splitHandle;rw [mul_comm (fourHandle k 1 (physicalY F) (hol (z N))),mul_div_cancel_right₀ _ nz,split_scaled hk (S N)]
#print axioms split_relative_handle
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
