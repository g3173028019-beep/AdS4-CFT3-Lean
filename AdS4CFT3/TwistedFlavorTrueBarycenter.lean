import AdS4CFT3.TwistedFlavorBaryonDerivative
import AdS4CFT3.TwistedFlavorSlopeProbe
/-! # A microscopic ABJM eigenvalue statistic at unequal fugacities
The baryonic derivative of the large-rank Bethe value equals the mean
imaginary Cartan position in the genuine finite solutions, in the limit.
This is a theorem about the empirical eigenvalues, not differentiation
of a continuum saddle ansatz or an assumed holonomy distribution. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent FlavorCertificate RadialBethe
open scoped Topology
def chosen (N:ℕ){k:ℕ}(hk:0<k)(p:Region)(ξ:ℝ):Point N:=by
  classical
  exact if h:Independent.allowed p ξ then Classical.choose (Baryonic.threeFlavorState N p (t:=levelTime k hk) (inv_pos.mpr (by exact_mod_cast hk)) h).exists else 0
theorem chosen_state (N:ℕ){k:ℕ}(hk:0<k){p:Region}{ξ:ℝ}(h:Independent.allowed p ξ):Baryonic.State p (levelTime k hk) ξ (chosen N hk p ξ):=by
  classical
  unfold chosen;rw [dif_pos h];exact Classical.choose_spec _
theorem center_moment_limit {k:ℕ}(hk:0<k){p:Region}{η:ℝ}(h:Independent.allowed p η)(w:∀N,Point N)
    (S:∀N,Baryonic.State p (levelTime k hk) η (w N)):
    Tendsto (fun N=>centerMoment k (w N)) atTop (𝓝 (response (sortedD p η) k)):=by
  let F:=fun (N:ℕ)(x:ℝ)=>vacuumValue k p x (chosen N hk p x)
  let r:=fun N=>centerMoment k (w N)
  have tp:0<(levelTime k hk:ℝ):=inv_pos.mpr (by exact_mod_cast hk)
  have eq(N:ℕ):chosen N hk p η=w N:=(Baryonic.threeFlavorState N p tp h).unique (chosen_state N hk h) (S N)
  apply slope_probe (U:=Ioo (lower p) (upper p)) (F:=F) isOpen_Ioo h (physical_response_deriv h k)
  · intro y Y;exact genuine_flavor_limit hk Y _ (fun N=>chosen_state N hk Y)
  · intro y Y;filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
    change vacuumValue k p y _≤vacuumValue k p η (chosen N hk p η)+_*_
    rw [eq N];exact value_supergradient hk hn (S N) (chosen_state N hk Y)
theorem radius_observable {N k:ℕ}(w:Point N)(η:ℝ)(i:Fin N):
    position w i=(gaugeU (Baryonic.physicalPoint k η w) (low i)).im/Real.sqrt N:=by
  have r:=physical_radius (k:=k) η w i
  change ((Baryonic.physicalPoint k η w) (low i)).re=rpart w i at r
  unfold position gaugeU;rw [Complex.mul_im];simp [r]
theorem physical_barycenter {k:ℕ}(hk:0<k){p:Region}{η:ℝ}(h:Independent.allowed p η)(w:∀N,Point N)
    (S:∀N,Baryonic.State p (levelTime k hk) η (w N)):
    Tendsto (fun N=>(k:ℝ)*(∑i,(gaugeU (Baryonic.physicalPoint k η (w N)) (low i)).im/Real.sqrt N)/(N:ℝ)) atTop
      (𝓝 (μk (sortedD p η) k/3*(1/(sortedD p η).a+1/(sortedD p η).b-1/(sortedD p η).c-1/(sortedD p η).d))):=by
  simp_rw [←radius_observable];exact center_moment_limit hk h w S
#print axioms center_moment_limit
#print axioms physical_barycenter
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
