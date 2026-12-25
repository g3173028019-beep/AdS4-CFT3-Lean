import AdS4CFT3.D4FluxNonuniformMonopoleCharges

/-! # Pole regularity and an explicit smooth magnetic monopole family

The lower edge n₂=0 admits an exact globally regular branch. The
normalized active density is n₁/2, the other vanishes, and the
north-regular azimuthal difference is linear in cos θ. At any other
flux, if *both electric derivatives remain bounded at a pole*, the
Gauss equation forces a flux-weighted scalar density to vanish there.
The boundedness condition is stated and is not confused with C⁰
regularity of the gauge profile. -/
noncomputable section
namespace AdS4CFT3.D4FluxNonuniformPolarBoundary
open Set Filter Topology
open D4FluxNonuniformMonopoleBPS (Channels Raw I j w pos)
open D4FluxNonuniformMonopoleCharges (Boundary interval flux Q J symplectic integral_charges)
def F (n:ℝ):Channels:=![fun _=>n/2,fun _=>0]
def G (n:ℝ):Channels:=![fun _=> -1/2,fun _=> -(n+1)/2]
def H (n:ℝ):Channels:=![fun _=>0,fun x=>n*(1-x)/2]
theorem solution (n:ℝ):Raw (F n) (G n) (H n) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i x _;fin_cases i <;>exact differentiableAt_const _
  · intro i x _;fin_cases i <;>simp [F,deriv_const,continuousAt_const]
  · intro i x _;fin_cases i <;>simp [F,G,H,j,Fin.rev] <;>ring
  · intro i x _;fin_cases i
    · simpa [F,G,H,j,Fin.rev] using hasDerivAt_const x (0:ℝ)
    · have A:=((hasDerivAt_id' x).const_sub 1).const_mul n
      apply (A.div_const 2).congr_deriv;simp [F,G,j,Fin.rev];ring
  · intro i x _;fin_cases i <;>simp [F,G,H,j,Fin.rev,hasDerivAt_const]
theorem poles (n:ℝ):Boundary (F n) (G n) (H n) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i;fin_cases i <;>exact continuousOn_const
  · intro i;fin_cases i <;>exact continuousOn_const
  · intro i;fin_cases i <;>simp [H] <;>fun_prop
  · intro i;fin_cases i <;>simp [H]
theorem fluxes (n:ℝ):flux (H n) 0=n ∧ flux (H n) 1=0:=by simp [flux,H,j,Fin.rev];ring
theorem observable (k n:ℝ):Q k (F n) (G n)=k*n/2 ∧ J k (F n) (G n) (H n)=0 ∧
    symplectic k (F n) (G n)=k*n := by
  obtain ⟨a,b⟩:=fluxes n;simpa [a,b] using integral_charges (solution n) (poles n) k
theorem south_product {f g h:Channels} (R:Raw f g h) (B:Boundary f g h) (i:Fin 2)
    {L:ℝ} (electricSlope:Tendsto (deriv (g i)) (𝓝[>] (-1:ℝ)) (𝓝 L)):
    h (j i) (-1)*f (j i) (-1)=0 := by
  have eq:(fun x=>w x*deriv (g i) x)=ᶠ[𝓝[>] (-1:ℝ)] (fun x=>2*h (j i) x*f (j i) x):=by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (-1:ℝ)<1 by norm_num))] with x a b
    have p:x∈I:=⟨a,b⟩;rw [(R.gaussG i x p).deriv];field_simp [(pos p).ne']
  have finite:Tendsto w (𝓝[>] (-1:ℝ)) (𝓝 0):=by
    have cm:Continuous w:=by unfold w;fun_prop
    convert cm.continuousAt.continuousWithinAt.tendsto using 1;norm_num [w]
  have iv:interval∈𝓝[>] (-1:ℝ):=by
    apply Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (-1:ℝ)<1 by norm_num))))
    intro x hx;exact ⟨le_of_lt hx.1,le_of_lt hx.2⟩
  have atSouth:(-1:ℝ)∈interval:=by constructor <;>norm_num
  have hf:=((B.cf (j i) (-1) atSouth).tendsto.mono_left (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr iv)))
  have hh:=((B.ch (j i) (-1) atSouth).tendsto.mono_left (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr iv)))
  have a:=tendsto_nhds_unique ((finite.mul electricSlope).congr' eq) ((tendsto_const_nhds.mul hh).mul hf)
  linarith
theorem supported_south {f g h:Channels} (R:Raw f g h) (B:Boundary f g h) (i:Fin 2)
    (occupied:flux h i≠0) {L:ℝ} (E:Tendsto (deriv (g i)) (𝓝[>] (-1:ℝ)) (𝓝 L)):
    f (j i) (-1)=0 := by
  apply (mul_eq_zero.mp (south_product R B i E)).resolve_left
  simpa [flux,B.north] using occupied
end AdS4CFT3.D4FluxNonuniformPolarBoundary
#print axioms AdS4CFT3.D4FluxNonuniformPolarBoundary.observable
#print axioms AdS4CFT3.D4FluxNonuniformPolarBoundary.supported_south
