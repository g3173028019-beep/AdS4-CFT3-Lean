import AdS4CFT3.TwistedABJMPairedTransverseBranch
/-! # Existence and local uniqueness of the genuine transverse Bethe response
Every occupied solution on the paired flavor locus has a unique
complex analytic continuation in the balanced, normal mass direction.
Both gauge nodes remain on the original Bethe equations; Weyl chambers
and the chiral poles remain separated on a sufficiently small
neighborhood. The neighborhood is allowed to depend on the orbit. -/
noncomputable section
open scoped Classical Topology ContDiff
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Complex Filter
variable {N k:ℕ}

def PairedPhysicalGerm (k:ℕ)(a b τ:ℂ)(x y:Fin N→ℂ)(G:ℂ→PairedLogSpace N):Prop:=
  G 0=0 ∧ AnalyticAt ℂ G 0 ∧
    (∀ᶠt in 𝓝 (0:ℂ),solutions k τ (deformPair a b t) (shiftedLower k x (G t)) (shiftedUpper k y (G t)))∧
    (∀ᶠq:Prod ℂ (PairedLogSpace N) in 𝓝 (0,0),
      solutions k τ (deformPair a b q.1) (shiftedLower k x q.2) (shiftedUpper k y q.2)↔G q.1=q.2)

theorem genuine_local_mass_branch (hk:0<k){a b τ:ℂ}(na:a≠0)(nb:b≠0)(x y:Fin N→ℂ)
    (nx:∀i,x i≠0)(X:∀i,x i^k=1)(Y:∀j,τ*(y j)^k=1)(R:∀i j,regular (reciprocalFlavor a b) (y j/x i)):
    ∃G:ℂ→PairedLogSpace N,PairedPhysicalGerm k a b τ x y G:=by
  let O:Prod ℂ (PairedLogSpace N):=(0,0)
  let F:=pairContinuationSystem k a b x y
  have H:ContDiffAt ℂ ω F O:=rational_system_near_occupied k a b x y nx R
  let right:=ContinuousLinearMap.inr ℂ ℂ (PairedLogSpace N)
  let D:=fderiv ℂ F O
  have dr:HasFDerivAt (fun v=>F (right v)) (D.comp right) (0:PairedLogSpace N):=
    (H.differentiableAt (by decide)).hasFDerivAt.comp _ right.hasFDerivAt
  have vert:D.comp right=ContinuousLinearMap.id ℂ (PairedLogSpace N):=
    dr.fderiv.symm.trans (physical_log_vertical_is_identity k a b x y na nb nx R)
  have inv:(D.comp right).IsInvertible:=by rw [vert];exact ⟨ContinuousLinearEquiv.refl ℂ _,rfl⟩
  have base:F O=fun _=>1:=by
    have eq:=(undeformed_product_system k a b x y na nb nx R).eq_of_nhds
    simpa only [Pi.zero_apply,Complex.exp_zero] using eq
  let G:=H.implicitFunction (by decide) inv
  refine ⟨G,H.implicitFunction_apply_self (by decide) inv,
      (H.contDiffAt_implicitFunction (by decide) inv).analyticAt,?_,?_⟩
  · filter_upwards [H.eventually_apply_implicitFunction (by decide) inv] with t ht
    exact (actual_deformed_Bethe_equations hk a b τ x y X Y t (G t)).mpr (ht.trans base)
  · filter_upwards [H.eventually_apply_eq_iff_implicitFunction (by decide) inv] with q hq
    rw [actual_deformed_Bethe_equations hk a b τ x y X Y]
    exact (congrArg (fun v=>F q=v) base.symm).to_iff.trans hq

theorem all_occupied_configurations_leave_the_paired_torus (hk:0<k){a b τ:ℂ}(na:a≠0)(nb:b≠0)(nt:τ≠0)
    (P:EqualReduced N k τ (reciprocalFlavor a b)):
    let x:=sortedSpectrum P.val.val.1 P.property.1
    let y:=sortedSpectrum P.val.val.2 P.property.2
    ∃G:ℂ→PairedLogSpace N,PairedPhysicalGerm k a b τ x y G:=by
  let x:=sortedSpectrum P.val.val.1 P.property.1;let y:=sortedSpectrum P.val.val.2 P.property.2
  obtain ⟨X,Y⟩:=(paired_Bethe_no_cross_interaction a b na nb τ nt _ _ P.val.property.2.2).mp P.val.property.2.1
  apply genuine_local_mass_branch hk na nb x y (fun i=>P.val.property.1.1 _ (sorted_in _ _ i))
    (fun i=>X _ (sorted_in _ _ i))
  · intro j;rw [Y _ (sorted_in _ _ j),mul_inv_cancel₀ nt]
  · intro i j;exact P.val.property.2.2 _ (sorted_in _ _ i) _ (sorted_in _ _ j)

private theorem open_chiral_deformation {a b:ℂ}{r:ℂ→ℂ}(c:ContinuousAt r 0)
    (R:regular (reciprocalFlavor a b) (r 0)):∀ᶠt in 𝓝 (0:ℂ),regular (deformPair a b t) (r t):=by
  have n:ContinuousAt (fun t:ℂ=>numerator (deformPair a b t) (r t)) 0:=by
    change ContinuousAt (fun t:ℂ=>(1-a⁻¹*Complex.exp t*r t)*(1-b⁻¹*Complex.exp (-t)*r t)) 0
    fun_prop
  have d:ContinuousAt (fun t:ℂ=>denominator (deformPair a b t) (r t)) 0:=by
    change ContinuousAt (fun t:ℂ=>(a-r t)*(b-r t)) 0;fun_prop
  exact (n.eventually_ne (by simpa only [balanced_pair_at_zero] using R.1)).and
    (d.eventually_ne (by simpa only [balanced_pair_at_zero] using R.2))

private theorem distinct_germ_coordinates {f:Fin N→ℂ→ℂ}
    (cf:∀i,ContinuousAt (f i) 0)(ix:Function.Injective (fun i=>f i 0)):
    ∀ᶠt in 𝓝 (0:ℂ),Function.Injective (fun i=>f i t):=by
  have d(i j:Fin N):∀ᶠt in 𝓝 (0:ℂ),i≠j→f i t≠f j t:=by
    by_cases e:i=j
    · exact .of_forall (fun _ h=>False.elim (h e))
    · have p:=(cf i).sub (cf j)
      have V:f i 0-f j 0≠0:=sub_ne_zero.mpr (ix.ne e)
      filter_upwards [p.eventually_ne V] with t ht;exact fun _=>sub_ne_zero.mp ht
  filter_upwards [eventually_all.mpr (fun i=>eventually_all.mpr (d i))] with t Dt
  exact fun ⦃i j⦄ eq=>by_contra (fun ne=>Dt i j ne eq)

theorem selected_branch_safely_perturbs {a b τ:ℂ}(x y:Fin N→ℂ)(nx:∀i,x i≠0)(ny:∀j,y j≠0)
    (ix:Function.Injective x)(iy:Function.Injective y)(R:∀i j,regular (reciprocalFlavor a b) (y j/x i))
    {G:ℂ→PairedLogSpace N}(H:PairedPhysicalGerm k a b τ x y G):
    ∀ᶠt in 𝓝 (0:ℂ),
      Function.Injective (shiftedLower k x (G t))∧Function.Injective (shiftedUpper k y (G t))∧
      configurationRegular (deformPair a b t) (shiftedLower k x (G t)) (shiftedUpper k y (G t)):=by
  have c:=H.2.1.continuousAt
  have coord (q : Fin N ⊕ Fin N):ContinuousAt (fun t=>G t q) 0:=(continuous_apply q).continuousAt.comp c
  have X(i):ContinuousAt (fun t:ℂ=>shiftedLower k x (G t) i) 0:=
    continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp ((coord (.inl i)).div_const (k:ℂ)))
  have Y(j):ContinuousAt (fun t:ℂ=>shiftedUpper k y (G t) j) 0:=
    continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp ((coord (.inr j)).div_const (k:ℂ)))
  have x0(i):shiftedLower k x (G 0) i=x i:=by simp [shiftedLower,H.1]
  have y0(j):shiftedUpper k y (G 0) j=y j:=by simp [shiftedUpper,H.1]
  have D0:Function.Injective (fun i=>shiftedLower k x (G 0) i):=by simpa only [x0] using ix
  have D1:Function.Injective (fun j=>shiftedUpper k y (G 0) j):=by simpa only [y0] using iy
  have reg(i j:Fin N):∀ᶠt in 𝓝 (0:ℂ),regular (deformPair a b t) (shiftedUpper k y (G t) j/shiftedLower k x (G t) i):=
    open_chiral_deformation ((Y j).div (X i) (by rw [x0];exact nx i)) (by rw [y0,x0];exact R i j)
  filter_upwards [distinct_germ_coordinates X D0,distinct_germ_coordinates Y D1,
    eventually_all.mpr (fun i=>eventually_all.mpr (reg i))] with t A B R'
  exact ⟨A,B,(no_zero_logarithmic_coordinates nx ny (G t)).1,
    (no_zero_logarithmic_coordinates nx ny (G t)).2,R'⟩

#print axioms genuine_local_mass_branch
#print axioms selected_branch_safely_perturbs
end AdS4CFT3.Twisted.CyclicSector
