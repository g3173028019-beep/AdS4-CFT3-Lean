import AdS4CFT3.TwistedABJMPoleFreeWeylCollisionExclusion
/-! # The pure Weyl boundary is not a source of extra nearby vacua
Use a scalar local implicit graph with the entire opposite gauge
node as parameters. The cleared polynomial's simple-root derivative
is invertible. Consequently any pair of rows with equal limiting
same-node root must themselves coincide if all of its incident
matter ratios avoid a and b. This separates the chiral collision
front from ordinary Weyl collisions without assuming a global
enumeration of finite-rank vacua. -/
noncomputable section
open scoped Classical Topology ContDiff
namespace AdS4CFT3.Twisted.CyclicSector.Star
open Complex Filter Finset

private def nonzeroComplexScalar (c:ℂ)(nz:c≠0):ℂ≃L[ℂ]ℂ where
  toLinearEquiv:=LinearEquiv.smulOfNeZero ℂ ℂ c nz
  continuous_toFun:=by change Continuous (fun z:ℂ=>c*z);fun_prop
  continuous_invFun:=by change Continuous (fun z:ℂ=>c⁻¹*z);fun_prop

theorem simple_complex_root_near_graph {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E][CompleteSpace E]
    (f:E × ℂ→ℂ)(p:E)(z:ℂ)(H:ContDiffAt ℂ ω f (p,z))
    (nz:deriv (fun w=>f (p,w)) z≠0):
    ∃G:E→ℂ,∀ᶠu in 𝓝 (p,z),f u=f (p,z) ↔ G u.1=u.2:=by
  let right:=ContinuousLinearMap.inr ℂ E ℂ
  let D:=fderiv ℂ f (p,z)
  let v:=deriv (fun w=>f (p,w)) z
  have embed:HasFDerivAt (fun w:ℂ=>(p,w)) right z:=by
    simpa only [right,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,add_zero,zero_add] using
      (right.hasFDerivAt (x:=z)).const_add (p,(0:ℂ))
  have hf:HasFDerivAt (fun w=>f (p,w)) (D.comp right) z:=
    (H.differentiableAt (by decide)).hasFDerivAt.comp z embed
  have hv:HasDerivAt (fun w=>f (p,w)) v z:=hf.differentiableAt.hasDerivAt
  have eq:D.comp right=ContinuousLinearMap.toSpanSingleton ℂ v:=hf.fderiv.symm.trans hv.hasFDerivAt.fderiv
  let e:=nonzeroComplexScalar v nz
  have inv:(D.comp right).IsInvertible:=by
    refine ⟨e,?_⟩
    rw [eq];apply ContinuousLinearMap.ext;intro q;change v*q=q*v;ring
  let G:=H.implicitFunction (by decide) inv
  exact ⟨G,H.eventually_apply_eq_iff_implicitFunction (by decide) inv⟩

variable {J:Type*}[Fintype J][DecidableEq J]

theorem lower_original_row_local_uniqueness (k:ℕ)(hk:0<k){a b x₀:ℂ}(na:a≠0)(nb:b≠0)
    (nx:x₀≠0)(X:x₀^k=1)(y₀:J→ℂ)
    (R:∀j,rowDenominator a b x₀ (y₀ j)≠0):
    ∃G:OtherNode J→ℂ,
      ∀ᶠp:OtherNode J × ℂ in 𝓝 ((0,y₀),x₀),lowerCleared k a b p=0↔G p.1=p.2:=by
  have H:=lower_cleared_analytic k a b ((0,y₀),x₀)
  have simple:=lower_slice_simple_root k hk nx X y₀ R
  obtain ⟨G,E⟩:=simple_complex_root_near_graph (lowerCleared k a b) (0,y₀) x₀ H simple
  have z:lowerCleared k a b ((0,y₀),x₀)=0:=by rw [lower_slice_identity,X,sub_self,zero_mul]
  exact ⟨G,by simpa only [z] using E⟩

theorem upper_original_row_local_uniqueness (k:ℕ)(hk:0<k){τ a b y₀:ℂ}(nt:τ≠0)
    (ny:y₀≠0)(Y:τ*y₀^k=1)(x₀:J→ℂ)
    (R:∀i,rowDenominator a b (x₀ i) y₀≠0):
    ∃G:OtherNode J→ℂ,
      ∀ᶠp:OtherNode J × ℂ in 𝓝 ((0,x₀),y₀),upperCleared k τ a b p=0↔G p.1=p.2:=by
  have H:=upper_cleared_analytic k τ a b ((0,x₀),y₀)
  have simple:=upper_slice_simple_root k hk nt ny Y x₀ R
  obtain ⟨G,E⟩:=simple_complex_root_near_graph (upperCleared k τ a b) (0,x₀) y₀ H simple
  have z:upperCleared k τ a b ((0,x₀),y₀)=0:=by rw [upper_slice_identity,Y,sub_self,zero_mul]
  exact ⟨G,by simpa only [z] using E⟩

variable {ι:Type*}{F:Filter ι}[NeBot F]

theorem distinct_lower_limit_collision_requires_matter_pole (k:ℕ)(hk:0<k){τ a b:ℂ}(na:a≠0)(nb:b≠0)
    (t:ι→ℂ)(ht:Tendsto t F (𝓝 0))(x y:ι→J→ℂ)(y₀:J→ℂ)(hy:Tendsto y F (𝓝 y₀))
    (x₀:ℂ)(nx:x₀≠0)(i j:J)(ij:i≠j)
    (hi:Tendsto (fun q=>x q i) F (𝓝 x₀))(hj:Tendsto (fun q=>x q j) F (𝓝 x₀))
    (S:∀ᶠq in F,solutions k τ (pairedMass a b (t q)) (x q) (y q))
    (R:∀ᶠq in F,configurationRegular (pairedMass a b (t q)) (x q) (y q))
    (I:∀ᶠq in F,Function.Injective (x q)):
    ∃l:J,y₀ l=a*x₀ ∨ y₀ l=b*x₀:=by
  by_contra! H
  have reg(l:J):rowDenominator a b x₀ (y₀ l)≠0:=mul_ne_zero
    (sub_ne_zero.mpr (H l).1.symm) (sub_ne_zero.mpr (H l).2.symm)
  have lower0:lowerCleared k a b ((0,y₀),x₀)=0:=by
    have lim:=(lower_cleared_analytic k a b ((0,y₀),x₀)).continuousAt.tendsto.comp ((ht.prodMk_nhds hy).prodMk_nhds hi)
    have eq:(fun q=>lowerCleared k a b ((t q,y q),x q i))=ᶠ[F](fun _=>0):=by
      filter_upwards [S,R] with q s r;exact actual_lower_cleared na nb _ _ s r i
    exact tendsto_nhds_unique lim (tendsto_const_nhds.congr' eq.symm)
  have X:x₀^k=1:=by
    rw [lower_slice_identity] at lower0
    exact sub_eq_zero.mp ((mul_eq_zero.mp lower0).resolve_right
      (prod_ne_zero_iff.mpr (fun l _=>reg l)))
  obtain ⟨G,E⟩:=lower_original_row_local_uniqueness k hk na nb nx X y₀ reg
  have A:=((ht.prodMk_nhds hy).prodMk_nhds hi).eventually E
  have B:=((ht.prodMk_nhds hy).prodMk_nhds hj).eventually E
  have bad:∀ᶠq in F,False:=by
    filter_upwards [A,B,S,R,I] with q a₀ b₀ s r inj
    have ei:=a₀.mp (actual_lower_cleared na nb _ _ s r i)
    have ej:=b₀.mp (actual_lower_cleared na nb _ _ s r j)
    exact ij (inj (ei.symm.trans ej))
  exact (inferInstance:NeBot F).ne (eventually_false_iff_eq_bot.mp bad)

theorem distinct_upper_limit_collision_requires_matter_pole (k:ℕ)(hk:0<k){τ a b:ℂ}
    (nt:τ≠0)(na:a≠0)(nb:b≠0)
    (t:ι→ℂ)(ht:Tendsto t F (𝓝 0))(x y:ι→J→ℂ)(x₀:J→ℂ)(hx:Tendsto x F (𝓝 x₀))
    (y₀:ℂ)(ny:y₀≠0)(i j:J)(ij:i≠j)
    (hi:Tendsto (fun q=>y q i) F (𝓝 y₀))(hj:Tendsto (fun q=>y q j) F (𝓝 y₀))
    (S:∀ᶠq in F,solutions k τ (pairedMass a b (t q)) (x q) (y q))
    (R:∀ᶠq in F,configurationRegular (pairedMass a b (t q)) (x q) (y q))
    (I:∀ᶠq in F,Function.Injective (y q)):
    ∃l:J,y₀=a*x₀ l ∨ y₀=b*x₀ l:=by
  by_contra! H
  have reg(l:J):rowDenominator a b (x₀ l) y₀≠0:=mul_ne_zero
    (sub_ne_zero.mpr (H l).1.symm) (sub_ne_zero.mpr (H l).2.symm)
  have upper0:upperCleared k τ a b ((0,x₀),y₀)=0:=by
    have lim:=(upper_cleared_analytic k τ a b ((0,x₀),y₀)).continuousAt.tendsto.comp ((ht.prodMk_nhds hx).prodMk_nhds hi)
    have eq:(fun q=>upperCleared k τ a b ((t q,x q),y q i))=ᶠ[F](fun _=>0):=by
      filter_upwards [S,R] with q s r;exact actual_upper_cleared na nb _ _ s r i
    exact tendsto_nhds_unique lim (tendsto_const_nhds.congr' eq.symm)
  have Y:τ*y₀^k=1:=by
    rw [upper_slice_identity] at upper0
    exact sub_eq_zero.mp ((mul_eq_zero.mp upper0).resolve_right
      (prod_ne_zero_iff.mpr (fun l _=>reg l)))
  obtain ⟨G,E⟩:=upper_original_row_local_uniqueness k hk nt ny Y x₀ reg
  have A:=((ht.prodMk_nhds hx).prodMk_nhds hi).eventually E
  have B:=((ht.prodMk_nhds hx).prodMk_nhds hj).eventually E
  have bad:∀ᶠq in F,False:=by
    filter_upwards [A,B,S,R,I] with q a₀ b₀ s r inj
    have ei:=a₀.mp (actual_upper_cleared na nb _ _ s r i)
    have ej:=b₀.mp (actual_upper_cleared na nb _ _ s r j)
    exact ij (inj (ei.symm.trans ej))
  exact (inferInstance:NeBot F).ne (eventually_false_iff_eq_bot.mp bad)

#print axioms distinct_lower_limit_collision_requires_matter_pole
#print axioms distinct_upper_limit_collision_requires_matter_pole
end AdS4CFT3.Twisted.CyclicSector.Star

