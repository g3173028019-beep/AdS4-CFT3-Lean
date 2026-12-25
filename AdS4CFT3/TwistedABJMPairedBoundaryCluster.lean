import AdS4CFT3.TwistedABJMClusterRadialLimit
import AdS4CFT3.TwistedABJMStarRegularization
/-! # Pair-torus radial cluster constraints with actual microscopic links
Along a genuine family Y=(a,b,a⁻¹eᵗ,b⁻¹e⁻ᵗ), external links may
tend to zero ratio, infinite ratio, or a noncollision finite ratio.
All these links tend to one; the internal links of a singular cluster
are not subjected to that false assumption. Consequently any isolated
radial escape cluster is balanced and obeys its exact normalized CS
determinant constraint. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star
open Finset Complex Filter
variable {ι:Type*}{F:Filter ι}[NeBot F]

def inverseChartRatio (a b t s:ℂ):ℂ:=
  ((a*s-Complex.exp t)*(b*s-Complex.exp (-t)))/((a*s-1)*(b*s-1))

theorem original_ratio_in_inverse_chart {a b:ℂ}(na:a≠0)(nb:b≠0)(t:ℂ){r:ℂ}(nr:r≠0):
    matter (pairedMass a b t) r=inverseChartRatio a b t r⁻¹:=by
  rw [microscopic_ratio_identity na nb,actualRatio,inverseChartRatio]
  have A:(a*r⁻¹-Complex.exp t)*(b*r⁻¹-Complex.exp (-t))=
      ((a-Complex.exp t*r)*(b-Complex.exp (-t)*r))/r^2:=by field_simp [nr]
  have B:(a*r⁻¹-1)*(b*r⁻¹-1)=((a-r)*(b-r))/r^2:=by field_simp [nr]
  rw [A,B,div_div_div_cancel_right₀ (pow_ne_zero _ nr)]

theorem finite_off_collision_link_limit {a b r₀:ℂ}(na:a≠0)(nb:b≠0)(A:r₀≠a)(B:r₀≠b)
    {t r:ι→ℂ}(ht:Tendsto t F (𝓝 0))(hr:Tendsto r F (𝓝 r₀)):
    Tendsto (fun s=>matter (pairedMass a b (t s)) (r s)) F (𝓝 1):=by
  have C:ContinuousAt (fun (p:ℂ × ℂ)=>actualRatio a b p.1 p.2) (0,r₀):=(regularLink_analytic A B).continuousAt
  have T:=C.tendsto.comp (ht.prodMk_nhds hr)
  rw [show actualRatio a b 0 r₀=1 from regularLink_boundary A B] at T
  exact T.congr' (.of_forall (fun s=>(microscopic_ratio_identity na nb _ _).symm))

theorem escape_link_limit {a b:ℂ}(na:a≠0)(nb:b≠0){t r:ι→ℂ}
    (ht:Tendsto t F (𝓝 0))(hr:Tendsto (fun s=>(r s)⁻¹) F (𝓝 0))
    (nr:∀ᶠs in F,r s≠0):
    Tendsto (fun s=>matter (pairedMass a b (t s)) (r s)) F (𝓝 1):=by
  have C:ContinuousAt (fun (p:ℂ × ℂ)=>inverseChartRatio a b p.1 p.2) (0,0):=by
    unfold inverseChartRatio;fun_prop (disch:=norm_num)
  have T:=C.tendsto.comp (ht.prodMk_nhds hr)
  rw [show inverseChartRatio a b 0 0=1 by simp [inverseChartRatio]] at T
  exact T.congr' (nr.mono (fun s h=>(original_ratio_in_inverse_chart na nb _ h).symm))

def NoncollisionBoundary (a b:ℂ)(F:Filter ι)(r:ι→ℂ):Prop:=
  (∃r₀:ℂ,r₀≠a ∧ r₀≠b ∧ Tendsto r F (𝓝 r₀)) ∨
    (Tendsto (fun s=>(r s)⁻¹) F (𝓝 0) ∧ ∀ᶠs in F,r s≠0)

theorem all_boundary_links_go_to_one {a b:ℂ}(na:a≠0)(nb:b≠0){t r:ι→ℂ}
    (ht:Tendsto t F (𝓝 0))(H:NoncollisionBoundary a b F r):
    Tendsto (fun s=>matter (pairedMass a b (t s)) (r s)) F (𝓝 1):=by
  rcases H with ⟨r₀,A,B,H⟩|⟨H,nz⟩
  · exact finite_off_collision_link_limit na nb A B ht H
  · exact escape_link_limit na nb ht H nz

variable {J:Type*}[Fintype J][DecidableEq J]

theorem external_cluster_blocks_normalize {a b:ℂ}(na:a≠0)(nb:b≠0)
    (t:ι→ℂ)(ht:Tendsto t F (𝓝 0))(x y:ι→J→ℂ)(L U:Finset J)
    (low:∀i∈L,∀j∈univ\U,NoncollisionBoundary a b F (fun s=>y s j/x s i))
    (high:∀j∈U,∀i∈univ\L,NoncollisionBoundary a b F (fun s=>y s j/x s i)):
    Tendsto (fun s=>outsideLower (pairedMass a b (t s)) (x s) (y s) L U) F (𝓝 1) ∧
    Tendsto (fun s=>outsideUpper (pairedMass a b (t s)) (x s) (y s) L U) F (𝓝 1):=by
  constructor
  · unfold outsideLower
    have inner(i:J)(hi:i∈L):Tendsto (fun s=>∏j∈univ\U,matter (pairedMass a b (t s)) (y s j/x s i)) F (𝓝 1):=by
      simpa only [prod_const_one] using
        (tendsto_finsetProd (univ\U) (fun j hj=>all_boundary_links_go_to_one na nb ht (low i hi j hj)))
    simpa only [prod_const_one] using (tendsto_finsetProd L inner)
  · unfold outsideUpper
    have inner(j:J)(hj:j∈U):Tendsto (fun s=>∏i∈univ\L,matter (pairedMass a b (t s)) (y s j/x s i)) F (𝓝 1):=by
      simpa only [prod_const_one] using
        (tendsto_finsetProd (univ\L) (fun i hi=>all_boundary_links_go_to_one na nb ht (high j hj i hi)))
    simpa only [prod_const_one] using (tendsto_finsetProd U inner)

theorem original_balanced_radial_cluster (k:ℕ)(hk:0<k){a b τ:ℂ}(na:a≠0)(nb:b≠0)(nt:τ≠0)
    (t:ι→ℂ)(ht:Tendsto t F (𝓝 0))(x y X Z:ι→J→ℂ)(ξ η:J→ℂ)
    (s:ι→ℂ)(L U:Finset J)
    (S:∀ᶠq in F,solutions k τ (pairedMass a b (t q)) (x q) (y q))
    (scale:∀ᶠq in F,(∀i∈L,x q i=s q*X q i) ∧ (∀j∈U,y q j=s q*Z q j))
    (sn:∀ᶠq in F,s q≠0)(radial:Tendsto s F (𝓝 0) ∨ Tendsto (fun q=>(s q)⁻¹) F (𝓝 0))
    (NX:∀i∈L,Tendsto (fun q=>X q i) F (𝓝 (ξ i)))(NZ:∀j∈U,Tendsto (fun q=>Z q j) F (𝓝 (η j)))
    (nonzeroX:∀i∈L,ξ i≠0)(nonzeroZ:∀j∈U,η j≠0)
    (low:∀i∈L,∀j∈univ\U,NoncollisionBoundary a b F (fun q=>y q j/x q i))
    (high:∀j∈U,∀i∈univ\L,NoncollisionBoundary a b F (fun q=>y q j/x q i)):
    L.card=U.card ∧ (∏i∈L,(ξ i)^k)=τ^U.card*∏j∈U,(η j)^k:=by
  obtain ⟨LC,UC⟩:=external_cluster_blocks_normalize na nb t ht x y L U low high
  have P: Tendsto (fun q=>∏i∈L,(X q i)^k) F (𝓝 (∏i∈L,(ξ i)^k)):=
    tendsto_finsetProd L (fun i hi=>(NX i hi).pow k)
  have Q: Tendsto (fun q=>∏j∈U,(Z q j)^k) F (𝓝 (∏j∈U,(η j)^k)):=
    tendsto_finsetProd U (fun j hj=>(NZ j hj).pow k)
  have lp:Tendsto (normalizedLowerBlock (fun q=>pairedMass a b (t q)) x y X L U k) F
      (𝓝 (∏i∈L,(ξ i)^k)):=by
    unfold normalizedLowerBlock;simpa only [mul_one] using P.mul LC
  have up:Tendsto (normalizedUpperBlock (fun q=>pairedMass a b (t q)) x y Z L U k τ) F
      (𝓝 (τ^U.card*∏j∈U,(η j)^k)):=by
    unfold normalizedUpperBlock;simpa only [mul_one] using (tendsto_const_nhds.mul Q).mul UC
  exact physical_escape_equal_node_ranks k hk τ (fun q=>pairedMass a b (t q)) x y X Z s L U S scale sn radial
    (prod_ne_zero_iff.mpr (fun i hi=>pow_ne_zero _ (nonzeroX i hi)))
    (mul_ne_zero (pow_ne_zero _ nt) (prod_ne_zero_iff.mpr (fun j hj=>pow_ne_zero _ (nonzeroZ j hj)))) lp up

#print axioms original_balanced_radial_cluster
end AdS4CFT3.Twisted.CyclicSector.Star

