import AdS4CFT3.TwistedABJMGaugeLiftIndependence
import AdS4CFT3.TwistedABJMLocalGaugeLifts
/-! # Pure Weyl limits of the actual all-genus localized term
The unsquared ordinary gauge factor has the exact quotient
continuation. The actual lifted chiral products are continuous
at finite nonzero matter-regular limits, with all flavor signs
retained. Positive genus (g≥1) therefore admits a finite orbital
limit at a pure Weyl degeneracy. Sphere genus g=0 additionally
requires that the limiting quotient gauge factor be nonzero.
For integral balanced twists the result is independent of gauge
square-root conventions; explicit local continuous lifts exist. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {N:ℕ}
variable {ι:Type*}{F:Filter ι}

theorem physical_halfRatio_tendsto {H₀:Flavors}{p₀ q₀:ℂ}
    (H:ι→Flavors)(p q:ι→ℂ)(HH:Tendsto H F (𝓝 H₀))
    (HP:Tendsto p F (𝓝 p₀))(HQ:Tendsto q F (𝓝 q₀))
    (np:p₀≠0)(nq:q₀≠0)(a:Fin 4):
    Tendsto (fun t=>physicalHalfRatio (H t) (p t) (q t) a) F
      (𝓝 (physicalHalfRatio H₀ p₀ q₀ a)):=by
  have A:Tendsto (fun t=>H t a) F (𝓝 (H₀ a)):=
    ((continuous_apply a).continuousAt.tendsto).comp HH
  unfold physicalHalfRatio
  split_ifs
  · exact A.mul (HP.div HQ nq)
  · exact A.mul (HQ.div HP np)

theorem liftedRamond_tendsto {Y₀ H₀:Flavors}{p₀ q₀ x₀ y₀:ℂ}
    (L:PhysicalHalfLift Y₀ H₀)(P:p₀^2=x₀)(Q:q₀^2=y₀)(nx:x₀≠0)(nz:y₀≠0)
    (R:regularEdge Y₀ x₀ y₀)(H:ι→Flavors)(p q:ι→ℂ)(HH:Tendsto H F (𝓝 H₀))
    (HP:Tendsto p F (𝓝 p₀))(HQ:Tendsto q F (𝓝 q₀))(a:Fin 4):
    Tendsto (fun t=>liftedRamond (H t) (p t) (q t) a) F (𝓝 (liftedRamond H₀ p₀ q₀ a)):=by
  have np:p₀≠0:=fun E=>nx (by rw [←P,E,zero_pow (by decide)])
  have nq:q₀≠0:=fun E=>nz (by rw [←Q,E,zero_pow (by decide)])
  have nonzero:(∏b:Fin 4,(1-(physicalHalfRatio H₀ p₀ q₀ b)^2))≠0:=by
    rw [lifted_pair_divisor_product L P Q nx nz]
    apply div_ne_zero _ (pow_ne_zero _ (mul_ne_zero nx nz))
    have E:fourChirals Y₀ x₀ y₀=edgeNum Y₀ x₀ y₀*edgeDen Y₀ x₀ y₀:=by unfold fourChirals edgeNum edgeDen;ring
    rw [E];exact mul_ne_zero R.1 R.2
  have A:=physical_halfRatio_tendsto H p q HH HP HQ np nq a
  unfold liftedRamond
  exact A.div (tendsto_const_nhds.sub (A.pow 2)) (prod_ne_zero_iff.mp nonzero a (mem_univ a))

theorem liftedMatterProducts_tendsto {Y₀ H₀:Flavors}{p₀ q₀ x₀ y₀:Fin N→ℂ}
    (L:PhysicalHalfLift Y₀ H₀)(P:∀i,p₀ i^2=x₀ i)(Q:∀j,q₀ j^2=y₀ j)
    (nx:∀i,x₀ i≠0)(nz:∀j,y₀ j≠0)(R:∀i j,regularEdge Y₀ (x₀ i) (y₀ j))
    (H:ι→Flavors)(p q:ι→Fin N→ℂ)(HH:Tendsto H F (𝓝 H₀))
    (HP:∀i,Tendsto (fun t=>p t i) F (𝓝 (p₀ i)))(HQ:∀j,Tendsto (fun t=>q t j) F (𝓝 (q₀ j)))
    (a:Fin 4):
    Tendsto (fun t=>liftedMatterProducts (H t) (p t) (q t) a) F
      (𝓝 (liftedMatterProducts H₀ p₀ q₀ a)):=by
  unfold liftedMatterProducts
  exact tendsto_finsetProd univ (fun i _=>tendsto_finsetProd univ (fun j _=>
    liftedRamond_tendsto L (P i) (Q j) (nx i) (nz j) (R i j) H (fun t=>p t i) (fun t=>q t j)
      HH (HP i) (HQ j) a))

theorem liftedMatterProducts_nonzero {Y H:Flavors}{x y p q:Fin N→ℂ}
    (L:PhysicalHalfLift Y H)(P:∀i,p i^2=x i)(Q:∀j,q j^2=y j)
    (nx:∀i,x i≠0)(nz:∀j,y j≠0)(R:∀i j,regularEdge Y (x i) (y j))(a:Fin 4):
    liftedMatterProducts H p q a≠0:=prod_ne_zero_iff.mpr (fun i _=>
      prod_ne_zero_iff.mpr (fun j _=>lifted_pair_nonzero L (P i) (Q j) (nx i) (nz j) (R i j) a))

def extendedAllGenusLiftedTerm(g:ℕ)(n:Fin 4→ℤ)(k:ℕ)(τ:ℂ)(Y H:Flavors)
    (z:CoeffPoint N)(p q:Fin N→ℂ):ℂ:=
  (extendedGaugeFactor k τ Y z)^((g:ℤ)-1)*
    ∏a:Fin 4,(liftedMatterProducts H p q a)^(1-(g:ℤ)-n a)

theorem actual_all_genus_lifted_limit (g:ℕ)(n:Fin 4→ℤ)(k:ℕ)(τ:ℂ)
    (Y H:ι→Flavors)(z:ι→CoeffPoint N)(p q:ι→Fin N→ℂ)
    (Y₀ H₀:Flavors)(z₀:CoeffPoint N)(p₀ q₀:Fin N→ℂ)
    (HY:Tendsto Y F (𝓝 Y₀))(HH:Tendsto H F (𝓝 H₀))(HZ:Tendsto z F (𝓝 z₀))
    (HP:∀i,Tendsto (fun t=>p t i) F (𝓝 (p₀ i)))(HQ:∀j,Tendsto (fun t=>q t j) F (𝓝 (q₀ j)))
    (L:PhysicalHalfLift Y₀ H₀)
    (P:∀i,p₀ i^2=lowerTuple z₀ i)(Q:∀j,q₀ j^2=upperTuple z₀ j)
    (nx:∀i,lowerTuple z₀ i≠0)(nz:∀j,upperTuple z₀ j≠0)
    (R₀:∀i j,regularEdge Y₀ (lowerTuple z₀ i) (upperTuple z₀ j))
    (gauge:extendedGaugeFactor k τ Y₀ z₀≠0∨1≤g)
    (B:∀ᶠt in F,balanced (Y t)∧∀a,Y t a≠0)
    (S:∀ᶠt in F,solutions k τ (Y t) (lowerTuple (z t)) (upperTuple (z t)))
    (R:∀ᶠt in F,configurationRegular (Y t) (lowerTuple (z t)) (upperTuple (z t)))
    (W:∀ᶠt in F,Function.Injective (lowerTuple (z t))∧Function.Injective (upperTuple (z t))):
    Tendsto (fun t=>actualAllGenusLiftedTerm g n k τ (Y t) (H t) (z t) (p t) (q t)) F
      (𝓝 (extendedAllGenusLiftedTerm g n k τ Y₀ H₀ z₀ p₀ q₀)):=by
  have G:=actual_gauge_through_pure_Weyl_limit k τ Y z Y₀ z₀ HY HZ
    (fun a=>by rw [←L.1];exact pow_ne_zero _ (half_lift_nonzero L a))
    (fun i j=>(R₀ i j).2) B S R W
  have GE:extendedGaugeFactor k τ Y₀ z₀≠0∨0≤(g:ℤ)-1:=by
    rcases gauge with NG|PG
    · exact Or.inl NG
    · exact Or.inr (by omega)
  have M(a:Fin 4):Tendsto (fun t=>liftedMatterProducts (H t) (p t) (q t) a) F
      (𝓝 (liftedMatterProducts H₀ p₀ q₀ a)):=
    liftedMatterProducts_tendsto L P Q nx nz R₀ H p q HH HP HQ a
  have MN(a:Fin 4):liftedMatterProducts H₀ p₀ q₀ a≠0:=
    liftedMatterProducts_nonzero L P Q nx nz R₀ a
  unfold actualAllGenusLiftedTerm extendedAllGenusLiftedTerm
  exact (G.zpow₀ _ GE).mul (tendsto_finsetProd univ (fun a _=>(M a).zpow₀ _ (Or.inl (MN a))))

#print axioms actual_all_genus_lifted_limit
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
