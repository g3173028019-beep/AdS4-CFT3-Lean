import AdS4CFT3.ThermalHairPolarRestrictionsOfIncomingData
import AdS4CFT3.ThermalHairPolarCanonicalWaveUniqueness

/-!
# The ordinary exterior solution is independent of the horizon-slab aperture

Two Einstein solutions may originally have been obtained on different
regular neighborhoods. Below the smaller of their two apertures, the
true nonextremal horizon contraction at the frequency in question
gives a third unique common comparison seed. Restrict both original
uneliminated systems to it, then use Cauchy uniqueness above an
interior radius. There is no common initial cutoff in the hypothesis.
This is a needed gluing step for physical spectral germs, not a
completeness statement about arbitrarily weak horizon behavior.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex Frequency FiniteTransfer
open scoped Topology

structure HorizonNormalization {R b : ℝ} (G : SlabChart R b) (rb : R<b) (d₀ k : ℝ) : Prop where
  inverse : G.invRadius (horizonPoint rb.le)=(R:ℂ)⁻¹
  lapse : G.lapse (horizonPoint rb.le)=(d₀:ℂ)
  speed : G.speed (horizonPoint rb.le)=0
  redshift : G.redshift (horizonPoint rb.le)=(k:ℂ)

theorem canonical_normalization {R b k d₀ p₀ p₁ l B₀ U₀ : ℝ} {d s p pot M : ℝ→ℝ}
    (H : HorizonLimits R k d₀ p₀ p₁ l B₀ U₀ d s p pot M) (G : HorizonMetric R b k d s) :
    HorizonNormalization (canonicalSlab H G) G.interval d₀ k :=by
  refine ⟨rfl,realClosed_tip H.lapseTip H.lapseCont,G.speedTip,?_⟩
  change G.speedPrime _+G.speed _*G.densitySlope _=(k:ℂ)
  unfold horizonPoint;rw [G.primeTip,G.speedTip,zero_mul,add_zero]

def ExteriorRegular {R b : ℝ} (k : ℝ) (G : SlabChart R b) (g γ lam : ℝ)
    (d s Z φ p τ : ℝ→ℝ) (C V z : ℂ) (w : ℝ→Cell) :=
  ∃t,∃rt : R<t,∃tb : t≤b,AdmittedWave (k:=k) rt (restrictChart tb G) g γ lam d s Z φ p τ C V z w

theorem aperture_independent {R b k d₀ g γ lam : ℝ} {d s Z φ p τ : ℝ→ℝ} {K : SlabChart R b}
    (G : HorizonMetric R b k d s) (N : HorizonNormalization K G.interval d₀ k) (dp : 0<d₀) (lp : 0<lam)
    (charts : ∀a,R<a → RealExterior a d s Z φ p g) {z C V : ℂ} (hz : 0≤z.re) {w u : ℝ→Cell}
    (W : ExteriorRegular k K g γ lam d s Z φ p τ C V z w)
    (U : ExteriorRegular k K g γ lam d s Z φ p τ C V z u) : EqOn w u (Ioi R) :=by
  obtain ⟨t,rt,tb,ws,P,p,wp⟩:=W
  obtain ⟨v,rv,vb,us,Q,q,uq⟩:=U
  let h:=min t v;have rh:R<h:=lt_min rt rv;have hb:h≤b:=(min_le_left ..).trans tb
  let H:=restrictChart hb K;let G':=G.cut rh hb
  obtain ⟨a,ra,ah,A⟩:=unique_physical_spectral_seed G' H (γ:=γ) lp dp hz N.inverse N.lapse N.speed N.redshift
  have at':a≤t:=ah.trans (min_le_left ..);have av:a≤v:=ah.trans (min_le_right ..)
  obtain ⟨S,_,E⟩:=A C V
  have i:=E.self_of_nhds.2
  have p₀:SeedODE ra (restrictChart ah H) d s k γ lam z C V (cutSeed at' P):=p.restrict ra at'
  have q₀:SeedODE ra (restrictChart ah H) d s k γ lam z C V (cutSeed av Q):=q.restrict ra av
  have same:cutSeed at' P=cutSeed av Q:=(i _ p₀).trans (i _ q₀).symm
  have overlap(r : ℝ)(er : r∈Ioo R a):w r=u r:=by
    rw [wp ⟨er.1,er.2.trans_le at'⟩,uq ⟨er.1,er.2.trans_le av⟩,←restricted_stationary ra at' P s τ z (Ioo_subset_Icc_self er),
      ←restricted_stationary ra av Q s τ z (Ioo_subset_Icc_self er),same]
  obtain ⟨m,rm,ma⟩:=exists_between ra
  have far:=exterior_unique_after_match (charts m rm) rm ws us (overlap m ⟨rm,ma⟩)
  intro r er;by_cases mr:m≤r
  · exact far mr
  · exact overlap r ⟨er,(lt_of_not_ge mr).trans ma⟩

#print axioms aperture_independent
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
