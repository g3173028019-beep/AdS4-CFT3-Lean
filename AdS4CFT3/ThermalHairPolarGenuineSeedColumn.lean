import AdS4CFT3.ThermalHairPolarPhysicalSlabGluing
import AdS4CFT3.ThermalHairPolarTrueSeedLocalField

/-!
# One holomorphic nonextremal frequency seed gives an actual global Einstein column

At a frequency where the short physical Schur slab is regular, join
the horizon packet to the exterior trajectory at any strictly
interior sampling radius. The same wave obeys all five stationary
differential equations and the ADM constraint on the entire exterior;
its two advanced amplitudes are exactly the prescribed amplitudes.
Only the original optical phase enters the horizon condition.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex Frequency FiniteTransfer ConstraintLift
open scoped Topology

theorem Ingoing.replace_near_horizon {R : ℝ} {d s Z p : ℝ→ℂ} {γ lam z : ℂ} {v w : ℝ→Cell}
    {h : ℝ→ℂ} {a : ℝ→Advanced} {t : Advanced} (I : Ingoing R d s Z p γ lam z w h a t) (eq : v=ᶠ[𝓝[>]R]w) :
    Ingoing R d s Z p γ lam z v h a t :=by
  refine ⟨I.regular,I.nonzero,eq.trans I.state,?_⟩
  filter_upwards [eq,I.slope] with r e o;rw [e];exact o

theorem physical_seed_column {R t k g γ lam : ℝ} {H : SlabChart R t} {d s Z p φ τ : ℝ→ℝ} {C V z : ℂ}
    {P : ℂ→Seed R t} {rt : R<t} (w : SeedODE rt H d s k γ lam z C V (P z))
    (F : PhysicalSlab H d s Z p (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r)) τ γ)
    (x : Domain R t) (e : x.val∈Ioo R t) (G : RealExterior x d s Z φ p g)
    (zn : z≠0) (rank : ∀r∈Ioo R t,ConstraintLift.gap r (d r) (s r) (Z r) (p r) γ lam z≠0) :
    ∃S : CenterColumn R x g γ lam d s Z φ p τ (spectralJet P x s τ) z,S.tip.size=C ∧ S.tip.matter=V :=by
  let v:=seedWave rt.le s τ z (P z)
  have J (r : ℝ) (er : r∈Ioo R t):HasDerivAt v (PhysicalDirection d s Z φ p g γ lam z r (v r)) r:=
    local_polynomial_equation w F zn er (rank r er)
  obtain ⟨c,h,I,diag⟩:=actual_horizon_packet (Z:=Z) (p:=p) (b:=fun r=>quarticPrime g (φ r)) (τ:=τ) w F.radius F.speed zn F.rows
  have reg (r : ℝ) (er : R<r):(r:ℂ)≠0 ∧ (s r:ℂ)≠0 ∧ (Z r:ℂ)≠0:=
    ⟨ofReal_ne_zero.mpr (F.radius.trans er).ne',ofReal_ne_zero.mpr (F.speed r er),ofReal_ne_zero.mpr (F.red r er)⟩
  obtain ⟨u,hu,near,field⟩:=graft_adm G e.1 e.2 zn J F.geometry reg (diag x e)
  have n:u=ᶠ[𝓝[>]R]v:=by filter_upwards [Ioo_mem_nhdsGT rt] with r er using near er
  exact ⟨⟨u,_,_,hu.trans (sample_inside rt.le s τ P z x),field,Ingoing.replace_near_horizon I n⟩,c,h⟩

#print axioms physical_seed_column
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
