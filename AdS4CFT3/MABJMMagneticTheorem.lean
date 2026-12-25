import AdS4CFT3.MABJMMagneticEinstein
/-! Existence, regularity, physical BPS equations and entropy match
over the complete strictly positive magnetic flux triangle.
The independent Einstein blocks provide a second check of the
scalar/metric normalization. These are near-horizon solutions,
not a claim that all extend to the Warner asymptotic vacuum. -/
noncomputable section
namespace AdS4CFT3.MABJM.Magnetic
open Real Set

structure RegularHorizon (g a b c:ℝ):Prop where
  positive : simplex a b c
  f2_pos : 0<horizonF2 g a b c
  h2_pos : 0<horizonH2 g a b c
  x_pos : 0<horizonX a b c
  x_lt_one : horizonX a b c<1
  h_bps : g/sqrt 2*bpsW a b c+bpsH g a b c/horizonH2 g a b c=0
  f_bps : sqrt (horizonF2 g a b c)*(g/sqrt 2*bpsW a b c-bpsH g a b c/horizonH2 g a b c)= -1
  scalar1 : g/sqrt 2*bpsWLam a b c+bpsHLam g a b c/horizonH2 g a b c=0
  scalar2 : g/sqrt 2*bpsWLam b c a+bpsHLam g b c a/horizonH2 g b c a=0
  scalar3 : g/sqrt 2*bpsWLam c a b+bpsHLam g c a b/horizonH2 g c a b=0
  hyper : HasDerivAt (wMag (xi a b c) (xi b c a) (xi c a b)) 0 (ps a b c)
  massive_neutral : m0 g=m1 g a b c+m1 g b c a+m1 g c a b
  twist : g*(m0 g+m1 g a b c+m1 g b c a+m1 g c a b)=1
  einsteinA : -1/horizonF2 g a b c=g^2*horizonPotential a b c-magneticStress g a b c/2
  einsteinH : -1/horizonH2 g a b c=g^2*horizonPotential a b c+magneticStress g a b c/2

theorem regular_horizon {g a b c:ℝ}(hg:0<g)(h:simplex a b c):RegularHorizon g a b c:=by
  obtain ⟨f,hp,xp,xu⟩:=regular_data hg.ne' h
  obtain ⟨v1,v2,v3,v4,v5,v6,v7⟩:=full_bps_horizon hg h
  obtain ⟨e1,e2⟩:=einstein_blocks hg h
  exact ⟨h,f,hp,xp,xu,v1,v2,v3,v4,v5,v6,v7,(magnetic_twist hg h).2,e1,e2⟩

theorem full_triangle_horizon_entropy {G g u v w n:ℝ}
    (hG:0<G)(hg:0<g)(hn:0<n)(h:simplex u v w):
    ∃ a b c,RegularHorizon g a b c ∧ nu a (ps a b c)=u ∧ nu b (ps a b c)=v ∧ nu c (ps a b c)=w ∧
      0<magneticEntropy G g n a b c ∧
      magneticEntropy G g n a b c=boundaryIndex G g n a b c u v w ∧
      ∀ A B C:ℝ,A+B+C=0→HasDerivAt (fun t=>trialIndex (a+A*t) (b+B*t) (c+C*t) u v w) 0 0:=by
  obtain ⟨a,b,c,hs,ha,hb,hc,hder,he⟩:=all_flux_entropy hG hg h n
  have H:=regular_horizon hg hs
  exact ⟨a,b,c,H,ha,hb,hc,by unfold magneticEntropy;positivity [H.h2_pos],he,hder⟩

theorem universal_from_triangle {G g n:ℝ}(hG:0<G)(hg:0<g):
    magneticEntropy G g n (1/3) (1/3) (1/3)=
      n*freeUV G g*boundaryRatio 1 (1/3) (1/3) (1/3):=by
  unfold magneticEntropy horizonH2 ps rootProd freeUV
  rw [IR_boundary_value]
  have e:sqrt ((1/3:ℝ)*(1/3)*(1/3))=1/(3*sqrt 3):=by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (by norm_num),div_pow,mul_pow,sq_sqrt (by norm_num)];norm_num
  rw [e]
  ring

#print axioms full_triangle_horizon_entropy
#print axioms universal_from_triangle
end AdS4CFT3.MABJM.Magnetic
