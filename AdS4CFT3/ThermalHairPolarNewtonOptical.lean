import AdS4CFT3.ThermalHairPolarNewtonVariation
import AdS4CFT3.ThermalHairPolarPhysicalOpticalMatrix

/-!
# Absolutely normalized coupled gravitational–scalar optical response

Vary the classical EH+GHY action against *integrated harmonic* sources:
the previous two canonical response slots both acquire 2N/(8πG₄).
The positive anti-Hermitian determinant is consequently multiplied by
its square. The factor is unrelated to the trace contact or to a
phenomenological choice of Green-function units.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux
open Set Filter Complex
open scoped Topology ComplexConjugate

def Newton.portScale (G N : ℝ) := 2*Newton.byork G*N
def scaledResponse (c : ℝ) (A : BoundaryColumn→ℂ × ℂ) (q : BoundaryColumn) :=
  ((c:ℂ)*(A q).1,(c:ℂ)*(A q).2)

theorem Newton.action_normalizes_ports (G N : ℝ) (P A γ m j : ℂ) :
    (byork G:ℂ)*(N:ℂ)*((P*(2*m)+P*(2*m))/2+2*γ*A*j)=(portScale G N:ℂ)*(P*m+γ*A*j) := by
  rw [scalar_and_metric_action];dsimp [portScale];push_cast;ring

theorem scaled_antihermitian (c : ℝ) (A J : BoundaryColumn→ℂ × ℂ) (z : ℂ) (u v : BoundaryColumn) :
    normalizedDissipation (scaledResponse c A) J z u v=(c:ℂ)*normalizedDissipation A J z u v := by
  dsimp [scaledResponse,normalizedDissipation,sesqui]
  simp only [map_mul,map_add,Complex.conj_ofReal];ring

def twoDet {X : Type*} (L : X→X→ℂ) (u v : X) :=L u u*L v v-L u v*L v u

theorem scaled_determinant (c : ℝ) (A J : BoundaryColumn→ℂ × ℂ) (z : ℂ) (u v : BoundaryColumn) :
    twoDet (normalizedDissipation (scaledResponse c A) J z) u v=
    (c:ℂ)^2*twoDet (normalizedDissipation A J z) u v := by
  simp only [twoDet,scaled_antihermitian];ring

theorem Realized.Newton_two_port_green {R d₀ k p₀ b₀ γ lam : ℝ} {d s Z p b mass log weight τ : ℝ→ℝ}
    (G : RealBackground R d₀ k p₀ b₀ d s Z p b log weight) (gp : 0<γ) (lp : 0<lam) {z : ℂ} (iz : z.re=0) (nz : z≠0)
    {S : Sources} (E : Realized R γ lam d s Z p b mass log weight τ z S) (A₀ κ : ℝ) (clock : MonotoneOn τ (Ioi R))
    {G₄ N : ℝ} (gravity : 0<G₄) (harmonic : 0<N) :
    ∃ W V : ModePacket R γ lam d s Z p b mass log weight τ z,
      let T:=scaledResponse (Newton.portScale G₄ N) (mixedResponse γ lam A₀ κ z)
      let J:=mixedSources κ
      let Δ:=twoDet (normalizedDissipation T J z) W.boundary V.boundary
      J W.boundary=(1,0) ∧ J V.boundary=(0,1) ∧ (T W.boundary).2=(T V.boundary).1 ∧
        Δ=(((Newton.portScale G₄ N)^2*(R^4*γ*horizonWeight R d₀ lam/(Complex.normSq (S.robinDet κ)*Complex.normSq (gap R d₀ lam z))):ℝ):ℂ) ∧ 0<Δ.re := by
  obtain ⟨W,V,dw,dv,recip,det,pos⟩:=E.two_port_green G gp lp iz nz A₀ κ clock
  let K:=Newton.portScale G₄ N
  have sc:0<K:=by dsimp [K,Newton.portScale];positivity [Newton.byork_positive gravity]
  let X:=R^4*γ*horizonWeight R d₀ lam/(normSq (S.robinDet κ)*normSq (gap R d₀ lam z))
  have old:twoDet (normalizedDissipation (mixedResponse γ lam A₀ κ z) (mixedSources κ) z) W.boundary V.boundary=(X:ℂ):=det
  have xp:0<X:=by change 0<(twoDet _ W.boundary V.boundary).re at pos;simpa [old] using pos
  have newDet:twoDet (normalizedDissipation (scaledResponse K (mixedResponse γ lam A₀ κ z)) (mixedSources κ) z)
      W.boundary V.boundary=((K^2*X:ℝ):ℂ):=by rw [scaled_determinant,old];push_cast;rfl
  exact ⟨W,V,dw,dv,congrArg ((K:ℂ)*·) recip,newDet,by rw [newDet,ofReal_re];positivity⟩

#print axioms Realized.Newton_two_port_green
end AdS4CFT3.Scalar.Thermal.Polar.Flux
