import AdS4CFT3.HydroElectricRNDyonicThermalACDCValues
import Mathlib.Analysis.Calculus.Deriv.Basic
/-!
# Closed-domain continuity of the exact regularized thermal algebra

This generic algebraic lemma takes only continuous Green
and dissipative-moment functions and the checked nonvanishing
determinant. It is instantiated by the actual RN Volterra
and Wronskian functions, keeping their expensive radial
definitions opaque in the continuity proof.
-/
noncomputable section
set_option maxHeartbeats 300000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ThermalAC

theorem raw_curves_closed {domain:Set ℂ} {G Iq:ℂ→ℂ}
    (g:ContinuousOn G domain) (h:ContinuousOn Iq domain)
    (μ c b:ℝ) (nz:∀s∈domain,denom c b s (G s)≠0) (Ex Ey Zx Zy:ℂ):
    ContinuousOn (fun s=>rawJX μ c b s (G s) Ex Ey Zx Zy) domain∧
    ContinuousOn (fun s=>rawJY μ c b s (G s) Ex Ey Zx Zy) domain∧
    ContinuousOn (fun s=>rawEnergyX μ c b s (G s) (Iq s) Ex Ey Zx Zy) domain∧
    ContinuousOn (fun s=>rawEnergyY μ c b s (G s) (Iq s) Ex Ey Zx Zy) domain:=by
  have S:ContinuousOn (fun s:ℂ=>s) domain:=continuousOn_id
  let D:=fun s=>denom c b s (G s)
  have d:ContinuousOn D domain:=((S.pow 2).const_mul ((c:ℂ)^2)).add ((g.pow 2).const_mul ((b:ℂ)^2))
  have e0:ContinuousOn (fun s=>w μ*((c:ℂ)^2*s-((b:ℂ)^2*G s)*Iq s)) domain:=
    ((S.const_mul ((c:ℂ)^2)).sub ((g.const_mul ((b:ℂ)^2)).mul h)).const_mul (w μ)
  have energy:ContinuousOn (fun s=>energyReg μ c b s (G s) (Iq s)) domain:=e0.div d nz
  let A:=fun s=>-s*G s
  let H:=fun s=>(c:ℂ)*(b:ℂ)*(s^2-G s^2)
  have a:ContinuousOn A domain:=S.neg.mul g
  have k:ContinuousOn H domain:=((S.pow 2).sub (g.pow 2)).const_mul ((c:ℂ)*(b:ℂ))
  have M:ContinuousOn (fun s=>2*(c:ℂ)*(μ:ℂ)*s) domain:=S.const_mul (2*(c:ℂ)*(μ:ℂ))
  have N:ContinuousOn (fun s=>2*(b:ℂ)*(μ:ℂ)*G s) domain:=g.const_mul (2*(b:ℂ)*(μ:ℂ))
  have J:ContinuousOn (fun s=>A s*(Ex-2*(μ:ℂ)*(c:ℂ)*Zx)+H s*(Ey-2*(μ:ℂ)*(c:ℂ)*Zy)+
      2*(c:ℂ)*(μ:ℂ)*s*Zx+2*(b:ℂ)*(μ:ℂ)*G s*Zy) domain:=
    (((a.mul_const (Ex-2*(μ:ℂ)*(c:ℂ)*Zx)).add (k.mul_const (Ey-2*(μ:ℂ)*(c:ℂ)*Zy))).add
      (M.mul_const Zx)).add (N.mul_const Zy)
  have K:ContinuousOn (fun s=>A s*(Ey-2*(μ:ℂ)*(c:ℂ)*Zy)-H s*(Ex-2*(μ:ℂ)*(c:ℂ)*Zx)+
      2*(c:ℂ)*(μ:ℂ)*s*Zy-2*(b:ℂ)*(μ:ℂ)*G s*Zx) domain:=
    (((a.mul_const (Ey-2*(μ:ℂ)*(c:ℂ)*Zy)).sub (k.mul_const (Ex-2*(μ:ℂ)*(c:ℂ)*Zx))).add
      (M.mul_const Zy)).sub (N.mul_const Zx)
  let ex:=normElectric μ c Ex Zx
  let ey:=normElectric μ c Ey Zy
  have TX:ContinuousOn (fun s=>4*(μ:ℂ)*((c:ℂ)*s*ex-(c:ℂ)*(b:ℂ)*(μ:ℂ)*Zy+(b:ℂ)*G s*ey)) domain:=
    ((((S.const_mul (c:ℂ)).mul_const ex).sub (continuousOn_const : ContinuousOn (fun _ : ℂ=> (c:ℂ)*(b:ℂ)*(μ:ℂ)*Zy) domain)).add ((g.const_mul (b:ℂ)).mul_const ey)).const_mul (4*(μ:ℂ))
  have TY:ContinuousOn (fun s=>4*(μ:ℂ)*(-(b:ℂ)*G s*ex+(c:ℂ)*s*ey+(c:ℂ)*(b:ℂ)*(μ:ℂ)*Zx)) domain:=
    ((((g.const_mul (-(b:ℂ))).mul_const ex).add ((S.const_mul (c:ℂ)).mul_const ey)).add
      (continuousOn_const : ContinuousOn (fun _ : ℂ=> (c:ℂ)*(b:ℂ)*(μ:ℂ)*Zx) domain)).const_mul (4*(μ:ℂ))
  exact ⟨J.div d nz,K.div d nz,(TX.div d nz).add (energy.mul_const Zx),(TY.div d nz).add (energy.mul_const Zy)⟩

theorem transport_curves_closed {domain:Set ℂ} {G Iq:ℂ→ℂ}
    (g:ContinuousOn G domain) (h:ContinuousOn Iq domain)
    (μ c b:ℝ) (nz:∀s∈domain,denom c b s (G s)≠0) (Ex Ey Zx Zy:ℂ):
    ContinuousOn (fun s=>transportJX μ c b s (G s) Ex Ey Zx Zy) domain∧
    ContinuousOn (fun s=>transportJY μ c b s (G s) Ex Ey Zx Zy) domain∧
    ContinuousOn (fun s=>transportQX μ c b s (G s) (Iq s) Ex Ey Zx Zy) domain∧
    ContinuousOn (fun s=>transportQY μ c b s (G s) (Iq s) Ex Ey Zx Zy) domain:=by
  obtain ⟨J,K,P,Q⟩:=raw_curves_closed g h μ c b nz Ex Ey Zx Zy
  exact ⟨J.sub continuousOn_const,K.add continuousOn_const,
    ((P.sub (J.const_mul _)).sub continuousOn_const).sub continuousOn_const,
    ((Q.sub (K.const_mul _)).add continuousOn_const).add continuousOn_const⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.ThermalAC
