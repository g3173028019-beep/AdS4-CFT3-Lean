import AdS4CFT3.PlanarComplexOperators
import AdS4CFT3.PlanarAnalyticResolvent
import AdS4CFT3.PlanarKubo
/-! # Holomorphic full-dimensional bulk resolvent and holographic boundary quotient -/
noncomputable section
namespace AdS4CFT3.Planar.ComplexMode
open Complex Filter Set DC
open scoped Topology
def sys{a:ℝ}(ha:0≤a)(ht:a<3):ℂ→EndRad:=Banach.system (bulk ha ht)
def sol{a:ℝ}(ha:0≤a)(ht:a<3):ℂ→Space:=Banach.inverseMode (bulk ha ht) 1
def current{a:ℝ}(ha:0≤a)(ht:a<3):ℂ→ℂ:=Banach.flux (bulk ha ht) (UV ha ht) 1
def src{a:ℝ}(ha:0≤a)(ht:a<3)(z:ℂ):ℂ:=(sol ha ht z) (clip 0)
def reg{a:ℝ}(ha:0≤a)(ht:a<3)(z:ℂ):ℂ:=1+2*current ha ht z/src ha ht z
@[simp] lemma sol_zero{a:ℝ}(ha:0≤a)(ht:a<3):sol ha ht 0=1:=Banach.inverse0 .. 
@[simp] lemma src_zero{a:ℝ}(ha:0≤a)(ht:a<3):src ha ht 0=1:=by simp [src]
lemma solAna{a:ℝ}(ha:0≤a)(ht:a<3):AnalyticAt ℂ (sol ha ht) 0:=Banach.invAna (bulkAna ha ht) 1
lemma currentAna{a:ℝ}(ha:0≤a)(ht:a<3):AnalyticAt ℂ (current ha ht) 0:=Banach.fluxAna (bulkAna ha ht) (uvAna ha ht) 1
lemma srcAna{a:ℝ}(ha:0≤a)(ht:a<3):AnalyticAt ℂ (src ha ht) 0:=
  ((ContinuousMap.evalCLM ℂ (clip 0) : Space→L[ℂ]ℂ).analyticAt _).comp (solAna ha ht)
theorem reg_holomorphic{a:ℝ}(ha:0≤a)(ht:a<3):AnalyticAt ℂ (reg ha ht) 0:=
  analyticAt_const.fun_add ((analyticAt_const.fun_mul (currentAna ha ht)).fun_div (srcAna ha ht) (by simp))
lemma resolvent_eq{a:ℝ}(ha:0≤a)(ht:a<3):∀ᶠ z:ℂ in 𝓝 0,sys ha ht z (sol ha ht z)=1:=
  Banach.solves (bulkAna ha ht) 1
end AdS4CFT3.Planar.ComplexMode
