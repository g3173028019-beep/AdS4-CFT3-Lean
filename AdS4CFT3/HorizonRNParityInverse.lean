import AdS4CFT3.HorizonRNJointGreen
/-! # Resolvent on the ramified spectral quotient, without square roots
For (I-A-tB)Y=e, construct analytic even/odd fields directly in the
physical coordinates (η=t²,z). The unipotent center is solved, not
assumed away. This avoids any multivalued numerical eigenvectors. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hor.RN.Parity
open JointGreen
abbrev C2:=ℂ × ℂ
variable {B:Type*}[NormedAddCommGroup B][NormedSpace ℂ B][CompleteSpace B]
local notation "EndB" => (B→L[ℂ]B)
def base(A:C2→EndB)(p:C2):EndB:=1-A p
def T(A R:C2→EndB)(p:C2):EndB:=(Ring.inverse (base A p)).comp (R p)
def schur(A R:C2→EndB)(p:C2):EndB:=base A p-p.1 • (R p).comp (T A R p)
def even(A R:C2→EndB)(e:B)(p:C2):B:=(Ring.inverse (schur A R p)) e
def odd(A R:C2→EndB)(e:B)(p:C2):B:=T A R p (even A R e p)
lemma b0{A:C2→EndB}(a0:A 0=0):base A 0=1:=by simp[base,a0]
lemma s0{A:C2→EndB}(a0:A 0=0)(R:C2→EndB):schur A R 0=1:=by simp[schur,b0 a0]
lemma invA{V:C2→EndB}(va:AnalyticAt ℂ V 0)(v0:V 0=1):AnalyticAt ℂ (fun p=>Ring.inverse (V p)) 0:=by
 have e:AnalyticAt ℂ Ring.inverse (V 0):=by rw[v0];exact analyticAt_inverse (𝕜:=ℂ) (1:EndBˣ)
 exact e.comp va
lemma unitV{V:C2→EndB}(va:AnalyticAt ℂ V 0)(v0:V 0=1):∀ᶠp in 𝓝 (0:C2),IsUnit (V p):=by
 apply va.continuousAt.preimage_mem_nhds ((show IsOpen {y:EndB|IsUnit y} from Units.isOpen).mem_nhds _)
 change IsUnit (V 0);rw[v0];exact isUnit_one
lemma bA{A:C2→EndB}(aA:AnalyticAt ℂ A 0):AnalyticAt ℂ (base A) 0:=analyticAt_const.fun_sub aA
lemma tA{A R:C2→EndB}(aA:AnalyticAt ℂ A 0)(a0:A 0=0)(ra:AnalyticAt ℂ R 0):AnalyticAt ℂ (T A R) 0:=
 compA (invA (bA aA) (b0 a0)) ra
lemma sA{A R:C2→EndB}(aA:AnalyticAt ℂ A 0)(a0:A 0=0)(ra:AnalyticAt ℂ R 0):AnalyticAt ℂ (schur A R) 0:=
 (bA aA).fun_sub (analyticAt_fst.fun_smul (compA ra (tA aA a0 ra)))
theorem evenA{A R:C2→EndB}(aA:AnalyticAt ℂ A 0)(a0:A 0=0)(ra:AnalyticAt ℂ R 0)(e:B):AnalyticAt ℂ (even A R e) 0:=
 appA (invA (sA aA a0 ra) (s0 a0 R)) analyticAt_const
theorem oddA{A R:C2→EndB}(aA:AnalyticAt ℂ A 0)(a0:A 0=0)(ra:AnalyticAt ℂ R 0)(e:B):AnalyticAt ℂ (odd A R e) 0:=
 appA (tA aA a0 ra) (evenA aA a0 ra e)
lemma residue{A R:C2→EndB}(a0:A 0=0)(e:B):even A R e 0=e ∧ odd A R e 0=R 0 e:=by
 simp[even,odd,T,b0 a0,s0 a0]
theorem equations{A R:C2→EndB}(aA:AnalyticAt ℂ A 0)(a0:A 0=0)(ra:AnalyticAt ℂ R 0)(e:B):
 ∀ᶠp in 𝓝 (0:C2), let Y:=even A R e p;let Z:=odd A R e p
 Y-A p Y-p.1 • R p Z=e ∧ Z-A p Z=R p Y:=by
 filter_upwards[unitV (bA aA) (b0 a0),unitV (sA aA a0 ra) (s0 a0 R)] with p bp sp
 dsimp only
 constructor
 · change (schur A R p*Ring.inverse (schur A R p)) e=e
   rw[Ring.mul_inverse_cancel _ sp];rfl
 · change (base A p*Ring.inverse (base A p)) ((R p) (even A R e p))=_
   rw[Ring.mul_inverse_cancel _ bp];rfl
lemma collapse{A R:EndB}{Y Z e:B}{t:ℂ}(hy:Y-A Y-t^2 • R Z=e)(hz:Z-A Z=R Y):
 (Y+t • Z)-(A+t • R) (Y+t • Z)=e:=by
 change _-(A (Y+t • Z)+t • R (Y+t • Z))=_
 rw[map_add,map_add,map_smul,map_smul,smul_add,smul_smul,←pow_two]
 calc _=(Y-A Y-t^2 • R Z)+t • ((Z-A Z)-R Y):=by module
      _=e:=by rw[hy,hz,sub_self,smul_zero,add_zero]
end AdS4CFT3.Planar.Hor.RN.Parity

