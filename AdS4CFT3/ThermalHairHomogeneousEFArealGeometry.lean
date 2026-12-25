import AdS4CFT3.ThermalHairHomogeneousEFOrbitGeometry

/-! Actual EF warped four-dimensional connection and orbit Ricci. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Finset

def efMetric4 (r:ℝ) (J:EFOrbitJet):Coord→Coord→ℝ
  | .inl a,.inl b=>efOrbitMetric J a b
  | .inr i,.inr j=>r^2*diagonal i j
  | _,_=>0

def efInverse4 (r:ℝ) (J:EFOrbitJet):Coord→Coord→ℝ
  | .inl a,.inl b=>efOrbitInverse J a b
  | .inr i,.inr j=>diagonal i j/r^2
  | _,_=>0

def efPartial4 (r:ℝ) (J:EFOrbitJet):Coord→Coord→Coord→ℝ
  | .inl k,.inl a,.inl b=>efOrbitPartial J k a b
  | .inl k,.inr i,.inr j=>(if k=1 then 2*r else 0)*diagonal i j
  | _,_,_=>0

def efConnection4 (r:ℝ) (J:EFOrbitJet) (c a b:Coord):ℝ:=
  ∑ e:Coord,efInverse4 r J c e/2*(efPartial4 r J a b e+
    efPartial4 r J b a e-efPartial4 r J e a b)

def efWarpedConnection (r:ℝ) (J:EFOrbitJet):Coord→Coord→Coord→ℝ
  | .inl c,.inl a,.inl b=>efOrbitConn J c a b
  | .inl c,.inr i,.inr j=> -r*efOrbitInverse J c 1*diagonal i j
  | .inr i,.inl a,.inr j=>if a=1 then diagonal i j/r else 0
  | .inr i,.inr j,.inl a=>if a=1 then diagonal i j/r else 0
  | _,_,_=>0

theorem exact_EF_four_dimensional_connection (r:ℝ) (rn:r≠0)
    (J:EFOrbitJet) (bn:J.B≠0) (c a b:Coord):
    efConnection4 r J c a b=efWarpedConnection r J c a b:=by
  cases c with
  | inl c =>
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        simpa [efConnection4,efInverse4,efPartial4,efWarpedConnection,Fintype.sum_sum_type,efOrbitKoszul] using
          exact_EF_orbit_connection J bn c a b
      | inr b => simp [efConnection4,efInverse4,efPartial4,efWarpedConnection,Fintype.sum_sum_type]
    | inr a =>
      cases b with
      | inl b => simp [efConnection4,efInverse4,efPartial4,efWarpedConnection,Fintype.sum_sum_type]
      | inr b =>
        fin_cases c <;> simp [efConnection4,efInverse4,efPartial4,efWarpedConnection,
          Fintype.sum_sum_type,Fin.sum_univ_two,efOrbitInverse] <;> ring
  | inr c =>
    cases a with
    | inl a =>
      cases b with
      | inl b => simp [efConnection4,efInverse4,efPartial4,efWarpedConnection,Fintype.sum_sum_type]
      | inr b =>
        fin_cases a <;> fin_cases b <;> fin_cases c <;>
          simp [efConnection4,efInverse4,efPartial4,efWarpedConnection,
            Fintype.sum_sum_type,Fin.sum_univ_two,diagonal] <;> field_simp [rn] <;> ring
    | inr a =>
      cases b with
      | inl b =>
        fin_cases b <;> fin_cases a <;> fin_cases c <;>
          simp [efConnection4,efInverse4,efPartial4,efWarpedConnection,
            Fintype.sum_sum_type,Fin.sum_univ_two,diagonal] <;> field_simp [rn] <;> ring
      | inr b => simp [efConnection4,efInverse4,efPartial4,efWarpedConnection,Fintype.sum_sum_type]

def efOrbitProducts4 (r:ℝ) (J:EFOrbitJet) (a b:Orbit):ℝ:=
  ∑ c:Coord,∑ e:Coord,
    (efWarpedConnection r J c c e*efWarpedConnection r J e (.inl a) (.inl b)-
    efWarpedConnection r J c (.inl b) e*efWarpedConnection r J e (.inl a) c)

def efOrbitProducts2 (J:EFOrbitJet) (a b:Orbit):ℝ:=
  ∑ c:Orbit,∑ e:Orbit,
    (efOrbitConn J c c e*efOrbitConn J e a b-efOrbitConn J c b e*efOrbitConn J e a c)

theorem actual_EF_warp_orbit_products (r:ℝ) (rn:r≠0) (J:EFOrbitJet) (a b:Orbit):
    efOrbitProducts4 r J a b=efOrbitProducts2 J a b+
      2*efOrbitConn J 1 a b/r-(if a=1∧b=1 then 2/r^2 else 0):=by
  fin_cases a <;> fin_cases b <;>
    simp [efOrbitProducts4,efOrbitProducts2,Fintype.sum_sum_type,Fin.sum_univ_two,
      efWarpedConnection,diagonal] <;> field_simp [rn] <;> ring

def efArealRicciOrbit (r:ℝ) (J:EFOrbitJet) (a b:Orbit):ℝ:=
  (∑ c:Orbit,(efOrbitConnD J c c a b-efOrbitConnD J b c a c))+
    warpTraceDerivative r a b+efOrbitProducts4 r J a b

theorem exact_EF_actual_orbit_Ricci (r:ℝ) (rn:r≠0) (J:EFOrbitJet) (a b:Orbit):
    efArealRicciOrbit r J a b=efOrbitRicci J a b+2*efOrbitConn J 1 a b/r:=by
  rw [efArealRicciOrbit,actual_EF_warp_orbit_products r rn,efOrbitRicci]
  unfold warpTraceDerivative efOrbitProducts2
  ring

theorem actual_EF_DF_orbit_Ricci_readouts {r D F Dv Dr Fv Fr:ℝ}
    (rn:r≠0) (dn:D≠0) (J:EFOrbitJet)
    (a:J.A= -D^2*F) (b:J.B=D)
    (av:J.dA 0= -2*D*Dv*F-D^2*Fv) (ar:J.dA 1= -2*D*Dr*F-D^2*Fr)
    (bv:J.dB 0=Dv) (br:J.dB 1=Dr)
    (sa:J.ddA 0 1=J.ddA 1 0) (sb:J.ddB 0 1=J.ddB 1 0):
    efArealRicciOrbit r J 1 1=2*Dr/(r*D)∧
      efArealRicciOrbit r J 0 0/D+F*efArealRicciOrbit r J 1 0= -Fv/r:=by
  have bn:J.B≠0:=b ▸ dn
  constructor
  · rw [exact_EF_actual_orbit_Ricci r rn,exact_EF_orbit_Ricci_rr J bn]
    simp [efOrbitConn,efConnNumerator,efConnDenominator,b,br]
    field_simp [rn,dn] <;> ring
  · rw [exact_EF_actual_orbit_Ricci r rn,exact_EF_actual_orbit_Ricci r rn]
    have C:=exact_EF_orbit_Ricci_mixed J bn sa sb
    rw [a,b] at C
    simp [efOrbitConn,efConnNumerator,efConnDenominator,a,b,av,ar,bv,br]
    linear_combination (norm:=field_simp [rn,dn] <;> ring) C

#print axioms exact_EF_four_dimensional_connection
#print axioms actual_EF_DF_orbit_Ricci_readouts
end AdS4CFT3.Scalar.Thermal.Homogeneous
