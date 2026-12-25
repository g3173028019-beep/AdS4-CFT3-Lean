import AdS4CFT3.MellinEvenKKDescendantKinematics
namespace AdS4CFT3.MellinEvenKKLowCoefficients
open MellinEvenKKDescendantKinematics
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
theorem raw₆ : raw 2 0=(-16549888000:ℚ)/14553 ∧ raw 2 2=1634467840/4719:=by decide +kernel
def data : ℕ→ℕ→ℚ
  | 0,0=>1310720/3
  | 0,1=>385875968/3
  | 1,0=> -2181038080/11
  | 1,1=>142807662592/15
  | 2,0=> -2327201185792/195
  | 2,1=>3607772528640/17
  | 3,0=> -78882443100160/323
  | 3,1=>1099511627776000/437
  | _,_=>0
def check (m i:ℕ):Prop:=raw m (2*i)=lead m (2*i)*data m i+
    ∑t∈Finset.range m,(data t 0*sub t m 0 (2*i)+data t 1*sub t m 2 (2*i))
instance (m i:ℕ):Decidable (check m i):=inferInstanceAs (Decidable (_=_))
theorem row00 : check 0 0:=by decide +kernel
theorem row01 : check 0 1:=by decide +kernel
theorem row10 : check 1 0:=by decide +kernel
theorem row11 : check 1 1:=by decide +kernel
theorem row20 : check 2 0:=by decide +kernel
theorem row21 : check 2 1:=by decide +kernel
theorem row30 : check 3 0:=by decide +kernel
theorem row31 : check 3 1:=by decide +kernel
#print axioms row31
end AdS4CFT3.MellinEvenKKLowCoefficients
