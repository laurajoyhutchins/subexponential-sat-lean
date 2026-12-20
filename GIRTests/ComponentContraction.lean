import GIR.Counting.ComponentContraction
import GIRTests.ContractionFixture

namespace GIRTests.ComponentContraction
open GIR.Algebra GIR.Algebra.OwnershipQuotient GIR.Counting

-- Forgotten coordinates still need to exist, and suffixes are immaterial.
example : componentKey 1 [false,true] [9,1,0,7] = some [1,0] := by decide
example : componentKey 1 [false,true] [9,1] = none := by decide
example : componentKey 1 [true,false] [2,0,0] = none := by decide
example : ownedSum 1 2 [([2,5,1],-7),([1,5,1],9),([2,5],10),([3,3,0,1],4)] = -3 := by decide
example : alternating (fun bs => componentRead 1 bs
    [([2,5,1],-7),([1,5,1],9),([2,5],10),([3,3,0,1],4)]) 2 = -3 := by decide

#eval GIRTests.ContractionFixture.run "persistent components"
  schemeContractComponents countWithSchemeComponents

end GIRTests.ComponentContraction
