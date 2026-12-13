import Fujii.SharpnessCatalogSigns0166To0197
import Fujii.SharpnessCatalogSigns0198To0229
import Fujii.SharpnessCatalogSigns0230To0261
import Fujii.SharpnessCatalogSigns0262To0293
import Fujii.SharpnessCatalogSigns0294To0325
import Fujii.SharpnessCatalogSigns0326To0357
import Fujii.SharpnessCatalogSigns0358To0389
import Fujii.SharpnessCatalogSigns0390To0421
import Fujii.SharpnessCatalogSigns0422To0453
import Fujii.SharpnessCatalogSigns0454To0485
import Fujii.SharpnessCatalogSigns0486To0517
import Fujii.SharpnessCatalogSigns0518To0549
import Fujii.SharpnessCatalogSigns0550To0581
import Fujii.SharpnessCatalogSigns0582To0613
import Fujii.SharpnessCatalogSigns0614To0645
import Fujii.SharpnessCatalogSigns0646To0677
import Fujii.SharpnessCatalogSigns0678To0709
import Fujii.SharpnessCatalogSigns0710To0741
import Fujii.SharpnessCatalogSigns0742To0773
import Fujii.SharpnessCatalogSigns0774To0805
import Fujii.SharpnessCatalogSigns0806To0837
import Fujii.SharpnessCatalogSigns0838To0869
import Fujii.SharpnessCatalogSigns0870To0901
import Fujii.SharpnessCatalogSigns0902To0933
import Fujii.SharpnessCatalogSigns0934To0965
import Fujii.SharpnessCatalogSigns0966To0997
import Fujii.SharpnessCatalogSigns0998To1000

namespace Fujii.SharpnessFine.PairBounds

attribute [local irreducible] SignSpan

/-- Both original endpoints have opposite strict signs in rows 166 through 1000. -/
theorem catalogSigns_low : SignSpan 165 1000 :=
  (@SignSpan.join 165 581 1000
    (@SignSpan.join 165 357 581
    (@SignSpan.join 165 261 357
    (@SignSpan.join 165 197 261
    catalogSigns_0166_0197
    (@SignSpan.join 197 229 261
    catalogSigns_0198_0229
    catalogSigns_0230_0261))
    (@SignSpan.join 261 293 357
    catalogSigns_0262_0293
    (@SignSpan.join 293 325 357
    catalogSigns_0294_0325
    catalogSigns_0326_0357)))
    (@SignSpan.join 357 453 581
    (@SignSpan.join 357 389 453
    catalogSigns_0358_0389
    (@SignSpan.join 389 421 453
    catalogSigns_0390_0421
    catalogSigns_0422_0453))
    (@SignSpan.join 453 517 581
    (@SignSpan.join 453 485 517
    catalogSigns_0454_0485
    catalogSigns_0486_0517)
    (@SignSpan.join 517 549 581
    catalogSigns_0518_0549
    catalogSigns_0550_0581))))
    (@SignSpan.join 581 805 1000
    (@SignSpan.join 581 677 805
    (@SignSpan.join 581 613 677
    catalogSigns_0582_0613
    (@SignSpan.join 613 645 677
    catalogSigns_0614_0645
    catalogSigns_0646_0677))
    (@SignSpan.join 677 741 805
    (@SignSpan.join 677 709 741
    catalogSigns_0678_0709
    catalogSigns_0710_0741)
    (@SignSpan.join 741 773 805
    catalogSigns_0742_0773
    catalogSigns_0774_0805)))
    (@SignSpan.join 805 901 1000
    (@SignSpan.join 805 837 901
    catalogSigns_0806_0837
    (@SignSpan.join 837 869 901
    catalogSigns_0838_0869
    catalogSigns_0870_0901))
    (@SignSpan.join 901 965 1000
    (@SignSpan.join 901 933 965
    catalogSigns_0902_0933
    catalogSigns_0934_0965)
    (@SignSpan.join 965 997 1000
    catalogSigns_0966_0997
    catalogSigns_0998_1000)))))

end Fujii.SharpnessFine.PairBounds
