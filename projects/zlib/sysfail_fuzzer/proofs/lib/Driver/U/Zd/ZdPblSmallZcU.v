(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState DeflateInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdPblSmallU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdDeflSplitR0ZcU ZdC1U.
Local Open Scope Z_scope.

Theorem pbl_small0_ZcU : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdC1U.pbl_small0_stmtZc.
Proof.
  intros m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD G0 DW DI0 HW _ AD BSL IBV.
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeflSplitR0ZcU.dfacts_g0R m L HA pv z ds ds' S p gh gzh inb out_cap flush
           SR DQ SA BYR IL OC FL HD G0 DW DI0 HW
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdPblSmallU.DI_pbl512 ds DI0) AD BSL IBV).
Qed.
