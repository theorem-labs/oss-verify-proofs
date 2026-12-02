(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState DeflateInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeflInvGU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdPblSmallU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdDeflSplitRP ZdDeflUnionP ZdDeflSplitR0ZcP ZdC1P.
Local Open Scope Z_scope.

Theorem pbl_small0_P : ZdDeflUnionP.pbl_small0_stmtP.
Proof.
  intros m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD G0 DW DI0 HW _ AD BSL IBV.
  exact (ZdDeflSplitRP.dfacts_g0RP m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD G0
           DW DI0 HW (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdPblSmallU.DI_pbl512 ds DI0) AD BSL IBV).
Qed.

Theorem pbl_smallG_P : ZdDeflUnionP.pbl_smallG_stmtP.
Proof.
  intros m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD G1 DG W HW _ AD BY.
  exact (ZdDeflSplitRP.dfacts_gnRP m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD G1
           DG W HW (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdPblSmallU.DIG_pbl512 ds DG) AD BY).
Qed.

Theorem pbl_small0_ZcP : ZdC1P.pbl_small0_stmtZcP.
Proof.
  intros m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD G0 DW DI0 HW _ AD BSL IBV.
  exact (ZdDeflSplitR0ZcP.dfacts_g0RP m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD G0
           DW DI0 HW (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdPblSmallU.DI_pbl512 ds DI0) AD BSL IBV).
Qed.
