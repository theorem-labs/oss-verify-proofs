(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require HdNewT.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtRepP ZtRepLawsP.

Print Assumptions OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdNewT.HDNEW_T.
Print Assumptions OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdNewT.SREP_HAX_T.
Print Assumptions OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdNewT.HDUPD_T.
Print Assumptions OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdNewT.TREP_FP_T.
Print Assumptions OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdNewT.SLOTW_T.
Print Assumptions OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdNewT.IHDRP_T.
Print Assumptions OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdNewT.TREP_FRAME_T.
Print Assumptions OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdNewT.LR_SLOT_DEFHDR_ZS_lawS.
Print Assumptions OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdNewT.LR_SLOT_INFHDR_ZS_lawS.
About OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdNewT.LR_SLOT_DEFHDR_ZS_lawS.
About OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdNewT.LR_SLOT_INFHDR_ZS_lawS.
About OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdNewT.TREP_FRAME_T.
About OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdNewT.IHDRP_T.

Lemma TREP_FP_T_inst : HdNewT.TREP_FP_T ZtRepP.trep ZtRepP.tfp.
Proof. exact ZtRepLawsP.trep_fp_ok. Qed.
Print Assumptions TREP_FP_T_inst.

Lemma TREP_FRAME_T_inst : HdNewT.TREP_FRAME_T ZtRepP.trep ZtRepP.tfp.
Proof. exact ZtRepLawsP.trep_frame_ok. Qed.
Print Assumptions TREP_FRAME_T_inst.

Lemma SLOTW_T_inst {rc : runConstT} : forall srep_def srep_inf,
  HdNewT.SLOTW_T (LibRepP.librepP srep_def srep_inf ZtRepP.trep ZtRepP.tfp).
Proof.
  intros srep_def srep_inf m d ps LA LBL s LB blk m' (HA & LX) HP H0 H16.
  exact (proj2 (LibRepP.lux_fresh srep_def srep_inf ZtRepP.trep ZtRepP.tfp ZtRepLawsP.trep_fp_ok ZtRepLawsP.trep_arena_ok
                  m d ps LA LBL HA s LB blk m' LX HP H0 H16)).
Qed.
