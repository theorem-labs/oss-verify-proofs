(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzDeflCallSU GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzDeflCallPfU GzDeflResetPfU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdLib3DU ZdC1U ZdRdiProjU ZdRdiBsU ZdPblSmallZcU ZdRdiDeflU
  ZdRows14U ZdRdiPostTPU ZdRdiRkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiPostU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Ck Require CkLibDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.

Section GzDeflInstU.
  Context {rc : runConstT}.

   
  Lemma inst_h_deflU : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflCallSU.gz_deflate_stmtU rc
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC.
  Proof.
    exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.GzDeflCallPfU.gz_deflate_stmtU_ok rc
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdLib3DU.SAFEU3
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdLib3DU.DRGU3
             (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdC1U.dfacts0_zc
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRdiProjU.mi0_zc
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRdiBsU.bslibv0_zc
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdPblSmallZcU.pbl_small0_ZcU)
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRdiDeflU.rdi_deflate_ok).
  Qed.

   
  Lemma inst_h_drstU : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflCallSU.gz_deflateReset_stmtU rc
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC.
  Proof.
    exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.GzDeflResetPfU.gz_deflateReset_stmtU_ok rc
             (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRdiPostTPU.rdi_tune
               (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiPostU.rdi_sethdr
                 (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRdiRkU.rdi_resetkeep
                   (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRdiRkU.rdi_reset
                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRdiPostTPU.rdi_prime))))
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRows14U.deq_reset14_ok
             (fun F fc => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Ck.CkLibDU.ck_libDU_all
                            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkFP F fc))).
  Qed.
End GzDeflInstU.
