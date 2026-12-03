(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD ZLogFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksSFacts.                                     
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

                                          
Lemma zlc2_den_frees : forall l, frees_only l -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny l = false.
Proof.
  intros l H. induction H as [|e l He _ IH]; [reflexivity|].
  destruct e; cbn in He |- *; [contradiction| contradiction| exact IH].
Qed.

Section D.
  Context {ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).

                                                               
  Lemma zlc2_zlogD_sdb : forall {A} (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) (d : DS) bs,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog req garb m (sd_blocks d bs) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog req garb m d.
  Proof. intros A req garb m d bs. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog. destruct d; reflexivity. Qed.

                                                                    
  Lemma zlc2_compress2_den : forall (d : DS) dl inb lvl,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog req_zc G0 (fun hk => compress2_m hk dl inb lvl) d)
    = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog req_zc G0
        (fun hk => deflateInit2_m hk (mkZCall [] 0 zstrm0) lvl Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL Z_DEFAULT_STRATEGY) d).
  Proof.
    intros d dl inb lvl. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog. cbv beta. unfold compress2_m.
    destruct (deflateInit2_m (hooksD req_zc G0) (mkZCall [] 0 zstrm0) lvl Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL Z_DEFAULT_STRATEGY
                (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])) as [[[os r] g1]| bs k| c| k] eqn:EI;
      [| unfold sbind; rewrite EI; reflexivity| unfold sbind; rewrite EI; reflexivity| unfold sbind; rewrite EI; reflexivity].
    rewrite (sbind_run _ _ _ _ _ EI). cbv beta iota zeta.
    destruct os as [s|]; [| reflexivity].
    match goal with |- context [deflateEnd_m _ ?S ?ZC] =>
      destruct (deflateEnd_log req_zc G0 S ZC g1) as [r' ER] end.
    rewrite (sbind_run _ _ _ _ _ ER). cbv beta iota.
    destruct (deflateStateCheck _); [reflexivity|]. unfold sret. cbv beta iota. cbn [zg_log].
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.has_deny_app, (zlc2_den_frees _ (dend_frees_only _)). reflexivity.
  Qed.

                                                      
  Lemma zlc2_compress_den : forall (d : DS) dl inb,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog req_zc G0 (fun hk => compress_m hk dl inb) d)
    = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog req_zc G0
        (fun hk => deflateInit2_m hk (mkZCall [] 0 zstrm0) Z_DEFAULT_COMPRESSION Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL Z_DEFAULT_STRATEGY) d).
  Proof. intros d dl inb. unfold compress_m. apply zlc2_compress2_den. Qed.
End D.
