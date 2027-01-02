(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import MainExport. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Mem Cells Step Frame Arr InitMem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ARep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ASec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AHeapP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ALayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pBase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pStk. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pFldC. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pShd. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pKb.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pSym. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pRep1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pRep2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pRep4. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pRep5. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pLay.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pExit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

Section JSECH.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  Variable U : list (list Z).

  Lemma jh_asec_inst : ASec.asec_inst (jL (bv_unsigned (en_sp en)) V U) m.
  Proof using J.
    unfold ASec.asec_inst, ABase.al_ptr_array, jL. cbn [ABase.al_V]. rewrite jV_239.
    repeat (match goal with |- _ /\ _ => split end).
    - jsym1 en inp w V m mo J.
    - let z := eval vm_compute in (kval (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d__ZN6__asanL8instanceE + 0x80) 1)
        in exists (Z_to_bv 8 z). jauto en inp w V m mo J.
    - exists (kbytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d__ZN6__asanL8instanceE + 0x88) 32).
      change 32%nat with (length (kbytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d__ZN6__asanL8instanceE + 0x88) 32)) at 1.
      jauto en inp w V m mo J.
    - exists (repeat (Z_to_bv 8 0) 512).
      change (Z.to_nat 512) with (length (repeat (Z_to_bv 8 0) 512)) at 1.
      apply (j_img_cells en inp w V m mo J);
        [ vm_compute; reflexivity | vm_compute; reflexivity | cbn; repeat split; exact I
        | vm_compute; reflexivity | vm_compute; intro; discriminate | vm_compute; intro; discriminate ].
    - pose proof (j_find en inp w V m mo J
                    (MRo (ZLit (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d__ZN6__asanL8instanceE + 0x2a9)) 3 (ZLit 0))
                    ltac:(vm_compute; reflexivity)) as H.
      cbn [mfact_ok zv] in H.
      apply (rw_cells_recast asegs m _ [CB 3 (word_to_le_bytes 3 (Z_to_bv 64 0))]).
      + change 3%nat with (length (word_to_le_bytes 3 (Z_to_bv 64 0))) at 1.
        apply ro_rw_cells; [exact H | vm_compute; reflexivity].
      + cbn; repeat split; exact I.
      + vm_compute. reflexivity.
      + reflexivity.
    - exists (kbytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d__ZN6__asanL8instanceE + 0x2c0) 16).
      change 16%nat with (length (kbytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d__ZN6__asanL8instanceE + 0x2c0) 16)) at 1.
      jauto en inp w V m mo J.
  Qed.
End JSECH.
