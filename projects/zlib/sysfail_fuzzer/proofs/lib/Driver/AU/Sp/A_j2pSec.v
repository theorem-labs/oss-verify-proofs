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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pSh0. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pExit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_j2pSecH. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_j2pSecZ.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

Section JSEC.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  Hypothesis HAT : ATOP = bv_unsigned (en_sp en) - 8388608.
  Variable U : list (list Z).
  Hypothesis HU : (length U <= 4096)%nat.

  Lemma j_ashz : ASec.ashz (jL (bv_unsigned (en_sp en)) V U) [] m.
  Proof. exact (A_j2pSecZ.jh_ashz en inp w V m mo J HAT U). Qed.

  Lemma j_asec_inst : ASec.asec_inst (jL (bv_unsigned (en_sp en)) V U) m.
  Proof. exact (A_j2pSecH.jh_asec_inst en inp w V m mo J U). Qed.

  Lemma j_asec : ASec.ASEC_of (jL (bv_unsigned (en_sp en)) V U) (jst (jL (bv_unsigned (en_sp en)) V U)) jX m.
  Proof.
    pose proof (j_space_rng en inp w V m mo J U) as (S1 & S2).
    pose proof (j_space_ok en inp w V m mo J HAT U) as (SAL & S3 & S4).
    unfold ASec.ASEC_of. replace (AHeapP.sec_chunks_of (jst (jL (bv_unsigned (en_sp en)) V U))) with (@nil achunk)
      by reflexivity.
    unfold ASec.ASECc. repeat (match goal with |- _ /\ _ => split end).
    - unfold ASec.asec_wf, jst, ainit. cbn [a_ptr_array a_nres a_nsec length Z.of_nat].
      repeat (match goal with |- _ /\ _ => split end); try reflexivity; try lia.
      + exact (j_alayout_ok en inp w V m mo J HAT U HU).
      + constructor.
      + exact ASec.sec_disjoint_nil.
    - exists []. unfold jst, ainit. cbn [a_nsec a_nres map]. repeat (match goal with |- _ /\ _ => split end).
      + constructor.
      + unfold u64arr. cbn [u64s length]. jpvar V J 226%nat P.
        unfold ABase.al_ptr_array, jL. cbn [ABase.al_V]. unfold jV. cbn [Nat.eqb]. split.
        * apply bytes_at_nil. lia.
        * unfold wr_at. cbn [Z.of_nat]. split; [lia|]. split; [lia|]. intros i Hi. exfalso. lia.
      + exists []. apply rw_cells_nil0; [reflexivity|]. jpvar V J 226%nat P.
        unfold ABase.al_ptr_array, jL. cbn [ABase.al_V]. unfold jV. cbn [Nat.eqb]. lia.
      + intros i ch H. destruct i; discriminate H.
    - exact j_asec_inst.
    - unfold ASec.aprim0, K_REGION. change (2 ^ 32) with 4294967296. unfold shlen.
      rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      apply (j_azero_space en inp w V m mo J HAT U); [lia | unfold K_ALIGN in SAL; Z.div_mod_to_equations; lia
                                                    | Z.div_mod_to_equations; lia
                                                    | unfold K_SPACE_SIZE; Z.div_mod_to_equations; lia].
    - exact j_ashz.
  Qed.
End JSEC.
