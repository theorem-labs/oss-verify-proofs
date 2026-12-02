(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Mem Bytes InitMem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS DUSImg RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDpostSeqP.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import SysStep PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP RMallocRep RDriver_iface SchedRepSU ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
Open Scope Z_scope.

Section GzRpresLawsU.
  Context {rc : runConstT}.

  Lemma gz_rpres_trans_U : GzDpostSeqP.GZ_RPRES_TRANS USpPres.rpres.
  Proof. exact USpPres.rpres_trans. Qed.

  Lemma gz_rpres_weaken_U : GzDpostSeqP.GZ_RPRES_WEAKEN USpPres.rpres.
  Proof. exact USpPres.rpres_weaken. Qed.

  Lemma gz_rpres_list_U : GzDpostSeqP.GZ_RPRES_LIST USpPres.rpres.
  Proof.
    intros LB LB' SP X m m' H HL a Ha HC NX. apply H; [exact Ha| | exact NX].
    unfold RMalloc_iface.rclient_addr in *.
    destruct HC as [HC|[HC|(b & Hb & Hr)]]; [left; exact HC| right; left; exact HC|].
    destruct (HL b Hb) as [Hb'|Hc]; [right; right; exists b; split; [exact Hb'| exact Hr]|].
    exfalso. apply NX. exact (Hc a Hr).
  Qed.

   
  Lemma gz_rpres_xU : @GzCallP.GZ_RPRES_X rc DUSImg.psegsUS USpPres.rpres.
  Proof.
    unfold GzCallP.GZ_RPRES_X, USpPres.rpres.
    intros LB lo sp X m m' AL HB WM UN a Ha CL NX.
    pose proof (@ATOP_lo rc) as AT.
    split.
    - rewrite UN; [reflexivity| |].
      + rewrite wa_unsigned by lia.
        destruct CL as [H|[(H12 & _)|(b & Hb & B12)]].
        * lia.
        * lia.
        * pose proof (HB b Hb). lia.
      + rewrite wa_unsigned by lia. exact NX.
    - intros W. exact (WM (wa a) W).
  Qed.

   
  Lemma gz_rpres_blkU : GzCallP.GZ_RPRES_BLK DUSImg.psegsUS USpPres.rpres.
  Proof. intros LB sp X m m' a H Ha HB NX. apply H; [exact Ha| right; right; exact HB| exact NX]. Qed.

   
  Lemma gz_rpres_clientU : GzCallP.GZ_RPRES_CLIENT DUSImg.psegsUS USpPres.rpres RMalloc_iface.rclient_addr.
  Proof. intros LB sp X m m' a H Ha HC NX. exact (H a Ha HC NX). Qed.

  Lemma gz_rclient_aboveU : GzCallP.GZ_RCLIENT_ABOVE RMalloc_iface.rclient_addr.
  Proof. intros LB sp a H. left. exact H. Qed.

  Lemma gz_rclient_monoU : GzCallP.GZ_RCLIENT_MONO RMalloc_iface.rclient_addr.
  Proof.
    intros LB LB' sp sp' a H Hs HB. destruct H as [H|[H|H]]; [left; lia| right; left; exact H| right; right; exact (HB H)].
  Qed.

   
  Lemma gz_prelro_rpresU : GzCallP.GZ_PRELRO_RPRES AddrUS.d_fabsent RMalloc_iface.RHEAP USpPres.rpres SchedRepSU.sched_fpSU
                             RMallocRep.RATP ArmStmtSU.prelro_cells0.
  Proof.
    intros st LB sp X m m' P0 RH HX RP a Ha.
    pose proof (P0 a Ha) as N0.
    unfold RDriver_iface.PRELRO_LO, RDriver_iface.PRELRO_HI in Ha.
    assert (TPV : bv_unsigned (Z_to_bv 64 RMallocRep.RATP) = RMallocRep.RATP)
      by (unfold RMallocRep.RATP; vm_compute; reflexivity).
    destruct (RP a ltac:(lia)) as [E _].
    - right. left. split; [lia|]. unfold RMalloc_iface.ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX,
        RMallocRep.RERRNO, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP. lia.
    - intros [Xa|[S1|[S2|S3]]].
      + destruct (HX a Xa) as (k & Hk & Hr).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ RH Hk) as R.
        unfold RMalloc_iface.rblock_range in R. lia.
      + unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in S1. lia.
      + rewrite TPV in S2. unfold RMallocRep.RATP in S2. lia.
      + unfold SchedRepSU.sched_fpSU, DUSImg.PAEF_BLOCK, DUSImg.PAEF_EXT in S3. lia.
    - change (m' (wa a) = None). rewrite E. exact N0.
  Qed.

   
  Lemma gz_tls_clientU : GzCallP.GZ_TLS_CLIENT AddrUS.d_fabsent SchedRepSU.sched_fpSU RMallocRep.RATP RMalloc_iface.rclient_addr.
  Proof.
    intros LB sp i Hi.
    assert (TPV : bv_unsigned (Z_to_bv 64 RMallocRep.RATP) = RMallocRep.RATP)
      by (unfold RMallocRep.RATP; vm_compute; reflexivity).
    unfold GzCallP.gz_xsys. rewrite TPV. unfold RMallocRep.RATP. split.
    - right. left. split; [lia|]. unfold RMalloc_iface.ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX,
        RMallocRep.RERRNO, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP. lia.
    - unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, SchedRepSU.sched_fpSU, DUSImg.PAEF_BLOCK, DUSImg.PAEF_EXT. lia.
  Qed.

   
  Lemma gz_locale_romU : forall i, 0 <= i < 8 -> seg_rom DUSImg.psegsUS (wa (RMallocRep.RLIBC + 0x38 + 40 + i)) <> None.
  Proof.
    intros i Hi. assert (i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7) as Hc by lia.
    unfold RMallocRep.RLIBC.
    destruct Hc as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; vm_compute; discriminate.
  Qed.
End GzRpresLawsU.



Section GzRpresLawsU5.
  Context {rc : runConstT}.

  

  Lemma gz_rpres_shiftU : GzDpostSeqP.GZ_RPRES_SHIFT USpPres.rpres.
  Proof.
    intros LB lo spk sp X X' m m' CE Hs HB H HX a Ha HC NX'.
    pose proof (@ATOP_lo rc) as AL.
    assert (HC' : RMalloc_iface.rclient_addr LB spk a).
    { destruct HC as [HC|[HC|HC]]; [left; lia| right; left; exact HC| right; right; exact HC]. }
    apply (H a Ha HC'). intros Xa. destruct (HX a Xa) as [X'a|Hf]; [exact (NX' X'a)|].
    destruct HC as [HC|[(HC1 & _)|(b & Hb & Hr)]]; [lia| lia|].
    pose proof (HB b Hb). lia.
  Qed.

   
  Lemma gz_rheap_tls_U : GzDpostSeqP.GZ_RHEAP_TLS RMalloc_iface.RHEAP RMallocRep.RATP.
  Proof.
    intros st LB m a H (k & Hk & Ha).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ H Hk) as (A0 & _ & N0 & RA & IMG).
    assert (TPV : bv_unsigned (Z_to_bv 64 RMallocRep.RATP) = RMallocRep.RATP)
      by (unfold RMallocRep.RATP; vm_compute; reflexivity).
    rewrite TPV. unfold RMallocRep.RATP. lia.
  Qed.

   
  Lemma gz_tls_belowU : GzDpostSeqP.GZ_TLS_BELOW RMallocRep.RATP.
  Proof.
    unfold GzDpostSeqP.GZ_TLS_BELOW. pose proof (@ATOP_lo rc) as AL.
    assert (TPV : bv_unsigned (Z_to_bv 64 RMallocRep.RATP) = RMallocRep.RATP)
      by (unfold RMallocRep.RATP; vm_compute; reflexivity).
    rewrite TPV. unfold RMallocRep.RATP. lia.
  Qed.
End GzRpresLawsU5.
