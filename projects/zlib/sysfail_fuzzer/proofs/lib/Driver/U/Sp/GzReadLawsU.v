(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Mem Bytes InitMem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS DUSImg RMalloc_iface RMalloc_ifaceP RMallocRep RDriver_iface
  SchedRepSU ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP TrampSysStmt GzReadLawsP.
Open Scope Z_scope.

Section GzReadLawsU.
  Context {rc : runConstT}.

  Lemma gz_prelro_bufU : GzReadLawsP.GZ_PRELRO_BUF AddrUS.d_fabsent RMalloc_iface.RHEAP USpPres.rpres SchedRepSU.sched_fpSU
                           RMallocRep.RATP ArmStmtSU.prelro_cells0.
  Proof.
    intros st LB sp X b len m m' P0 RH HX RP BUF.
    apply (BUF (fun x : word => if (b <=? bv_unsigned x) && (bv_unsigned x <? b + len) then m x else m' x)).
    - intros a Ha. pose proof (P0 a Ha) as N0.
      unfold RDriver_iface.PRELRO_LO, RDriver_iface.PRELRO_HI in Ha.
      assert (UA : bv_unsigned (wz a) = a) by (apply unsigned_lit; lia).
      cbv beta. rewrite UA.
      destruct ((b <=? a) && (a <? b + len)) eqn:IB; [exact N0|].
      assert (TPV : bv_unsigned (Z_to_bv 64 RMallocRep.RATP) = RMallocRep.RATP)
        by (unfold RMallocRep.RATP; vm_compute; reflexivity).
      destruct (RP a ltac:(lia)) as [E _].
      + right. left. split; [lia|]. unfold RMalloc_iface.ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX,
          RMallocRep.RERRNO, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP. lia.
      + intros [[Xa|Ba]|[S1|[S2|S3]]].
        * destruct (HX a Xa) as (k & Hk & Hr).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ RH Hk) as R.
          unfold RMalloc_iface.rblock_range in R. lia.
        * unfold GzReadP.in_buf in Ba. apply andb_false_iff in IB.
          destruct IB as [IB|IB]; [apply Z.leb_gt in IB | apply Z.ltb_ge in IB]; lia.
        * unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in S1. lia.
        * rewrite TPV in S2. unfold RMallocRep.RATP in S2. lia.
        * unfold SchedRepSU.sched_fpSU, DUSImg.PAEF_BLOCK, DUSImg.PAEF_EXT in S3. lia.
      + change (m' (wa a) = None). rewrite E. exact N0.
    - intros x NB. destruct ((b <=? bv_unsigned x) && (bv_unsigned x <? b + len)) eqn:IB; [|reflexivity].
      exfalso. apply NB. unfold GzReadP.in_buf. apply andb_true_iff in IB. destruct IB as [I1 I2].
      apply Z.leb_le in I1. apply Z.ltb_lt in I2. lia.
  Qed.

  Lemma gz_rpres_shrinkU : GzReadLawsP.GZ_RPRES_SHRINK USpPres.rpres RMalloc_iface.rclient_addr.
  Proof.
    intros LB sp X Y m m' RP HY a Ha HC NX. apply RP; [exact Ha | exact HC |].
    intros [Xa|Ya]; [exact (NX Xa)|]. destruct (HY a Ya) as [Xa|NC]; [exact (NX Xa) | exact (NC HC)].
  Qed.

  Lemma gz_errno_posU : GzReadLawsP.GZ_ERRNO_POS RMallocRep.RATP.
  Proof. unfold GzReadLawsP.GZ_ERRNO_POS, RMallocRep.RATP. vm_compute. reflexivity. Qed.
End GzReadLawsU.
