(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadLaws2P.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_iface RMalloc_ifaceP.
Import ListNotations.
Open Scope Z_scope.

Section GzReadLaws2U.
  Context {rc : runConstT}.

  Lemma gz_fresh_drop_U :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzReadLaws2P.GZ_FRESH_DROP
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_addr.
  Proof.
    intros st LB LBL LBL1 m SP X k a HR Hk HID HL HSP Ha.
    assert (Ik : In k (LB ++ LBL1)) by (apply in_or_app; right; exact Hk).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL1) m k HR Ik)
      as (A0 & _ & N0 & AT & IM).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzReadLaws2P.in_blocks_dec LBL a) as [(k' & I' & R')|NIN].
    - destruct (HL k' I') as [I1|WX]; [| left; exact (WX a R')].
      exfalso.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof st (LB ++ LBL1) m k k'
                  HR Ik ltac:(apply in_or_app; right; exact I1) (HID k' I' I1)); lia.
    - right. split.
      + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_addr.
        intros [RC|[((RC1 & RC2) & _)|(b & Ib & Rb)]].
        * lia.
        * destruct IM as [IM|IM]; lia.
        * apply in_app_or in Ib. destruct Ib as [Ib|Ib]; [| exact (NIN b Ib Rb)].
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof st (LB ++ LBL1) m HR)
            as ND.
          rewrite map_app in ND.
          assert (Eid : blk_id b <> blk_id k).
          { intros E. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzReadLaws2P.nodup_app_apart
                               (map blk_id LB) (map blk_id LBL1) (blk_id b) ND); [apply in_map; exact Ib|].
            rewrite E. apply in_map. exact Hk. }
          destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof st (LB ++ LBL1) m b k
                      HR ltac:(apply in_or_app; left; exact Ib) Ik Eid); lia.
      + intros (b & Ib & Rb). exact (NIN b Ib Rb).
  Qed.
End GzReadLaws2U.
