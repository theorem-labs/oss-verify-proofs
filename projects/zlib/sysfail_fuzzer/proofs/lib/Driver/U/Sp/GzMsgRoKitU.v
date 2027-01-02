(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GzMsgRoKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS DUSImg RoLitU RMalloc_iface RMalloc_ifaceP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section GzMsgRoKitU.
  Context {rc : runConstT}.

   
  Lemma rheap_not_ro_U :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.GzMsgRoKitP.RHEAP_NOT_RO DUSImg.psegsUS
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP.
  Proof.
    intros st LBs m k x HR Hk Hx.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof st LBs m k HR Hk)
      as (A0 & _ & N0 & AT & IM).
    pose proof (@ATOP_hi rc) as AH.
    rewrite DUSImg.p_ro_addr. rewrite Z_to_bv_small by (unfold bv_modulus; cbn; lia).
    destruct IM as [IM|IM].
    - destruct (Z.leb_spec AddrUS.img_lo x); [lia| reflexivity].
    - destruct (Z.leb_spec AddrUS.img_lo x); cbn [andb]; [| reflexivity].
      destruct (Z.ltb_spec x AddrUS.seg2_lo); [lia| reflexivity].
  Qed.
End GzMsgRoKitU.

 
Lemma gz_ungetc_room_lit_U : forall m : mem, Mem.mem_inv DUSImg.psegsUS m ->
  exists slack : list byte,
    let a := AddrUS.a_gzungetc_1 in let s := RoLitU.GzMsg.ungetc_room in
    0 < a /\ a + Z.of_nat (length s) + 8 <= 2^47
    /\ Mem.bytes_at DUSImg.psegsUS m a (zbytes (s ++ [0])) /\ Forall (fun c => 0 < c < 256) s /\ Z.of_nat (length s) <= 40
    /\ (forall x, a <= x < a + Z.of_nat (length s) + 8 -> Mem.ro_addr DUSImg.psegsUS (Z_to_bv 64 x) = true)
    /\ Mem.bytes_at DUSImg.psegsUS m (a + Z.of_nat (length s) + 1) slack
    /\ (- (a + Z.of_nat (length s) + 1)) mod 8 <= Z.of_nat (length slack) <= 7.
Proof.
  intros m MI.
  pose proof (RoLitU.gz_ro_lits_ok AddrUS.a_gzungetc_1 RoLitU.GzMsg.ungetc_room
                ltac:(do 6 right; left; reflexivity)) as (RO & BY & BR).
  set (b := AddrUS.a_gzungetc_1 + Z.of_nat (length RoLitU.GzMsg.ungetc_room) + 1).
  exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.GzMsgRoKitP.rom_slack DUSImg.psegsUS b (Z.to_nat ((- b) mod 8))).
  cbv zeta. fold b.
  assert (LS : Z.of_nat (length RoLitU.GzMsg.ungetc_room) = 30) by reflexivity.
  split; [lia|]. split; [lia|].
  split; [exact (BY m MI)|]. split; [exact BR|]. split; [lia|]. split; [exact RO|].
  split.
  - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.GzMsgRoKitP.rom_slack_at;
      [exact MI| unfold b; lia| unfold b; rewrite LS; apply Z.leb_le; vm_compute; reflexivity|].
    unfold b. vm_compute. reflexivity.
  - rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.GzMsgRoKitP.rom_slack_length. unfold b. rewrite LS.
    split; apply Z.leb_le; vm_compute; reflexivity.
Qed.
