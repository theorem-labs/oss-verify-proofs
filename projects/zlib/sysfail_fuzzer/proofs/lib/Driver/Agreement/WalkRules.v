(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.J3 Require PhiPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokCapsSA MokCapsKitSA MokReqSA MokRoomSA MokPrimSA MokLogicSA MokLogicFdsSA MokIoSA MokRulesSA MokInvSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require AllocatorWalk.
Local Open Scope Z_scope.

Definition frame_laws X :=
  MokCapsKitSA.flaws_CAPS MokReqSA.REQOK_A MokCapsSA.CAPS_VM_ok MokCapsSA.SET_ok
    MokCapsSA.CLR_ok MokCapsSA.ZLIFT_ok
    (MokCapsSA.ARENA_ok MokReqSA.REQOK_A MokReqSA.req_arena_A) MokReqSA.req_room_A X.

Lemma height_nonnegative c : 1 <= c <= 31 -> 0 <= MokRoomSA.H_A c.
Proof.
  intros Hc.
  assert (F : Forall (fun c => 0 <= MokRoomSA.H_A c) (map Z.of_nat (seq 1 31))).
  { repeat constructor; apply Z.leb_le; reflexivity. }
  apply (proj1 (Forall_forall _ _) F c).
  apply in_map_iff. exists (Z.to_nat c). split; [lia|apply in_seq; lia].
Qed.

Section Rules.
  Context {rc : runConstT}.
  Variables B6 L6 B8 NL0 NA0 N0 Y0 : Z.
  Variable resv : list (Z * Z).
  Hypothesis room : MokInvSA.ROOM_MAX MokRoomSA.NMAX_A NL0 NA0 N0 Y0 MokRoomSA.CARVE_MAX_A
    MokRoomSA.PTR_MAX_A MokRoomSA.SEC_MAX_A MokPrimSA.K_SEC_SA MokRoomSA.RMAP_MAX_A MokRoomSA.LIM_A.
  #[local] Abbreviation own := (MokRulesSA.OWNA_A MokRoomSA.LIM_A).
  #[local] Abbreviation nm := MokRoomSA.NMAX_A.
  #[local] Abbreviation h := MokRoomSA.H_A.
  #[local] Abbreviation ks := MokPrimSA.K_SEC_SA.
  Local Opaque MokRoomSA.NMAX_A.

  Definition malloc_fds := AllocatorWalk.malloc_rule B6 L6 B8 NL0 NA0 N0 Y0 ks resv room.
  Definition free_fds := AllocatorWalk.free_rule B6 L6 B8 NL0 NA0 N0 Y0 ks room.
  Definition malloc := MokLogicFdsSA.amalloc_rule_of_fds nm resv B6 L6 B8 NL0 NA0 N0 Y0 ks h own MokReqSA.REQOK_A malloc_fds.
  Definition free := MokLogicFdsSA.afree_rule_of_fds nm B6 L6 B8 NL0 NA0 N0 Y0 ks h own free_fds.
  Definition io := MokIoSA.io_rule_ok nm B6 L6 B8 NL0 NA0 N0 Y0 ks h MokRoomSA.LIM_A PhiPA.MI2_pres.

  Lemma replay : @MokLogicSA.REPLAY_RULE nm _ resv B6 L6 B8 NL0 NA0 N0 Y0 ks h own
    DslZlibS.zt DslZlibS.zobj (MokCapsSA.LOGOK MokReqSA.REQOK_A).
  Proof.
    eapply MokLogicSA.replay_rule.
    - exact malloc.
    - exact free.
    - exact (MokRulesSA.OWNA_A_perm MokRoomSA.LIM_A).
    - apply MokCapsSA.LZA_ok.
    - apply MokCapsSA.LZD_ok.
    - apply MokCapsSA.LZF_ok.
  Qed.
End Rules.
