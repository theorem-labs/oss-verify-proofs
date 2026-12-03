(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require DeflateGrants MokRoomSA MokReqSA MokRulesSA MokPrimSA MokInvSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require OperationWalk SystemWalk ModelLeaves DriverWalk WalkRules.
Local Open Scope Z_scope.
Section Operations.
  Context {rc : runConstT}.
  Variables (resv : list (Z * Z)) (sc B6 L6 B8 NL0 NA0 N0 Y0 : Z).
  Hypothesis room : MokInvSA.ROOM_MAX MokRoomSA.NMAX_A NL0 NA0 N0 Y0 MokRoomSA.CARVE_MAX_A
    MokRoomSA.PTR_MAX_A MokRoomSA.SEC_MAX_A MokPrimSA.K_SEC_SA MokRoomSA.RMAP_MAX_A MokRoomSA.LIM_A.
  #[local] Abbreviation cert := (DriverWalk.certified resv sc B6 L6 B8 NL0 NA0 N0 Y0).
  Local Opaque MokRoomSA.NMAX_A.
  Local Ltac counted theorem :=
    apply ModelLeaves.from_counted; [lia|]; intros X kb ceiling H;
    exact (theorem MokRoomSA.NMAX_A rc resv B6 L6 B8 NL0 NA0 N0 Y0 MokPrimSA.K_SEC_SA
      MokRoomSA.H_A (MokRulesSA.OWNA_A MokRoomSA.LIM_A) MokReqSA.REQOK_A
      (WalkRules.io B6 L6 B8 NL0 NA0 N0 Y0) (WalkRules.malloc B6 L6 B8 NL0 NA0 N0 Y0 resv room)
      (WalkRules.replay B6 L6 B8 NL0 NA0 N0 Y0 resv room) (MokRulesSA.OWNA_A_so MokRoomSA.LIM_A)
      MokReqSA.req_room_A MokReqSA.req_arena_A ceiling H X kb).
  Lemma ready_3 : cert 3%N.
  Proof. counted DeflateGrants.arm3_DB. Qed.
  Lemma ready_4 : cert 4%N.
  Proof. counted DeflateGrants.arm4_DB. Qed.
  Lemma ready_5 : cert 5%N.
  Proof. counted DeflateGrants.arm5_DB. Qed.
  Lemma ready_6 : cert 6%N.
  Proof. counted DeflateGrants.arm6_DB. Qed.
  Lemma ready_7 : cert 7%N.
  Proof. counted DeflateGrants.arm7_DB. Qed.
  Lemma ready_8 : cert 8%N.
  Proof. counted DeflateGrants.arm8_DB. Qed.
  Lemma ready_9 : cert 9%N.
  Proof. counted DeflateGrants.arm9_DB. Qed.
  Lemma ready_10 : cert 10%N.
  Proof. counted DeflateGrants.arm10_DB. Qed.
  Lemma ready_11 : cert 11%N.
  Proof. counted DeflateGrants.arm11_DB. Qed.
  Lemma ready_12 : cert 12%N.
  Proof. counted DeflateGrants.arm12_DB. Qed.
  Lemma ready_13 : cert 13%N.
  Proof. counted DeflateGrants.arm13_DB. Qed.
End Operations.
