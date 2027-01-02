(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require InflateGrants MokRoomSA MokReqSA MokRulesSA MokPrimSA MokInvSA.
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
  Lemma ready_23 : cert 23%N.
  Proof. counted InflateGrants.arm23_DB. Qed.
  Lemma ready_20 : cert 20%N.
  Proof. counted InflateGrants.arm20_DB. Qed.
  Lemma ready_17 : cert 17%N.
  Proof. counted InflateGrants.arm17_DB. Qed.
  Lemma ready_14 : cert 14%N.
  Proof. counted InflateGrants.arm14_DB. Qed.
  Lemma ready_15 : cert 15%N.
  Proof. counted InflateGrants.arm15_DB. Qed.
  Lemma ready_16 : cert 16%N.
  Proof. counted InflateGrants.arm16_DB. Qed.
  Lemma ready_18 : cert 18%N.
  Proof. counted InflateGrants.arm18_DB. Qed.
  Lemma ready_19 : cert 19%N.
  Proof. counted InflateGrants.arm19_DB. Qed.
  Lemma ready_21 : cert 21%N.
  Proof. counted InflateGrants.arm21_DB. Qed.
  Lemma ready_22 : cert 22%N.
  Proof. counted InflateGrants.arm22_DB. Qed.
  Lemma ready_24 : cert 24%N.
  Proof.
    apply ModelLeaves.from_counted; [lia|]. intros X kb ceiling H.
    exact (InflateGrants.arm24_DB MokRoomSA.NMAX_A resv B6 L6 B8 NL0 NA0 N0 Y0 MokPrimSA.K_SEC_SA
      MokRoomSA.H_A (MokRulesSA.OWNA_A MokRoomSA.LIM_A) MokReqSA.REQOK_A
      (WalkRules.io B6 L6 B8 NL0 NA0 N0 Y0)
      (WalkRules.replay B6 L6 B8 NL0 NA0 N0 Y0 resv room) (MokRulesSA.OWNA_A_so MokRoomSA.LIM_A)
      MokReqSA.req_room_A ceiling H X kb).
  Qed.
End Operations.
