(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import AcctCore ExecF ITreeAU2 TsafeQA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS DslZlibDSA ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require RSimD ZArmsModelSA SysOkD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokArmsMutSA MokInvSA MokLogicSA MokLogicFdsSA MokRulesSA MokReqSA MokRoomSA MokPrimSA MokCapsSA MokRunSA MokDrvSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require WalkRules.
Import ListNotations.
Local Open Scope Z_scope.

Section Driver.
  Context {rc : runConstT}.
  Variables (resv : list (Z * Z)) (sc B6 L6 B8 NL0 NA0 N0 Y0 : Z).
  #[local] Abbreviation nm := MokRoomSA.NMAX_A.
  #[local] Abbreviation ks := MokPrimSA.K_SEC_SA.
  #[local] Abbreviation h := MokRoomSA.H_A.
  #[local] Abbreviation own := (MokRulesSA.OWNA_A MokRoomSA.LIM_A).
  #[local] Abbreviation ds := (dstate aptr DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation dsinv := (MokLogicSA.DINV nm B6 L6 B8 NL0 NA0 N0 Y0 ks h own (T:=DslZlibS.zt) (Hd:=DslZlibS.zobj)).
  #[local] Abbreviation inv := (MokLogicSA.INV nm B6 L6 B8 NL0 NA0 N0 Y0 ks h own).
  #[local] Abbreviation step := (ZArmsModelSA.ZSTEPSA resv sc).
  #[local] Abbreviation tgt := (DslZlibDSA.zlib_targetSA resv step (ZArmsModelSA.ZKDA resv)
    (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv) ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS).
  #[local] Abbreviation file_ok k d := ((28 <= k)%N -> SysState.sysm_file_size (DslZlibS.zt_sys (d_t d)) <= SysState.FILE_MAX).
  #[local] Abbreviation caps X d := (MokCapsSA.CAPS X d /\ ZtInvU.GZ_SLOT_MODE d).
  #[local] Abbreviation okh d := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d)).
  Local Opaque MokRoomSA.NMAX_A.

  Definition arm (k : N) := if N.eqb k 27 then dtD_step tgt 27%N else step k.
  Definition certified k := MokRunSA.graded nm B6 L6 B8 NL0 NA0 N0 Y0 ks h own (fun X d => caps X d)
    (arm k) (MokPrimSA.KS_SA k) (fun d => file_ok k d).

  Definition framed k := MokRunSA.graded nm B6 L6 B8 NL0 NA0 N0 Y0 ks h own
    (fun X d => caps X d /\ SysOkD.sys_ok (DslZlibS.zt_sys (d_t d))) (arm k) MokPrimSA.KSMAX_SA (fun d => file_ok k d).

  Lemma library_arm k : k <> 27%N -> arm k = step k.
  Proof. intro K. unfold arm. apply N.eqb_neq in K. now rewrite K. Qed.


  #[local] Abbreviation ranks := (Z -> list (DslState.handle DslZlibS.zobj) -> Prop).
  Definition positioned (rank : ranks) k := MokRunSA.indexed nm B6 L6 B8 NL0 NA0 N0 Y0 ks h own
    (fun X d => caps X d /\ SysOkD.sys_ok (DslZlibS.zt_sys (d_t d))) rank (arm k) MokPrimSA.KSMAX_SA (fun d => file_ok k d).
  Lemma walk_positioned (rank : ranks) stage argv s0 (Q : Empty_set -> MokLogicSA.tassn) :
    MokInvSA.ROOM_MAX nm NL0 NA0 N0 Y0 MokRoomSA.CARVE_MAX_A MokRoomSA.PTR_MAX_A
      MokRoomSA.SEC_MAX_A ks MokRoomSA.RMAP_MAX_A MokRoomSA.LIM_A ->
    (forall t u h, t <= u -> rank t h -> rank u h) ->
    (forall t, rank t (DslBytes.repeatN (DslState.DSL_HANDLES DslZlib.Lz) DslState.h_empty)) ->
    (forall k, (k<59)%N -> positioned rank k) ->
    MokLogicSA.mspecT nm (fun s mo R A n => (s=s0 /\ inv [] s mo R A n /\ n=0) /\
      MokLogicFdsSA.OPENG (nth 1 argv []) mo) (MokDrvSA.program resv sc stage argv) Q.
  Proof.
    intros room Mono Empty C.
    eapply (MokDrvSA.DRV_T nm resv sc stage B6 L6 B8 NL0 NA0 N0 Y0 ks h own MokReqSA.REQOK_A
      (MokCapsSA.LOGOK MokReqSA.REQOK_A)) with (rank:=rank).
    - apply WalkRules.io.
    - apply WalkRules.malloc_fds, room.
    - apply WalkRules.replay, room.
    - apply WalkRules.free_fds, room.
    - apply MokRulesSA.OWNA_A_so.
    - apply MokRulesSA.OWNA_A_perm.
    - apply WalkRules.frame_laws.
    - exact Mono.
    - exact Empty.
    - intros k K D. specialize (C k K). unfold positioned in C. now rewrite (library_arm k D) in C.
    - intros X kb t. eapply MokLogicSA.dspecT_conseq; [exact (C 27%N ltac:(lia) X kb t)| |].
      + intros d s mo R A n [(D & F & B & K & L & H & _) Rk]. split; [|exact Rk].
        split; [exact D|]. split; [exact F|]. split; [exact B|]. split; [exact K|].
        split; [exact L|]. split; [exact H|lia].
      + intros; assumption.
    - exact MokReqSA.req_drv_A.
    - apply Z.leb_le. vm_compute. reflexivity.
  Qed.

  Lemma walk stage argv s0 (Q : Empty_set -> MokLogicSA.tassn) :
    MokInvSA.ROOM_MAX nm NL0 NA0 N0 Y0 MokRoomSA.CARVE_MAX_A MokRoomSA.PTR_MAX_A
      MokRoomSA.SEC_MAX_A ks MokRoomSA.RMAP_MAX_A MokRoomSA.LIM_A ->
    (forall k, (k<59)%N -> framed k) ->
    MokLogicSA.mspecT nm (fun s mo R A n => (s=s0 /\ inv [] s mo R A n /\ n=0) /\
      MokLogicFdsSA.OPENG (nth 1 argv []) mo) (MokDrvSA.program resv sc stage argv) Q.
  Proof.
    intros room C. apply (walk_positioned (fun _ _ => True) stage argv s0 Q); [exact room|auto|auto|].
    intros k K X kb t. eapply MokLogicSA.dspecT_conseq; [exact (C k K X kb t)| |].
    - intros d s mo R A n [B _]. exact B.
    - intros a d s mo R A n B. exact (conj B I).
  Qed.
End Driver.
