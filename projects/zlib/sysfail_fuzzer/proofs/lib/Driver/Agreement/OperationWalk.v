(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require RSimD ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokLogicSA MokCapsSA MokRoomSA MokPrimSA MokRulesSA MokReqSA MokInvSA MokArmsGzSA MokArmsSysSA MokTickKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require WalkRules.
Local Open Scope Z_scope.

Section Operations.
  Context {rc : runConstT}.
  Variables (resv : list (Z * Z)) (sc B6 L6 B8 NL0 NA0 N0 Y0 : Z).
  Hypothesis room : MokInvSA.ROOM_MAX MokRoomSA.NMAX_A NL0 NA0 N0 Y0 MokRoomSA.CARVE_MAX_A
    MokRoomSA.PTR_MAX_A MokRoomSA.SEC_MAX_A MokPrimSA.K_SEC_SA MokRoomSA.RMAP_MAX_A MokRoomSA.LIM_A.
  #[local] Abbreviation nm := MokRoomSA.NMAX_A.
  #[local] Abbreviation ks := MokPrimSA.K_SEC_SA.
  #[local] Abbreviation h := MokRoomSA.H_A.
  #[local] Abbreviation own := (MokRulesSA.OWNA_A MokRoomSA.LIM_A).
  #[local] Abbreviation dspec := (MokLogicSA.dspecT nm).
  #[local] Abbreviation dinv := (MokLogicSA.DINV nm B6 L6 B8 NL0 NA0 N0 Y0 ks h own
    (T:=DslZlibS.zt) (Hd:=DslZlibS.zobj)).
  #[local] Abbreviation DS := (dstate aptr DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation step := (ZArmsModelSA.ZSTEPSA resv sc).
  #[local] Abbreviation fs d := (SysState.sysm_file_size (DslZlibS.zt_sys (d_t d)) <= SysState.FILE_MAX).
  #[local] Abbreviation okh d := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d)).
  Local Opaque MokRoomSA.NMAX_A.

  Record operation (k : N) (side : DS -> Prop) : Prop := {
    accounting : forall X kb, dspec (fun d s mo R A n => dinv X d s mo R A n /\ MokCapsSA.CAPS X d
      /\ n + MokPrimSA.KS_SA k <= kb /\ kb <= ks /\ 0 <= d_alloc_n d /\ d_alloc_n d + 64 < 2^31 /\ fs d)
      (step k) (fun _ d s mo R A n => dinv X d s mo R A n /\ n <= kb);
    handles : forall X d s, MokCapsSA.CAPS X d -> 0 <= d_alloc_n d -> d_alloc_n d + 64 < 2^31 ->
      fs d -> side d -> Keeps.tall (fun p => MokCapsSA.CAPS X (snd (fst p))) (step k d s);
    ticks : MokLogicSA.TICK_T (fun d => okh d /\ fs d) step k
  }.

  Local Ltac rules :=
    first [apply (WalkRules.io B6 L6 B8 NL0 NA0 N0 Y0)|
           apply (WalkRules.malloc_fds B6 L6 B8 NL0 NA0 N0 Y0 resv room)|
           apply (WalkRules.replay B6 L6 B8 NL0 NA0 N0 Y0 resv room)|
           apply (MokRulesSA.OWNA_A_so MokRoomSA.LIM_A)|
           apply MokReqSA.req_room_A|apply MokReqSA.req_arena_A|apply WalkRules.frame_laws].

  Local Ltac gzip_rule acct cap tick :=
    constructor;
      [intros X kb; first [eapply acct with (REQOK:=MokReqSA.REQOK_A) | eapply acct]; rules
      |intros X d s HC L H F S; eapply cap; first [exact HC|exact L|exact H|exact F|exact S|rules]
      |eapply tick].

  Lemma gzip_35 : operation 35 (fun _ => True).
  Proof. gzip_rule MokArmsGzSA.ACCT_SA_35 MokArmsGzSA.CAPS_SA_35 MokArmsGzSA.TICK_SA_35. Qed.
  Lemma gzip_36 : operation 36 (fun _ => True).
  Proof. gzip_rule MokArmsGzSA.ACCT_SA_36 MokArmsGzSA.CAPS_SA_36 MokArmsGzSA.TICK_SA_36. Qed.
  Lemma gzip_37 : operation 37 (fun _ => True).
  Proof. gzip_rule MokArmsGzSA.ACCT_SA_37 MokArmsGzSA.CAPS_SA_37 MokArmsGzSA.TICK_SA_37. Qed.
  Lemma gzip_52 : operation 52 (fun _ => True).
  Proof. gzip_rule MokArmsGzSA.ACCT_SA_52 MokArmsGzSA.CAPS_SA_52 MokArmsGzSA.TICK_SA_52. Qed.
  Lemma gzip_53 : operation 53 (fun _ => True).
  Proof. gzip_rule MokArmsGzSA.ACCT_SA_53 MokArmsGzSA.CAPS_SA_53 MokArmsGzSA.TICK_SA_53. Qed.
  Lemma gzip_54 : operation 54 (fun _ => True).
  Proof. gzip_rule MokArmsGzSA.ACCT_SA_54 MokArmsGzSA.CAPS_SA_54 MokArmsGzSA.TICK_SA_54. Qed.
  Lemma gzip_56 : operation 56 (fun _ => True).
  Proof. gzip_rule MokArmsGzSA.ACCT_SA_56 MokArmsGzSA.CAPS_SA_56 MokArmsGzSA.TICK_SA_56. Qed.
  Lemma gzip_57 : operation 57 (fun _ => True).
  Proof. gzip_rule MokArmsGzSA.ACCT_SA_57 MokArmsGzSA.CAPS_SA_57 MokArmsGzSA.TICK_SA_57. Qed.
  Lemma gzip_58 : operation 58 ZtInvU.GZ_SLOT_MODE.
  Proof. gzip_rule MokArmsGzSA.ACCT_SA_58 MokArmsGzSA.CAPS_SA_58 MokArmsGzSA.TICK_SA_58. Qed.
End Operations.
