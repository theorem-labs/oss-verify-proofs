(* B twin (       ,           ;                    option (a)):                  over                                                                                 , md5                                  *)
(** * ZL2W.RtLawsRtbaX2B — the rest of the JK walks' laws at the AX / RTBA instance, at an ABSTRACT client-statics
      parameter (       ,           ; the M3-at-AX assembly,           s2).  NEW.
          's RtLawsRtbaXB restates RtLawsRtba's laws at an abstract [rt_cstatic] (so FUZZJ is served at
    W5D/CstaticNeA.client_static_ne as well as at client_static), but only the ones its K instances needed. The M3
    cuts (UA_rt_plan_chainJK, RtM2WholeJK, RtM2MemJK, RtM2FileJK) also read LIMG, LSFREE, LSO, LA7, LOU, LSOWN (slot
    form), L_fresh and L_cown. Each is RtLawsRtba's statement with client_static -> rt_cstatic, and its proof word for
    word (generic RtEnvBXLaws lemmas at RtLawsRtba's runtime facts, which read no rt_cstatic). The laws whose
    statement does not name the env (LSF, L_fkeep, LFC, LFF, L_csub, ARTM_ms, LFREL, MON, PDS) are RtLawsRtba's own. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import MState Mem Frame Cells Step Arr Exec ImageA RzCPS Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs asan_ubsan_agrees.Gz.GzRel asan_ubsan_agrees.Gz.GzContracts asan_ubsan_agrees.Gz.GzEnvLaws.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RT_B.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_rec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_flag.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtImageB RtKitB RtM2ShB RtM2FsB RtEnvB0 RtEnvB5 RtEnvBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtEnvBXLaws RtEnvBXLawsJK2 RtM2FileB RtLawsRtbaB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLawsA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcGlueA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.DrvKeepA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freelift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_fs_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_frame OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_write.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtEnvLawsJ2B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtM2Defs RtM2MemDefs RtM2Run RtM2MemDefsB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Bytes FP.
Import ListNotations.
Open Scope Z_scope.

Module RMS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Module L := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLaws.
Module RSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.
Module RLA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLawsA.
Module RFA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FileB.
Module LR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaB.
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.

Section LawsRtbaX2.
Context {CE__ : Ceiling} {AR__ : RMSA.AsanRes} {LAY : layoutA}.
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).
Local Notation St := Prog.PState.
Variable rt_cstatic : Z -> Prop.

Local Notation envR := (envAX (St := St) RMS.gaddr (rts RTBA) (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B RSA.allowBA).
Local Notation frameR := (frameAX (St := St)).
Local Notation clientR := (clientAX (St := St)).
Local Notation ffrR := (ffrAX (St := St)).

(** LIMG *)
Theorem LIMG_X2 : law_lo_img envR rta_img_hi.
Proof. exact (L.AXL_lo_img _ _ _ _ _ _ _ _ _ _ _). Qed.

(** LSFREE *)
Theorem LSFREE_X2 : law_sha_free envR frameR.
Proof. exact (L.AXL_sha_free _ _ _ _ _ _ _ _ _ _ _). Qed.

(** LSO *)
Theorem LSO_X2 : law_sha_owned RMS.gaddr envR.
Proof. exact (L.AXL_sha_owned _ _ _ _ _ _ _ _ _ _ _ LR.af_acc_live_RTBA). Qed.

(** LA7 *)
Theorem LA7_X2 : law_sha_own_apart RMS.gaddr envR clientR.
Proof. exact (L.AXL_sha_own_apart _ _ _ _ _ _ _ _ _ _ _). Qed.

(** LOU: law_own_unsha from the pointwise form *)
Theorem LOU_X2 : RFA.law_own_unsha RMS.gaddr envR.
Proof.
  intros c s m O sp tp lo p k x H I X.
  exact (L.AXL_own_unsha_u _ _ _ _ _ _ _ _ _ _ _ RLA.ART_live_place_RTBA LR.ART_live_disj_RTBA
           RLA.ART_live_ff_apart_RTBA c s m O sp tp lo p k x H I X).
Qed.

(** LSOWN, slot branch only (RtLawsRtbaB.LSOWN_ff_RTBA's text and proof) *)
Theorem LSOWN_ff_X2 : forall c s m m' O sp tp lo A n W,
  envR c s m O sp tp lo -> 0 < n -> (ffrR c s A /\ n = rta_ff_size) ->
  munch W m m' -> sub_fp W [RtM2FsB.sha_of A n] -> wmono psegs m m' -> mem_inv psegs m' ->
  envR c s m' O sp tp lo /\ frameR c s s m m' sp W.
Proof.
  intros c s m m' O sp tp lo A n W
    (Σ & AR & MI & ST & LOSP & SEG & WIN & CE1 & CE2 & BU & INC & FRS & SC & DYN & TOP & AL & OSH & CSH & CBL
       & FFS & FFL & FFSH & FF5 & SPB & ND) N0 ((-> & F0 & F1) & ->) MU SUB WM MI'.
  assert (MU1 : munch [RtM2FsB.sha_of (rcX_ff c) rta_ff_size] m m') by (eapply munch_weaken; [exact SUB| exact MU]).
  pose proof (LR.slot_shadow_RTBA Σ m m' W (rcX_ff c) AR FF5 MU SUB WM) as AR'.
  pose proof (proj1 (L.ff_two_cases c FFS)) as HA1.
  assert (HIMG : Forall img_apartA [RtM2FsB.sha_of (rcX_ff c) rta_ff_size]).
  { constructor; [| constructor]. unfold img_apartA, RtM2FsB.sha_of; cbn [fst snd]. right.
    clear - HA1. unfold RTA_SEGTOP, SHTOP, shad, SHB, UTOP in *. Z.div_mod_to_equations. lia. }
  assert (HTBL : Forall tbl_apartA [RtM2FsB.sha_of (rcX_ff c) rta_ff_size]).
  { constructor; [| constructor]. unfold tbl_apartA, RtM2FsB.sha_of; cbn [fst snd]. right.
    clear - HA1. unfold RTA_SEGTOP, SHTOP, shad, SHB, rta_strategy_tbl, UTOP in *. Z.div_mod_to_equations. lia. }
  split.
  - exists Σ. split; [exact AR'|]. split; [exact MI'|]. split; [exact (stk_wmonoA0 _ _ _ _ ST WM)|].
    split; [exact LOSP|]. split; [exact SEG|]. split; [exact WIN|]. split; [exact CE1|]. split; [exact CE2|].
    split; [exact BU|]. split; [exact INC|]. split; [exact FRS|].
    split; [exact (L.sha_consts_munch _ m m' SC MU1 HIMG HTBL)|]. split; [exact DYN|]. split; [exact TOP|].
    split; [exact AL|]. split; [exact OSH|]. split; [exact CSH|]. split; [exact CBL|]. split; [exact FFS|].
    split; [exact FFL|]. split; [exact FFSH|]. split; [exact FF5|]. split; [exact SPB|].
    destruct ND as (ND1 & ELO & FFC & STI & TPA & FLG & ALB & LIBm & SPB0).
    split; [exact ND1|]. split; [exact ELO|]. split; [exact FFC|]. split; [exact STI|]. split; [exact TPA|].
    split; [exact FLG|]. split; [exact ALB|]. split; [exact (LIB_A_munchX _ m m' LIBm MU1 HIMG)| exact SPB0].
  - apply (L.frame_of_munch c s m m' sp W W MU WM); [intros a _ _ Ho; exact Ho| intros a _ _ _ Ho; exact Ho].
Qed.

(** L_fresh *)
Theorem L_fresh_X2 : law_ff_fresh envR (ffreshAX (St := St) (rts RTBA) (ART RTBA) (rt_frames RTBA) ff5_B).
Proof. exact (L.AXL_ff_fresh _ _ _ _ _ _ _ _ _ _ _ _ LR.ART_user_write_RTBA LR.ART_fs_det_RTBA). Qed.

(** L_cown (no runtime fact) *)
Definition L_cown_X2 := L.AXL_cown (St := St) RMS.gaddr (rts RTBA) (ART RTBA) (rt_live RTBA) (rt_frames RTBA)
                          (rt_sp0 RTBA) (rt_ceil RTBA) slot5_B rt_cstatic flag5_B RSA.allowBA.
End LawsRtbaX2.
