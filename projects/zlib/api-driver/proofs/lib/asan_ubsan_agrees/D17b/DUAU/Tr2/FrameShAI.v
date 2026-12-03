(*                      (                   writer;                           item E (a);            FrameShAI row): D17b/DUAU/Tr2/FrameShAI.v =
   a CUT TWIN (   ): relabel_au r14 (                         ) of the PLACED DUA r2 text                          md5                                  (0 replay lines, walk-free; REVIEW lines 0; no AddrAU name), cut to FSH = frame_sh_AI_of and FBLK = frame_blk_AI_of of the AU ZCL sub-laws; statements as A's (FrameShA.frame_sh_a / frame_blk_a (AInstanceF.AI_of FREE)), proofs A's. Dropped: frame_fixed_AI_of (frame_fixed_a is not in AU FrameShA), frame_hb_AI_of and frame_geo_AI_of (their AU home is AU AsanLawsAI). PROVISIONAL (    ) over          's AU FrameShA EDITION 2                                  (published          , REPLACE for      by the     's word          ), which adds frame_sh_a / frame_blk_a / fk_hdr_same / fk_flags_same back; built with that edition overlaid read-only on the         's edition 1 (                  ). The comments below are the A text's (the tool relabeled them). *)
(*                      (                      ;                       "YES, you write it ...                l.243 sends
   the *_AI_of instance theorems to NEW modules named <LawModule>I"; A_infwDispI's blocker, found by       dp1):
   D17b/DUA/Tr2/FrameShAI.v = the five instance theorems that r2's D17b/DUA/Tr2/FrameShA cut (its header: "the instance block is composition work
   (          )"; AInstanceF had no r2 twin then),                                         (11-15, md5         , replay 0)
   l.85-117: frame_sh_AI_of, frame_fixed_AI_of, frame_blk_AI_of, frame_hb_AI_of, frame_geo_AI_of. Statements as 11-15: the
   laws are now FrameShA.frame_*_a, the instance is r2's                  (                    , placed     ). Proofs the
   11-15 ones, D17b.AsanW -> D17b.DUA.Tr2.AsanW.       one settings line, #[local] Set Keyed Unification (       's
   AInstanceF set it Global; its r2 edition sets it #[local]). *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AImg AFake_iface AMalloc_iface AInstanceF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameShA.
#[local] Set Keyed Unification.   (*                        's AsanW/AInstanceF set it Global; its r2 edition          sets it #[local] *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Section FI. Context {rc : runConstT}.
  (** the instance meets the laws (11-15 FrameShA l.85-117) *)
  Theorem frame_sh_AI_of : forall FREE,
    FrameShA.frame_sh_a (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AInstanceF.AI_of FREE).
  Proof.
    intros FREE L RNG st LB m m' W H MU WM CW AH FG.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AInstanceF.AI_of_E in H |- *.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AInstanceF.AI_of] in CW.
    exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AInstanceF.AHI_frame_sh L RNG st LB m m' W H MU WM CW AH FG).
  Qed.

  Theorem frame_blk_AI_of : forall FREE,
    FrameShA.frame_blk_a (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AInstanceF.AI_of FREE).
  Proof.
    intros FREE L RNG st LB m b H Hin. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AInstanceF.AI_of_E in H.
    exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AInstanceF.AHI_blk_fake L RNG st LB m b H Hin).
  Qed.

End FI.
