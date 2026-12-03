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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AImg AFake_iface AMalloc_iface AInstanceF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameShA.
#[local] Set Keyed Unification.   (*                        's AsanW/AInstanceF set it Global; its r2 edition          sets it #[local] *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Section FI. Context {rc : runConstT}.
  (** the instance meets the laws (11-15 FrameShA l.85-117) *)
  Theorem frame_sh_AI_of : forall FREE,
    FrameShA.frame_sh_a (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of FREE).
  Proof.
    intros FREE L RNG st LB m m' W H MU WM CW AH FG.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of_E in H |- *.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci
         OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of] in CW.
    exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AHI_frame_sh L RNG st LB m m' W H MU WM CW AH FG).
  Qed.

  Theorem frame_fixed_AI_of : forall FREE,
    FrameShA.frame_fixed_a (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of FREE).
  Proof.
    intros FREE L RNG RNG' st st' LB m m' H H'.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of_E in H, H'.
    exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AHI_fixed L RNG RNG' st st' LB m m' H H').
  Qed.

  Theorem frame_blk_AI_of : forall FREE,
    FrameShA.frame_blk_a (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of FREE).
  Proof.
    intros FREE L RNG st LB m b H Hin. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of_E in H.
    exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AHI_blk_fake L RNG st LB m b H Hin).
  Qed.

  Theorem frame_hb_AI_of : forall FREE,
    FrameShA.frame_hb_a (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of FREE).
  Proof.
    intros FREE L RNG st LB m p B n H Hin. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of_E in H.
    exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AHI_hb_fake L RNG st LB m p B n H Hin).
  Qed.

  Theorem frame_geo_AI_of : forall FREE,
    FrameShA.frame_geo_a (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of FREE).
  Proof.
    intros FREE L RNG st LB m H. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of_E in H.
    exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AHI_fake_geo L RNG st LB m H).
  Qed.
End FI.
