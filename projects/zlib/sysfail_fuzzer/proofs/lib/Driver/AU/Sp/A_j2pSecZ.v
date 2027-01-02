(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import MainExport. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Mem Cells Step Frame Arr InitMem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ARep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ASec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AHeapP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ALayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pBase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pStk. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pFldC. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pShd. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pKb.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pSym. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pRep1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pRep2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pRep4. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pRep5. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pLay.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pSh0. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pExit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

Section JSECZ.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  Hypothesis HAT : ATOP = bv_unsigned (en_sp en) - 8388608.
  Variable U : list (list Z).

  Lemma jh_ashz : ASec.ashz (jL (bv_unsigned (en_sp en)) V U) [] m.
  Proof using HAT J.
    intros x Hx HH _.
    pose proof (j_v208 en inp w V m mo J) as (B208 & B209).
    pose proof (j_usp en inp w V m mo J) as (R & _). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KEND in R. pose proof (j_Vsp _ _ _ _ _ _ J) as SP.
    pose proof (j_V _ _ _ _ _ _ J 6%nat) as B6.
    assert (B6' : 16 * V 6%nat <= 4095) by (rewrite (j_V6 _ _ _ _ _ _ J); Z.div_mod_to_equations; lia).
    pose proof (j_V _ _ _ _ _ _ J 0%nat) as B0. pose proof (j_V _ _ _ _ _ _ J 10%nat) as B10.
    unfold ABase.AIMG_HI, ABase.KLS, K_HIGH_MEM in Hx. rewrite HAT in Hx.
    unfold ASec.astartup_hulls, ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes,
      ABase.al_store, ABase.al_fake, ABase.al_ptr_array, jL in HH.
    cbn [ABase.al_V] in HH.
    rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222 in HH.
    rewrite ?jV_239, ?jV_240, ?jV_241, ?jV_258 in HH.
    rewrite ?jV_323, ?jV_406, ?jV_485 in HH.
    rewrite ?jV_486, ?jV_503, ?jV_584 in HH.
    repeat (match goal with H : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in H; destruct H end).
    cbn [fst snd] in *.
    destruct (Z_lt_le_dec x (32768 * V 0%nat + 4096 * V 10%nat + -8388608)) as [Lx | Gx].
    - apply (j_shad_zero en inp w V m mo J);
        [ unfold ABase.AIMG_HI; first [ (clear - Hx Lx B208 B209 SP R B6 B6' B0 B10; lia) | lia ]
        | unfold ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KLOW, AsanCtrl.LOW_SHADOW_ADDR, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH in *;
          first [ (clear - Hx Lx B208 B209 SP R B6 B6' B0 B10; lia) | lia ] |].
      intros bn Hin. unfold asan_vis_app in Hin.
      repeat (destruct Hin as [<- | Hin];
              [ cbn [fst snd zv]; intro Hb;
                first [ clear - Hb Hx Lx B209 SP R B6 B6'; lia
                      | match goal with N : ~ (_ <= x < _) |- False => apply N; clear - Hb B209; lia end ] |]).
      destruct Hin.
    - apply (j_stack_sh0 en inp w V m mo J). unfold j_shlo, shad, ASHOFF.
      rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - Gx Hx SP R B6 B6'. Z.div_mod_to_equations. lia.
  Qed.
End JSECZ.
