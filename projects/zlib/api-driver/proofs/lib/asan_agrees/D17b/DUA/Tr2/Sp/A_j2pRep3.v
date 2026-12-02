(* r2 edition (the rename map; T-path imports re-pointed to their placed Tr2 homes) of tree T's                         md5               *)
(*            (J2-P,           ): ARep.athread at main's entry (layout jL, initial state jst, empty jX). The thread
   block (4096 * V 227) as the start-up left it: ctx / stack top / bottom, the fake-stack pointer, and zero runs
   (MZeroC at +80, 3088 bytes) under the 31 caches, the stats and the flags. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import MainExport MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import MState Mem Cells Step Frame Arr InitMem RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AImg ABase ARep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_j2pBase A_j2pStk A_j2pShd A_j2pImg A_j2pKb A_j2pSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_j2pRep1 A_j2pFldC A_j2pRep2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

Section JR3.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  Hypothesis HAT : ATOP = bv_unsigned (en_sp en) - 8388608.
  Variable U : list (list Z).
  Let usp := bv_unsigned (en_sp en).
  Let L := jL usp V U.

  (** the thread block's zero run [+80, +3168) *)
  Lemma j_tzero : forall k len, 80 <= k -> 0 <= len -> k + len <= 3168 ->
    rw_cells asegs m (4096 * V 227%nat + k) [CB (Z.to_nat len) (zeros len)].
  Proof.
    intros k len H1 H2 H3.
    pose proof (j_find en inp w V m mo J (MZeroC (ZAdd (ZMul (ZLit 4096) (ZV 227)) (ZLit 80)) 3088)
                  ltac:(vm_compute; reflexivity)) as Z0.
    cbn [mfact_ok zv] in Z0.
    pose proof (rw_zeros_sub asegs m _ 3088 (k - 80) len Z0 ltac:(lia) H2 ltac:(lia)) as Z1.
    replace (4096 * V 227%nat + 80 + (k - 80)) with (4096 * V 227%nat + k) in Z1 by lia. exact Z1.
  Qed.

  Lemma j_athread : ARep.athread L (jst L) jX m.
  Proof.
    pose proof (j_top en inp w V m mo J U) as TOP. pose proof (j_bot en inp w V m mo J U) as BOT.
    fold usp L in TOP, BOT.
    unfold ARep.athread. rewrite TOP, BOT.
    unfold L, ABase.al_t, ABase.al_ctx, ABase.al_fake, jL. cbn [ABase.al_V]. lazy [jV Nat.eqb].
    repeat (match goal with |- _ /\ _ => split end).
    - apply rw_cells_cons2; [jsym1 en inp w V m mo J|]. apply rw_cells_cons2; [jsym1 en inp w V m mo J|].
      jsym1 en inp w V m mo J.
    - jsym1 en inp w V m mo J.
    - (* the 31 class caches: empty, counts and sizes 0 *)
      intros c Hc. unfold K_NUM_CLASSES in Hc.
      unfold ARep.acache_cells, ARep.acache_addr, ABase.al_t, jL. cbn [ABase.al_V]. lazy [jV Nat.eqb]. exists (repeat (Z_to_bv 64 0) 16).
      unfold get_cls, jst, ainit, max_count. cbn [a_cls a_cinit jX ARep.x_cls ARep.xc_cache map app].
      split; [|split; [|reflexivity]].
      + apply (rw_cells_recast asegs m _ [CB 16 (zeros 16)]).
        * replace (4096 * V 227%nat + 208 + c * 80) with (4096 * V 227%nat + (208 + c * 80)) by lia.
          change 16%nat with (Z.to_nat 16). apply j_tzero; lia.
        * cbn. repeat split; exact I.
        * reflexivity.
        * reflexivity.
      + replace (4096 * V 227%nat + 208 + c * 80 + 16) with (4096 * V 227%nat + (224 + c * 80)) by lia.
        apply zeros_u32arr. cbn [Z.of_nat Pos.of_succ_nat]. apply j_tzero; lia.
    - exists (zeros 32). change 32%nat with (Z.to_nat 32). apply j_tzero; lia.
    - exists (repeat (Z_to_bv 64 0) 46). split; [|apply repeat_length].
      apply zeros_u64arr. cbn [Z.of_nat Pos.of_succ_nat]. apply j_tzero; lia.
    - jsym1 en inp w V m mo J.
    - exists (4096 * V 377%nat). split; [jsym1 en inp w V m mo J | right; reflexivity].
    - (* the stack's shadow above ATOP, writable *)
      pose proof (j_usp en inp w V m mo J) as (R & M16). pose proof (j_Vsp _ _ _ _ _ _ J) as SP.
      pose proof (j_V6 _ _ _ _ _ _ J) as E6. pose proof (j_V _ _ _ _ _ _ J 344%nat) as B344.
      pose proof (pfact_find V _ (PVar 344 0 1) (j_pfc en inp w V m mo J) ltac:(vm_compute; reflexivity)) as P1.
      cbn [pfact_ok] in P1.
      assert (B6 : 16 * V 6%nat <= 4095) by (rewrite E6; Z.div_mod_to_equations; lia).
      pose proof (j_V _ _ _ _ _ _ J 6%nat) as B6'. pose proof (j_v344 en inp w V m mo J) as (Q1 & Q2).
      pose proof (j_V _ _ _ _ _ _ J 0%nat) as B0. pose proof (j_V _ _ _ _ _ _ J 10%nat) as B10.
      apply (j_stack_shw en inp w V m mo J); unfold j_shlo, shad, shlen, ASHOFF; rewrite HAT;
        rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8.
      + Z.div_mod_to_equations. lia.
      + Z.div_mod_to_equations. lia.
      + Z.div_mod_to_equations. lia.
  Qed.
End JR3.
