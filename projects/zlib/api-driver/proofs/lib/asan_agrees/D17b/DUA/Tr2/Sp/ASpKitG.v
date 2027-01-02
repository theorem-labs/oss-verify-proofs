(*                         (piece              ,                         ;            directs; api r2         , ASan pin
           , lps         ): D17b/DUA/Tr2/Sp/ASpKitG.v =           's relabel/e4 edition (            ) of the 11-15        
   D17b/DUA/Sp/ASpKitG.v (0 replay lines). Same names, same statements (stk_shz0_join3, afkA_eqonA, afkA_munchG). No image
   address or constant. Its imports' r2 texts: ASpKitS 80f32958 (mine), ASpKitB d6889ec5 / ASpKitW e33009c2 (            
   shz0_munchA, win_g1, outside_g1 keep their 11-15 statements), ShadowKitA, ASpKit, ASpPres, A_minvA (     ). *)
(* s5 (      ,                 ),            (G2, the ASan ORIGINAL image): Orig/ OWNER TEXT r0, NEW (no patched
   counterpart). What a CALL-MAKING fragment of the original's spine needs beyond the round's window kit (ASpKitW):
   in the original a callee's stack lies BELOW THE FRAME BASE ac_s1 F and target_run's real frame [ac_s1 F, ac_sp F)
   lies between it and the top of what the arm contract calls the stack (way (A)). ASpKitW's lemmas bound a
   callee's piece by ac_sp F from above, so they apply to such a window as they are; two facts do not carry over:
   - [stk_shz0_join3]: the stack's zero shadow over ARM_STACK_A below ac_sp F after a callee whose top is the
     frame base: three parts (below the callee: kept by the window; the callee's top k bytes: its post; the frame:
     kept by the window). ASpKitW.stk_shz0_join is the two-part form (the callee's top ends at ac_sp F);
   - [afkA_munchG]: the arm contract's locals in the fake frame across an ASpKitW.win_g1 window ([afkA_eqonA] is
     the general step; a copy of it is local to A_fr_RE r0). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame ASpInv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpPres A_minvA ASpKit ASpKitB ASpKitS ASpKitW.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section KitG.
  Context {rc : runConstT}.

  (** the stack's zero shadow below SP over ARM_STACK_A, after a callee rewrote the shadow of its top [k] bytes,
      which end at S1 < SP (S1 = target_run's frame base, SP = the frame's top) *)
  Lemma stk_shz0_join3 : forall W m m' SP S1 k,
    0 < k -> k mod 8 = 0 -> SP mod 8 = 0 -> S1 mod 8 = 0 -> S1 < SP -> k + (SP - S1) < ARM_STACK_A ->
    ARM_STACK_A <= SP -> SP <= 2^47 ->
    stk_shz0 psegs m SP ARM_STACK_A -> munch W m m' ->
    disjoint_from W (shadow_of (SP - ARM_STACK_A)) (Z.of_nat (nshz (SP - ARM_STACK_A) (ARM_STACK_A - k - (SP - S1)))) ->
    disjoint_from W (shadow_of S1) (Z.of_nat (nshz S1 (SP - S1))) ->
    stk_shz0 psegs m' S1 k -> stk_shz0 psegs m' SP ARM_STACK_A.
  Proof.
    intros W m m' SP S1 k K0 K8 S8 S18 LT KA SA S47 Z0 MU DJ1 DJ2 Z1. unfold stk_shz0 in *.
    set (n1 := ARM_STACK_A - k - (SP - S1)) in *.
    assert (N1 : 0 < n1) by (unfold n1; lia).
    assert (P1 : shz0 psegs m' (SP - ARM_STACK_A) n1).
    { eapply shz0_munchA; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub; [| | | | | exact Z0]| exact MU| exact DJ1];
        unfold n1; lia. }
    assert (P3 : shz0 psegs m' S1 (SP - S1)).
    { eapply shz0_munchA; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub; [| | | | | exact Z0]| exact MU| exact DJ2];
        lia. }
    assert (E12 : shz0 psegs m' (SP - ARM_STACK_A) (n1 + k)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_app;
        [lia| lia| lia| unfold ARM_STACK_A in *; Z.div_mod_to_equations; lia
                       | unfold n1, ARM_STACK_A in *; Z.div_mod_to_equations; lia| unfold n1; lia| exact P1|].
      replace (SP - ARM_STACK_A + n1) with (S1 - k) by (unfold n1; lia). exact Z1. }
    assert (E : shz0 psegs m' (SP - ARM_STACK_A) ((n1 + k) + (SP - S1))).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_app;
        [lia| lia| lia| unfold ARM_STACK_A in *; Z.div_mod_to_equations; lia
                       | unfold n1, ARM_STACK_A in *; Z.div_mod_to_equations; lia| unfold n1; lia| exact E12|].
      replace (SP - ARM_STACK_A + (n1 + k)) with S1 by (unfold n1; lia). exact P3. }
    replace (n1 + k + (SP - S1)) with ARM_STACK_A in E by (unfold n1; lia). exact E.
  Qed.

  (** the arms' locals in the fake frame across a step that keeps their bytes and their shadow *)
  Lemma afkA_eqonA : forall F m m', afkA F m ->
    (forall a, (ac_fr F + 32 <= a < ac_fr F + 480) \/ (shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60) -> eqon m m' a) ->
    afkA F m'.
  Proof.
    intros F m m' ((bs & HB) & HS) K. split.
    - exists bs. eapply rw_cells_eqon; [exact HB|]. intros a Ha. cbn [cells_size csize] in Ha.
      unfold A_FK_LOC, A_FK_LOCSZ in Ha. rewrite Nat.add_0_r in Ha. change (Z.of_nat 448) with 448 in Ha. apply K. left. lia.
    - eapply rw_cells_eqon; [exact HS|]. intros a Ha. rewrite fkloc_shcells_size in Ha. change (Z.of_nat 56) with 56 in Ha.
      apply K. right. lia.
  Qed.

  (** the arms' locals across an ASpKitW.win_g1 window (the statics run, V, a callee's frame below the frame base
      and its shadow) *)
  Lemma afkA_munchG : forall F m m' W LOW, afkA F m -> munch W m m' -> wmono psegs m m' -> win_g1 F LOW W ->
    amem_rng (ac_fr F) 2048 -> HIGHMEM_LO <= LOW -> AddrA.img_hi <= ac_fr F ->
    ac_fr F + 2048 <= LOW -> LOW <= ac_s1 F -> ac_s1 F <= 2^47 -> afkA F m'.
  Proof.
    intros F m m' W LOW AK MU WM HW RF HL HI F1 LS S47. unfold amem_rng in RF.
    eapply afkA_eqonA; [exact AK|]. intros a Ha. rewrite shadow_of_div in Ha.
    apply (eqon_munchA W); [exact MU| exact WM| unfold SHB, HIGHMEM_LO in *; Z.div_mod_to_equations; lia|].
    eapply outside_g1; [exact HW| | | |]; unfold V_A, A_V_OFF, A_V_SIZE; rewrite ?shadow_of_div;
      unfold SHB, HIGHMEM_LO in *; Z.div_mod_to_equations; lia.
  Qed.
End KitG.
