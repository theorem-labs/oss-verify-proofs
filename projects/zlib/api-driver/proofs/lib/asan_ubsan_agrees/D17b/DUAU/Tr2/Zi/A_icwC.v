(*            (shared C5               , rules                ):                          ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET +      (         ,                              helper, item ICOPY;            row 29;           ):
                     (                  ): port_r4 +            , then retarget_r5 +            , one file per call:
   NO image literal (every address goes through AddrA names, which the port maps to AddrAU); no 6-8 digit decimal
   that is an image value (only 2^23 and listing line numbers in comments);                                       
   inflateCopy api-driver.asan-ubsan vs                EQUAL (338/338), so the 17b Both code offsets hold on AU.
   The data the walks read (the .got shadow-base cell, image bytes) come from the placed AU image facts (DAUImg,
   RtCellsA), so the AU build checks them; no image-data literal stands in the text.
   NO STATEMENT CHANGED. No      edit (every sentence under 1.5 s u). *)
(* over D17b/Both/DUA/Zi/A_icwC.v                                  (the mover's copy that stood in the cut tdc);       's edition s1-e2 = s1-e1                                  + this line only *)
(* DRAFT (              , by its copy of       's                    ): G3 of        gifts (                                      ), taker               
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(* pc-inflate            (       's ICOPY, layer 1): A_icwA.copy_walkA_ok past the state zalloc's hook when it
   GRANTED the copy C = A + 32 and the source HAS a window W:
   - the model: cut at the window's zalloc (ZLiftSplitA.zliftD_splitA with A_icModelA.icopy_k2_runA);
   - the machine: A_icF.aicA_zaC (KW) to the window's zalloc, the hook's own statement (A_hookFW.zalloc_hookA_ok);
     REFUSED: A_icF.aicA_zw0, the zfree hook (A_hookFW.zfree_hookA_ok) gives the state back, A_icF.aicA_zf, Z_MEM_ERROR;
     GRANTED W' = A2 + 32: A_icF.aicA_zwW, then A_icTailB.aicA_tail with the new window, Z_OK;
   - the post: A_copyCS.copy_postA at A_icwStmt.icopy_bytesA.
   ZLIB 1.4 EDITION (            ,           ): the machine opens with A_icwKitA.aicA_zamsA (aicA_zaC, the NEW
   __asan_memset(copy, 0, 7176) call, aicA_ms: KW); the frame's slot holds dest throughout; REFUSED: the failure tail
   stores NULL to dest->state (A_icStmt.aicA_fail_post), a store inside the destination's 112 bytes; GRANTED: the new
   window holds the source's first whave bytes, then the grant's own (the model: A_icModelA.icopy_win14).
   The section's variables are copy_walkA_ok's context at that point, as Show printed it, with the names of AddrA /
   ABase put back where it printed set-16 image literals (no image literal is left); the theorem takes all of them
   (Proof using All), so A_icwA passes its context in order.
   BOTH IMAGE (              , ed3, row G3-W2): the both aicA_enter keeps s1 = dest and gives (jk a4 a5) with the
   frame slot CB 8 jk; the both aicA_ms stores the shadow address of S + 88 into the slot. So the variable s1j is
   replaced by jk : list byte, FRM2 holds CB 8 jk, winA starts at the both register file (s1 = dest, s4 / s5 =
   pv + 64 / 72, s9 / s10 / s11 the shadow of pv + 72 / 64 / 80), the aicA_zamsA call passes jk (its KW also gives a4),
   the frame after the memset holds the shadow address of S + 88 (FRM4, FRM5), the both aicA_zw0 / aicA_zwW read no
   frame, and the both aicA_zf takes the slot word. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState Inflate InflateApi2.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ZLiftSplitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_copyCS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookFW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_icStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_icF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_icwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zi Require A_icModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_icTailA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_icTailB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_icwKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_i2wKitA.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepLawsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_icwB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_uwbodyF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_rkKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShzHeapA.

Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.
(** close a cell goal with a fact at the same address, up to ring arithmetic *)
Local Ltac at_addr X := match type of X with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ ?a _ => match goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ ?g _ =>
                    replace g with a by ring; exact X end end.

(** a shadow byte of the stack window [lo, sp) is off the tail's store with a new window W' *)
Lemma tail_out_shWA : forall lo sp pd A W' k a,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= lo -> lo + 8304 <= sp -> sp <= 2 ^ 47 -> sp mod 16 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng pd 112 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng A 7208 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng W' k -> sp - 8304 <= a < sp - 4208 \/ sp - 112 <= a < sp ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside [(sp - 112 - 4096, sp); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 112 - 4096), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 112 - 4096) + 512); (pd, pd + 112);
           (A + 32, A + 32 + 7176); (W', W' + k)] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a).
Proof.
  intros lo sp pd A W' k a LO LS SH S16 PD AM WM R. unfold amem_rng, HIGHMEM_LO, SHB in *.
  cbn [outside fst snd]. unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia.
  repeat split; try exact I; Z.div_mod_to_equations; lia.
Qed.

(** a window's shadow ends below the high memory *)
Lemma shz_belowA : forall P len, 0 <= P -> 0 < len -> P + len <= 2 ^ 47 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P len) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO.
Proof.
  intros P len P0 L0 PH. unfold shadow_of, SHB, nshz, HIGHMEM_LO. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

(** a window's shadow survives a store in the high memory (the frame, the frame slot) *)
Lemma high_shzA : forall (m m' : word -> option byte) lo hi P len, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(lo, hi)] m m' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= lo -> 0 <= P -> 0 < len -> P + len <= 2 ^ 47 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' P len.
Proof.
  intros m m' lo hi P len H MU SL P0 L0 PH.
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_uwbodyF.shz_munch; [exact P0| exact L0| exact H| exact MU|].
  pose proof (shz_belowA P len P0 L0 PH). cbn [disjoint_from fst snd]. split; [lia| exact I].
Qed.

(** zlib 1.4: a window's shadow survives __asan_memset(copy, 0, 7176) (A_icwKitA.aic_mswA: the copy, memset's stack
    window, that window's shadow) and, BOTH IMAGE (ed3), the both aicA_ms store into the frame slot [sp - 112, sp - 104) *)
Lemma mset_shzA : forall (m m' : word -> option byte) sp C P len, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P len ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwKitA.aic_mswA sp C ++ [(sp - 112, sp - 104)]) m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng C 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= sp - 112 - 4096 -> sp <= 2 ^ 47 ->
  sp mod 16 = 0 -> 0 <= P -> 0 < len -> P + len <= 2 ^ 47 -> (P + len <= sp - 112 - 4096 \/ sp - 112 <= P) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' P len.
Proof.
  intros m m' sp C P len H MU CM SL SH S16 P0 L0 PH D.
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_uwbodyF.shz_munch; [exact P0| exact L0| exact H| exact MU|].
  pose proof (shz_belowA P len P0 L0 PH) as UB.
  pose proof (A_rkKitA.sh_apart_stkF 112 P len sp ltac:(lia) ltac:(reflexivity) P0 L0 S16
                ltac:(unfold HIGHMEM_LO in SL; lia) D) as AP.
  assert (LB : 2147450880 <= shadow_of P)
    by (unfold shadow_of, SHB; pose proof (proj2 (Z.shiftr_nonneg P 3) P0); lia).
  unfold A_icwKitA.aic_mswA. cbn [disjoint_from fst snd app].
  unfold amem_rng, HIGHMEM_LO, SHB in CM, SL, UB.
  split; [clear - CM UB LB; lia|]. split; [clear - SL UB; lia|]. split; [exact AP| split; [clear - SL UB; lia| exact I]].
Qed.

(** BOTH IMAGE (ed3): what the both aicA_zamsA K0 / KW may have changed is __asan_memset's set (A_icwKitA.aic_mswA)
    and the frame slot [sp - 112, sp - 104) (the both aicA_ms stores into it): a cell run apart from both survives *)
Lemma msetC_cellsA : forall (m m' : word -> option byte) sp C X cs n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m X cs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwKitA.aic_mswA sp C ++ [(sp - 112, sp - 104)]) m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) = n ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng X n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= sp - 112 - 4096 -> sp <= 2 ^ 47 ->
  (X + n <= C \/ C + 7176 <= X) -> (X + n <= sp - 112 - 4096 \/ sp - 104 <= X) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' X cs.
Proof.
  intros m m' sp C X cs n H MU WM N AM SL SH D1 D2.
  eapply rw_cells_transport; [exact H| exact MU| exact WM|].
  unfold A_icwKitA.aic_mswA. cbn [disjoint_from fst snd app]. rewrite N.
  split; [exact D1|]. split; [clear - D2; lia|]. split; [| split; [clear - D2; lia| exact I]].
  unfold amem_rng, HIGHMEM_LO, SHB in AM, SL. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia.
  change (2 ^ 3) with 8. change (2 ^ 47) with 140737488355328 in *. clear - AM SL SH. Z.div_mod_to_equations. lia.
Qed.

(** ... and the zero shadow of an 8-aligned range of application memory apart from memset's stack window *)
Lemma msetC_shz0A : forall (m m' : word -> option byte) sp C P len, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P len ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwKitA.aic_mswA sp C ++ [(sp - 112, sp - 104)]) m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng C 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= sp - 112 - 4096 ->
  sp <= 2 ^ 47 -> sp mod 16 = 0 ->
  0 <= P -> P mod 8 = 0 -> len mod 8 = 0 -> 0 < len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng P len ->
  (P + len <= sp - 112 - 4096 \/ sp - 112 <= P) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' P len.
Proof.
  intros m m' sp C P len H MU CM SL SH S16 P0 P8 L8 L0 PM D.
  eapply A_icTailA.shz0_munchI; [exact H| exact MU| exact P0| exact P8| exact L8| exact L0|].
  unfold A_icwKitA.aic_mswA. cbn [disjoint_from fst snd app].
  unfold amem_rng, HIGHMEM_LO, SHB in CM, PM, SL. unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia.
  change (2 ^ 3) with 8. change (2 ^ 47) with 140737488355328 in *.
  clear - CM PM SL SH S16 P0 P8 L8 L0 D.
  repeat split; try exact I; Z.div_mod_to_equations; lia.
Qed.

(** the first n items of [the first n items of l, then r] are l's (the 1.4 window: whave bytes of the source's) *)
Lemma firstn_app_firstnA : forall {T} (n : nat) (l r : list T), (n <= length l)%nat ->
  firstn n (firstn n l ++ r) = firstn n l.
Proof.
  induction n as [|n IH]; intros l r H; [reflexivity|].
  destruct l as [|x l]; [cbn in H; lia|]. cbn [firstn app]. f_equal. apply IH. cbn in H. lia.
Qed.

(** release path (              ): aicA_fp across a free (fpk). The image and the frame (HighMem) are zone-apart by
    numbers; the two z_streams by the caller's zapart (client blocks); their shadows come back at RNG' *)
Lemma aicA_fp_fpkA `{rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} : forall L RNG RNG' sp pv pd,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk L RNG RNG' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= sp - 112 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart L pv 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of pv) 14 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart L pd 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of pd) 14 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.aicA_fp RNG sp pv pd -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.aicA_fp RNG' sp pv pd.
Proof.
  intros L RNG RNG' sp pv pd K HS ZV SV ZD SD (F1 & F2 & F3 & F4 & F5 & F6).
  refine (conj _ (conj _ (conj _ (conj SV (conj _ SD))))).
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact K| exact F1|].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_img.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI. lia.
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact K| exact F2|].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_hm. unfold HIGHMEM_LO in HS. lia.
  - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk _ _ _ _ _ K F3 ZV).
  - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk _ _ _ _ _ K F5 ZD).
Qed.

Section IcwC.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  Local Notation HBA p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n).

  Lemma nodup_apartA : forall {T} (l1 l2 : list T) x, List.NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
  Proof.
    induction l1 as [|a l1 IH]; intros l2 x ND I1 I2; [destruct I1|]. cbn in ND. apply List.NoDup_cons_iff in ND.
    destruct ND as [NI ND]. destruct I1 as [<-|I1]; [apply NI; apply in_or_app; right; exact I2| exact (IH l2 x ND I1 I2)].
  Qed.

  (** a block of the caller's arena and one of the library's lie apart *)
  Lemma blk_apartA : forall L RNG st LB LBL FK (m : word -> option byte) (b1 b2 : ablk3),
    AHEAPa L RNG st (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK) m -> In b1 LB -> In b2 LBL ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b1 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b2 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b2 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b1.
  Proof.
    intros L RNG st LB LBL FK m b1 b2 HP I1 I2.
    assert (NE : to_ablock b1 <> to_ablock b2).
    { intros E. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
      assert (ND' : List.NoDup (map to_ablock LB ++ map to_ablock LBL)).
      { rewrite <- map_app. exact (List.NoDup_app_remove_r _ _ ND). }
      apply (nodup_apartA _ _ (to_ablock b1) ND'); [apply in_map; exact I1| rewrite E; apply in_map; exact I2]. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                  (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ (in_or_app _ _ _ (or_introl I1)))))
                  (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ (in_or_app _ _ _ (or_intror I2))))) NE) as DJ.
    destruct b1 as [[p1 A1] n1], b2 as [[p2 A2] n2]. unfold ab3_addr, ab3_size. cbn in DJ |- *. lia.
  Qed.

  (** a client address of a smaller list at a higher sp is one of the larger list at the lower sp *)
  Lemma aclient_weakenA : forall LB LB' SP SP' a, SP <= SP' -> (forall bb, In bb LB' -> In bb LB) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB' SP' a ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB SP a.
  Proof.
    intros LB LB' SP SP' a HS HL Hc.
    destruct Hc as [Hc|[Hc|[(b0 & Hb & Hr)|(a' & Ha' & ->)]]].
    - left; lia.
    - right; left; exact Hc.
    - right; right; left. exists b0. split; [apply HL; exact Hb| exact Hr].
    - right; right; right. exists a'. split; [|reflexivity].
      destruct Ha' as [X|[X|(c & A0 & n & Hin & X)]]; [left; lia| right; left; exact X| right; right].
      exists c, A0, n. split; [apply HL; exact Hin| exact X].
  Qed.

  (** cells inside a heap block across a hook *)
  Lemma hpres_blk_cellsA : forall LB SP (m m' : word -> option byte) X cs bb,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hpresA CI LB SP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m X cs -> In bb LB ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr bb <= X ->
    X + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr bb
                                    + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size bb ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' X cs.
  Proof.
    intros LB SP m m' X cs bb HPR H HB B1 B2 B3. eapply (hpres_rw_cellsA AI); [exact HPR| exact H|].
    intros x Hx. split; [right; right; left; exists bb; split; [exact HB| lia]|].
    unfold A_hookStmt.hook_XA, PAEF_BLOCK. lia.
  Qed.

  (** a zero shadow inside a heap block that stays in the heap list *)
  Lemma pin_shz0A : forall L RNG st LB (m : word -> option byte) L' RNG' st' LB' m' p A0 n P len,
    AHEAPa L RNG st LB m -> In (HBA p A0 n) LB -> AHEAPa L' RNG' st' LB' m' -> In (HBA p A0 n) LB' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P len -> A0 <= P -> P + len <= A0 + n -> 0 <= P -> P mod 8 = 0 -> 0 < len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' P len.
  Proof.
    intros L RNG st LB m L' RNG' st' LB' m' p A0 n P len HP IN HP' IN' H B1 B2 P0 P8 L0.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepLawsA.shz0_keepK; [exact P0| exact P8| exact L0| exact H|].
    intros a Ha.
    exact (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A0 n a
                    HP IN HP' IN' ltac:(lia))).
  Qed.

  (** an addressable shadow inside a heap block that stays in the heap list *)
  Lemma pin_shzA : forall L RNG st LB (m : word -> option byte) L' RNG' st' LB' m' p A0 n P len,
    AHEAPa L RNG st LB m -> In (HBA p A0 n) LB -> AHEAPa L' RNG' st' LB' m' -> In (HBA p A0 n) LB' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P len -> A0 <= P -> P + len <= A0 + n -> 0 <= P -> P mod 8 = 0 -> 0 < len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' P len.
  Proof.
    intros L RNG st LB m L' RNG' st' LB' m' p A0 n P len HP IN HP' IN' H B1 B2 P0 P8 L0.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepLawsA.shz_keepK; [exact P0| exact P8| exact L0| exact H|].
    intros a Ha.
    exact (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A0 n a
                    HP IN HP' IN' ltac:(lia))).
  Qed.

  (** a heap block's placement and shadow-writable window, from the heap *)
  Lemma blk_win_ofA : forall L RNG st LB (m : word -> option byte) p A0 n,
    AHEAPa L RNG st LB m -> In (HBA p A0 n) LB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwKitA.blk_winA RNG m A0 n.
  Proof.
    intros L RNG st LB m p A0 n HP IN.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A0 n HP IN)
      as (_ & (B & _) & _ & _ & _ & _ & _ & R).
    exact (conj B R).
  Qed.

  (** a zero shadow of the stack across a call that keeps the client addresses but [hook_XA] *)
  Lemma hook_shz0_stkA : forall LB SP (m m' : word -> option byte) P len,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hpresA CI LB SP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= P -> P + len <= 2 ^ 47 ->
    P mod 8 = 0 -> 0 < len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' P len.
  Proof.
    intros LB SP m m' P len HPR H PA PB P8 L0. pose proof (@ATOP_lo rc) as AL.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepLawsA.shz0_keepK; [lia| exact P8| exact L0| exact H|].
    intros a Ha. refine (proj1 (HPR (shadow_of a) _ _ _)).
    - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations. lia.
    - apply (shadow_clientA AI). lia.
    - unfold A_hookStmt.hook_XA, PAEF_BLOCK, shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations. lia.
  Qed.

  Variable L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Variable d : DS.
  Variable s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA.
  Variables LB LBL : list ablk3.
  Variable FK : list ablock.
  Variable HA : Z → option Z.
  Variable m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem.
  Variables ra gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word.
  Variable FR : bvmap 5 word.
  Variable fc : bv 32.
  Variables lo pv pd S W : Z.
  Variable z : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm.
  Variable st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state.
  Variables z0 z1 pdj b1 b2 b2' b3 b4 b5 wb : list byte.
  Variables opq mode wbits whave lc dc nx : Z.
  Variable HP : AHEAPa L RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s) (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK) m.
  Variable RV : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV.
  Variable HCI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA CI.
  Variable LREL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL.
  Variable AEF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m d.
  Variable SCH : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 d < 2 ^ 32.
  Variable AN0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d.
  Variable AN2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d + 2 < 2 ^ 31.
  Variable CFG : Forall (λ b : Z, 0 <= b < 256) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d).
  Variable IDS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ids_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d).
  Variable MI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m.
  Variable RT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m.
  Variable spZ : Z.
  Variable ST : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo spZ.
  Variable LOA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo.
  Variable LOH : 17594333495296 <= lo.
  (* the budget is stated as ICOPY_STK_A (112 + AFREE_STACK); the proofs split its numeric copy, a let *)
  Variable LOS0 : lo + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwStmt.ICOPY_STK_A <= spZ.
  Let LOS : lo + (112 + 8192) <= spZ := LOS0.
  Variable SPT : spZ <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L.
  Variable SP16 : spZ mod 16 = 0.
  Variable SZ00 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m spZ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwStmt.ICOPY_STK_A.
  Let SZ0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m spZ (112 + 8192) := SZ00.
  Variable RA2 : bv_unsigned ra mod 2 = 0.
  Variable FRM0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc.
  Variable U2 : In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.A_HOOK_MRA] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L).
  Variable U1 : In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L).
  Variable UF : In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.A_IC_RA_ZF] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L).
  Variable ZSC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwStmt.zs_cellsA z0 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.A_FA_ZALLOC OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.A_FA_ZFREE opq z1).
  Variable PV0 : 0 < pv.
  Variable PV8 : pv mod 8 = 0.
  Variable SHZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112.
  Variable PVR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng pv 112.
  Variable PVI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= pv.
  Variable PVS : pv + 112 <= lo ∨ spZ <= pv.
  Variable OPQ : 0 <= opq < 2 ^ 64.
  Variable bP : ablk3.
  Variable HbP : In bP LB.
  Variable PB1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bP <= pv.
  Variable PB2 : pv + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bP + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size bP.
  Variable SSC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwStmt.is_cellsA pv mode b1 wbits b2 whave b2' W b3 lc dc b4 nx b5).
  Variable SHS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S 7176.
  Variable pS : aptrA.
  Variables AS nS : Z.
  Variable HSB : In (pS, AS, nS) LBL.
  Variable ES : S = AS + 32.
  Variable ESZ : S + 7176 <= AS + nS.
  Variable MR : 16180 <= mode <= 16211.
  Variable LCR : 0 <= lc < 2 ^ 64.
  Variable DCR : 0 <= dc < 2 ^ 64.
  (* 17b, FORM A (      's edition s1-e1 of the moved text         ): copy_walkA's new premise, under `id` away from
     lia; handed to A_icTailB.aicA_tail_ok; nothing else differs *)
  Variable LDE : id (((S + 1384 <=? lc) && (lc <=? S + 7156)) = ((S + 1384 <=? dc) && (dc <=? S + 7156))).
  Variable NXR : S + 1384 <= nx <= S + 1384 + 5776.
  Variable WR : 0 <= W < 2 ^ 64.
  Variable WINF : W ≠ 0 → 0 <= wbits <= 23 ∧ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m W [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (2 ^ wbits)) wb] ∧ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m W (2 ^ wbits) ∧ (W + 2 ^ wbits <= S ∨ S + 7176 <= W) ∧ 0 <= whave <= 2 ^ wbits ∧ ∃ (p : aptrA) (A n : Z), In (p, A, n) LBL ∧ W = A + 32 ∧ W + 2 ^ wbits <= A + n.
  Variable PDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pd [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 112 pdj].
  Variable PD8 : pd mod 8 = 0.
  Variable PD0 : 0 < pd.
  Variable SHD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pd 112.
  Variable PDR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng pd 112.
  Variable PDI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= pd.
  Variable PDS : pd + 112 <= lo ∨ spZ <= pd.
  Variable bD : ablk3.
  Variable HbD : In bD LB.
  Variable DB1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bD <= pd.
  Variable DB2 : pd + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bD + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size bD.
  Variable PDV : pd + 112 <= pv ∨ pv + 112 <= pd.
  Variable FSTK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L - lo).
  Variable FSTKS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of lo) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L) - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of lo).
  Variable FIMG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo).
  Variable FIMGS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo).
  Variable FPD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG pd 112.
  Variable FPDS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of pd) 14.
  Variable FPV : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG pv 112.
  Variable FPVS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of pv) 14.
  Variable ISC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inflate.inflateStateCheck st = false.
  Variable WBE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits st = wbits.
  Variable WHE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_whave st = whave.
  Variable w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Prog.blk.
  Variable EW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window_blk st = Some w.
  Variable WEQ : W = 0 ↔ Some w = None.
  Variable AL : 140735332483072 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP.
  Variable AH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= 140737479966720.
  Variable TOP47 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L <= 2 ^ 47.
  Variable NZP : Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz pv 112) = 14.
  Variable NZD : Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz pd 112) = 14.
  Variable A16S : AS mod 16 = 0.
  Variable ASHS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_shadow m AS nS.
  Variable APS : bP.1.2 + bP.2 <= AS ∨ AS + nS <= bP.1.2.
  Variable ADS : bD.1.2 + bD.2 <= AS ∨ AS + nS <= bD.1.2.
  Variable GEO : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.aicA_geo spZ lo pv pd.
  Variable FP0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.aicA_fp RNG spZ pv pd.
  Variable BS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.aicA_blk RNG lo pv pd S.
  Variable m1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem.
  Variable jk : list byte.
  Variables a4' a5' : word.
  Variable MU1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(spZ - 112, spZ)] m m1.
  Variable WM1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m1.
  Variable MI1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1.
  Variable RT1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m1.
  Variable ST1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 lo (spZ - 112).
  Variable b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Prog.blk.
  Variable g : Z → Z.
  Variable d1 : DS.
  Variable st1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA.
  Variable RNG1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Variable FPLE1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG RNG1.
  Variables t0' t1' t2' a1' a2' a3'' a4'' a5'' a6'' a7'' t3' t4' t5' t6' : word.
  Variable m2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem.
  Variable p : aptrA.
  Variable ED1 : d1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_n (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks d ([(b, (p, 32 + 1 * 7176))] ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.m32 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d + 1)).
  Variable EB : b = Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d).
  Variable A : Z.
  Variable HP2 : AHEAPa L RNG1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m st1) ([{| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_kind := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr := A; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size := 32 + 1 * 7176 |}] ++ map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK) m2.
  Variable PSO : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so st1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so s.
  Variable AEF2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m2 d1.
  Variable MI2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2.
  Variable ST2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 lo (spZ - 112).
  Variable RT2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m2.
  Variable HPR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hpresA CI (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK) (spZ - 112) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA m1 m2.
  Variable FRM2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 (spZ - 112) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 jk; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s11; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s10; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s9; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s8; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s7; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s6; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s5; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s4; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s3; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s2; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s1; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 ra].
  Variable FP1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.aicA_fp RNG1 spZ pv pd.
  Variable USP : bv_unsigned (wz spZ) = spZ.
  Variable KEEP2 : ∀ a : Z, 0 <= a < 2 ^ 64 → OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK) spZ a → ¬ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_copyCS.copyX pd a → m2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) ∧ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) ≠ None → wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) ≠ None).
  Variable SZ020 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 spZ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwStmt.ICOPY_STK_A.
  Let SZ02 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 spZ (112 + 8192) := SZ020.
  Variable ZSC2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 pv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwStmt.zs_cellsA z0 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.A_FA_ZALLOC OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.A_FA_ZFREE opq z1).
  Variable SSC2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwStmt.is_cellsA pv mode b1 wbits b2 whave b2' W b3 lc dc b4 nx b5).
  Variable PDC2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 pd [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 112 pdj].
  Variable SHZ2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 pv 112.
  Variable SHS2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 S 7176.
  Variable SHD2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 pd 112.
  Variable HDR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (1 * 7176))].
  Variable body : list byte.
  Variable BODY : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 (A + 32) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (7176%nat) body].
  Variable FRB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG1 A (32 + 1 * 7176).
  Variable FRBS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad A) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen (32 + 1 * 7176 + 7)).
  Variable ABKC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk A (A + (32 + 1 * 7176)).
  Variable A16C : A mod 16 = 0.
  Variable ASHC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_shadow m2 A (32 + 1 * 7176).
  Variable WINC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwKitA.blk_winA RNG1 m2 A (32 + 1 * 7176).
  Variable WINP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwKitA.blk_winA RNG1 m2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bP) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size bP).
  Variable WIND : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwKitA.blk_winA RNG1 m2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bD) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size bD).
  Variable WINS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwKitA.blk_winA RNG1 m2 AS nS.
  Variable NEWB : ∀ bb : ablock, In bb (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK) → OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr bb + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size bb <= A ∨ A + (32 + 1 * 7176) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr bb.
  Variable APC : bP.1.2 + bP.2 <= A ∨ A + (32 + 1 * 7176) <= bP.1.2.
  Variable ADC : bD.1.2 + bD.2 <= A ∨ A + (32 + 1 * 7176) <= bD.1.2.
  Variable ASC : AS + nS <= A ∨ A + (32 + 1 * 7176) <= AS.
  Variable ABKC' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI <= A ∧ A + (32 + 1 * 7176) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS ∨ 17594333495296 <= A ∧ A + (32 + 1 * 7176) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP.
  Variable BC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.aicA_blk RNG1 lo pv pd (A + 32).
  Variable BS1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.aicA_blk RNG1 lo pv pd S.
  Variable SCX : S + 7176 <= A + 32 ∨ A + 32 + 7176 <= S.
  Variable SHC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 (A + 32) 7176.
  Variable NEWX : ∀ a : Z, A <= a < A + (32 + 1 * 7176) →¬ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK) spZ a.

  Local Notation HLC := ([HBA p A (32 + 1 * 7176)] ++ map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK).

  Theorem winA :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG1
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zliftD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.req_fa OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.G0 (fun hk : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zhooks OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zghost => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zi.A_icModelA.icopy_k st (Some (b, g)) hk) d1)
      st1
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_copyCS.copy_postA AI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwStmt.icopy_bytesA S W mode wbits whave lc dc nx opq z0 z1 b1 b2 b2' b3 b4 b5 wb)
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.inf_blksA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwStmt.icopy_keepA 2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwStmt.ICOPY_STK_A ra (wz spZ) gp (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A)
         s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pd z st m)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.A_IC_RA_ZA) (wz (spZ - 112)) gp (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) t0' t1' t2' s0 (wz pd) (wz (A + 32))
               a1' a2' a3'' a4'' a5'' a6'' a7'' (wz S) (wz 7176) (wz (pv + 64)) (wz (pv + 72)) (wz (pv + 80)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
               (wz pv) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 64))) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80))) t3' t4' t5' t6')
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.A_IC_RA_ZA) fc None m2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof using All.
    (* ABKC' as copy_walkA_ok has it (the section names ABase's bounds) *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in ABKC'.
    assert (WNZ : W <> 0) by (intros X; apply WEQ in X; discriminate X).
    destruct (WINF WNZ) as (WB8 & WBC & WSH & WSA & WHR & pW & AW & nW & HWB & EWA & EWZ).
    assert (P2 : 1 <= 2 ^ wbits <= 8388608).
    { split; [change 1 with (2 ^ 0)| change 8388608 with (2 ^ 23)]; apply Z.pow_le_mono_r; lia. }
    assert (AHI : AddrAU.img_hi <= A) by (clear - ABKC'; lia).
    assert (AAM : amem_rng A 7208) by (clear - ABKC' AH; unfold amem_rng, HIGHMEM_LO, SHB; lia).
    pose proof PDR as PDR'. unfold amem_rng, HIGHMEM_LO, SHB in PDR'.
    assert (SLH : HIGHMEM_LO <= spZ - 112) by (clear - LOH LOS; unfold HIGHMEM_LO; lia).
    assert (SLH4 : HIGHMEM_LO <= spZ - 112 - 4096) by (clear - LOH LOS; unfold HIGHMEM_LO; lia).
    assert (SPH : spZ <= 2 ^ 47) by (clear - SPT TOP47; lia).
    pose proof BS1 as (S0P & S8X & SMR & _ & SLO & _).
    pose proof BC as (C0P & BC8 & CMR & _ & CLO & CPVX & CPDX & _).
    (* the old window's block: placement, window, apart from the caller's other blocks and from the copy *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pW AW nW HP2
                  (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl (in_map to_ablock _ _
                                                                            (in_or_app _ _ _ (or_intror HWB))))))))
      as (NBW & (ABKW & _ & _ & A16W) & R1W & _ & _ & _ & _ & _).
    pose proof ABKW as ABKW'.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in ABKW'.
    assert (WAM : amem_rng W (2 ^ wbits)) by (clear - ABKW' AH EWA EWZ; unfold amem_rng, HIGHMEM_LO, SHB; lia).
    assert (WLO : W + 2 ^ wbits <= lo) by (clear - ABKW' EWA EWZ LOA LOH; lia).
    assert (WHI : AddrAU.img_hi <= AW) by (clear - ABKW'; lia).
    pose proof (blk_apartA _ _ _ _ _ _ _ _ _ HP HbP HWB) as APW.
    pose proof (blk_apartA _ _ _ _ _ _ _ _ _ HP HbD HWB) as ADW.
    unfold ab3_addr, ab3_size in APW, ADW. cbn [fst snd] in APW, ADW.
    pose proof (NEWB (to_ablock (pW, AW, nW))
                  (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ (in_or_app _ _ _ (or_intror HWB)))))) as ACW.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size
      to_ablock fst snd] in ACW.
    pose proof PB1 as PB1'. pose proof PB2 as PB2'. pose proof DB1 as DB1'. pose proof DB2 as DB2'.
    unfold ab3_addr, ab3_size in PB1', PB2', DB1', DB2'.
    assert (WPV : W + 2 ^ wbits <= pv \/ pv + 112 <= W) by (clear - APW PB1' PB2' EWA EWZ; lia).
    assert (WPD : W + 2 ^ wbits <= pd \/ pd + 112 <= W) by (clear - ADW DB1' DB2' EWA EWZ; lia).
    assert (WC : W + 2 ^ wbits <= A + 32 \/ A + 32 + 7176 <= W) by (clear - ACW EWA EWZ; lia).
    (* the old window's bytes and shadow after the state's hook *)
    assert (HP1 : AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m1).
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m m1 _ HP MU1 WM1 _).
      constructor; [| constructor]; cbn [fst snd]. left; left. clear - LOA LOS SPH. lia. }
    assert (WBC2 : rw_cells psegs m2 W [CB (Z.to_nat (2 ^ wbits)) wb]).
    { eapply (hpres_rw_cellsA AI); [exact HPR| eapply rw_cells_transport; [exact WBC| exact MU1| exact WM1|]|].
      + cbn [disjoint_from fst snd cells_size csize]. split; [| exact I]. left. clear - WLO LOS P2. lia.
      + intros x Hx. cbn [cells_size csize] in Hx.
        split.
        * right; right; left. exists (to_ablock (pW, AW, nW)).
          split; [apply in_or_app; left; apply in_map; apply in_or_app; right; exact HWB| cbn; clear - Hx EWA EWZ P2; lia].
        * unfold A_hookStmt.hook_XA, PAEF_BLOCK. clear - Hx EWA WHI P2. lia. }
    assert (WSH2 : shz psegs m2 W (2 ^ wbits)).
    { assert (WSH1 : shz psegs m1 W (2 ^ wbits)).
      { eapply (high_shzA m m1 (spZ - 112) spZ); [exact WSH| exact MU1| exact SLH| clear - EWA WHI; lia| lia|].
        clear - WAM. unfold amem_rng, HIGHMEM_LO, SHB in WAM. lia. }
      eapply (pin_shzA _ _ _ _ _ _ _ _ _ _ pW AW nW W (2 ^ wbits) HP1
                (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ (in_or_app _ _ _ (or_intror HWB)))))
                HP2 (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl (in_map to_ablock _ _
                                                                              (in_or_app _ _ _ (or_intror HWB))))))) WSH1);
        [clear - EWA; lia| clear - EWZ; lia| clear - EWA WHI; lia| rewrite EWA; clear - A16W; Z.div_mod_to_equations; lia
        | lia]. }
    clear WINF WBC WSH HP1.
    hide PVS. hide PDS. hide PDV. hide APS. hide ADS. hide APC. hide ADC. hide ASC. hide ABKC'. hide SCX.
    hide WEQ. hide PDR'. hide APW. hide ADW. hide ACW. hide ABKW'. hide WSA. hide WPV. hide WPD. hide WC.
    hide CPVX. hide CPDX.
    (* the model: the window's zalloc, then the continuation *)
    assert (SHL : shl32 1 (is_wbits st) = 2 ^ wbits).
    { rewrite WBE. unfold shl32, wrap32. rewrite Z.shiftl_1_l by lia. change 4294967295 with (Z.ones 32).
      rewrite Z.land_ones by lia. apply Z.mod_small. clear - P2. lia. }
    eapply (A_icwKitA.zliftD_extA RESV req_fa G0 _
              (fun hk : zhooks zghost => sbind (zalloc hk (2 ^ wbits) 1) (fun r2 => A_icModelA.icopy_k2 st b r2 hk)));
      [intros hk; rewrite (A_icModelA.icopy_k_winA hk st b g w EW), SHL; reflexivity|].
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ZLiftSplitA.zliftD_splitA (amallocD RESV) afreeD req_fa G0
              (fun hk : zhooks zghost => zalloc hk (2 ^ wbits) 1)
              (fun r2 (hk : zhooks zghost) => A_icModelA.icopy_k2 st b r2 hk)).
    { intros t sc cf b' g' E. cbn in E. destruct (aef_bit sc (sched_ext cf) t); injection E as <- <-; split; reflexivity. }
    { intros b' t sc cf l a g' E. cbv beta in E |- *. rewrite A_icModelA.icopy_k2_runA in E |- *. injection E as <- <-.
      cbn. rewrite app_nil_r. reflexivity. }
    { intros b' t sc cf l N a g' _. exact (N _ _ (A_icModelA.icopy_k2_runA req_fa G0 st b b' t sc cf [])). }
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    (* the cells zaC reads *)
    pose proof (proj1 (A_icTailA.zs_cellsA_split m2 pv _ _ _ _ _ _) ZSC2) as (_ & _ & ZS64).
    destruct (unglueA _ _ _ _ ZS64) as [Z64 Z72]. destruct (unglueA _ _ _ _ Z72) as [_ Z80].
    destruct (unglueA _ _ _ _ Z80) as [Z80' _]. clear ZS64 Z72 Z80.
    cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in Z80'.
    pose proof (proj1 (A_icTailA.is_cellsA_split m2 S _ _ _ _ _ _ _ _ _ _ _ _ _ _) SSC2) as (_ & Q8 & Q88 & _).
    destruct (unglueA _ _ _ _ Q8) as [_ Q12]. destruct (unglueA _ _ _ _ Q12) as [_ Q56].
    destruct (unglueA _ _ _ _ Q56) as [Q56' _]. clear Q8 Q12 Q56.
    cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in Q56'.
    (* __asan_memset's stack window below the frame: its shadow is zero; the copy passes its region check *)
    assert (SZ2' : stk_shz0 psegs m2 (spZ - 112) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK).
    { unfold stk_shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK. unfold stk_shz0 in SZ02.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m2 (spZ - (112 + 8192))
                (112 + 8192)); [clear - LOH LOS; lia| clear; lia| clear; lia| clear; lia| clear - SPH; lia| exact SZ02]. }
    destruct (A_icwKitA.blk_win_asanA RNG1 m2 _ _ (A + 32) 7176 WINC ltac:(clear; lia) ltac:(clear; lia) ltac:(clear; lia))
      as [AWC2 SWC2].
    (* zlib 1.4: back from the hook, memset(copy, 0, 7176), the window test: at the window's zalloc, the copy all zero *)
    eapply (A_icwKitA.aicA_zamsA RNG1 FR fc spZ lo pv pd S (A + 32) W wbits A_hookStmt.A_FA_ZALLOC opq _ m2 body jk
              ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
      [ exact GEO| exact FP1| exact BS1| exact BC| exact SCX| exact ST2| exact MI2| exact RT2| exact SZ2'
      | unfold A_icStmt.aicA_frame; exact FRM2| exact Z64| at_addr Z80'| exact SHZ2| exact Q88| exact SHS2
      | exact BODY| exact SHC| exact AWC2| exact SWC2| exact WR
      | unfold A_hookStmt.A_FA_ZALLOC; lia| unfold A_hookStmt.A_FA_ZALLOC; reflexivity| exact OPQ
      | intros _; split; [at_addr Q56'| lia]| intros X; exfalso; exact (WNZ X)| ].
    intros _ m3 t0x t1x t2x a4x a5x a6x a7x t3x t4x t5x t6x MU3 WM3 MI3 RT3 ST3 SZ3 FRM3 BODY3.
    apply evtF_done.
    unfold A_icStmt.aicA_frame in FRM3. unfold A_icwKitA.aic_mswA in MU3. cbn [app] in MU3.
    (* the source's shadows after the memset *)
    assert (SHZ3 : shz0 psegs m3 pv 112).
    { eapply (msetC_shz0A m2 m3 spZ (A + 32) pv 112 SHZ2 MU3 CMR SLH4 SPH SP16);
        [clear - PV0; lia| exact PV8| reflexivity| lia| exact PVR|].
      clear - PVS LOS. unhide PVS. lia. }
    assert (SHS3 : shz0 psegs m3 S 7176).
    { eapply (msetC_shz0A m2 m3 spZ (A + 32) S 7176 SHS2 MU3 CMR SLH4 SPH SP16);
        [clear - S0P; lia| exact S8X| reflexivity| lia| exact SMR|].
      clear - SLO LOS. lia. }
    (* the heap and          's cells after the memset *)
    assert (HP3 : AHEAPa L RNG1 (psa_m st1) HLC m3).
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m2 m3 _ HP2 MU3 WM3 _).
      apply Forall_cons.
      { cbn [fst snd]. right; left. exists (HBA p A (32 + 1 * 7176)). split; [left; reflexivity| cbn; clear; lia]. }
      apply Forall_cons; [cbn [fst snd]; left; left; clear - LOA LOS SPH; lia|].
      (* the both aicA_ms: the frame slot [spZ - 112, spZ - 104), the last item *)
      apply Forall_cons; [| apply Forall_cons; [cbn [fst snd]; left; left; clear - LOA LOS SPH; lia| apply Forall_nil]].
      cbn [fst snd]. right; right; left.
      unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
      rewrite !Z.shiftr_div_pow2 by lia. clear - LOA LOS SPH SP16. Z.div_mod_to_equations. lia. }
    assert (AEF3 : aef_cells psegs PAEF_BLOCK PAEF_EXT m3 d1).
    { eapply aef_cells_munchA; [exact AEF2| exact MU3| exact WM3|].
      intros X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from fst snd].
      unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia.
      clear - HX LOA LOS AL AHI SP16. repeat split; try exact I; Z.div_mod_to_equations; lia. }
    (* the whole stack budget's zero shadow at m3: below and above memset's window from m2, the window from the call *)
    assert (SZ3A : shz0 psegs m3 (spZ - 8304) ((4096 + 4096) + 112)).
    { unfold stk_shz0 in SZ02. unfold stk_shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in SZ3.
      assert (X1 : shz0 psegs m3 (spZ - 8304) 4096).
      { eapply (msetC_shz0A m2 m3 spZ (A + 32));
          [| exact MU3| exact CMR| exact SLH4| exact SPH| exact SP16| clear - LOH LOS; lia
           | clear - SP16; Z.div_mod_to_equations; lia| reflexivity| lia
           | clear - LOH LOS SPH; unfold amem_rng, HIGHMEM_LO; lia| clear; lia].
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m2 (spZ - (112 + 8192))
                  (112 + 8192)); [clear - LOH LOS; lia| clear; lia| clear; lia| clear; lia| clear - SPH; lia| exact SZ02]. }
      assert (X3 : shz0 psegs m3 (spZ - 112) 112).
      { eapply (msetC_shz0A m2 m3 spZ (A + 32));
          [| exact MU3| exact CMR| exact SLH4| exact SPH| exact SP16| clear - LOH LOS; lia
           | clear - SP16; Z.div_mod_to_equations; lia| reflexivity| lia
           | clear - LOH LOS SPH; unfold amem_rng, HIGHMEM_LO; lia| clear; lia].
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m2 (spZ - (112 + 8192))
                  (112 + 8192)); [clear - LOH LOS; lia| clear; lia| clear; lia| clear; lia| clear - SPH; lia| exact SZ02]. }
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_app;
        [clear - LOH LOS; lia| lia| lia| clear - SP16; Z.div_mod_to_equations; lia
         | clear - SP16; Z.div_mod_to_equations; lia| clear - SPH; lia| |].
      - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_app;
          [clear - LOH LOS; lia| lia| lia| clear - SP16; Z.div_mod_to_equations; lia
           | clear - SP16; Z.div_mod_to_equations; lia| clear - SPH; lia| exact X1|].
        replace (spZ - 8304 + 4096) with (spZ - 112 - 4096) by lia. exact SZ3.
      - replace (spZ - 8304 + (4096 + 4096)) with (spZ - 112) by lia. exact X3. }
    (* the window's zalloc hook: one [zalloc hk (2 ^ wbits) 1] of the model *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ZLiftSplitA.implMDA_bindD_fwdA.
    { eapply (A_hookFW.zalloc_hookA_ok AI RESV G0 L RNG1 d1 st1 HLC m3);
        [ exact HP3| exact RV| exact HCI| exact MI3| exact ST3| exact LOA
        | unfold A_hookStmt.HOOK_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK; clear - LOS; lia
        | clear - SP16; Z.div_mod_to_equations; lia| clear - SPT; lia| exact U2| exact U1| exact RT3| exact AEF3
        | rewrite ED1; exact SCH| rewrite ED1; cbn [d_alloc_n sd_alloc_n]; rewrite m32_smallA by lia; lia
        | rewrite ED1; exact CFG| clear - P2; lia| lia
        | unfold A_hookStmt.HOOK_HDR_A; clear - NBW EWA EWZ; lia
        | exact (ITreeAU2.rng_fp_le _ _ _ _ FPLE1 FSTK)| exact (ITreeAU2.rng_fp_le _ _ _ _ FPLE1 FIMG)]. }
    intros o2 d2 st2 RNG2 ms2 HPOST2.
    unfold A_hookStmt.zalloc_hook_postA in HPOST2. cbv beta iota in HPOST2.
    destruct HPOST2 as (FPLE2 & u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & m4 & nb2
                        & NL2 & EMS2 & ED2 & HNB2 & HP4 & PSO2 & HBLK2 & AEF4 & MI4 & ST4 & RT4 & HPR2).
    subst ms2.
    assert (UZW : ret_pc (wz A_icStmt.A_IC_RA_ZW) = wz A_icStmt.A_IC_RA_ZW)
      by (apply ret_pc_even; unfold A_icStmt.A_IC_RA_ZW; lia).
    rewrite UZW.
    pose proof (ITreeAU2.fp_le_trans _ _ _ FPLE1 FPLE2) as FPLE12.
    assert (FP2 : A_icStmt.aicA_fp RNG2 spZ pv pd).
    { pose proof FP1 as (F1 & F2 & F3 & F4 & F5 & F6).
      refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))); eapply (ITreeAU2.rng_fp_le _ _ _ _ FPLE2); eassumption. }
    (* the frame, the source's z_stream and its shadow after the window's hook *)
    assert (FRM4 : rw_cells psegs m4 (spZ - 112)
                     [C8 (wz (shadow_of (S + 88))); C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3;
                      C8 s2; C8 s1; C8 s0; C8 ra]).
    { eapply (hpres_rw_cellsA AI); [exact HPR2| exact FRM3|]. intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
      split; [left; lia| unfold A_hookStmt.hook_XA, PAEF_BLOCK; lia]. }
    assert (ZSC3 : rw_cells psegs m3 pv (A_icwStmt.zs_cellsA z0 S A_hookStmt.A_FA_ZALLOC A_hookStmt.A_FA_ZFREE opq z1)).
    { eapply (msetC_cellsA m2 m3 spZ (A + 32) _ _ 112);
        [exact ZSC2| exact MU3| exact WM3| reflexivity| exact PVR| exact SLH4| exact SPH| |].
      - unhide CPVX. exact CPVX.
      - clear - PVS LOS. unhide PVS. lia. }
    assert (ZSC4 : rw_cells psegs m4 pv (A_icwStmt.zs_cellsA z0 S A_hookStmt.A_FA_ZALLOC A_hookStmt.A_FA_ZFREE opq z1)).
    { eapply (hpres_blk_cellsA _ _ m3 m4 pv _ (to_ablock bP)); [exact HPR2| exact ZSC3| | | |].
      - apply in_or_app; right; apply in_or_app; left; apply in_map; apply in_or_app; left; exact HbP.
      - cbn [to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr]. clear - PB1'. lia.
      - change (Z.of_nat (cells_size (A_icwStmt.zs_cellsA z0 S A_hookStmt.A_FA_ZALLOC A_hookStmt.A_FA_ZFREE opq z1)))
          with 112.
        cbn [to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
        clear - PB2'. lia.
      - exact PVI. }
    assert (SHZ4 : shz0 psegs m4 pv 112).
    { eapply (pin_shz0A _ _ _ _ _ _ _ _ _ _ (fst (fst bP)) (snd (fst bP)) (snd bP) pv 112 HP3
                (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl (in_map to_ablock _ _
                                                                          (in_or_app _ _ _ (or_introl HbP))))))) HP4
                (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl (in_map to_ablock _ _
                                                                     (in_or_app _ _ _ (or_introl HbP)))))))))
                SHZ3); [clear - PB1'; lia| clear - PB2'; lia| lia| exact PV8| lia]. }
    (* the stack's zero shadow below and above the tail's window, across zaC's store and the hook *)
    assert (SZL4 : forall P len, spZ - 8304 <= P -> P + len <= spZ -> P mod 8 = 0 -> 0 < len -> shz0 psegs m4 P len).
    { intros P len HQ0 HQ1 HQ8 HL0.
      eapply (hook_shz0_stkA _ _ m3 m4); [exact HPR2| | clear - HQ0 LOA LOS; lia| clear - HQ1 SPH; lia| exact HQ8
                                         | exact HL0].
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m3 (spZ - 8304)
                ((4096 + 4096) + 112)); [clear - LOH LOS; lia| clear - HQ0; lia| exact HL0| clear - HQ1; lia| clear - SPH; lia
                                      | exact SZ3A]. }
    (* the destination's bytes and shadow after the memset and the window's hook (both branches read them: the 1.4
       failure tail stores NULL to dest->state) *)
    assert (IND3 : In (to_ablock bD) HLC)
      by exact (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl (in_map to_ablock _ _
                                                                (in_or_app _ _ _ (or_introl HbD))))))).
    assert (PDC4 : rw_cells psegs m4 pd [CB 112 pdj]).
    { eapply (hpres_blk_cellsA _ _ m3 m4 pd _ (to_ablock bD)); [exact HPR2| | exact IND3| | | exact PDI].
      - eapply (msetC_cellsA m2 m3 spZ (A + 32) _ _ 112);
          [exact PDC2| exact MU3| exact WM3| reflexivity| exact PDR| exact SLH4| exact SPH| |].
        + unhide CPDX. exact CPDX.
        + clear - PDS LOS. unhide PDS. lia.
      - cbn [to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr]. clear - DB1'. lia.
      - cbn [cells_size csize to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size]. clear - DB2'. lia. }
    assert (SHD4 : shz0 psegs m4 pd 112).
    { eapply (pin_shz0A _ _ _ _ _ _ _ _ _ _ (fst (fst bD)) (snd (fst bD)) (snd bD) pd 112 HP3 IND3 HP4
                (in_or_app _ _ _ (or_intror IND3))); [| clear - DB1'; lia| clear - DB2'; lia| lia| exact PD8| lia].
      eapply (msetC_shz0A m2 m3 spZ (A + 32) pd 112 SHD2 MU3 CMR SLH4 SPH SP16);
        [clear - PD0; lia| exact PD8| reflexivity| lia| exact PDR|].
      clear - PDS LOS. unhide PDS. lia. }
    destruct o2 as [[bw gw]|].
    2: {
      (* ===== the window's zalloc DENIED: the state's block goes back to the heap; Z_MEM_ERROR ===== *)
      destruct HNB2 as [-> ->].
      apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ZLiftSplitA.zliftD_runA (amallocD RESV) afreeD req_fa G0
                      (fun hk : zhooks zghost => A_icModelA.icopy_k2 st b None hk) d2 _ _ RNG2 st2 _ _
                      (A_icModelA.icopy_k2_runA req_fa G0 st b None _ _ _ []))).
      cbn [A_icModelA.ick2_log A_icModelA.ick2_res zg_log zg_tick app rev].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
      pose proof (proj1 (A_icTailA.zs_cellsA_split m4 pv _ _ _ _ _ _) ZSC4) as (_ & _ & ZS64).
      destruct (unglueA _ _ _ _ ZS64) as [_ Z72]. clear ZS64.
      change [C8 (wz A_hookStmt.A_FA_ZFREE); C8 (wz opq); CB 24 z1]
        with ([C8 (wz A_hookStmt.A_FA_ZFREE); C8 (wz opq)] ++ [CB 24 z1]) in Z72.
      apply Startup_kit.rw_cells_app in Z72. destruct Z72 as [Z72 _].
      cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in Z72.
      eapply (A_icF.aicA_zw0_ok RNG2 FR fc spZ lo pv pd (A + 32) A_hookStmt.A_FA_ZFREE opq _ m4);
        [ exact GEO| exact FP2| exact MI4
        | at_addr Z72| exact SHZ4| unfold A_hookStmt.A_FA_ZFREE; lia| unfold A_hookStmt.A_FA_ZFREE; reflexivity
        | exact OPQ| clear - AHI AAM; unfold amem_rng, HIGHMEM_LO, SHB in AAM; lia| ].
      apply evtF_done.
      (* the zfree hook: one [zfree hk b] of the model *)
      eapply (implMDA_retswapA RESV).
      { apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ZLiftSplitA.zliftD_runA (amallocD RESV) afreeD req_fa G0
                        (fun hk : zhooks zghost => zfree hk b) d2 tt
                        (mkG (d_alloc_n d2) (d_sched32 d2) (d_cfg d2) [ZF b]) RNG2 st2 _ _ eq_refl)).
        pose proof (A_hookFW.zfree_hookA_ok AI RESV G0) as ZFH. unfold A_hookStmt.zfree_hookA in ZFH.
        eapply (ZFH L RNG2 d2 st2 _ m4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  (spZ - 112) lo A (32 + 1 * 7176) (32 + 1 * 7176) b p []).
        - exact HP4.
        - left. reflexivity.
        - rewrite ED2, ED1. cbn [d_blocks sd_alloc_n sd_blocks app blk_lookup]. rewrite N.eqb_refl. reflexivity.
        - exact MI4.
        - exact ST4.
        - exact LOA.
        - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK. clear - LOS. lia.
        - clear - SP16. Z.div_mod_to_equations. lia.
        - clear - SPT. lia.
        - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aunw. left.
          rewrite !unsigned_lit by (try unfold A_icStmt.A_IC_RA_ZF; lia).
          split; [lia|].
          split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.uc_stop; intros (X & _); lia|].
          split; [cbn; lia|]. split; [exact UF|].
          exact (ITreeAU2.rng_fp_le _ _ _ _ FPLE12 FSTK).
        - rewrite unsigned_lit by lia. lia.
        - rewrite unsigned_lit by (unfold A_icStmt.A_IC_RA_ZF; lia). unfold A_icStmt.A_IC_RA_ZF. lia.
        - rewrite unsigned_lit by (unfold A_icStmt.A_IC_RA_ZF; lia).
          unfold A_icStmt.A_IC_RA_ZF, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC. lia.
        - exact RT4.
        - eapply rng_sub; [exact (ITreeAU2.rng_fp_le _ _ _ _ FPLE12 FSTK)| lia| lia].
        - exact (ITreeAU2.rng_fp_le _ _ _ _ FPLE12 FIMG). }
      intros d' s' RNG' ms' HQ.
      unfold A_hookStmt.zfree_hook_postA in HQ. cbv beta iota in HQ.
      destruct HQ as (FPLE3 & v0 & v1 & v2 & va0 & va1 & va2 & va3 & va4 & va5 & va6 & va7 & v3 & v4 & v5 & v6 & m5
                      & EMS5 & ED5 & HP5 & PSO5 & MI5 & ST5 & RT5 & PRES5).
      subst ms'.
      assert (URZ : ret_pc (wz A_icStmt.A_IC_RA_ZF) = wz A_icStmt.A_IC_RA_ZF)
        by (apply ret_pc_even; unfold A_icStmt.A_IC_RA_ZF; lia).
      rewrite URZ.
      (* the free took the copy's block off the head of the heap list *)
      assert (NPF : ~ In p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.hb_ids (map to_ablock (LB ++ LBL) ++ FK))).
      { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_hb_ids AI _ _ _ _ _ HP3) as HID.
        change (List.NoDup (p :: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.hb_ids (map to_ablock (LB ++ LBL) ++ FK)))
          in HID.
        apply List.NoDup_cons_iff in HID. exact (proj1 HID). }
      assert (ELB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.lb_remove p ([] ++ HLC) = map to_ablock (LB ++ LBL) ++ FK).
      { change ([] ++ HLC) with (HBA p A (32 + 1 * 7176) :: (map to_ablock (LB ++ LBL) ++ FK)).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.lb_remove.
        rewrite stdpp.list_basics.list.filter_cons_False; [exact (lb_remove_noneA p _ NPF)|].
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_kind OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.abkind_eqb].
        rewrite N.eqb_refl. intros []. }
      rewrite ELB in HP5, PRES5.
      assert (FRM5 : rw_cells psegs m5 (spZ - 112)
                       [C8 (wz (shadow_of (S + 88))); C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3;
                        C8 s2; C8 s1; C8 s0; C8 ra]).
      { eapply (hpres_rw_cellsA AI _ _ (fun _ => False)); [intros a Ha HC _; exact (PRES5 a Ha HC)| exact FRM4|].
        intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx. split; [left; lia| intros []]. }
      (* release path: the free's fpk; the z_streams' zone-apartness and shadows from their heap blocks at RNG' *)
      assert (FP5 : A_icStmt.aicA_fp RNG' spZ pv pd).
      { destruct (blk_fpkA AI L RNG' (psa_m s') _ m5 (fst (fst bP)) (snd (fst bP)) (snd bP) pv 14 HP5
                    (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ (in_or_app _ _ _ (or_introl HbP)))))
                    ltac:(clear - PB1'; lia) ltac:(clear - PB2'; lia) ltac:(lia))
          as (ZPV & SPV).
        destruct (blk_fpkA AI L RNG' (psa_m s') _ m5 (fst (fst bD)) (snd (fst bD)) (snd bD) pd 14 HP5
                    (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ (in_or_app _ _ _ (or_introl HbD)))))
                    ltac:(clear - DB1'; lia) ltac:(clear - DB2'; lia) ltac:(lia))
          as (ZPD & SPD).
        refine (aicA_fp_fpkA L _ _ spZ pv pd FPLE3 _ ZPV SPV ZPD SPD FP2).
        pose proof GEO as (_ & _ & _ & G4 & _). exact G4. }
      (* back in inflateCopy: return Z_MEM_ERROR *)
      (* zlib 1.4: the failure tail stores NULL to dest->state: the destination's bytes and shadow after the free *)
      assert (INDF : In (to_ablock bD) (map to_ablock (LB ++ LBL) ++ FK))
        by (apply in_or_app; left; apply in_map; apply in_or_app; left; exact HbD).
      assert (PDC5 : rw_cells psegs m5 pd [CB 112 pdj]).
      { eapply (hpres_blk_cellsA _ _ m4 m5 pd _ (to_ablock bD));
          [intros a Ha HC _; exact (PRES5 a Ha HC)| exact PDC4| exact INDF| | | exact PDI].
        - cbn [to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr]. clear - DB1'. lia.
        - cbn [cells_size csize to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size]. clear - DB2'. lia. }
      assert (SHD5 : shz0 psegs m5 pd 112).
      { eapply (pin_shz0A _ _ _ _ _ _ _ _ _ _ (fst (fst bD)) (snd (fst bD)) (snd bD) pd 112 HP4
                  (in_or_app _ _ _ (or_intror IND3)) HP5 INDF SHD4);
          [clear - DB1'; lia| clear - DB2'; lia| lia| exact PD8| lia]. }
      destruct (A_hookF.rw_cells_split_CBA m5 pd 112 56 pdj ltac:(lia) PDC5) as [_ D56a].
      change (pd + Z.of_nat 56) with (pd + 56) in D56a.
      destruct (A_hookF.rw_cells_split_CBA m5 (pd + 56) (112 - 56) 8 (skipn 56 pdj) ltac:(lia) D56a) as [D56b _].
      eapply (A_icF.aicA_zf_ok RNG' FR fc spZ lo pv pd _ m5 (firstn 8 (skipn 56 pdj)) (wz (shadow_of (S + 88)))
                ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
        [ exact GEO| exact FP5| exact ST5| exact MI5| unfold A_icStmt.aicA_frame; exact FRM5| exact D56b| exact SHD5| ].
      unfold A_icStmt.aicA_fail_post. intros m6 MU6 WM6 MI6 STF D56'.
      unfold A_icStmt.aicA_ret. intros y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31.
      (* the heap after the store into the destination *)
      assert (HP6 : AHEAPa L RNG' (psa_m s') (map to_ablock (LB ++ LBL) ++ FK) m6).
      { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m5 m6 _ HP5 MU6 WM6 _).
        apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. right; left. exists (to_ablock bD).
        split; [exact INDF|].
        cbn [to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
        clear - DB1' DB2'. lia. }
      (* ---- the post: Z_MEM_ERROR, nothing allocated ---- *)
      unfold A_copyCS.copy_postA. cbv beta iota zeta. rewrite USP.
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_le_l _ _ _ _ FPLE12 FPLE3)|].
      do 14 eexists. exists FR, fc, m6, [], [].
      split; [reflexivity|].
      split; [exact FRM0|].
      split; [rewrite ED5, ED2, ED1; cbn [d_blocks sd_blocks sd_alloc_n app blk_remove]; rewrite N.eqb_refl; reflexivity|].
      split.
      { rewrite ED5, ED2, ED1. cbn [d_alloc_n d_blocks sd_alloc_n sd_blocks].
        rewrite (m32_smallA (d_alloc_n d + 1)) by lia. rewrite m32_smallA by lia. lia. }
      split; [intros b' []|]. split; [constructor|]. split; [exact I|].
      split; [exact HP6|].
      split; [rewrite PSO5, PSO2; exact PSO|].
      split.
      { rewrite ED5.
        eapply aef_cells_munchA; [exact (aef_cells_presA AI _ _ m4 m5 _ AEF4 HCI PRES5)| exact MU6| exact WM6|].
        intros X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from fst snd].
        clear - HX PDI. repeat split; try exact I; lia. }
      split; [exact MI6|].
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HP HP6 RT)|].
      split; [exact STF|].
      split.
      { unfold stk_shz0, A_icwStmt.ICOPY_STK_A, A_hookStmt.HOOK_STACK_A,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK.
        eapply (shz0_munch_amemA [(pd + 56, pd + 64)] m5 m6);
          [| exact MU6| | clear - LOH LOS; lia| clear - SP16; Z.div_mod_to_equations; lia| lia| clear - SPH; lia].
        - eapply (hook_shz0_stkA _ _ m4 m5); [intros a Ha HC _; exact (PRES5 a Ha HC)| | clear - LOA LOS; lia
                                             | clear - SPH; lia| clear - SP16; Z.div_mod_to_equations; lia| lia].
          apply SZL4; [lia| lia| clear - SP16; Z.div_mod_to_equations; lia| lia].
        - apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. clear - PDR'. unhide PDR'.
          unfold amem_rng, HIGHMEM_LO, SHB. lia. }
      split.
      { intros a Ha HC NX. destruct (KEEP2 a Ha HC NX) as [E2 W2].
        assert (NXX : ~ A_hookStmt.hook_XA a) by (intros X; apply NX; right; exact X).
        assert (HC3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI HLC (spZ - 112) a)
          by (eapply aclient_weakenA; [| | exact HC]; [lia| intros bb Hbb; apply in_or_app; right; exact Hbb]).
        destruct (HPR2 a Ha HC3 NXX) as [E4 W4].
        assert (HC5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI
                        (map to_ablock (LB ++ LBL) ++ FK) (spZ - 112) a)
          by (eapply aclient_weakenA; [| | exact HC]; [lia| intros bb Hbb; exact Hbb]).
        destruct (PRES5 a Ha HC5) as [E5 W5].
        pose proof (aclient_splitA AI _ _ _ _ _ _ _ HP HC) as SPL.
        assert (NA : ~ (A <= a < A + (32 + 1 * 7176))) by (intros R; exact (NEWX a R HC)).
        assert (NP : ~ (pd <= a < pd + 112)) by (intros X; apply NX; left; exact X).
        split; [| intros X; apply WM6, W5, W4, WM3, W2, X].
        transitivity (m5 (Mem.wa a));
          [apply (munch_keepA _ _ _ _ MU6 Ha); cbn [outside fst snd]; clear - NP; split; [lia| exact I]|].
        rewrite E5, E4.
        (* the memset wrote its stack window's shadow and left it zero, as it was at entry *)
        destruct (Z_le_gt_dec (shadow_of (spZ - 4240)) a) as [L1|L1];
          [destruct (Z_lt_ge_dec a (shadow_of (spZ - 112))) as [L2|L2]|].
        - unfold stk_shz0 in SZ0.
          assert (AI0 : AddrAU.img_hi <= a < 2^64)
            by (unfold shadow_of, SHB in L1; rewrite Z.shiftr_div_pow2 in L1 by lia; clear - L1 Ha LOH LOS;
                Z.div_mod_to_equations; lia).
          rewrite (shz0_byteA m3 _ _ a SZ3A), (shz0_byteA m _ _ a SZ0); [reflexivity| | exact AI0| | exact AI0];
            rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by (clear - LOH LOS; lia);
            unfold shadow_of, SHB in L1, L2 |- *; rewrite !Z.shiftr_div_pow2 in L1, L2 |- * by lia;
            clear - L1 L2 SP16 LOH LOS; Z.div_mod_to_equations; lia.
        - unfold shadow_of, SHB in L1, L2. rewrite !Z.shiftr_div_pow2 in L1, L2 by lia.
          transitivity (m2 (Mem.wa a)); [| exact E2]. apply (munch_keepA _ _ _ _ MU3 Ha). cbn [outside fst snd].
          unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia.
          clear - SPL NA L1 L2 SP16 LOA LOS. repeat split; try exact I; Z.div_mod_to_equations; lia.
        - unfold shadow_of, SHB in L1. rewrite !Z.shiftr_div_pow2 in L1 by lia.
          transitivity (m2 (Mem.wa a)); [| exact E2]. apply (munch_keepA _ _ _ _ MU3 Ha). cbn [outside fst snd].
          unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia.
          clear - SPL NA L1 SP16 LOA LOS. repeat split; try exact I; Z.div_mod_to_equations; lia. }
      split; [cbv [Z_MEM_ERROR]; lia|].
      split; [cbv [Z_MEM_ERROR Z_OK]; lia|]. split; reflexivity. }
    (* ===== the window's zalloc GRANTED: the new window W' = A2 + 32 ===== *)
    destruct HNB2 as (EBW & p2 & A2 & -> & ->).
    destruct (HBLK2 _ (or_introl eq_refl)) as (HDR2 & (wbody & WBODY) & FRB2 & FRBS2). clear HBLK2.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr] in HDR2, WBODY, FRB2, FRBS2.
    unfold req_fa, A_hookStmt.HOOK_HDR_A in HP4, ED2, WBODY, FRB2, FRBS2.
    rewrite Z.mul_1_r in WBODY.
    (* the model: Z_OK, the copy with both new blocks; nothing logged, no tick *)
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ZLiftSplitA.zliftD_runA (amallocD RESV) afreeD req_fa G0
                    (fun hk : zhooks zghost => A_icModelA.icopy_k2 st b (Some (bw, gw)) hk) d2 _ _ RNG2 st2 _ _
                    (A_icModelA.icopy_k2_runA req_fa G0 st b (Some (bw, gw)) _ _ _ []))).
    cbn [A_icModelA.ick2_log A_icModelA.ick2_res zg_log zg_tick app rev].
    apply (implMDA_nolog_retA RESV). cbv beta iota.
    (* the new window's block: placement, window, apart from every block before it *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p2 A2 (32 + 2 ^ wbits * 1) HP4
                  (or_introl eq_refl)) as (_ & (ABK2 & _ & _ & A162) & _ & _ & ASH2 & _ & _ & RRG2).
    assert (WIN2 : A_icwKitA.blk_winA RNG2 m4 A2 (32 + 2 ^ wbits * 1)) by exact (conj ABK2 RRG2).
    pose proof ABK2 as ABK2'.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in ABK2'.
    assert (NEWB2 : forall bb, In bb HLC ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr bb
                + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size bb <= A2
              \/ A2 + (32 + 2 ^ wbits * 1) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr bb).
    { intros bb Hbb.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP4) as ND.
      cbn [app] in ND. apply List.NoDup_cons_iff in ND.
      assert (NE : HBA p2 A2 (32 + 2 ^ wbits * 1) <> bb) by (intros E; apply (proj1 ND); rewrite E; exact Hbb).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP4
                    (or_introl eq_refl) (or_intror Hbb) NE) as DJ.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in DJ.
      clear - DJ. lia. }
    pose proof (NEWB2 (HBA p A (32 + 1 * 7176)) (or_introl eq_refl)) as N2C.
    pose proof (NEWB2 (to_ablock bP) (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl (in_map to_ablock _ _
                                                                    (in_or_app _ _ _ (or_introl HbP)))))))) as N2P.
    pose proof (NEWB2 (to_ablock bD) (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl (in_map to_ablock _ _
                                                                    (in_or_app _ _ _ (or_introl HbD)))))))) as N2D.
    pose proof (NEWB2 (to_ablock (pS, AS, nS)) (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl
                  (in_map to_ablock _ _ (in_or_app _ _ _ (or_intror HSB)))))))) as N2S.
    pose proof (NEWB2 (to_ablock (pW, AW, nW)) (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl
                  (in_map to_ablock _ _ (in_or_app _ _ _ (or_intror HWB)))))))) as N2W.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size
      to_ablock fst snd] in N2C, N2P, N2D, N2S, N2W.
    (* the new window's footprint and placement for the tail *)
    assert (AW2 : A_icTailB.aicA_win RNG2 m4 lo pv pd S (A + 32) (A2 + 32) wbits).
    { unfold A_icTailB.aicA_win.
      destruct (A_icwKitA.blk_win_asanA RNG2 m4 _ _ (A2 + 32) (2 ^ wbits) WIN2 ltac:(lia) ltac:(lia) ltac:(lia))
        as [AS2 SS2].
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj AS2 (conj SS2 _)))))))))))).
      - clear - ABK2'. lia.
      - clear - A162. Z.div_mod_to_equations. lia.
      - clear - ABK2' AH P2. unfold amem_rng, HIGHMEM_LO, SHB. lia.
      - clear - ABK2'. lia.
      - clear - ABK2' LOA LOH. lia.
      - clear - N2P PB1' PB2'. lia.
      - clear - N2D DB1' DB2'. lia.
      - clear - N2S ES ESZ. lia.
      - clear - N2C. lia.
      - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShzHeapA.shz_of_ablock_any psegs m4 A2 (32 + 2 ^ wbits * 1) (A2 + 32)
                  (2 ^ wbits) ASH2); clear - ABK2' A162 AH P2; Z.div_mod_to_equations; lia.
      - eapply rng_sub; [exact FRB2| clear; lia| clear; lia]. }
    assert (WW2 : A2 + 32 + 2 ^ wbits <= W \/ W + 2 ^ wbits <= A2 + 32) by (clear - N2W EWA EWZ; lia).
    hide N2C. hide N2P. hide N2D. hide N2S. hide N2W. hide WW2.
    (* the old window at m4 *)
    assert (INW3 : In (to_ablock (pW, AW, nW)) HLC)
      by exact (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl (in_map to_ablock _ _
                                                                (in_or_app _ _ _ (or_intror HWB))))))).
    assert (WBC4 : rw_cells psegs m4 W [CB (Z.to_nat (2 ^ wbits)) wb]).
    { eapply (hpres_blk_cellsA _ _ m3 m4 W _ (to_ablock (pW, AW, nW))); [exact HPR2| | exact INW3| | |].
      - eapply (msetC_cellsA m2 m3 spZ (A + 32) _ _ (2 ^ wbits));
          [exact WBC2| exact MU3| exact WM3| clear - P2; cbn [cells_size csize]; lia| exact WAM| exact SLH4| exact SPH| |].
        + unhide WC. exact WC.
        + clear - WLO LOS. lia.
      - cbn [to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr fst snd]. clear - EWA. lia.
      - cbn [cells_size csize to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size fst snd]. clear - EWA EWZ P2. lia.
      - clear - EWA WHI. lia. }
    assert (WSH4 : shz psegs m4 W (2 ^ wbits)).
    { eapply (pin_shzA _ _ _ _ _ _ _ _ _ _ pW AW nW W (2 ^ wbits) HP3 INW3 HP4
                (in_or_app _ _ _ (or_intror INW3)));
        [| clear - EWA; lia| clear - EWZ; lia| clear - EWA WHI; lia| rewrite EWA; clear - A16W; Z.div_mod_to_equations; lia
        | lia].
      eapply (mset_shzA m2 m3 spZ (A + 32) W (2 ^ wbits) WSH2 MU3 CMR SLH4 SPH SP16);
        [clear - EWA WHI; lia| lia| clear - WAM; unfold amem_rng, HIGHMEM_LO, SHB in WAM; lia| clear - WLO LOS; lia]. }
    assert (AWW : A_icTailB.aicA_win RNG2 m4 lo pv pd S (A + 32) W wbits).
    { unfold A_icTailB.aicA_win.
      destruct (A_icwKitA.blk_win_asanA RNG2 m4 _ _ W (2 ^ wbits)
                  (blk_win_ofA _ _ _ _ _ pW AW nW HP4 (in_or_app _ _ _ (or_intror INW3)))
                  ltac:(clear - EWA; lia) ltac:(clear - EWZ; lia) ltac:(lia)) as [ASW SSW].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pW AW nW HP4
                    (in_or_app _ _ _ (or_intror INW3))) as (_ & _ & R1W4 & _).
      refine (conj _ (conj _ (conj WAM (conj _ (conj WLO (conj WPV (conj WPD (conj WSA (conj WC
                (conj WSH4 (conj ASW (conj SSW _)))))))))))).
      - clear - EWA WHI. lia.
      - rewrite EWA. clear - A16W. Z.div_mod_to_equations. lia.
      - clear - EWA WHI. lia.
      - eapply rng_sub; [exact R1W4| clear - EWA; lia| clear - EWZ; lia]. }
    (* the tail's other inputs at m4 *)
    pose proof BS1 as (_ & BS8 & _ & BSI & _).
    assert (BS2 : A_icStmt.aicA_blk RNG2 lo pv pd S).
    { pose proof BS1 as (B1 & B2' & B3 & B4 & B5 & B6 & B7 & B8 & B9).
      refine (conj B1 (conj B2' (conj B3 (conj B4 (conj B5 (conj B6 (conj B7 (conj _ _))))))));
        eapply (ITreeAU2.rng_fp_le _ _ _ _ FPLE2); eassumption. }
    assert (BC2 : A_icStmt.aicA_blk RNG2 lo pv pd (A + 32)).
    { pose proof BC as (B1 & B2' & B3 & B4 & B5 & B6 & B7 & B8 & B9).
      refine (conj B1 (conj B2' (conj B3 (conj B4 (conj B5 (conj B6 (conj B7 (conj _ _))))))));
        eapply (ITreeAU2.rng_fp_le _ _ _ _ FPLE2); eassumption. }
    assert (SZ4 : stk_shz0 psegs m4 (spZ - 112) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK).
    { unfold stk_shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
      apply SZL4; [lia| lia| clear - SP16; Z.div_mod_to_equations; lia| lia]. }
    assert (INP3 : In (to_ablock bP) HLC)
      by exact (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl (in_map to_ablock _ _
                                                                (in_or_app _ _ _ (or_introl HbP))))))).
    assert (INC3 : In (HBA p A (32 + 1 * 7176)) HLC) by exact (or_introl eq_refl).
    assert (INS3 : In (to_ablock (pS, AS, nS)) HLC)
      by exact (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl (in_map to_ablock _ _
                                                                (in_or_app _ _ _ (or_intror HSB))))))).
    assert (SSC4 : rw_cells psegs m4 S (A_icwStmt.is_cellsA pv mode b1 wbits b2 whave b2' W b3 lc dc b4 nx b5)).
    { eapply (hpres_blk_cellsA _ _ m3 m4 S _ (to_ablock (pS, AS, nS))); [exact HPR2| | exact INS3| | | exact BSI].
      - eapply (msetC_cellsA m2 m3 spZ (A + 32) _ _ 7176);
          [exact SSC2| exact MU3| exact WM3| reflexivity| exact SMR| exact SLH4| exact SPH| |].
        + unhide SCX. exact SCX.
        + clear - SLO LOS. lia.
      - cbn [to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr fst snd]. clear - ES. lia.
      - change (Z.of_nat (cells_size (A_icwStmt.is_cellsA pv mode b1 wbits b2 whave b2' W b3 lc dc b4 nx b5))) with 7176.
        cbn [to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size
          fst snd]. clear - ES ESZ. lia. }
    (* the copy, all zero since the memset, after the window's hook *)
    assert (BODY4 : rw_cells psegs m4 (A + 32) [CB 7176 (repeat (Z_to_bv 8 0) 7176%nat)]).
    { eapply (hpres_blk_cellsA _ _ m3 m4 (A + 32) _ (HBA p A (32 + 1 * 7176))); [exact HPR2| exact BODY3| left; reflexivity| | |].
      - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr]. clear. lia.
      - match goal with |- context [Z.of_nat (cells_size ?c)] => change (Z.of_nat (cells_size c)) with 7176 end.
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
        clear. lia.
      - clear - AHI. lia. }
    assert (SHS4 : shz0 psegs m4 S 7176).
    { eapply (pin_shz0A _ _ _ _ _ _ _ _ _ _ pS AS nS S 7176 HP3 INS3 HP4 (in_or_app _ _ _ (or_intror INS3)));
        [exact SHS3| clear - ES; lia| clear - ES ESZ; lia| clear - BSI; lia| exact BS8| lia]. }
    assert (SHC4 : shz0 psegs m4 (A + 32) 7176).
    { eapply (pin_shz0A _ _ _ _ _ _ _ _ _ _ p A (32 + 1 * 7176) (A + 32) 7176 HP3 INC3 HP4
                (in_or_app _ _ _ (or_intror INC3))); [| clear; lia| clear; lia| clear - AHI; lia| exact BC8| lia].
      eapply (msetC_shz0A m2 m3 spZ (A + 32) (A + 32) 7176 SHC MU3 CMR SLH4 SPH SP16);
        [clear - C0P; lia| exact BC8| reflexivity| lia| exact CMR|].
      clear - CLO LOS. lia. }
    destruct (A_icwKitA.blk_win_asanA RNG2 m4 _ _ pv 112
                (blk_win_ofA _ _ _ _ _ (fst (fst bP)) (snd (fst bP)) (snd bP) HP4 (in_or_app _ _ _ (or_intror INP3)))
                PB1 PB2 ltac:(lia)) as [AWP SWP].
    destruct (A_icwKitA.blk_win_asanA RNG2 m4 _ _ pd 112
                (blk_win_ofA _ _ _ _ _ (fst (fst bD)) (snd (fst bD)) (snd bD) HP4 (in_or_app _ _ _ (or_intror IND3)))
                DB1 DB2 ltac:(lia)) as [AWD SWD].
    destruct (A_icwKitA.blk_win_asanA RNG2 m4 _ _ S 7176
                (blk_win_ofA _ _ _ _ _ pS AS nS HP4 (in_or_app _ _ _ (or_intror INS3)))
                ltac:(clear - ES; lia) ltac:(clear - ES ESZ; lia) ltac:(lia)) as [AWS SWS].
    destruct (A_icwKitA.blk_win_asanA RNG2 m4 _ _ (A + 32) 7176
                (blk_win_ofA _ _ _ _ _ p A (32 + 1 * 7176) HP4 (in_or_app _ _ _ (or_intror INC3)))
                ltac:(lia) ltac:(lia) ltac:(lia)) as [AWC SWC].
    (* the new window is no client address of the caller's heap *)
    assert (NEWX2 : forall a, A2 <= a < A2 + 32 + 2 ^ wbits ->
              ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) spZ a).
    { intros a Ha HC. destruct HC as [X|[X|[X|X]]].
      - clear - X Ha ABK2' LOA LOS LOH. lia.
      - destruct X as (iv & Hiv & R). pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as B.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B. clear - B R Ha ABK2'. lia.
      - destruct X as (bb & Hbb & R). pose proof (NEWB2 bb (in_or_app _ _ _ (or_intror Hbb))) as DJ. clear - DJ R Ha. lia.
      - destruct X as (a' & Ha' & ->).
        assert (A47 : 0 <= a' < 2^47).
        { destruct Ha' as [Ha'|[(iv & Hiv & R)|(cls & A1 & n1 & Hin & R)]]; [clear - Ha' AL; lia| |].
          - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as B.
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as B'.
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B. clear - B B' R. lia.
          - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hin)
              as (B0 & _ & B).
            cbn in B0, B. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0. clear - B0 B R AH. lia. }
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in Ha.
        rewrite Z.shiftr_div_pow2 in Ha by lia. clear - Ha A47 ABK2'. Z.div_mod_to_equations. lia. }
    (* back from the window's zalloc: s5 = W'; the three memcpy calls and the fix-ups with the new window *)
    eapply (A_icF.aicA_zwW_ok RNG2 FR fc spZ lo pv pd (A2 + 32) _ m4);
      [ exact GEO| exact FP2| clear - ABK2' AH; lia| ].
    eapply (A_icTailB.aicA_tail_ok RNG2 FR fc spZ lo pv pd S (A + 32) W (A2 + 32) wbits whave _ m4 z0 z1 pdj b1 b2 b2' b3 b4
              b5 wb (repeat (Z_to_bv 8 0) 7176%nat) wbody A_hookStmt.A_FA_ZALLOC A_hookStmt.A_FA_ZFREE opq mode lc dc nx ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              gp (wz RATP_A));
      [ exact GEO| exact FP2| exact BS2| exact BC2| exact SCX| exact ST4| exact MI4| exact RT4| exact SZ4| exact FRM4
      | exact ZSC4| exact SHZ4| exact AWP| exact SWP| exact PDC4| exact SHD4| exact AWD| exact SWD
      | exact SSC4| exact SHS4| exact AWS| exact SWS| exact BODY4| exact SHC4| exact AWC| exact SWC
      | exact LCR| exact DCR| exact LDE| exact NXR| exact WR| clear - ABK2' AH; lia
      | split; intros X; exfalso; [clear - X ABK2'; lia| exact (WNZ X)]
      | intros _; exact (conj WB8 (conj WHR (conj WBC4 AWW)))| intros _; exact (conj WBODY (conj AW2 WW2))| ].
    (* ===== the post: Z_OK, the copy on its new block with its new window ===== *)
    intros m5 MU5 WM5 MI5 ST5 SZ5 PDC5 CSC5 WB5.
    assert (WL : A_icTailB.wlenA (A2 + 32) wbits = 2 ^ wbits).
    { unfold A_icTailB.wlenA. destruct (Z.eqb_spec (A2 + 32) 0) as [E0|E0]; [clear - E0 ABK2'; lia| reflexivity]. }
    rewrite WL in MU5.
    (* the heap: both grants join the caller's blocks; the tail wrote client ranges only *)
    assert (HP5 : AHEAPa L RNG2 (psa_m st2) ([HBA p2 A2 (32 + 2 ^ wbits * 1)] ++ HLC) m5).
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m4 m5 _ HP4 MU5 WM5 _).
      apply Forall_cons; [cbn [fst snd]; left; left; clear - LOA LOS SPH; lia|].
      apply Forall_cons.
      { cbn [fst snd]. right; right; left.
        unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
        rewrite !Z.shiftr_div_pow2 by lia. clear - LOA LOS SPH SP16. Z.div_mod_to_equations. lia. }
      apply Forall_cons.
      { cbn [fst snd]. right; left. exists (to_ablock bD). split; [apply in_or_app; right; exact IND3|].
        cbn [to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
        clear - DB1' DB2'. lia. }
      apply Forall_cons.
      { cbn [fst snd]. right; left. exists (HBA p A (32 + 1 * 7176)). split; [right; left; reflexivity| cbn; lia]. }
      apply Forall_cons; [| apply Forall_nil].
      cbn [fst snd]. right; left. exists (HBA p2 A2 (32 + 2 ^ wbits * 1)). split; [left; reflexivity| cbn; lia]. }
    (* the stack's zero shadow: below and above the tail's window from m2, the window from the tail *)
    assert (OUT5 : forall a, spZ - 8304 <= a < spZ - 4208 \/ spZ - 112 <= a < spZ ->
              m5 (Mem.wa (shadow_of a)) = m4 (Mem.wa (shadow_of a))).
    { intros a Ha. apply (munch_keepA _ _ _ _ MU5).
      - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. clear - Ha SPH LOH LOS. Z.div_mod_to_equations. lia.
      - eapply tail_out_shWA; [exact LOH| | exact SPH| exact SP16| exact PDR| exact AAM| | exact Ha];
          [clear - LOS; lia| clear - ABK2' AH P2; unfold amem_rng, HIGHMEM_LO, SHB; lia]. }
    assert (FIN : stk_shz0 psegs m5 spZ A_icwStmt.ICOPY_STK_A).
    { clear - OUT5 SZL4 SZ5 LOH LOS SP16 SPH.
      unfold stk_shz0, A_icwStmt.ICOPY_STK_A, A_hookStmt.HOOK_STACK_A,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK.
      unfold stk_shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in SZ5.
      assert (X1 : shz0 psegs m5 (spZ - 8304) 4096).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepLawsA.shz0_keepK;
          [lia| clear - SP16; Z.div_mod_to_equations; lia| lia| | intros a Ha; apply OUT5; lia].
        apply SZL4; [lia| lia| clear - SP16; Z.div_mod_to_equations; lia| lia]. }
      assert (X3 : shz0 psegs m5 (spZ - 112) 112).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepLawsA.shz0_keepK;
          [lia| clear - SP16; Z.div_mod_to_equations; lia| lia| | intros a Ha; apply OUT5; lia].
        apply SZL4; [lia| lia| clear - SP16; Z.div_mod_to_equations; lia| lia]. }
      replace (spZ - (112 + 8192)) with (spZ - 8304) by lia.
      replace (112 + 8192) with ((4096 + 4096) + 112) by lia.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_app;
        [lia| lia| lia| clear - SP16; Z.div_mod_to_equations; lia| clear - SP16; Z.div_mod_to_equations; lia| lia| |].
      - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_app;
          [lia| lia| lia| clear - SP16; Z.div_mod_to_equations; lia| clear - SP16; Z.div_mod_to_equations; lia| lia
          | exact X1|].
        replace (spZ - 8304 + 4096) with (spZ - 112 - 4096) by lia. exact SZ5.
      - replace (spZ - 8304 + (4096 + 4096)) with (spZ - 112) by lia. exact X3. }
    unfold A_icStmt.aicA_ret. intros y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31.
    unfold A_copyCS.copy_postA. cbv beta iota zeta. rewrite USP.
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le _ _ _ FPLE12)|].
    do 14 eexists. exists FR, fc, m5, [(bw, (p2, 32 + 2 ^ wbits * 1)); (b, (p, 32 + 1 * 7176))],
      [(p2, A2, 32 + 2 ^ wbits * 1); (p, A, 32 + 1 * 7176)].
    split; [reflexivity|].
    split; [exact FRM0|].
    split; [rewrite ED2, ED1; reflexivity|].
    split.
    { rewrite ED2, ED1. cbn [d_alloc_n sd_alloc_n]. rewrite (m32_smallA (d_alloc_n d + 1)) by lia.
      rewrite m32_smallA by lia. lia. }
    split.
    { intros b' Hb'. cbn [map fst In] in Hb'. rewrite ED2, ED1. cbn [d_alloc_n sd_alloc_n].
      rewrite (m32_smallA (d_alloc_n d + 1)) by lia. rewrite m32_smallA by lia.
      destruct Hb' as [<-|[<-|[]]].
      - rewrite EBW, ED1. cbn [d_alloc_n sd_alloc_n]. rewrite m32_smallA by lia. rewrite Z2N.id by lia. lia.
      - rewrite EB. rewrite Z2N.id by lia. lia. }
    assert (NB : (bw =? b)%N = false).
    { apply N.eqb_neq. intros E. rewrite EB, EBW, ED1 in E. cbn [d_alloc_n sd_alloc_n] in E.
      rewrite m32_smallA in E by lia. apply (f_equal Z.of_N) in E. rewrite !Z2N.id in E by lia. lia. }
    split.
    { cbn [map fst]. constructor; [| constructor; [intros []| constructor]].
      intros [E|[]]. rewrite E, N.eqb_refl in NB. discriminate NB. }
    split; [cbn; repeat split|].
    split.
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_perm AI _ _ _ _ _ _ _ HP5).
      rewrite !map_app. cbn [map app]. rewrite <- !app_assoc. cbn [app].
      eapply perm_trans; [apply perm_skip, Permutation_middle| apply Permutation_middle]. }
    split; [rewrite PSO2; exact PSO|].
    split.
    { eapply aef_cells_munchA; [exact AEF4| exact MU5| exact WM5|].
      intros X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from fst snd].
      unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia.
      clear - HX LOA LOS AL PDI AHI SP16 ABK2'. repeat split; try exact I; Z.div_mod_to_equations; lia. }
    split; [exact MI5|].
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HP HP5 RT)|].
    split; [exact ST5|].
    split; [exact FIN|].
    split.
    { (* the caller's client addresses off the copy's z_stream: kept; the stack's shadow is zero at both ends *)
      intros a Ha HC NX. destruct (KEEP2 a Ha HC NX) as [E2 W2].
      assert (NXX : ~ A_hookStmt.hook_XA a) by (intros X; apply NX; right; exact X).
      assert (HC3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI HLC (spZ - 112) a)
        by (eapply aclient_weakenA; [| | exact HC]; [lia| intros bb Hbb; apply in_or_app; right; exact Hbb]).
      destruct (HPR2 a Ha HC3 NXX) as [E4 W4].
      split; [| intros X; apply WM5, W4, WM3, W2, X].
      pose proof (aclient_splitA AI _ _ _ _ _ _ _ HP HC) as SPL.
      assert (NA : ~ (A <= a < A + (32 + 1 * 7176))) by (intros R; exact (NEWX a R HC)).
      assert (NA2 : ~ (A2 <= a < A2 + 32 + 2 ^ wbits)) by (intros R; exact (NEWX2 a R HC)).
      assert (NP : ~ (pd <= a < pd + 112)) by (intros X; apply NX; left; exact X).
      destruct (Z_le_gt_dec (shadow_of (spZ - 4240)) a) as [L1|L1];
        [destruct (Z_lt_ge_dec a (shadow_of (spZ - 112))) as [L2|L2]|].
      - unfold stk_shz0, A_icwStmt.ICOPY_STK_A, A_hookStmt.HOOK_STACK_A,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK in FIN.
        unfold stk_shz0 in SZ0.
        assert (AI0 : AddrAU.img_hi <= a < 2^64)
          by (unfold shadow_of, SHB in L1; rewrite Z.shiftr_div_pow2 in L1 by lia; clear - L1 Ha LOH LOS;
              Z.div_mod_to_equations; lia).
        rewrite (shz0_byteA m5 _ _ a FIN), (shz0_byteA m _ _ a SZ0); [reflexivity| | exact AI0| | exact AI0];
          rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by (clear - LOH LOS; lia);
          unfold shadow_of, SHB in L1, L2 |- *; rewrite !Z.shiftr_div_pow2 in L1, L2 |- * by lia;
          clear - L1 L2 SP16 LOH LOS; Z.div_mod_to_equations; lia.
      - unfold shadow_of, SHB in L1, L2. rewrite !Z.shiftr_div_pow2 in L1, L2 by lia.
        transitivity (m4 (Mem.wa a)).
        + apply (munch_keepA _ _ _ _ MU5 Ha). cbn [outside fst snd]. unfold shadow_of, SHB.
          rewrite !Z.shiftr_div_pow2 by lia. clear - SPL NA NA2 NP L1 L2 SP16 LOA LOS. repeat split; try exact I;
          Z.div_mod_to_equations; lia.
        + rewrite E4. transitivity (m2 (Mem.wa a)); [| exact E2]. apply (munch_keepA _ _ _ _ MU3 Ha).
          cbn [outside fst snd]. unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia.
          clear - SPL NA L1 L2 SP16 LOA LOS. repeat split; try exact I; Z.div_mod_to_equations; lia.
      - unfold shadow_of, SHB in L1. rewrite !Z.shiftr_div_pow2 in L1 by lia.
        transitivity (m4 (Mem.wa a)).
        + apply (munch_keepA _ _ _ _ MU5 Ha). cbn [outside fst snd]. unfold shadow_of, SHB.
          rewrite !Z.shiftr_div_pow2 by lia. clear - SPL NA NA2 NP L1 SP16 LOA LOS. repeat split; try exact I;
          Z.div_mod_to_equations; lia.
        + rewrite E4. transitivity (m2 (Mem.wa a)); [| exact E2]. apply (munch_keepA _ _ _ _ MU3 Ha).
          cbn [outside fst snd]. unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia.
          clear - SPL NA L1 SP16 LOA LOS. repeat split; try exact I; Z.div_mod_to_equations; lia. }
    split; [cbv [Z_OK]; lia|].
    split; [reflexivity|].
    split.
    { cbn [map fst]. unfold LibRepA.inf_blksA.
      cbn [is_self_blk is_reqwrap is_reqbits is_window_blk iset_self_blk iset_reqwrap iset_reqbits iset_window_blk iset_window LibRepA.oblkA]. apply perm_swap. }
    split.
    { unfold A_icwStmt.icopy_bytesA. exists (p, A, 32 + 1 * 7176), (A + 32), (A2 + 32).
      split; [cbn [is_self_blk is_reqwrap is_reqbits iset_self_blk iset_reqwrap iset_reqbits iset_window_blk iset_window LibRepA.bmapA app]; rewrite NB, N.eqb_refl; reflexivity|].
      split; [unfold ab3_addr, A_hookStmt.HOOK_HDR_A; reflexivity|].
      split; [unfold ab3_addr, ab3_size; cbn [fst snd]; clear; lia|].
      split; [pose proof BC as (_ & _ & _ & _ & _ & _ & BCD & _); exact BCD|].
      split.
      { cbn [is_window_blk iset_self_blk iset_reqwrap iset_reqbits iset_window_blk iset_window]. exists (p2, A2, 32 + 2 ^ wbits * 1).
        split; [cbn [LibRepA.bmapA app]; rewrite N.eqb_refl; reflexivity|].
        split; [unfold ab3_addr, A_hookStmt.HOOK_HDR_A; reflexivity|].
        split; [unfold ab3_addr, ab3_size; cbn [fst snd]; clear; lia|].
        pose proof AW2 as (_ & _ & _ & _ & _ & _ & AWPD & _ & AWCC & _).
        split; [clear - AWPD; lia| clear - AWCC; lia]. }
      split; [split; intros X; exfalso; [clear - X ABK2'; lia| exact (WNZ X)]|].
      split; [exact CSC5|]. split; [exact PDC5|].
      (* zlib 1.4: the new window: the source's first whave bytes, then the grant's own *)
      intros X. exists (firstn (Z.to_nat whave) wb ++ skipn (Z.to_nat whave) wbody). split; [exact (WB5 X)|].
      apply firstn_app_firstnA. pose proof WBC4 as [[[WLEN _] _] _].
      rewrite WLEN. clear - WHR. lia. }
    exists b, (Some bw). split; [split; intros X; [discriminate X| rewrite EW in X; discriminate X]|].
    right. exists bw, gw. split; reflexivity.
  Qed.
End IcwC.
(* the section's variables: generated by pc-inflate's                       from a Show of the context *)
