(*                             (for                , its request of       ): minvc_close_pure, the re-frame after a PURE library
   call made from an inlined arm at sp = SPF (ZiStmtDP / ZdStmtDP entry points whose post is zi_pure_post / zd_pure_post with the
   footprint X_none: inflateMark, inflateCodesUsed, inflateSyncPoint, deflateBound, ...). From the opened relation at m and the
   callee's post at m' (RHEAP, errno, auxv, mem_inv, stk, and [rpres LB SPF (fun _ => False) m m']), it gives the relation at
   m' with the SAME (d, st, c) and [presP F (fun _ => False) m m'] (nothing at or above SPF changed).
   Proof: V, the constant band,            's cells and the scratch layer's cells lie on client addresses and X is empty, so
   PSpPres.rpres_rw_cells carries them; then       's PA_minvR.minvc_close_lib with S = [] (its armX contains X_none,
   PSpPres.rpres_weaken). Over the FREE librep / hp with minvc_close_lib's two laws (arm_machP fields lr_frame_s, lr_vm).
   11-15 source of the step: the re-frame inside D17b/DP/Sp/P_queryO.v l.391-551 (rpres X_none of zi_mark, then
   PA_supd.minvc_close_supd);       's PA_minvR.minvc_close_lib is that file's r2 tool. Tree path (suggested):
   D17b/DP/Tr2/Sp/minvc_close_pure.v. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_minv PA_minvR.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad DslPrimD DslZlibD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** cell sizes as Z literals without unary arithmetic in [cbn] (11-15 P_infO_lib.v:105-108 cs8192O / cs16384O, restated by    ) *)
Lemma cs_CB4096 : forall (j : list byte), Z.of_nat (cells_size [CB 4096 j]) = 4096. Proof. intros j. vm_compute. reflexivity. Qed.
Lemma cs_CB8192 : forall (j : list byte), Z.of_nat (cells_size [CB 8192 j]) = 8192. Proof. intros j. vm_compute. reflexivity. Qed.
Lemma cs_CB16384 : forall (j : list byte), Z.of_nat (cells_size [CB 16384 j]) = 16384. Proof. intros j. vm_compute. reflexivity. Qed.
Lemma cs_CB32768 : forall (j : list byte), Z.of_nat (cells_size [CB 32768 j]) = 32768. Proof. intros j. vm_compute. reflexivity. Qed.
Lemma cs_C1 : forall (w : bv 8), Z.of_nat (cells_size [C1 w]) = 1. Proof. intros w. reflexivity. Qed.
Lemma cs_C4C4 : forall (w1 w2 : word), Z.of_nat (cells_size [C4 w1; C4 w2]) = 8. Proof. intros. reflexivity. Qed.
Lemma cs_C8 : forall (w : word), Z.of_nat (cells_size [C8 w]) = 8. Proof. intros. reflexivity. Qed.
Lemma cs_C8x4 : forall (w1 w2 w3 w4 : word), Z.of_nat (cells_size [C8 w1; C8 w2; C8 w3; C8 w4]) = 32. Proof. intros. reflexivity. Qed.

Section MinvPure.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME_S : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.

  Ltac img_range := rewrite ?cs_C1, ?cs_C4C4, ?cs_C8, ?cs_C8x4;
    unfold PAEF_BLOCK, PAEF_EXT, PDSL_STATICS, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia.

  (** the relation after a pure callee (footprint X_none) called at sp = SPF *)
  Lemma minvc_close_pure : forall F (d : DS) st m m' (c : vmc) LA LBL errv',
    (* the opened invariant at m (MemInvPc's conjuncts with its witnesses LA LBL) *)
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> PCONSTS_any F m ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    stdout_ptr_cells m -> prelro_cells0 m ->
    pactx_ok F ->
    (* the pure callee's post *)
    rpres (ac_lb F ++ LA ++ LBL) (ac_sp F) (fun _ => False) m m' ->
    RHEAP st (ac_lb F ++ LA ++ LBL) m' -> rw_cells psegs m' RERRNO [C4 errv'] -> rauxv_ok m' (ac_ab F) ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
    MemInvPc librep hp F d st m' c /\ presP F (fun _ => False) m m'.
  Proof.
    intros F d st m m' c LA LBL errv' V REL WF BAND CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 UP UR AOK PR HP' ERR' AUX' MI' ST'.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    (* V and the constant band: at / above SPF *)
    assert (V' : VAT psegs m' (ac_sp F + P_V_OFF) c).
    { unfold VAT in *. eapply rpres_rw_cells; [exact PR| exact V| left; unfold P_V_OFF; lia| intros a _ X; exact X]. }
    assert (BAND' : PCONSTS_any F m').
    { destruct BAND as (af & rp & PCA & PCB). exists af, rp. split.
      - eapply rpres_rw_cells; [exact PR| exact PCA| left; unfold P_BAND_OFF; lia| intros a _ X; exact X].
      - eapply rpres_rw_cells; [exact PR| exact PCB| left; unfold P_PRIME_OFF; lia| intros a _ X; exact X]. }
    (*            's cells: image data outside the allocator statics *)
    assert (AEF' : aef_cells psegs PAEF_BLOCK PAEF_EXT m' d).
    { destruct AEF as (E1 & E2 & E3 & (rest & LRS & E4)). split; [| split; [| split]].
      - eapply rpres_rw_cells; [exact PR| exact E1| right; left; img_range| intros a _ X; exact X].
      - eapply rpres_rw_cells; [exact PR| exact E2| right; left; img_range| intros a _ X; exact X].
      - eapply rpres_rw_cells; [exact PR| exact E3| right; left; img_range| intros a _ X; exact X].
      - exists rest. split; [exact LRS|]. eapply rpres_rw_cells; [exact PR| exact E4| right; left| intros a _ X; exact X].
        rewrite cs_CB4096. unfold PAEF_EXT, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. lia. }
    (* the scratch layer: dsl.c's four pointer cells and the three scratch payloads (arena blocks) *)
    assert (SCR' : scratch_ok m' d LA).
    { destruct SCR as (O1 & O2 & O3 & O4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SPC & C1 & C2 & C3).
      split; [exact O1|]. split; [exact O2|]. split; [exact O3|]. split; [exact O4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
      assert (INL : forall b, In b [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> In b (ac_lb F ++ LA ++ LBL)).
      { intros b Hb. apply in_or_app. right. apply in_or_app. left. rewrite ELA. apply in_or_app. right. exact Hb. }
      split; [eapply rpres_rw_cells; [exact PR| exact SPC| right; left; img_range| intros a _ X; exact X]|].
      split; [eapply rpres_rw_cells; [exact PR| exact C1| right; right; exists (p1, A1, 8208); split; [apply INL; cbn; tauto|]
                                      | intros a _ X; exact X];
              rewrite cs_CB8192; change (blk_addr (p1, A1, 8208)) with A1; change (blk_size (p1, A1, 8208)) with 8208; lia|].
      split; [eapply rpres_rw_cells; [exact PR| exact C2| right; right; exists (p2, A2, 16400); split; [apply INL; cbn; tauto|]
                                      | intros a _ X; exact X];
              rewrite cs_CB16384; change (blk_addr (p2, A2, 16400)) with A2; change (blk_size (p2, A2, 16400)) with 16400; lia|].
      eapply rpres_rw_cells; [exact PR| exact C3| right; right; exists (p3, A3, 32784); split; [apply INL; cbn; tauto|]
                             | intros a _ X; exact X];
      rewrite cs_CB32768; change (blk_addr (p3, A3, 32784)) with A3; change (blk_size (p3, A3, 32784)) with 32784; lia. }
    split.
    - eapply (minvc_close_lib librep hp LR_FRAME_S LR_VM F d d st st m m' [] c c LA LBL errv');
        [ exact V | exact REL | exact WF | exact CH | exact HP | exact LR | exact PAY | exact CFG | exact IB1 | exact IB2 | exact IB3
        | exact UP | exact UR | exact SO | exact AOK
        | eapply rpres_weaken; [exact PR| lia| intros b Hb; exact Hb| intros a X; destruct X]
        | intros iv Hiv; destruct Hiv
        | exact MI' | exact ST' | reflexivity | exact HP' | exact AEF' | exact ERR' | exact AUX' | exact SCR'
        | exact V' | exact REL | exact WF | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
        | reflexivity | reflexivity | exact BAND' ].
    - intros a Ha HC. apply PR; [exact Ha| | intros X; exact X].
      destruct HC as [[H1 H2]|[HC|[HC NU]]].
      + left. lia.
      + right. right. destruct HC as (b & Hb & Hr). exists b. split; [apply in_or_app; left; exact Hb| exact Hr].
      + right. left. unfold PRELRO_LO, GLOBALS_TOP in HC. split; [lia| intros R; apply NU; right; left; exact R].
  Qed.
End MinvPure.
