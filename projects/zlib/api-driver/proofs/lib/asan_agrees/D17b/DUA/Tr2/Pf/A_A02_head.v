(*                      (          , row A_A02,             ; api r2         , ASan pin         , lps         ):
   D17b/DUA/Tr2/Pf/A_A02_head.v = THE r2 PORT of         D17b/DUA/Sp/A2_headA.v (           relabel/e11 base, replay
   count 0): ASan arm 2's head, from the entry target_run+0xf50 to the two callee entries, over      's
   D17b/DUA/Tr2/Pf/A_A02_walk (6e537808; the 11-15 A2_segA / A2_seg2A names). Symbol plus offset only.
   MECHANICAL (                                ): the route modules A2_segA / A2_seg2A -> A_A02_walk; target_run's frame
   slots 64 -> 72 (&sourceLen), 464 -> 488 (sc_in's auipc base), 448 -> 472 (sc_out's), 496 -> 424 (the parked op
   index); AFrameWA.ascr_set496 -> ascr_set424 (r2 AFrameWA).
   BY HAND (R2-HAND comments): every mkR register list and arm_regsA binder list in r2 registers (V s10, SHB s6, the
   arm's rc s8, the op index s4; s6 .. s11 fixed by ArmStmtA.arm_regsA); a2_slotsA over r2's aflo_cells words 9 / 13 /
   59 / 61 / 53 with AddrA.p_target_run__51c / __514 and ax_424; the op index's window 424 .. 432 and aframe_set424A;
   RSo slot arguments; a2A_d0 takes F fc S1 FB on r2; the 11-15 decimal shadow bound (SHR's first conjunct) restated
   as AddrA.img_hi <= shadow_of FB; ARM_STACK_A unfolded where lia needs the stack layout.
   The 11-15 header below describes the 11-15 code: its offsets, registers and slots are 11-15's. *)
(* seat G (           ,                 ),           ; subagent of           , on loan to              (G2, the ASan
   ORIGINAL image; arm 2 [uncompress]): Orig/DUA/Sp/A_A02_head.v, r0. A NEW rel of the no-patch tree (the patched
                   is about dsl_step's own frame and has no twin here). Nothing here is called proved: a build in my
   trial tree F/trial/tg7/tree.
   THE HEAD OF ARM 2 FOR THE ORIGINAL, where dsl_step is inlined in target_run: from the arm's entry + 0xf4c to the
   two callee entries (uncompress's, flag clear; uncompress2's, flag set), UNDER THE MODEL's THREE BINDS (the stage,
   the bounded length, the flag), inside       's phase invariant over the arm's window (A_inlrdS.axLA):
     a2_slotsA    the five words of target_run's frame that arm 2 reads or writes (64, 104, 448, 464, 496);
     a2_h0A       the entry to stage_bytes' entry (A_A02_walk.a2A_s0; the two locals split off, their shadow bytes
                  cleared; the kit's local-write close);
     a2_fr_amemA  the fake frame's first 512 bytes are app memory;
     a2_h1A       stage_bytes' return to + 0x2e04: the two inlined program bytes of dsl_bounded SC_OUT (A_A02_walk.a2A_b,
                  a2A_c), ONE close (the kit's bounded close);
     a2_h2A       + 0x2e04 to + 0x2e40 (A_A02_walk.a2A_j): the clamp, destLen := it, sourceLen := n (the kit's
                  local-write close);
     a2_h3A       + 0x2e40 to + 0x427c (A_A02_walk.a2A_f): the inlined dsl_flag's refill (the kit's flag-fill close);
     a2_h4A       + 0x427c to + 0x4280 (A_A02_walk.a2A_d0): the op index parked in frame word 496 (re-base at V's
                  window, the kit's frame write A8_axA.ax8A_wrW, back);
     a2_h5A       + 0x4280 to the two callee entries (A_A02_walk.a2A_d1): the flag's take (the kit's flag-take close);
     a2_hsA       the arm's entry to stage_bytes' return with the model's stage step (the kit's A26_axA.ax26A_stageK at
                  the kind K_ZBUF, through the re-base / back pair);
     a2_scrA      the two scratch pointers' cells from the invariant's scratch conjunct;
     a2_headTA    THE HEAD's COMPOSITION under the model's three binds: the continuation stands at the callee's entry
                  with the phase invariant over the arm's window (the frame at the scratch record with word 496 set),
                  the staged bytes, destLen and sourceLen as words in the two locals, their two cleared shadow bytes,
                  the locals' rest.
   THE FORM IS       's A1_headA (arm 1's head at this image). THE KIT's CLOSES ARE CITED, NOT ASSUMED: the Section
   hypotheses are the kit's own (LR_FRAME, LR_VM, LR_ARENA, GS_FRAME, ACI_FILE, ACI_BUF, in A_inlrdA's / A8_axA's words)
   and the stage site STAGE; the closes LWC, BCL, FFC, FTC, RB, BK, WRW, NB1 are lemmas here, each one line over the
   kit's lemma (A_inllwA.lw_close, A_inlrdA.bounded_close, flag_fill_close, flag_take_close, ax_rebase, ax_back,
   A8_axA.ax8A_wrW, A_inlrdA.flag_refill_nbitsA).
   MADE OF MY TRIAL TEXTS, each of which passed a local build in tg7 (their lemmas word for word; the changes: one
   Section, the closes as lemmas in place of hypotheses, the calls between the pieces without module prefix and
   Section arguments): A2_segT7 2b8f693f2800634a58d1da5d0926a518, A2_segT9 e2fba0f5ba0ca8b44f9a3738d14655b1,
   A2_segT12 839048368ceeb6b07725a40ca26db932, A2_segT13 437ae4406e75317a66cf438372889dd5,
   A2_segT14 06a21ba17d4441694be89622d434b819, A2_segT15 30721a5e9422d10102de7d065c5f2dc2.
   BUILT OVER THE CONTRACT's FIFTH EDITION (ArmStmtA r5         ), the kit's r4 (A_inlrdA         , A_inllwA
   2cfe0940), A26_axA r3 e88b1e29, A8_axA r4 351d66f7, AFrameWA r4 b05cc180, A38_kitA r2c 60767b9b, ASegKitA r8
           , ATopKitA r4         , and my rows A2_segA         , A2_seg2A           *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateHead.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit CalleeF6a FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import USpVm U_u8 U_u32 H_u16 H_bounded.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_hsiteS A_hsiteA A_stageSo A_ksiteA ASpPres ArmKit25A ArmKitM1A A8_axA A26_axA A_inlrdV A_inlrdS A_inlrdPA A_inlrdA A_inllwA A38_kitA ATopKitA AFrameWA ASegKitA AFpZoneA A_tr_closeA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_A02_walk.   (* r2: the arm-2 route *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation evtFx := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF.
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation dkeepA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.dkeepA.
#[local] Abbreviation flagDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.flagD.
#[local] Abbreviation flag_refillA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.flag_refill.
#[local] Abbreviation flag_refillD := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.flag_refill.
#[local] Abbreviation boundedDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.boundedDA.
Local Notation wz z := (Z_to_bv 64 z).

(* one cell list across a write set: the kit's transport, the side goal opened for lia *)
Local Ltac tport H MU WM :=
  eapply rw_cells_transport; [exact H| exact MU| exact WM|]; cbn [disjoint_from cells_size csize].

Section A2HeadA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  (** the kit's Section hypotheses, in the kit's words (A_inlrdA's, A_inllwA's, A8_axA's, A26_axA's) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
    d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  (** the stage site (A_stageSo's statement) *)
  Hypothesis STAGE : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_stageSo.stage_siteAo_stmt librep hp AI glob_shzA.

  (* ===================================================================== *)
  (**       's kit closes, each cited at its own statement                  *)
  (* ===================================================================== *)
  Lemma LWC : A_inllwA.lw_close_stmt librep hp AI glob_shzA.
  Proof. apply A_inllwA.lw_close; assumption. Qed.
  Lemma BCL : A_inlrdS.bounded_close_stmt librep hp AI glob_shzA.
  Proof. apply A_inlrdA.bounded_close; assumption. Qed.
  Lemma FFC : A_inlrdS.flag_fill_close_stmt librep hp AI glob_shzA.
  Proof. apply A_inlrdA.flag_fill_close; assumption. Qed.
  Lemma FTC : A_inlrdS.flag_take_close_stmt librep hp AI glob_shzA.
  Proof. apply A_inlrdA.flag_take_close; assumption. Qed.
  Lemma RB : A_inlrdS.ax_rebase_stmt librep hp AI glob_shzA.
  Proof. apply A_inlrdA.ax_rebase; assumption. Qed.
  Lemma BK : A_inlrdS.ax_back_stmt librep hp AI glob_shzA.
  Proof. apply A_inlrdA.ax_back; assumption. Qed.
  (** the frame write at V's window: A8_axA.ax8A_wrW, read over axWA (winVA F), which IS A8_axA.ax8A
      (A_inlrdS.axWA_is_ax8A_check) *)
  Lemma WRW : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame frame' K (d : DS) s m m' c pre errv W S,
    A_inlrdS.axWA librep hp AI glob_shzA (winVA F) F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv ->
    actx_siteA F -> (4 <= length LA2)%nat ->
    munch W m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    Forall (fun iv : Z * Z => (sp <= fst iv /\ snd iv <= ac_sp F) \/ In iv S) W -> A8_lemA.nb_ivsA pre S ->
    rw_cells psegs m' sp frame' -> cells_size frame' = cells_size frame ->
    A_inlrdS.axWA librep hp AI glob_shzA (winVA F) F RNG m0 d0 d2 LA2 LBL ps sp frame' K d s m' c pre errv.
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps sp frame frame' K d s m m' c pre errv W S H1 H2 H3 H4 H5 H6 H7 H8 H9 H10.
    change (A8_axA.ax8A librep hp AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv) in H1.
    change (A8_axA.ax8A librep hp AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps sp frame' K d s m' c pre errv).
    eapply A8_axA.ax8A_wrW; eassumption.
  Qed.
  (** after the refill the reservoir holds a bit (the kit's A_inlrdA.flag_refill_nbitsA) *)
  Lemma NB1 : forall d : DS, 0 <= d_nbits d -> 0 < d_nbits (flag_refillA d).
  Proof. exact A_inlrdA.flag_refill_nbitsA. Qed.

  (* ===================================================================== *)
  (** the frame's words                                                     *)
  (* ===================================================================== *)
  (** [a2_slotsA]: the five frame words of arm 2 (r2 ArmStmtA.aflo_cells, words 9, 13, 59, 61, 53: &sourceLen at 72,
      &destLen at 104, sc_out's auipc base at 472, sc_in's at 488, the parked op index at 424 (R2-HAND; 11-15 words 8,
      13, 56, 58, 62 at 64 / 104 / 448 / 464 / 496)). The conjuncts keep the 11-15 ORDER (sourceLen, destLen, sc_out
      base, sc_in base, op index) so that the destructs below keep their names *)
  Lemma a2_slotsA : forall (m : mem) S1 FB T X (w : word) fhi,
    rw_cells psegs m S1 (aflo_cells FB T X ++ C8 w :: fhi) ->
    rw_cells psegs m (S1 + 72) [C8 (wz (FB + 96))]
    /\ rw_cells psegs m (S1 + 104) [C8 (wz (FB + 64))]
    /\ rw_cells psegs m (S1 + 472) [C8 (wz AddrA.p_target_run__51c)]
    /\ rw_cells psegs m (S1 + 488) [C8 (wz AddrA.p_target_run__514)]
    /\ rw_cells psegs m (S1 + 424) [C8 (wz (ax_424 X))].
  Proof.
    intros m S1 FB T X w fhi H.
    pose proof (proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m S1
                                (aflo_cells FB T X) (C8 w :: fhi)) H)) as H0.
    split; [exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 9 H0))|].
    split; [exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 13 H0))|].
    split; [exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 59 H0))|].
    split; [exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 61 H0))|].
    exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 53 H0)).
  Qed.

  (* ===================================================================== *)
  (** the machine stretches inside the phase invariant                      *)
  (* ===================================================================== *)
  (** [a2_h0A]: the entry to stage_bytes' entry inside the phase invariant *)
  Lemma a2_h0A : forall (Q : machine_state -> Prop) (F : actxA) (RNG : footprint) (m0 : mem) (d0 d2 : DS)
      (LA2 LBL : list ablk3) (ps : list Z) (K : Z) (d : DS) (s : PStateA) (m : mem) (c : vmc) (errv : word)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (DI DO : Z)
      (FR : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 : word),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG ->
    A_inlrdS.axLA librep hp AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F)
      (aframe_cells (ac_fr F) T X hv sn st h2 fsv) K d s m c [] errv ->
    afkA F m ->
    rw_cells psegs m AddrA.d_sc_in [C8 (wz DI)] -> rw_cells psegs m AddrA.d_sc_out [C8 (wz DO)] ->
    0 < DI < 2 ^ 64 -> 0 < DO < 2 ^ 64 ->
    (forall (m1 : mem) (j1 j2 : list byte),
       A_inlrdS.axLA librep hp AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F)
         (aframe_cells (ac_fr F) T X hv sn st h2 fsv) K d s m1 c [] errv ->
       A_inllwA.loc_rest2A (ac_fr F) 32 8 4 64 8 8 m1 ->
       rw_cells psegs m1 (ac_fr F + 64) [CB 8 j1] -> rw_cells psegs m1 (ac_fr F + 96) [CB 8 j2] ->
       rw_cells psegs m1 (shadow_of (ac_fr F) + 8) [C1 (Z_to_bv 8 0)] ->
       rw_cells psegs m1 (shadow_of (ac_fr F) + 12) [C1 (Z_to_bv 8 0)] ->
       rw_cells psegs m1 AddrA.d_sc_in [C8 (wz DI)] -> rw_cells psegs m1 AddrA.d_sc_out [C8 (wz DO)] ->
       (* r2 (R2-HAND): my walk's a2A_s0 continuation: s8 = 2 (the arm's rc), s6 = SHB, s7 = shadow(FB), s9 = V + 576,
          s10 = V, s11 = V + 192 *)
       evtFx psegs RNG Q
         (MS (mkR (wz A_A02_walk.A2_RET_STAGE) (wz (ac_s1 F)) gp tp t0 t1 t2 s0 (wz (ac_s1 F))
                  (wz (V_A F)) (wz DI) (wz 8192) (wz 2) a4 a5 a6 a7
                  s2 s3 s4 s5 (wz SHB) (wz (shadow_of (ac_fr F))) (wz 2) (wz (V_A F + 576)) (wz (V_A F))
                  (wz (V_A F + 192)) t3 t4 t5 t6)
             FR (wz AddrA.f_stage_bytes) fc None m1 (seg_rom psegs))) ->
    evtFx psegs RNG Q
      (MS (arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6)
          FR (wz A_A02_walk.A2_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros Q F RNG m0 d0 d2 LA2 LBL ps K d s m c errv T X hv sn st h2 fsv DI DO FR fc
           ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6
           AOK ESP FP AX AK CIx CO DIR DOR KC.
    pose proof AX as (MO & FRM & _).
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO).
    destruct (A38_kitA.frame_rngs38A F RNG AOK ESP FP) as (RSo & RIMG).
    (* ---- where the fake frame, its locals and their shadow lie (as       's arm 7 top derives them) ---- *)
    destruct VFK as (cf & INF & VSZ).
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    assert (FS : 1128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    assert (AMB : amem_rng (ac_fr F) 512) by (eapply ATopKitA.amem_of_ablkTA; [exact FKF| lia]).
    assert (SHE : shadow_of (ac_fr F) = ac_fr F / 8 + 2147450880) by (rewrite shadow_of_div; reflexivity).
    assert (FWIN : (AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= 2147446784)
                   \/ (17594333495296 <= ac_fr F /\ ac_fr F + 1128 <= ATOP)).
    { clear - FKF FS. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF. lia. }
    assert (FSH : ac_fr F + 480 <= shadow_of (ac_fr F) + 4 \/ shadow_of (ac_fr F) + 60 <= ac_fr F + 32)
      by (rewrite SHE; clear - FWIN AH; Z.div_mod_to_equations; lia).
    (* r2 (R2-HAND): 11-15's first conjunct was a decimal literal (the 11-15 image's shadow bound), which e11 relabelled
       as ShadowA.shadow_of AddrA.img_hi, an atom for lia; its uses only need the fake frame's shadow above the image *)
    assert (SHR : AddrA.img_hi <= shadow_of (ac_fr F) /\ shadow_of (ac_fr F) + 64 <= 17594333495296
                  /\ shadow_of (ac_fr F) + 64 <= ac_lo F)
      by (rewrite SHE; clear - FBL AL AH ALO; Z.div_mod_to_equations; lia).
    (* ---- the frame words the segment loads ---- *)
    destruct (a2_slotsA m (ac_s1 F) (ac_fr F) T X hv (afhi_cells sn st h2 fsv) FRM)
      as (C64 & C104 & C448 & C464 & C496).
    (* ---- the locals, split at destLen (+ 64) and sourceLen (+ 96) and their shadow bytes ---- *)
    destruct (A_inllwA.afk_split2A F m 32 8 4 64 8 8 (-8) (-8) ltac:(lia) ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia)
                eq_refl eq_refl AK) as (REST0 & (j1 & L1) & (j2 & L2) & SH1 & SH2).
    replace (ac_fr F + A_FK_LOC + Z.of_nat 32) with (ac_fr F + 64) in L1 by (unfold A_FK_LOC; lia).
    replace (ac_fr F + A_FK_LOC + Z.of_nat 64) with (ac_fr F + 96) in L2 by (unfold A_FK_LOC; lia).
    replace (shadow_of (ac_fr F) + 4 + Z.of_nat 4) with (shadow_of (ac_fr F) + 8) in SH1 by lia.
    replace (shadow_of (ac_fr F) + 4 + Z.of_nat 8) with (shadow_of (ac_fr F) + 12) in SH2 by lia.
    assert (FW : A_inllwA.lw_piecesA F
                   [(Z.shiftr (ac_fr F) 3 + SHB + 8, Z.shiftr (ac_fr F) 3 + SHB + 9);
                    (Z.shiftr (ac_fr F) 3 + SHB + 12, Z.shiftr (ac_fr F) 3 + SHB + 13)]).
    { unfold A_inllwA.lw_piecesA, A_FK_LOC, A_FK_LSH_LO, A_FK_LSH_HI, V_A, A_V_OFF.
      apply Forall_cons; [cbn [fst snd]; unfold shadow_of; right; lia|].
      apply Forall_cons; [cbn [fst snd]; unfold shadow_of; right; lia| apply Forall_nil]. }
    (* ==== a2A_s0: the two shadow bytes := 0 ; the NULL tests ; jal stage_bytes ==== *)
    unfold arm_regsA.
    eapply (A_A02_walk.a2A_s0 FR fc (ac_s1 F) (V_A F) (ac_fr F) Q RNG m DI DO (Z_to_bv 8 (-8)) (Z_to_bv 8 (-8)));
      [ exact AMB | lia | lia
      | left; fold (shadow_of (ac_fr F)); clear - SHR S1R; unfold ARM_STACK_A in *; lia
      | exact MI | lia | lia
      | exact C464 | exact C448 | exact CIx | exact CO | exact SH1 | exact SH2
      | exact (RSo 488 ltac:(lia) ltac:(lia)) | exact (RSo 472 ltac:(lia) ltac:(lia))
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RIMG| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RIMG| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFRS| unfold shadow_of; lia| unfold shadow_of; lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFRS| unfold shadow_of; lia| unfold shadow_of; lia]
      | ].
    intros m1 MU WM MI1 SB8 SB12. split.
    - intros _ _.
      (* ---- the invariant closed again (      's local-write close), and what rides the two stores ---- *)
      destruct (LWC (winArmA F) F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) _ K d s m m1 c [] errv _
                  (fun a H => H) AX AOKs MI1 MU WM FW) as [AX1 _].
      assert (REST1 : A_inllwA.loc_rest2A (ac_fr F) 32 8 4 64 8 8 m1).
      { eapply (A_inllwA.loc_rest2_lwA F 32 8 4 64 8 8 m m1);
          [exact AOKs| lia| unfold A_FK_LOCSZ; lia| lia| lia| exact MU| | exact REST0].
        change (Z.shiftr (ac_fr F) 3 + SHB) with (shadow_of (ac_fr F)).
        repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil. }
      assert (L1' : rw_cells psegs m1 (ac_fr F + 64) [CB 8 j1]).
      { eapply rw_cells_transport; [exact L1| exact MU| exact WM|].
        cbn [disjoint_from cells_size csize]. fold (shadow_of (ac_fr F)). clear - FSH. repeat split; lia. }
      assert (L2' : rw_cells psegs m1 (ac_fr F + 96) [CB 8 j2]).
      { eapply rw_cells_transport; [exact L2| exact MU| exact WM|].
        cbn [disjoint_from cells_size csize]. fold (shadow_of (ac_fr F)). clear - FSH. repeat split; lia. }
      assert (CI1 : rw_cells psegs m1 AddrA.d_sc_in [C8 (wz DI)]).
      { eapply rw_cells_transport; [exact CIx| exact MU| exact WM|].
        cbn [disjoint_from cells_size csize]. fold (shadow_of (ac_fr F)). clear - SHR. repeat split; lia. }
      assert (CO1 : rw_cells psegs m1 AddrA.d_sc_out [C8 (wz DO)]).
      { eapply rw_cells_transport; [exact CO| exact MU| exact WM|].
        cbn [disjoint_from cells_size csize]. fold (shadow_of (ac_fr F)). clear - SHR. repeat split; lia. }
      eapply (KC m1 j1 j2); [exact AX1| exact REST1| exact L1'| exact L2'| exact SB8| exact SB12| exact CI1| exact CO1].
    - intros [E|E] y10 y11; exfalso; lia.
  Qed.

  (** [a2_fr_amemA]: the fake frame's first 512 bytes are app memory *)
  Lemma a2_fr_amemA : forall (F : actxA), actx_okA F -> amem_rng (ac_fr F) 512.
  Proof.
    intros F AOK.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    destruct VFK as (cf & INF & VSZ).
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    assert (FS : 1128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    eapply ATopKitA.amem_of_ablkTA; [exact FKF| lia].
  Qed.

  (** [a2_h1A]: stage_bytes' return to + 0x2e04: the two inlined bytes of dsl_bounded SC_OUT, one close *)
  Lemma a2_h1A : forall (Q : machine_state -> Prop) (F : actxA) (RNG : footprint) (m0 : mem) (d0 d2 : DS)
      (LA2 LBL : list ablk3) (ps : list Z) (K : Z) (d : DS) (s : PStateA) (m : mem) (c : vmc) (errv : word)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (nw : word)
      (FR : bvmap 5 word) (fc : bv 32)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG ->
    A_inlrdS.axLA librep hp AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F)
      (aframe_cells (ac_fr F) T X hv sn st h2 fsv) K d s m c [] errv ->
    0 < zlength (d_prog d) -> 0 <= K ->
    (forall (m2 : mem) (b0 b1 : Z) (y13 y14 : word),
       A_inlrdS.axLA librep hp AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F)
         (aframe_cells (ac_fr F) T X hv sn st h2 fsv) K (snd (boundedDA SC_OUT d)) s m2
         (set_pc c (u16_pc c (to_bytes (d_prog d)))) [] errv ->
       munch [(V_A F + 16, V_A F + 24)] m m2 -> wmono psegs m m2 ->
       0 <= b0 < 256 -> 0 <= b1 < 256 ->
       fst (boundedDA SC_OUT d) = Z.to_N ((b0 + 256 * b1) mod 16385) ->
       (* r2 (R2-HAND): SHB in s6 (x22), V in s10 (x26) *)
       evtFx psegs RNG Q
         (MS (mkR y1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 (wz (ac_s1 F))
                  (wz (b1 * 256)) (wz (mv_frame_end c)) (wz b0) y13 y14 (wz (ac_fr F + 96)) x16 x17
                  nw x19 x20 x21 (wz SHB) x23 x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
             FR (wz A_A02_walk.A2_J) fc None m2 (seg_rom psegs))) ->
    evtFx psegs RNG Q
      (MS (mkR y1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 (wz (ac_s1 F)) nw x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (ret_pc (wz A_A02_walk.A2_RET_STAGE)) fc None m (seg_rom psegs)).
  Proof.
    intros Q F RNG m0 d0 d2 LA2 LBL ps K d s m c errv T X hv sn st h2 fsv nw FR fc
           y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31
           AOK ESP FP AX PLP K0 KC.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO).
    destruct (A38_kitA.frame_rngs38A F RNG AOK ESP FP) as (RSo & RIMG).
    pose proof AX as (MO & FRM & _). cbn [app] in MO.
    destruct (a2_slotsA m (ac_s1 F) (ac_fr F) T X hv (afhi_cells sn st h2 fsv) FRM) as (C64 & _).
    assert (WVA : forall a, winVA F a -> winArmA F a)
      by (intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia).
    assert (RDP : A_inlrdS.rd_piecesA F [(V_A F + 16, V_A F + 24)])
      by (unfold A_inlrdS.rd_piecesA; constructor; [left; cbn [fst snd]; lia| constructor]).
    (* ---- the machine premises of an inlined read, from the opened invariant (      's rd_mach_ofA) ---- *)
    pose proof (A_inlrdPA.rd_mach_ofA librep hp AI glob_shzA F RNG d s m c LA2 LBL errv AOKs FP MO PLP)
      as (V1 & PB1 & MI1 & PRE1 & PL1 & SZP1 & RV1 & RP1 & FV1 & FPg1 & FPS1 & _).
    (* ==== a2A_b: the low byte ==== *)
    eapply (A_A02_walk.a2A_b FR fc (ac_s1 F) (V_A F) (ac_fr F) Q RNG m c (to_bytes (d_prog d)) nw);
      [ exact V1 | exact PB1 | exact MI1 | exact PRE1 | exact PL1 | exact SZP1 | exact RV1 | exact RP1 | exact FV1
      | exact FPg1 | exact FPS1 | lia | lia | left; clear - VLO S1R; unfold ARM_STACK_A in *; lia
      | exact C64 | exact (RSo 72 ltac:(lia) ltac:(lia)) | ].
    intros ma y10 y13 Va PBa MIa SZPa C64a MUa WMa.
    (* ==== a2A_c: the high byte ==== *)
    eapply (A_A02_walk.a2A_c FR fc (ac_s1 F) (V_A F) (ac_fr F) Q RNG ma (set_pc c (u8_pc c)) (to_bytes (d_prog d)));
      [ exact Va | exact PBa | exact MIa | exact (u8_pre_next _ _ _ PRE1) | exact PL1 | exact SZPa | exact RV1
      | exact RP1 | exact FV1 | exact FPg1 | exact FPS1 | ].
    intros m2 y13b y14 V2 PB2 MI2 SZP2 MUb WMb.
    (* ==== ONE close: the record after two byte reads is the record after the 16-bit read ==== *)
    destruct (ArmKitM1A.u16_two_u8 c (to_bytes (d_prog d))) as (EU16 & EP).
    assert (MU2 : munch [(V_A F + 16, V_A F + 24)] m m2) by (eapply munch_trans; [exact MUa| exact MUb]).
    assert (WM2 : wmono psegs m m2) by (eapply wmono_trans; [exact WMa| exact WMb]).
    assert (V2' : VAT psegs m2 (V_A F) (set_pc c (u16_pc c (to_bytes (d_prog d))))) by (rewrite EP; exact V2).
    destruct (BCL (winArmA F) SC_OUT F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) _ K d s m m2 c [] errv
                [(V_A F + 16, V_A F + 24)] WVA AX AOKs K0 V2' MI2 MU2 WM2 RDP) as (UV & AX2 & _).
    assert (CAP : cap_clamp (Z.of_N SC_OUT) + 1 = 16385) by reflexivity.
    assert (EOC : fst (boundedDA SC_OUT d)
                  = Z.to_N ((u8_val c (to_bytes (d_prog d))
                             + 256 * u8_val (set_pc c (u8_pc c)) (to_bytes (d_prog d))) mod 16385)).
    { rewrite <- (N2Z.id (fst (boundedDA SC_OUT d))). rewrite UV. unfold bounded_val. rewrite CAP, EU16.
      reflexivity. }
    eapply (KC m2 (u8_val c (to_bytes (d_prog d))) (u8_val (set_pc c (u8_pc c)) (to_bytes (d_prog d))) y13b y14);
      [ exact AX2 | exact MU2 | exact WM2 | apply u8_val_range | apply u8_val_range | exact EOC ].
  Qed.

  (** [a2_h2A]: + 0x2e04 to + 0x2e40: the clamp ; destLen := it ; sourceLen := n (two stores into the locals) *)
  Lemma a2_h2A : forall (Q : machine_state -> Prop) (F : actxA) (RNG : footprint) (m0 : mem) (d0 d2 : DS)
      (LA2 LBL : list ablk3) (ps : list Z) (K : Z) (d : DS) (s : PStateA) (m : mem) (c : vmc) (errv : word)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (hi lo : Z) (nw : word)
      (j64 j96 : list byte) (FR : bvmap 5 word) (fc : bv 32)
      (y1 x3 x4 x5 x6 x7 x8 x11 x13 x14 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG ->
    A_inlrdS.axLA librep hp AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F)
      (aframe_cells (ac_fr F) T X hv sn st h2 fsv) K d s m c [] errv ->
    0 <= hi < 256 -> 0 <= lo < 256 ->
    rw_cells psegs m (ac_fr F + 64) [CB 8 j64] -> rw_cells psegs m (ac_fr F + 96) [CB 8 j96] ->
    (forall (m1 : mem) (y10 y12 y13 : word),
       A_inlrdS.axLA librep hp AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F)
         (aframe_cells (ac_fr F) T X hv sn st h2 fsv) K d s m1 c [] errv ->
       munch [(ac_fr F + 64, ac_fr F + 72); (ac_fr F + 96, ac_fr F + 104)] m m1 -> wmono psegs m m1 ->
       rw_cells psegs m1 (ac_fr F + 64) [C8 (wz ((hi * 256 + lo) mod 16385))] ->
       rw_cells psegs m1 (ac_fr F + 96) [C8 nw] ->
       evtFx psegs RNG Q
         (MS (mkR y1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 (wz (ac_s1 F)) y10 x11 y12 y13
                  x14 (wz (ac_fr F + 96)) x16 x17
                  nw x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             FR (wz A_A02_walk.A2_FL) fc None m1 (seg_rom psegs))) ->
    evtFx psegs RNG Q
      (MS (mkR y1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 (wz (ac_s1 F)) (wz (hi * 256)) x11 (wz lo) x13
               x14 (wz (ac_fr F + 96)) x16 x17
               nw x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz A_A02_walk.A2_J) fc None m (seg_rom psegs)).
  Proof.
    intros Q F RNG m0 d0 d2 LA2 LBL ps K d s m c errv T X hv sn st h2 fsv hi lo nw j64 j96 FR fc
           y1 x3 x4 x5 x6 x7 x8 x11 x13 x14 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           AOK ESP FP AX HR LR L64 L96 KC.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    destruct (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO).
    destruct (A38_kitA.frame_rngs38A F RNG AOK ESP FP) as (RSo & RIMG).
    pose proof AX as (MO & FRM & _).
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _).
    destruct (a2_slotsA m (ac_s1 F) (ac_fr F) T X hv (afhi_cells sn st h2 fsv) FRM) as (_ & C104 & _).
    pose proof (a2_fr_amemA F AOK) as AMB.
    assert (FW : A_inllwA.lw_piecesA F [(ac_fr F + 64, ac_fr F + 72); (ac_fr F + 96, ac_fr F + 104)]).
    { unfold A_inllwA.lw_piecesA, A_FK_LOC, V_A, A_V_OFF.
      apply Forall_cons; [cbn [fst snd]; left; lia|].
      apply Forall_cons; [cbn [fst snd]; left; lia| apply Forall_nil]. }
    (* ==== a2A_j: the clamp and the two stores into the locals ==== *)
    eapply (A_A02_walk.a2A_j FR fc (ac_s1 F) (ac_fr F) Q RNG m hi lo nw j64 j96);
      [ exact HR | exact LR | exact MI | exact AMB | lia | lia | exact C104 | exact L64 | exact L96
      | exact (RSo 104 ltac:(lia) ltac:(lia))
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFR| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFR| lia| lia]
      | ].
    intros m1 y10 y12 y13 MU WM MI1 N64 N96.
    (* ---- the invariant closed again (      's local-write close) ---- *)
    destruct (LWC (winArmA F) F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) _ K d s m m1 c [] errv _
                (fun a H => H) AX AOKs MI1 MU WM FW) as [AX1 _].
    eapply (KC m1 y10 y12 y13); [ exact AX1 | exact MU | exact WM | exact N64 | exact N96 ].
  Qed.

  (** [a2_h3A]: + 0x2e40 to + 0x427c: the inlined dsl_flag's refill *)
  Lemma a2_h3A : forall (Q : machine_state -> Prop) (F : actxA) (RNG : footprint) (m0 : mem) (d0 d2 : DS)
      (LA2 LBL : list ablk3) (ps : list Z) (K : Z) (d : DS) (s : PStateA) (m : mem) (c : vmc) (errv : word)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell)
      (FR : bvmap 5 word) (fc : bv 32)
      (y1 x3 x4 x5 x6 x7 x8 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG ->
    A_inlrdS.axLA librep hp AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F)
      (aframe_cells (ac_fr F) T X hv sn st h2 fsv) K d s m c [] errv ->
    0 < zlength (d_prog d) -> 0 <= K ->
    (forall (m1 : mem) (y10 y11 y12 : word),
       A_inlrdS.axLA librep hp AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F)
         (aframe_cells (ac_fr F) T X hv sn st h2 fsv) K (flag_refillD d) s m1
         (A_inlrdV.flag_fill_vmc c (to_bytes (d_prog d))) [] errv ->
       munch [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584)] m m1 -> wmono psegs m m1 ->
       (* r2 (R2-HAND): SHB in s6 (x22), V in s10 (x26) *)
       evtFx psegs RNG Q
         (MS (mkR y1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 (wz (ac_s1 F)) y10 y11 y12 x13 x14 x15 x16 x17
                  x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
             FR (wz A_A02_walk.A2_D) fc None m1 (seg_rom psegs))) ->
    evtFx psegs RNG Q
      (MS (mkR y1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 (wz (ac_s1 F)) x10 (wz (mv_frame_end c)) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz A_A02_walk.A2_FL) fc None m (seg_rom psegs)).
  Proof.
    intros Q F RNG m0 d0 d2 LA2 LBL ps K d s m c errv T X hv sn st h2 fsv FR fc
           y1 x3 x4 x5 x6 x7 x8 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31
           AOK ESP FP AX PLP K0 KC.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof AX as (MO & _). cbn [app] in MO.
    assert (WVA : forall a, winVA F a -> winArmA F a)
      by (intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia).
    assert (RDP : A_inlrdS.rd_piecesA F [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584)]).
    { unfold A_inlrdS.rd_piecesA. constructor; [left; cbn [fst snd]; lia|].
      constructor; [right; cbn [fst snd]; lia| constructor]. }
    pose proof (A_inlrdPA.rd_mach_ofA librep hp AI glob_shzA F RNG d s m c LA2 LBL errv AOKs FP MO PLP)
      as (V1 & PB1 & MI1 & PRE1 & PL1 & SZP1 & RV1 & RP1 & FV1 & FPg1 & FPS1 & FOK1 & _).
    eapply (A_A02_walk.a2A_f FR fc (ac_s1 F) (V_A F) (ac_fr F) Q RNG m c (to_bytes (d_prog d)));
      [ exact V1 | exact PB1 | exact MI1 | exact PRE1 | exact PL1 | exact SZP1 | exact RV1 | exact RP1 | exact FV1
      | exact FPg1 | exact FPS1 | exact FOK1 | ].
    intros m1 y10 y11 y12 Vf PBf MIf SZPf MUf WMf.
    destruct (FFC (winArmA F) F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) _ K d s m m1 c [] errv
                [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584)] WVA AX AOKs K0 Vf MIf MUf WMf RDP)
      as (AX1 & _).
    eapply (KC m1 y10 y11 y12); [ exact AX1 | exact MUf | exact WMf ].
  Qed.

  (** [a2_h4A]: + 0x427c to + 0x4280: sd s5,496(s1), a frame word of target_run *)
  Lemma a2_h4A : forall (Q : machine_state -> Prop) (F : actxA) (RNG : footprint) (m0 : mem) (d0 d2 : DS)
      (LA2 LBL : list ablk3) (ps : list Z) (K : Z) (d : DS) (s : PStateA) (m : mem) (c : vmc) (errv : word)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (k : Z)
      (FR : bvmap 5 word) (fc : bv 32)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG ->
    A_inlrdS.axLA librep hp AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F)
      (aframe_cells (ac_fr F) T X hv sn st h2 fsv) K d s m c [] errv ->
    cells_size fsv = 104%nat -> (4 <= length LA2)%nat ->
    (* r2 (R2-HAND): sd s4,424(s1): the op index is s4 (x20), its slot 424 .. 432 (11-15: s5 at 496) *)
    (forall (m1 : mem),
       A_inlrdS.axLA librep hp AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F)
         (aframe_cells (ac_fr F) T (AFrameWA.ascr_set424 X k) hv sn st h2 fsv) K d s m1 c [] errv ->
       munch [(ac_s1 F + 424, ac_s1 F + 432)] m m1 -> wmono psegs m m1 ->
       evtFx psegs RNG Q
         (MS (mkR y1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17
                  x18 x19 (wz k) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             FR (wz A_A02_walk.A2_D1) fc None m1 (seg_rom psegs))) ->
    evtFx psegs RNG Q
      (MS (mkR y1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 (wz k) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz A_A02_walk.A2_D) fc None m (seg_rom psegs)).
  Proof.
    intros Q F RNG m0 d0 d2 LA2 LBL ps K d s m c errv T X hv sn st h2 fsv k FR fc
           y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           AOK ESP FP AX FSV L4 KC.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO).
    destruct (A38_kitA.frame_rngs38A F RNG AOK ESP FP) as (RSo & RIMG).
    pose proof AX as (MO & FRM & FSZ & SPL & PR0 & _).
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _).
    assert (WVA : forall a, winVA F a -> winArmA F a)
      by (intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia).
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    destruct (a2_slotsA m (ac_s1 F) (ac_fr F) T X hv (afhi_cells sn st h2 fsv) FRM)
      as (_ & _ & _ & _ & C496).
    pose proof (ASegKitA.c8_cb8S psegs m (ac_s1 F + 424) (wz (ax_424 X)) C496) as C496b.
    (* ==== a2A_d0: sd s5,496(s1) ==== *)
    eapply (A_A02_walk.a2A_d0 FR fc (ac_s1 F) (ac_fr F) Q RNG m _);   (* r2: a2A_d0 takes F fc S1 FB *)
      [ lia | lia | exact MI | exact C496b | exact (RSo 424 ltac:(lia) ltac:(lia)) | ].
    intros m1 MU WM MI1 N496.
    (* ---- re-base at V's window, the frame write, back ---- *)
    pose proof (RB (winArmA F) F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) _ K d s m c [] errv AX) as AXV.
    assert (AF1 : aframeA F T (AFrameWA.ascr_set424 X k) hv sn st h2 fsv m1)
      by exact (AFrameWA.aframe_set424A F T X hv sn st h2 fsv m m1 k FRM MU WM N496).
    assert (ESZ : cells_size (aframe_cells (ac_fr F) T (AFrameWA.ascr_set424 X k) hv sn st h2 fsv)
                  = cells_size (aframe_cells (ac_fr F) T X hv sn st h2 fsv)).
    { apply Nat2Z.inj.
      rewrite (AFrameWA.aframe_sizeA (ac_fr F) T (AFrameWA.ascr_set424 X k) hv sn st h2 fsv FSV).
      rewrite (AFrameWA.aframe_sizeA (ac_fr F) T X hv sn st h2 fsv FSV). reflexivity. }
    assert (FWS : Forall (fun iv : Z * Z => (ac_s1 F <= fst iv /\ snd iv <= ac_sp F) \/ In iv [])
                    [(ac_s1 F + 424, ac_s1 F + 432)])
      by (constructor; [left; cbn [fst snd]; lia| constructor]).
    assert (NB : A8_lemA.nb_ivsA [] []) by (intros iv Hiv; destruct Hiv).
    pose proof (WRW F RNG m d0 d2 LA2 LBL ps (ac_s1 F)
                  (aframe_cells (ac_fr F) T X hv sn st h2 fsv)
                  (aframe_cells (ac_fr F) T (AFrameWA.ascr_set424 X k) hv sn st h2 fsv) K d s m m1 c [] errv
                  [(ac_s1 F + 424, ac_s1 F + 432)] [] AXV AOKs L4 MU WM MI1 FWS NB AF1 ESZ) as AXV1.
    pose proof (BK (winArmA F) F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) _ K d s m m1 c [] errv WVA PR0 AXV1) as AX1.
    eapply (KC m1); [ exact AX1 | exact MU | exact WM ].
  Qed.

  (** [a2_h5A]: + 0x4280 to the two callee entries: the flag's take *)
  Lemma a2_h5A : forall (Q : machine_state -> Prop) (F : actxA) (RNG : footprint) (m0 : mem) (d0 d2 : DS)
      (LA2 LBL : list ablk3) (ps : list Z) (K : Z) (d : DS) (s : PStateA) (m : mem) (c : vmc) (errv : word)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (DI DO : Z) (nw : word)
      (FR : bvmap 5 word) (fc : bv 32)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG ->
    A_inlrdS.axLA librep hp AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F)
      (aframe_cells (ac_fr F) T X hv sn st h2 fsv) K d s m c [] errv ->
    0 < zlength (d_prog d) -> 0 <= K -> 0 < d_nbits d ->
    rw_cells psegs m AddrA.d_sc_in [C8 (wz DI)] -> rw_cells psegs m AddrA.d_sc_out [C8 (wz DO)] ->
    (forall (m1 : mem) (two : bool),
       A_inlrdS.axLA librep hp AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F)
         (aframe_cells (ac_fr F) T X hv sn st h2 fsv) K (snd (A_inlrdS.flag_takeD d)) s m1
         (A_inlrdV.flag_take_vmc c) [] errv ->
       fst (A_inlrdS.flag_takeD d) = two ->
       munch [(V_A F + 576, V_A F + 584)] m m1 -> wmono psegs m m1 ->
       (* r2 (R2-HAND): V in s10 (x26) *)
       evtFx psegs RNG Q
         (MS (mkR (wz (if two then A_A02_walk.A2_JOIN else A_A02_walk.A2_RET_U)) (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8
                  (wz (ac_s1 F)) (wz DO) (wz (ac_fr F + 64)) (wz DI) (if two then wz (ac_fr F + 96) else nw)
                  x14 (wz (ac_fr F + 96)) x16 x17
                  nw x19 (wz (Z.b2z two)) (wz (ac_fr F + 96)) x22 x23 x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
             FR (wz (if two then AddrA.f_uncompress2 else AddrA.f_uncompress)) fc None m1 (seg_rom psegs))) ->
    evtFx psegs RNG Q
      (MS (mkR y1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 (wz (ac_s1 F)) x10 x11 x12 x13
               x14 (wz (ac_fr F + 96)) x16 x17
               nw x19 x20 x21 x22 x23 x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz A_A02_walk.A2_D1) fc None m (seg_rom psegs)).
  Proof.
    intros Q F RNG m0 d0 d2 LA2 LBL ps K d s m c errv T X hv sn st h2 fsv DI DO nw FR fc
           y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31
           AOK ESP FP AX PLP K0 NBP CIx CO KC.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO).
    destruct (A38_kitA.frame_rngs38A F RNG AOK ESP FP) as (RSo & RIMG).
    pose proof AX as (MO & FRM & _). cbn [app] in MO.
    pose proof MO as (_ & REL & _).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB & ENB).
    assert (WVA : forall a, winVA F a -> winArmA F a)
      by (intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia).
    assert (RDP : A_inlrdS.rd_piecesA F [(V_A F + 576, V_A F + 584)])
      by (unfold A_inlrdS.rd_piecesA; constructor; [right; cbn [fst snd]; lia| constructor]).
    pose proof (A_inlrdPA.rd_mach_ofA librep hp AI glob_shzA F RNG d s m c LA2 LBL errv AOKs FP MO PLP)
      as (V1 & _ & MI1 & _ & _ & _ & RV1 & _ & FV1 & _ & _ & (FB1 & FN1) & _).
    destruct (a2_slotsA m (ac_s1 F) (ac_fr F) T X hv (afhi_cells sn st h2 fsv) FRM)
      as (_ & C104 & C448 & C464 & _).
    (* ==== a2A_d1: the take ; the scratch pointers ; the call's arguments ==== *)
    eapply (A_A02_walk.a2A_d1 FR fc (ac_s1 F) (V_A F) (ac_fr F) Q RNG m c DI DO nw);
      [ exact V1 | exact MI1 | exact FB1 | lia | exact RV1 | exact FV1 | lia | lia
      | left; clear - VLO S1R; unfold ARM_STACK_A in *; lia
      | exact C448 | exact C464 | exact CO | exact CIx | exact C104
      | exact (RSo 472 ltac:(lia) ltac:(lia)) | exact (RSo 488 ltac:(lia) ltac:(lia))
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RIMG| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RIMG| lia| lia]
      | exact (RSo 104 ltac:(lia) ltac:(lia))
      | | ].
    - (* the flag is clear: uncompress *)
      intros E0 m1 Vt MIt MUt WMt.
      destruct (FTC (winArmA F) F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) _ K d s m m1 c [] errv
                  [(V_A F + 576, V_A F + 584)] WVA AX AOKs K0 NBP Vt MIt MUt WMt RDP) as (EV & AX1 & _).
      assert (TWO : fst (A_inlrdS.flag_takeD d) = false).
      { rewrite E0 in EV. destruct (fst (A_inlrdS.flag_takeD d)); [cbn [Z.b2z] in EV; discriminate EV| reflexivity]. }
      eapply (KC m1 false); [ exact AX1 | exact TWO | exact MUt | exact WMt ].
    - (* the flag is set: uncompress2 *)
      intros E1 m1 Vt MIt MUt WMt.
      destruct (FTC (winArmA F) F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) _ K d s m m1 c [] errv
                  [(V_A F + 576, V_A F + 584)] WVA AX AOKs K0 NBP Vt MIt MUt WMt RDP) as (EV & AX1 & _).
      assert (TWO : fst (A_inlrdS.flag_takeD d) = true).
      { rewrite E1 in EV. destruct (fst (A_inlrdS.flag_takeD d)); [reflexivity| cbn [Z.b2z] in EV; discriminate EV]. }
      eapply (KC m1 true); [ exact AX1 | exact TWO | exact MUt | exact WMt ].
  Qed.

  (* ===================================================================== *)
  (** the stage piece, with the model's stage step                          *)
  (* ===================================================================== *)
  (** [a2_hsA]: FROM THE ARM's ENTRY TO stage_bytes' RETURN, with the model's stage step *)
  Lemma a2_hsA : forall (F : actxA) (RNG : footprint) (m0 : mem) (d0 d2 : DS) (LA2 LBL : list ablk3) (ps : list Z)
      (K : Z) (d : DS) (s : PStateA) (m : mem) (c : vmc) (errv : word)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (DI DO : Z)
      {B} (k : list Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj B) Q
      (FR : bvmap 5 word) (fc : bv 32)
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 : word),
    A_inlrdS.axLA librep hp AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F)
      (aframe_cells (ac_fr F) T X hv sn st h2 fsv) K d s m c [] errv ->
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG -> 0 < zlength (d_prog d) -> 0 <= K -> frm0 fc ->
    afkA F m ->
    rw_cells psegs m AddrA.d_sc_in [C8 (wz DI)] -> rw_cells psegs m AddrA.d_sc_out [C8 (wz DO)] ->
    0 < DI -> DI + 8192 <= ATOP -> 0 < DO < 2 ^ 64 -> scr_ivsA LA2 [(DI, DI + 8192)] ->
    (forall (inb : list Z) (d' : DS) (RNG' : footprint) (m' : mem) (c' : vmc) (FR' : bvmap 5 word) (fc' : bv 32)
            (j1 j2 : list byte) (z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
       fpk (ac_L F) RNG RNG' ->
       A_inlrdS.axLA librep hp AI glob_shzA F RNG' m0 d0 d2 LA2 LBL ps (ac_s1 F)
         (aframe_cells (ac_fr F) T X hv sn st h2 fsv) K d' s m' c' [] errv ->
       mv_h c' = mv_h c -> mv_arena c' = mv_arena c -> dkeepA d d' ->
       zlength inb <= 8192 -> Forall (fun b => 0 <= b < 256) inb -> bytes_at psegs m' DI (to_bytes inb) -> frm0 fc' ->
       A_inllwA.loc_rest2A (ac_fr F) 32 8 4 64 8 8 m' ->
       rw_cells psegs m' (ac_fr F + 64) [CB 8 j1] -> rw_cells psegs m' (ac_fr F + 96) [CB 8 j2] ->
       rw_cells psegs m' (shadow_of (ac_fr F) + 8) [C1 (Z_to_bv 8 0)] ->
       rw_cells psegs m' (shadow_of (ac_fr F) + 12) [C1 (Z_to_bv 8 0)] ->
       implMDA RNG' (k inb d') s Q
         (MS (mkR (wz A_A02_walk.A2_RET_STAGE) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) z5 z6 z7 s0 (wz (ac_s1 F))
                  (wz (zlength inb)) z11 z12 z13 z14 z15 z16 z17
                  (* r2 (R2-HAND): s6 = SHB, s7 = shadow(FB), s8 = 2 (the rc), s9 = V + 576, s10 = V, s11 = V + 192 *)
                  s2 s3 s4 s5 (wz SHB) (wz (shadow_of (ac_fr F))) (wz 2) (wz (V_A F + 576)) (wz (V_A F))
                  (wz (V_A F + 192)) z28 z29 z30 z31)
             FR' (ret_pc (wz A_A02_walk.A2_RET_STAGE)) fc' None m' (seg_rom psegs))) ->
    implMDA RNG (bindD (stageD (St:=PStateA) (ptr:=aptrA) SC_IN K_ZBUF) k d) s Q
      (MS (arm_regsA F ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6)
          FR (wz A_A02_walk.A2_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps K d s m c errv T X hv sn st h2 fsv DI DO B k Q FR fc
           ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6
           AX AOK ESP FP PLP K0 FC AK CIN COUT DI0 DIT DOR SIN KC.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof AOK as (A32 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    assert (WVA : forall a, winVA F a -> winArmA F a)
      by (intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia).
    (* ==== the entry segment inside the invariant (a2_h0A) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (a2_h0A _ F RNG m0 d0 d2 LA2 LBL ps K d s m c errv
              T X hv sn st h2 fsv DI DO FR fc);
      [ exact AOK | exact ESP | exact FP | exact AX | exact AK | exact CIN | exact COUT | lia | lia | ].
    intros m1 j1 j2 AX1 REST1 L1 L2 SB8 SB12 CI1 CO1.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    (* ==== stage_bytes at V's window (A26_axA.ax26A_stageK, the kind K_ZBUF), re-based at m1 ==== *)
    pose proof (RB (winArmA F) F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) _ K d s m1 c [] errv AX1) as AXV1.
    pose proof AX1 as (_ & _ & _ & _ & PR01 & _).
    change (wz AddrA.f_stage_bytes) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_stageSo.A_STAGE).
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A26_axA.ax26A_stageK librep hp AI glob_shzA LR_FRAME STAGE
              F RNG m1 d0 d2 LA2 LBL ps (ac_s1 F) _ K d s m1 c errv DI K_ZBUF);
      [ exact AXV1 | lia | right; reflexivity | exact AOKs | exact FP | exact PLP | exact K0 | exact CI1 | lia
      | exact DIT | exact SIN
      | unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_stageSo.STAGE_STACK_A; lia
      | clear - A32 ESPn; Z.div_mod_to_equations; lia
      | unfold A_A02_walk.A2_RET_STAGE; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.MState.unsigned_lit by (cbn; lia);
        reflexivity
      | exact FC | ].
    intros inb d3 RNG3 m3 c3 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 FR3 fc3
           FPLE3 AX3 MVH MVA DK INL INB3 BY3 FC3.
    cbv beta zeta.
    (* ---- back to the arm's window; the locals across the site ---- *)
    pose proof AX3 as (_ & _ & _ & _ & PR13 & _).
    assert (AX3L : A_inlrdS.axLA librep hp AI glob_shzA F RNG3 m0 d0 d2 LA2 LBL ps (ac_s1 F)
                     (aframe_cells (ac_fr F) T X hv sn st h2 fsv) K d3 s m3 c3 [] errv)
      by exact (BK (winArmA F) F RNG3 m0 d0 d2 LA2 LBL ps (ac_s1 F) _ K d3 s m1 m3 c3 [] errv WVA PR01 AX3).
    assert (REST3 : A_inllwA.loc_rest2A (ac_fr F) 32 8 4 64 8 8 m3)
      by exact (A_inllwA.loc_rest2_keepVA AI F 32 8 4 64 8 8 m1 m3 AOKs ltac:(lia) ltac:(unfold A_FK_LOCSZ; lia)
                  ltac:(lia) ltac:(lia) PR13 REST1).
    assert (L13 : rw_cells psegs m3 (ac_fr F + 64) [CB 8 j1]).
    { apply (A_inllwA.lw_keepVA AI F m1 m3 _ _ AOKs PR13 L1). left.
      unfold A_FK_LOC, V_A, A_V_OFF. change (Z.of_nat (cells_size [CB 8 j1])) with 8. lia. }
    assert (L23 : rw_cells psegs m3 (ac_fr F + 96) [CB 8 j2]).
    { apply (A_inllwA.lw_keepVA AI F m1 m3 _ _ AOKs PR13 L2). left.
      unfold A_FK_LOC, V_A, A_V_OFF. change (Z.of_nat (cells_size [CB 8 j2])) with 8. lia. }
    assert (SB83 : rw_cells psegs m3 (shadow_of (ac_fr F) + 8) [C1 (Z_to_bv 8 0)]).
    { apply (A_inllwA.lw_keepVA AI F m1 m3 _ _ AOKs PR13 SB8). right.
      unfold A_FK_LSH_LO, A_FK_LSH_HI. change (Z.of_nat (cells_size [C1 (Z_to_bv 8 0)])) with 1. lia. }
    assert (SB123 : rw_cells psegs m3 (shadow_of (ac_fr F) + 12) [C1 (Z_to_bv 8 0)]).
    { apply (A_inllwA.lw_keepVA AI F m1 m3 _ _ AOKs PR13 SB12). right.
      unfold A_FK_LSH_LO, A_FK_LSH_HI. change (Z.of_nat (cells_size [C1 (Z_to_bv 8 0)])) with 1. lia. }
    eapply (KC inb d3 RNG3 m3 c3 FR3 fc3 j1 j2);
      [ exact FPLE3 | exact AX3L | exact MVH | exact MVA | exact DK | exact INL | exact INB3 | exact BY3 | exact FC3
      | exact REST3 | exact L13 | exact L23 | exact SB83 | exact SB123 ].
  Qed.

  (* ===================================================================== *)
  (** THE HEAD's COMPOSITION                                                *)
  (* ===================================================================== *)
  (** [a2_scrA]: the scratch pointers' cells, from the invariant's scratch conjunct and the arena list's shape *)
  Lemma a2_scrA : forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (LA LBL LA0 : list ablk3) (errv : word) (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z),
    MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
    LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ->
    rw_cells psegs m AddrA.d_sc_in [C8 (wz (A1 + 16))] /\ rw_cells psegs m AddrA.d_sc_out [C8 (wz (A2 + 16))].
  Proof.
    intros F RNG d s m c LA LBL LA0 errv p1 p2 p3 p4 A1 A2 A3 A4 MO ELA.
    pose proof MO as (_ & _ & _ & _ & SCR & _).
    destruct SCR as (_ & _ & _ & _ & LA0' & q1 & q2 & q3 & q4 & B1 & B2 & B3 & B4 & j1 & j2 & j3 & ELA' & CIN & COUT & _).
    rewrite ELA in ELA'.
    apply (f_equal (@rev ablk3)) in ELA'. rewrite !rev_app_distr in ELA'. cbn [rev app] in ELA'.
    inversion ELA'. subst. split; assumption.
  Qed.

  (** [a2_headTA]: the arm's entry to the two callee entries, under the model's three binds *)
  Lemma a2_headTA : forall (F : actxA) (RNG : footprint) (m0 : mem) (d0 d2 : DS) (LA2 LBL LA0 : list ablk3)
      (ps : list Z) (K : Z) (d : DS) (s : PStateA) (m : mem) (c : vmc) (errv : word)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell)
      (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z)
      {B} (k : list Z -> N -> bool -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj B) Q
      (FR : bvmap 5 word) (fc : bv 32)
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 : word),
    A_inlrdS.axLA librep hp AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F)
      (aframe_cells (ac_fr F) T X hv sn st h2 fsv) K d s m c [] errv ->
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG -> 0 < zlength (d_prog d) -> 0 <= K -> frm0 fc ->
    afkA F m -> cells_size fsv = 104%nat ->
    LA2 = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ->
    (A1 + 8208 <= ac_fr F \/ ac_fr F + 1128 <= A1) ->
    AddrA.img_hi <= A1 /\ A1 + 8208 <= ATOP -> AddrA.img_hi <= A2 /\ A2 + 16400 <= ATOP ->
    scr_ivsA LA2 [(A1 + 16, A1 + 16 + 8192)] ->
    (forall (inb : list Z) (dl : N) (two : bool) (d8 : DS) (RNG8 : footprint) (m8 : mem) (c8 : vmc)
            (FR8 : bvmap 5 word) (fc8 : bv 32) (b0 b1 : Z) (z5 z6 z7 z14 z16 z17 z28 z29 z30 z31 : word),
       fpk (ac_L F) RNG RNG8 ->
       A_inlrdS.axLA librep hp AI glob_shzA F RNG8 m0 d0 d2 LA2 LBL ps (ac_s1 F)
         (aframe_cells (ac_fr F) T (AFrameWA.ascr_set424 X 2) hv sn st h2 fsv) K d8 s m8 c8 [] errv ->
       zlength inb <= 8192 -> Forall (fun b => 0 <= b < 256) inb -> bytes_at psegs m8 (A1 + 16) (to_bytes inb) ->
       frm0 fc8 ->
       A_inllwA.loc_rest2A (ac_fr F) 32 8 4 64 8 8 m8 ->
       rw_cells psegs m8 (ac_fr F + 64) [C8 (wz ((b1 * 256 + b0) mod 16385))] ->
       rw_cells psegs m8 (ac_fr F + 96) [C8 (wz (zlength inb))] ->
       rw_cells psegs m8 (shadow_of (ac_fr F) + 8) [C1 (Z_to_bv 8 0)] ->
       rw_cells psegs m8 (shadow_of (ac_fr F) + 12) [C1 (Z_to_bv 8 0)] ->
       0 <= b0 < 256 -> 0 <= b1 < 256 -> dl = Z.to_N ((b0 + 256 * b1) mod 16385) ->
       implMDA RNG8 (k inb dl two d8) s Q
         (MS (mkR (wz (if two then A_A02_walk.A2_JOIN else A_A02_walk.A2_RET_U)) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A)
                  z5 z6 z7 s0 (wz (ac_s1 F))
                  (wz (A2 + 16)) (wz (ac_fr F + 64)) (wz (A1 + 16))
                  (if two then wz (ac_fr F + 96) else wz (zlength inb))
                  z14 (wz (ac_fr F + 96)) z16 z17
                  (* r2 (R2-HAND): s2 = n, s4 = the flag, s5 = FB + 96, s6 = SHB, s7 = shadow(FB), s8 = 2 (the rc),
                     s9 = V + 576, s10 = V, s11 = V + 192 *)
                  (wz (zlength inb)) s3 (wz (Z.b2z two)) (wz (ac_fr F + 96)) (wz SHB) (wz (shadow_of (ac_fr F))) (wz 2)
                  (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) z28 z29 z30 z31)
             FR8 (wz (if two then AddrA.f_uncompress2 else AddrA.f_uncompress)) fc8 None m8 (seg_rom psegs))) ->
    implMDA RNG
      (bindD (stageD (St:=PStateA) (ptr:=aptrA) SC_IN K_ZBUF)
         (fun inb => bindD (DslPrimD.dsl_bounded DslZlib.Lz SC_OUT)
            (fun dl => bindD DslPrimD.dsl_flag (fun two => k inb dl two))) d) s Q
      (* r2 (R2-HAND): the op index 2 in s4 (11-15: s5) *)
      (MS (arm_regsA F ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz 2) s5
             t3 t4 t5 t6)
          FR (wz A_A02_walk.A2_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL LA0 ps K d s m c errv T X hv sn st h2 fsv p1 p2 p3 p4 A1 A2 A3 A4 B k Q FR fc
           ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6
           AX AOK ESP FP PLP K0 FC AK FSV ELA D1F B1L B2L SIN KC.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    destruct (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO).
    destruct (A38_kitA.frame_rngs38A F RNG AOK ESP FP) as (RSo & RIMG).
    assert (WVA : forall a, winVA F a -> winArmA F a)
      by (intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia).
    assert (VE : V_A F = ac_fr F + 480) by reflexivity.
    (* ---- where the fake frame's shadow lies ---- *)
    destruct VFK as (cf & INF & VSZ).
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    assert (FS : 1128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    assert (SHE : shadow_of (ac_fr F) = ac_fr F / 8 + 2147450880) by (rewrite shadow_of_div; reflexivity).
    assert (FWIN : (AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= 2147446784)
                   \/ (17594333495296 <= ac_fr F /\ ac_fr F + 1128 <= ATOP)).
    { clear - FKF FS. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF. lia. }
    assert (FSH : ac_fr F + 1128 <= shadow_of (ac_fr F) + 4 \/ shadow_of (ac_fr F) + 60 <= ac_fr F + 32)
      by (rewrite SHE; clear - FWIN AH; Z.div_mod_to_equations; lia).
    (* ---- the entry's heap fact and scratch cells ---- *)
    pose proof AX as (MO & _). cbn [app] in MO.
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    destruct (a2_scrA F RNG d s m c LA2 LBL LA0 errv p1 p2 p3 p4 A1 A2 A3 A4 MO ELA) as (CIN & COUT).
    (* ==== the stage piece ==== *)
    eapply (a2_hsA F RNG m0 d0 d2 LA2 LBL ps K d s m c errv T X hv sn st h2 fsv (A1 + 16) (A2 + 16));
      [ exact AX | exact AOK | exact ESP | exact FP | exact PLP | exact K0 | exact FC | exact AK | exact CIN | exact COUT
      | lia | lia | lia | exact SIN | ].
    intros inb d3 RNG3 m3 c3 FR3 fc3 j1 j2 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31
           FPLE3 AX3 MVH MVA DK INL INR BY3 FC3 REST3 L13 L23 SB83 SB123.
    cbv beta.
    assert (FP3 : fpA F RNG3) by exact (AFpZoneA.fpA_fpk AI F RNG RNG3 _ _ _ _ AOKs HP FPLE3 FP).
    assert (PLP3 : 0 < zlength (d_prog d3)) by (destruct DK as (KP & _); rewrite KP; exact PLP).
    assert (INLn : Z.of_nat (length inb) <= 8192) by exact INL.
    assert (LTB : length (to_bytes inb) = length inb) by (unfold to_bytes; apply length_map).
    (* ==== the model: dl <- dsl_bounded SC_OUT ; the two program bytes, ONE close ==== *)
    apply (A_hsiteA.implMDA_run_bind RNG3 (DslPrimD.dsl_bounded DslZlib.Lz SC_OUT) (boundedDA SC_OUT));
      [intros st0; apply ArmKitM1A.dsl_bounded_runA|].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (a2_h1A _ F RNG3 m0 d0 d2 LA2 LBL ps K d3 s m3 c3 errv
              T X hv sn st h2 fsv (wz (zlength inb)) FR3 fc3);
      [ exact AOK | exact ESP | exact FP3 | exact AX3 | exact PLP3 | exact K0 | ].
    intros m4 b0 b1 y13 y14 AX4 MU34 WM34 B0R B1R EOC.
    set (d4 := snd (boundedDA SC_OUT d3)) in *.
    set (c4 := set_pc c3 (u16_pc c3 (to_bytes (d_prog d3)))) in *.
    assert (REST4 : A_inllwA.loc_rest2A (ac_fr F) 32 8 4 64 8 8 m4).
    { eapply (A_inllwA.loc_rest2_lwA F 32 8 4 64 8 8 m3 m4);
        [exact AOKs| lia| unfold A_FK_LOCSZ; lia| lia| lia| exact MU34| | exact REST3].
      repeat (apply Forall_cons; [cbn [fst snd]; unfold A_V_SIZE; lia|]). apply Forall_nil. }
    assert (L14 : rw_cells psegs m4 (ac_fr F + 64) [CB 8 j1]) by (tport L13 MU34 WM34; rewrite VE; repeat split; lia).
    assert (L24 : rw_cells psegs m4 (ac_fr F + 96) [CB 8 j2]) by (tport L23 MU34 WM34; rewrite VE; repeat split; lia).
    assert (SB84 : rw_cells psegs m4 (shadow_of (ac_fr F) + 8) [C1 (Z_to_bv 8 0)])
      by (tport SB83 MU34 WM34; rewrite VE; clear - FSH; repeat split; lia).
    assert (SB124 : rw_cells psegs m4 (shadow_of (ac_fr F) + 12) [C1 (Z_to_bv 8 0)])
      by (tport SB123 MU34 WM34; rewrite VE; clear - FSH; repeat split; lia).
    assert (BY4 : bytes_at psegs m4 (A1 + 16) (to_bytes inb)).
    { eapply bytes_at_transport; [exact BY3| exact MU34|]. rewrite LTB. cbn [disjoint_from]. rewrite VE.
      clear - D1F INLn. repeat split; lia. }
    (* ==== the two stores into the locals ==== *)
    eapply (a2_h2A _ F RNG3 m0 d0 d2 LA2 LBL ps K d4 s m4 c4 errv
              T X hv sn st h2 fsv b1 b0 (wz (zlength inb)) j1 j2 FR3 fc3);
      [ exact AOK | exact ESP | exact FP3 | exact AX4 | exact B1R | exact B0R | exact L14 | exact L24 | ].
    intros m5 y10 y12 y13' AX5 MU45 WM45 N64 N96.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    assert (REST5 : A_inllwA.loc_rest2A (ac_fr F) 32 8 4 64 8 8 m5).
    { eapply (A_inllwA.loc_rest2_lwA F 32 8 4 64 8 8 m4 m5);
        [exact AOKs| lia| unfold A_FK_LOCSZ; lia| lia| lia| exact MU45| | exact REST4].
      repeat (apply Forall_cons; [cbn [fst snd]; unfold A_FK_LOC; lia|]). apply Forall_nil. }
    assert (SB85 : rw_cells psegs m5 (shadow_of (ac_fr F) + 8) [C1 (Z_to_bv 8 0)])
      by (tport SB84 MU45 WM45; clear - FSH; repeat split; lia).
    assert (SB125 : rw_cells psegs m5 (shadow_of (ac_fr F) + 12) [C1 (Z_to_bv 8 0)])
      by (tport SB124 MU45 WM45; clear - FSH; repeat split; lia).
    assert (BY5 : bytes_at psegs m5 (A1 + 16) (to_bytes inb)).
    { eapply bytes_at_transport; [exact BY4| exact MU45|]. rewrite LTB. cbn [disjoint_from].
      clear - D1F INLn. repeat split; lia. }
    assert (PLP4 : 0 < zlength (d_prog d4)).
    { pose proof AX5 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & MF5 & _). rewrite (mfa_prog _ _ _ MF5).
      pose proof AX3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & MF3 & _). rewrite <- (mfa_prog _ _ _ MF3). exact PLP3. }
    (* ==== the model: two <- dsl_flag = the refill, then the take ==== *)
    cbv beta.
    apply (A_hsiteA.implMDA_run_bind RNG3 DslPrimD.dsl_flag flagDA);
      [intros st0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.dsl_flag_run|].
    change (flagDA d4) with (A_inlrdS.flag_takeD (flag_refillA d4)).
    (* ---- the refill ---- *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (a2_h3A _ F RNG3 m0 d0 d2 LA2 LBL ps K d4 s m5 c4 errv
              T X hv sn st h2 fsv FR3 fc3);
      [ exact AOK | exact ESP | exact FP3 | exact AX5 | exact PLP4 | exact K0 | ].
    intros m6 y10' y11' y12' AX6 MU56 WM56.
    set (d5 := flag_refillA d4) in *.
    set (c5 := A_inlrdV.flag_fill_vmc c4 (to_bytes (d_prog d4))) in *.
    assert (REST6 : A_inllwA.loc_rest2A (ac_fr F) 32 8 4 64 8 8 m6).
    { eapply (A_inllwA.loc_rest2_lwA F 32 8 4 64 8 8 m5 m6);
        [exact AOKs| lia| unfold A_FK_LOCSZ; lia| lia| lia| exact MU56| | exact REST5].
      repeat (apply Forall_cons; [cbn [fst snd]; unfold A_V_SIZE; lia|]). apply Forall_nil. }
    assert (N646 : rw_cells psegs m6 (ac_fr F + 64) [C8 (wz ((b1 * 256 + b0) mod 16385))])
      by (tport N64 MU56 WM56; rewrite VE; repeat split; lia).
    assert (N966 : rw_cells psegs m6 (ac_fr F + 96) [C8 (wz (zlength inb))])
      by (tport N96 MU56 WM56; rewrite VE; repeat split; lia).
    assert (SB86 : rw_cells psegs m6 (shadow_of (ac_fr F) + 8) [C1 (Z_to_bv 8 0)])
      by (tport SB85 MU56 WM56; rewrite VE; clear - FSH; repeat split; lia).
    assert (SB126 : rw_cells psegs m6 (shadow_of (ac_fr F) + 12) [C1 (Z_to_bv 8 0)])
      by (tport SB125 MU56 WM56; rewrite VE; clear - FSH; repeat split; lia).
    assert (BY6 : bytes_at psegs m6 (A1 + 16) (to_bytes inb)).
    { eapply bytes_at_transport; [exact BY5| exact MU56|]. rewrite LTB. cbn [disjoint_from]. rewrite VE.
      clear - D1F INLn. repeat split; lia. }
    (* ---- the frame word 496 := the op index (a2A_d0): re-base, the frame write, back (inline here, so that the
            site-window keep of that step carries the locals) ---- *)
    pose proof AX6 as (MO6 & FRM6 & _ & _ & PR06 & _).
    pose proof MO6 as (_ & _ & WF6 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI6 & _).
    destruct (a2_slotsA m6 (ac_s1 F) (ac_fr F) T X hv (afhi_cells sn st h2 fsv) FRM6)
      as (_ & _ & _ & _ & C496).
    pose proof (ASegKitA.c8_cb8S psegs m6 (ac_s1 F + 424) (wz (ax_424 X)) C496) as C496b.
    eapply (A_A02_walk.a2A_d0 FR3 fc3 (ac_s1 F) (ac_fr F) _ RNG3 m6 _);   (* r2: a2A_d0 takes F fc S1 FB *)
      [ lia | lia | exact MI6 | exact C496b
      | destruct (A38_kitA.frame_rngs38A F RNG3 AOK ESP FP3) as (RSo3 & _); exact (RSo3 424 ltac:(lia) ltac:(lia)) | ].
    intros m7 MU67 WM67 MI7 N496.
    pose proof (RB (winArmA F) F RNG3 m0 d0 d2 LA2 LBL ps (ac_s1 F) _ K d5 s m6 c5 [] errv AX6) as AXV6.
    assert (AF7 : aframeA F T (AFrameWA.ascr_set424 X 2) hv sn st h2 fsv m7)
      by exact (AFrameWA.aframe_set424A F T X hv sn st h2 fsv m6 m7 2 FRM6 MU67 WM67 N496).
    assert (ESZ : cells_size (aframe_cells (ac_fr F) T (AFrameWA.ascr_set424 X 2) hv sn st h2 fsv)
                  = cells_size (aframe_cells (ac_fr F) T X hv sn st h2 fsv)).
    { apply Nat2Z.inj.
      rewrite (AFrameWA.aframe_sizeA (ac_fr F) T (AFrameWA.ascr_set424 X 2) hv sn st h2 fsv FSV).
      rewrite (AFrameWA.aframe_sizeA (ac_fr F) T X hv sn st h2 fsv FSV). reflexivity. }
    assert (FWS : Forall (fun iv : Z * Z => (ac_s1 F <= fst iv /\ snd iv <= ac_sp F) \/ In iv [])
                    [(ac_s1 F + 424, ac_s1 F + 432)])
      by (constructor; [left; cbn [fst snd]; lia| constructor]).
    assert (NB : A8_lemA.nb_ivsA [] []) by (intros iv Hiv; destruct Hiv).
    assert (L4 : (4 <= length LA2)%nat) by (rewrite ELA, length_app; cbn [length]; lia).
    pose proof (WRW F RNG3 m6 d0 d2 LA2 LBL ps (ac_s1 F)
                  (aframe_cells (ac_fr F) T X hv sn st h2 fsv)
                  (aframe_cells (ac_fr F) T (AFrameWA.ascr_set424 X 2) hv sn st h2 fsv) K d5 s m6 m7 c5 [] errv
                  [(ac_s1 F + 424, ac_s1 F + 432)] [] AXV6 AOKs L4 MU67 WM67 MI7 FWS NB AF7 ESZ) as AXV7.
    pose proof AXV7 as (_ & _ & _ & _ & PR67 & _).
    pose proof (BK (winArmA F) F RNG3 m0 d0 d2 LA2 LBL ps (ac_s1 F) _ K d5 s m6 m7 c5 [] errv WVA PR06 AXV7) as AX7.
    assert (REST7 : A_inllwA.loc_rest2A (ac_fr F) 32 8 4 64 8 8 m7)
      by exact (A_inllwA.loc_rest2_keepVA AI F 32 8 4 64 8 8 m6 m7 AOKs ltac:(lia) ltac:(unfold A_FK_LOCSZ; lia)
                  ltac:(lia) ltac:(lia) PR67 REST6).
    assert (N647 : rw_cells psegs m7 (ac_fr F + 64) [C8 (wz ((b1 * 256 + b0) mod 16385))]).
    { apply (A_inllwA.lw_keepVA AI F m6 m7 _ _ AOKs PR67 N646). left.
      unfold A_FK_LOC, V_A, A_V_OFF. change (Z.of_nat (cells_size [C8 (wz ((b1 * 256 + b0) mod 16385))])) with 8. lia. }
    assert (N967 : rw_cells psegs m7 (ac_fr F + 96) [C8 (wz (zlength inb))]).
    { apply (A_inllwA.lw_keepVA AI F m6 m7 _ _ AOKs PR67 N966). left.
      unfold A_FK_LOC, V_A, A_V_OFF. change (Z.of_nat (cells_size [C8 (wz (zlength inb))])) with 8. lia. }
    assert (SB87 : rw_cells psegs m7 (shadow_of (ac_fr F) + 8) [C1 (Z_to_bv 8 0)]).
    { apply (A_inllwA.lw_keepVA AI F m6 m7 _ _ AOKs PR67 SB86). right.
      unfold A_FK_LSH_LO, A_FK_LSH_HI. change (Z.of_nat (cells_size [C1 (Z_to_bv 8 0)])) with 1. lia. }
    assert (SB127 : rw_cells psegs m7 (shadow_of (ac_fr F) + 12) [C1 (Z_to_bv 8 0)]).
    { apply (A_inllwA.lw_keepVA AI F m6 m7 _ _ AOKs PR67 SB126). right.
      unfold A_FK_LSH_LO, A_FK_LSH_HI. change (Z.of_nat (cells_size [C1 (Z_to_bv 8 0)])) with 1. lia. }
    assert (BY7 : bytes_at psegs m7 (A1 + 16) (to_bytes inb)).
    { eapply bytes_at_transport; [exact BY6| exact MU67|]. rewrite LTB. cbn [disjoint_from].
      clear - B1L S1R INLn. unfold ARM_STACK_A in *. repeat split; lia. }
    (* ---- the take, to the two callee entries ---- *)
    pose proof AX7 as (MO7 & _). cbn [app] in MO7.
    destruct (a2_scrA F RNG3 d5 s m7 c5 LA2 LBL LA0 errv p1 p2 p3 p4 A1 A2 A3 A4 MO7 ELA) as (CIN7 & COUT7).
    assert (PLP5 : 0 < zlength (d_prog d5)).
    { pose proof AX7 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & MF7 & _). rewrite (mfa_prog _ _ _ MF7).
      pose proof AX3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & MF3 & _). rewrite <- (mfa_prog _ _ _ MF3). exact PLP3. }
    pose proof AX5 as (MO5 & _). pose proof MO5 as (_ & _ & WF5 & _).
    pose proof (NB1 d4 (proj1 (vw_nbits _ WF5))) as NBP. fold d5 in NBP.
    eapply (a2_h5A _ F RNG3 m0 d0 d2 LA2 LBL ps K d5 s m7 c5 errv
              T (AFrameWA.ascr_set424 X 2) hv sn st h2 fsv (A1 + 16) (A2 + 16) (wz (zlength inb)) FR3 fc3);
      [ exact AOK | exact ESP | exact FP3 | exact AX7 | exact PLP5 | exact K0 | exact NBP | exact CIN7 | exact COUT7 | ].
    intros m8 two AX8 TWO MU78 WM78.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    assert (REST8 : A_inllwA.loc_rest2A (ac_fr F) 32 8 4 64 8 8 m8).
    { eapply (A_inllwA.loc_rest2_lwA F 32 8 4 64 8 8 m7 m8);
        [exact AOKs| lia| unfold A_FK_LOCSZ; lia| lia| lia| exact MU78| | exact REST7].
      repeat (apply Forall_cons; [cbn [fst snd]; unfold A_V_SIZE; lia|]). apply Forall_nil. }
    assert (N648 : rw_cells psegs m8 (ac_fr F + 64) [C8 (wz ((b1 * 256 + b0) mod 16385))])
      by (tport N647 MU78 WM78; rewrite VE; repeat split; lia).
    assert (N968 : rw_cells psegs m8 (ac_fr F + 96) [C8 (wz (zlength inb))])
      by (tport N967 MU78 WM78; rewrite VE; repeat split; lia).
    assert (SB88 : rw_cells psegs m8 (shadow_of (ac_fr F) + 8) [C1 (Z_to_bv 8 0)])
      by (tport SB87 MU78 WM78; rewrite VE; clear - FSH; repeat split; lia).
    assert (SB128 : rw_cells psegs m8 (shadow_of (ac_fr F) + 12) [C1 (Z_to_bv 8 0)])
      by (tport SB127 MU78 WM78; rewrite VE; clear - FSH; repeat split; lia).
    assert (BY8 : bytes_at psegs m8 (A1 + 16) (to_bytes inb)).
    { eapply bytes_at_transport; [exact BY7| exact MU78|]. rewrite LTB. cbn [disjoint_from]. rewrite VE.
      clear - D1F INLn. repeat split; lia. }
    rewrite TWO.
    eapply (KC inb (fst (boundedDA SC_OUT d3)) two _ RNG3 m8 _ FR3 fc3 b0 b1);
      [ exact FPLE3 | exact AX8 | exact INL | exact INR | exact BY8 | exact FC3 | exact REST8 | exact N648 | exact N968
      | exact SB88 | exact SB128 | exact B0R | exact B1R | exact EOC ].
  Qed.
End A2HeadA.
