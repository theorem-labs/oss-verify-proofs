(*                      (                              ; helper of AU_A01's row holder          ;                   ): THE CALL
   OF AU ARM 1 (compress2 / compress) on the r2 ASAN+UBSAN target_run, D17b/DUAU/Tr2/Sp/A1_callA.v. A port by hand, in the AU
   vocabulary (frame way B: the call's sp is ac_sp F), of the 11-15 A1_callA and of          's ASan r2 Sp/A1_callA
   (published         , its lemma shapes and proofs), with the AU twins of          's              (placed) for the AU names.
   CUT EDITION 2 (au01c/CUT-DRAFT2.v         ,                          ; replaces CUT-DRAFT         ): START =          's
   walk Seg/AU_A01_walk.au01_c2 / au01_c1's conclusion state (pc AU1_RET_F2), END = au01_r2 / au01_r1's premise state
   (dsl_note's entry, ra AU1_RET_N). In between: the argument setup and the jal (au01_c2 / c1), compress2 / compress by ZCL
   (Zc/ZcStmtA.zc_compress2A / zc_compressA), the close of the opened invariant by the shared Sp/A1_zcloseA
   .minvc_close_zcA_fpk, then au01_r2 / r1.
   Section hypotheses beyond the CUT-DRAFT set, each     OK by             
   - FKSHW (      ): the fake region's shadow is writable under AHEAP. It is the wr_at weakening of the AU instance's AFAKE
     dc_at clause (AsanW/AFake_iface.v:143), in AI_block's spelling (AsanW/AMalloc_iface.v:318);         's
     Sp/A_fkshwI.fkshw_I closes it at the instance. With AI_zone it gives the destLen window's shadow (N6 / N7) by a LOCAL
     derivation in [a1_dlc_sliceA] (                    allowed);         's kit Sp/A_fkbandA (fkband_shwA / fkhdr_shwA,
     published         , not yet placed) is the shared form of that fact, so this text keeps to placed inputs.
   - LR_LBL (      ): librep -> lbl_relA (zc_preA's 4th conjunct). At the instance it is librepAx's 3rd conjunct.
   - LR_FRAMEs (      ; CUT EDITION 3 = CUT-DRAFT2          with this one change,                    ): the free
     librep's frame law in lib_lawsA's ll_frame_sA form (Sp/LibRepA.v:228-234): the statics d_fa_ready .. d_sc_win + 32
     and d_dsl_alloc_armed .. + 32, without the zalloc hook's two counters, which compress2 writes. It REPLACES
     CUT-DRAFT's LR_FRAME (the ll_frameA form keeps all of DSLC; that cannot be met across the call). At the instance it
     is LibRepA.ll_frame_sA _ _ LibRepFullA.lib_lawsA_full.
   G2 (B): the call's buffers are named from the state. SCI = ASpFrame.A_SCI_BASE and SCO = ASpFrame.A_SCO_BASE (pslotsA's
   ta_sci / ta_sco at the call memory,          's head), and A_SCI_BASE + 1192 = AddrAU.d_sc_in, A_SCO_BASE + 1216 =
   AddrAU.d_sc_out, so D = A1 + 16 and DO = A2 + 16 for scratch_okA's sc_in / sc_out blocks (ArmStmtA.v:218-223).
   Built over                    ALONE:          's                 (5c077a84) and               (d827ed71) are placed
   there. au01_call1 is au01_call2 without the flag, the level byte and its tie (START a0 = 0; END s4 = a2 = -1; the
   tail at Z_DEFAULT_COMPRESSION). Symbol plus offset only. *)
(* Modified by Theorem Labs, 2026-12. Share the output cells and reported lengths. *)
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Stream Require Output.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem InitMem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA A_d2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt ZiBackStmtA A_hookF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA RtCellsHeapA ImplA ImplAKit FrameOccA TreesApiF6a DeflPremA Callee6a CalleeF6a Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA A_hsiteA A_zallocA A_sitesA A_ksiteS A_ksiteA RelroLawsA ShadowKitA NoteKitA A1_zcloseA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A01_walk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A01_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require A1_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFpZone.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation FKBa c F' := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake c) F'
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c)).
Ltac zl1c := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength,
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength in *.

Section A1CallAU.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.            (* FREE librep,           *)
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable INF_IMG : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis HCI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA CI.
  Hypothesis ZCL : ZcStmtA.zc_libDA AI RESV INF_IMG.
  Hypothesis GS_TT : forall L RNG st LB m, AHEAPa L RNG st LB m -> glob_shzA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.trees_tab_shz m.
  Hypothesis GS_CK : forall m, glob_shzA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 m.
  (** compress.c's version string (the ASan A1_callA's VERSC in AU names;          's Sp/VersCTopA at the top) *)
  Hypothesis VERSC : forall m, mem_inv psegs m -> glob_shzA m ->
    bytes_at psegs m ZcStmtA.ZC_VER_C [Z_to_bv 8 49]
    /\ exists vk, u8ro psegs m (shadow_of ZcStmtA.ZC_VER_C) [Z_to_bv 8 vk] /\ addr_ok ZcStmtA.ZC_VER_C vk /\ 0 <= vk < 256.
  (** the free librep's frame law across a zc call: LibRepA.lib_lawsA's ll_frame_sA, word for word (Sp/LibRepA.v:228-234) *)
  Hypothesis LR_FRAMEs : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (AddrAU.d_fa_ready <= a < AddrAU.d_sc_win + 32)
        \/ (AddrAU.d_dsl_alloc_armed <= a < AddrAU.d_dsl_alloc_armed + 32)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  (** the block table's relation, zc_preA's conjunct (at the instance librepAx's third conjunct) *)
  Hypothesis LR_LBL : forall m d ps LA LBL, librep m d ps LA LBL -> LibRepA.lbl_relA (d_blocks d) LBL.
  (** the fake region's shadow is writable (the AU AInstance's AFAKE dc_at clause, weakened; Sp/A_fkshwI.fkshw_I) *)
  Hypothesis FKSHW : forall L RNG st LB m,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs m
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ).
  Let ACI_DSLC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_dslc _ _ LAWS.

  (* ===================================================================== *)
  (** small facts                                                           *)
  (* ===================================================================== *)
  (** the raw keep of one address across the call (its byte and its writability), as zc_postA's frame rule gives it *)
  Definition rk1A (m m' : mem) (x : Z) : Prop :=
    m' (Mem.wa x) = m (Mem.wa x) /\ (wview psegs m (Mem.wa x) <> None -> wview psegs m' (Mem.wa x) <> None).

  Lemma rk1A_rd : forall (m m' : mem) x, rk1A m m' x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m' x.
  Proof. intros m m' x [E W]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.rd_keep_eq; assumption. Qed.

  Lemma cells_rk1A : forall (m m' : mem) A cs, rw_cells psegs m A cs ->
    (forall x, A <= x < A + Z.of_nat (cells_size cs) -> rk1A m m' x) -> rw_cells psegs m' A cs.
  Proof.
    intros m m' A cs C K. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact C|].
    intros x Hx. apply rk1A_rd, K, Hx.
  Qed.

  (** the scratch blocks of two decompositions of one list are the same blocks *)
  Lemma tail4A : forall (l l' : list ablk3) (q1 q2 q3 q4 q1' q2' q3' q4' : aptrA) (B1 B2 B3 B4 B1' B2' B3' B4' : Z),
    l ++ [(q4, B4, 32784); (q3, B3, 32784); (q2, B2, 16400); (q1, B1, 8208)]
    = l' ++ [(q4', B4', 32784); (q3', B3', 32784); (q2', B2', 16400); (q1', B1', 8208)] ->
    q1 = q1' /\ B1 = B1' /\ q2 = q2' /\ B2 = B2'.
  Proof.
    intros l l' q1 q2 q3 q4 q1' q2' q3' q4' B1 B2 B3 B4 B1' B2' B3' B4' E.
    apply (f_equal (@rev ablk3)) in E. rewrite !rev_app_distr in E. cbn [rev app] in E.
    inversion E; subst; repeat split; auto.
  Qed.

  (** sc_out's block is in the scratch tail *)
  Lemma tl2A : forall (LA LA0 : list ablk3) (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z),
    LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> In (p2, A2, 16400) (scr_tailA LA).
  Proof.
    intros LA LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA.
    unfold scr_tailA. rewrite ELA, length_app. cbn [length].
    replace (length LA0 + 4 - 3)%nat with (S (length LA0)) by lia.
    rewrite skipn_app, skipn_all2 by lia. replace (S (length LA0) - length LA0)%nat with 1%nat by lia. cbn. tauto.
  Qed.

  (** presFA over a window is presFA over any larger window *)
  Lemma presFA_win_monoA : forall (F : actxA) (W W' : Z -> Prop) (m m' : mem),
    (forall a, W a -> W' a) -> presFA AI F W m m' -> presFA AI F W' m m'.
  Proof.
    intros F W W' m m' HW P a Ha HC. apply P; [exact Ha|]. unfold aclientA in *.
    destruct HC as [[Hs NW]|[Hb|[(b & Hb & Hr & NW)|[Hi|(a' & Ha' & NW & E)]]]].
    - left. split; [exact Hs| intros Wa; exact (NW (HW _ Wa))].
    - right; left; exact Hb.
    - right; right; left. exists b. split; [exact Hb|]. split; [exact Hr| intros Wa; exact (NW (HW _ Wa))].
    - right; right; right; left; exact Hi.
    - right; right; right; right. exists a'. split; [exact Ha'|]. split; [intros Wa; exact (NW (HW _ Wa))| exact E].
  Qed.

  (* ===================================================================== *)
  (** the call site's facts                                                 *)
  (* ===================================================================== *)
  (** [a1_dlc_sliceA]: the destLen local (FB + 32, 8 bytes; FB = target_run's fake frame, a fake block inside the fake
      region) as the call's length slice: its shadow byte 0, and the shadow of its 64-byte window writable. The window's
      floor may be the frame's base, so its shadow may begin with the header's four bytes; all of it lies in the fake
      region's shadow, writable by FKSHW (the local derivation of N6 / N7) *)
  Lemma a1_dlc_sliceA : forall RNG (m : mem) FB (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout),
    FB mod 32 = 0 -> amem_rng FB 512 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L <= FB ->
    FB + 2048 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L
                 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ ->
    wr_at psegs m (shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ / 8) ->
    u8ro psegs m (shadow_of FB + 4) [Z_to_bv 8 0] ->
    rng RNG (FB + 32) 8 -> rng RNG (shadow_of FB) 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG m (FB + 32) 8.
  Proof.
    intros RNG m FB L F32 AMB FL1 FL2 HW U4 RD RS. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA.
    intros P n H1 H2 H3.
    assert (F47 : 0 <= FB /\ FB + 512 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in AMB; lia).
    assert (SP : shadow_of P = shadow_of FB + 4)
      by (rewrite !shadow_of_div; clear - H1 H2 H3 F32 F47; Z.div_mod_to_equations; lia).
    split; [| split; [| split]].
    - exists 0. split.
      + unfold shz_last_ok. left. reflexivity.
      + unfold shz_bytes.
        assert (NS : nshz P n = 1%nat).
        { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          assert (E8 : (P + n - 1) / 8 = P / 8) by (clear - H1 H2 H3 F32; Z.div_mod_to_equations; lia).
          rewrite E8. replace (P / 8 - P / 8 + 1) with 1 by lia. reflexivity. }
        rewrite NS. cbn [Nat.pred repeat app]. rewrite SP. exact U4.
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win. split; [unfold amem_rng in *; lia|]. split; [lia|].
      assert (RB : exists R, R = 64 * ((FB + 32) / 64)) by (eexists; reflexivity).
      destruct RB as (R & RE).
      assert (RB : FB <= R <= FB + 32 /\ R mod 64 = 0) by (subst R; clear - F32 F47; Z.div_mod_to_equations; lia).
      clear RE.
      exists R, (R + 64).
      split; [exact (proj2 RB)|]. split; [clear - RB; Z.div_mod_to_equations; lia|].
      split; [lia|]. split; [lia|].
      unfold shw. replace (R + 64 - R) with 64 by lia.
      assert (NS : Z.of_nat (nshz R 64) = 8).
      { rewrite nshz_val by lia. clear - RB. Z.div_mod_to_equations. lia. }
      rewrite NS.
      assert (SR : shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L) <= shadow_of R
                   /\ shadow_of R + 8 <= shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L)
                                         + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ / 8)
        by (rewrite !shadow_of_div; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *;
            clear - RB FL1 FL2; Z.div_mod_to_equations; lia).
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs.
      assert (SRB : 0 <= shadow_of R /\ shadow_of R + 8 <= 2 ^ 64)
        by (rewrite !shadow_of_div; unfold SHB; clear - RB F47; Z.div_mod_to_equations; lia).
      split; [lia|]. split; [lia|].
      intros i Hi. destruct HW as (_ & _ & W).
      specialize (W (shadow_of R + i - shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L)) ltac:(lia)).
      replace (shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L)
               + (shadow_of R + i - shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L)))
        with (shadow_of R + i) in W by lia.
      exact W.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RD| lia| lia].
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RS| |];
        rewrite shadow_of_div; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, SHB;
        rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - H1 H2 H3 F32 F47; Z.div_mod_to_equations; lia.
  Qed.

  (** [a1A_preA]: the call site's zc_preA from the opened invariant at F (the call's sp is ac_sp F; the block table's
      relation by LR_LBL) *)
  Lemma a1A_preA : forall (F : actxA) RNG (d : DS) s (m : mem) c LA LBL errv (ra : word) (fc : bv 32),
    actx_siteA F -> fpA F RNG ->
    MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 2 ->
    d_alloc_n d + ZcStmtA.ZC_TICKS_A < 2^31 -> dinv d -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
    ZcStmtA.zc_preA AI RESV (ac_L F) RNG d s (ac_lb F ++ LA) LBL (ac_fk F) m ra
      (wz (ac_sp F)) (wz RATP_A) fc (ac_lo F) ZcStmtA.ZC_DMALLOCS
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.D2W_FREE_RAS ZcStmtA.ZC_VER_C.
  Proof.
    intros F RNG d s m c LA LBL errv ra fc AOK FP MO ARS SM2 TK DI RA FRM.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & VR & VIM & VAB & ATR).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RTC & SZS & SW & SZV & GLOB & VH & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof (LR_LBL _ _ _ _ _ LR) as LRL.
    pose proof RTC as (SHB0 & UAR0 & _).
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in UAR0.
    pose proof (VERSC m MI GLOB) as (VB & VS).
    assert (SPU : bv_unsigned (wz (ac_sp F)) = ac_sp F)
      by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit by (unfold ARM_STACK_A in *; lia); reflexivity).
    unfold ZcStmtA.zc_preA. rewrite SPU.
    split; [rewrite <- app_assoc; exact HP|].
    split; [exact ARS|]. split; [exact HCI|]. split; [exact LRL|]. split; [exact AEF|].
    split; [exact (vw_sched32 _ WF)|]. split; [pose proof (vw_alloc_n _ WF); lia|]. split; [exact TK|].
    split; [exact (vw_cfg _ WF)|]. split; [exact (di_ids _ DI)|]. split; [exact FAKR|]. split; [exact UAR0|].
    split; [rewrite <- app_assoc; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.sm_free_LBa F LA LBL 2 SM2)|].
    split; [exact MI|]. split; [exact RTC|]. split; [exists errv; exact ERR|].
    split; [exact STK|]. split; [exact ALO|]. split; [unfold HIGHMEM_LO; lia|].
    split; [unfold ZcStmtA.ZC_STACK_A, ARM_STACK_A in *; lia|]. split; [lia|].
    split; [clear - A32; Z.div_mod_to_equations; lia|].
    split.
    { unfold stk_shz0 in *.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m (ac_sp F - ARM_STACK_A) ARM_STACK_A);
        [| | | | | exact SZS]; unfold ARM_STACK_A, ZcStmtA.ZC_STACK_A in *; lia. }
    split.
    { unfold stk_shw in *.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shw_sub psegs m (ac_sp F - ARM_STACK_A) ARM_STACK_A);
        [| | | | | exact SW]; unfold ARM_STACK_A, ZcStmtA.ZC_STACK_A in *; lia. }
    split; [reflexivity|]. split; [exact RA|]. split; [exact FRM|].
    split.
    { unfold ZcStmtA.ZC_DMALLOCS.
      repeat (apply Forall_cons; [apply atraces_inA; [exact ATR| unfold ATRACES_A; repeat first [left; reflexivity| right]]|]).
      apply Forall_nil. }
    split; [exact UZ1|].
    split.
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.D2W_FREE_RAS.
      repeat (apply Forall_cons; [apply atraces_inA; [exact ATR| unfold ATRACES_A; repeat first [left; reflexivity| right]]|]).
      apply Forall_nil. }
    split; [exact VB|]. split; [exact VS|].
    split; [exact FSTK|]. split; [exact FSTKS|]. split; [exact FIMG| exact FIMGS].
  Qed.

  (** [a1A_cbufsA]: the call site's buffers (zc_cbufsA): the staged input at sc_in's payload, the destination at
      sc_out's, the destLen local in target_run's fake frame (its window's shadow by FKSHW and AI_zone) *)
  Lemma a1A_cbufsA : forall (F : actxA) RNG (d : DS) s (m : mem) c LA LBL errv
      (LA0 : list ablk3) (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z) (junk : list byte) (inb : list Z) (dlen : Z),
    actx_siteA F -> fpA F RNG ->
    MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
    LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ->
    bytes_at psegs m (A1 + 16) (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb <= 8192 ->
    rw_cells psegs m (A2 + 16) [CB (Z.to_nat dlen) junk] -> 0 <= dlen <= 16384 ->
    rw_cells psegs m (ac_fr F + 32) [C8 (wz dlen)] ->
    rw_cells psegs m (shadow_of (ac_fr F) + 4) [C1 (Z_to_bv 8 0)] ->
    ZcStmtA.zc_cbufsA AI RNG m (ac_lb F ++ LA) (ac_fk F) (wz (ac_sp F))
      (A2 + 16) (ac_fr F + 32) (A1 + 16) dlen inb junk.
  Proof.
    intros F RNG d s m c LA LBL errv LA0 p1 p2 p3 p4 A1 A2 A3 A4 junk inb dlen AOK FP MO ELA INB INR INL J2 DLR DL SH.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB0 & TOP & FKR & FKA & VFK & _).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    fold (LBa F LA LBL) in HP.
    destruct VFK as (cf & INF & VSZ). unfold A_V_OFF, A_V_SIZE in VSZ.
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (IN1 : In (p1, A1, 8208) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (IN2 : In (p2, A2, 16400) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact IN1).
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact IN2).
    pose proof (blkA_range AI _ _ _ F LA LBL m (p1, A1, 8208) HP IN1L) as (B1K & _ & B1T).
    pose proof (blkA_range AI _ _ _ F LA LBL m (p2, A2, 16400) HP IN2L) as (B2K & _ & B2T).
    unfold ab3_addr, ab3_size in B1K, B1T, B2K, B2T. cbn [fst snd] in B1K, B1T, B2K, B2T.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B1K, B2K.
    pose proof (In_LBa_l F LA LBL _ IN1L) as IN1B. pose proof (In_LBa_l F LA LBL _ IN2L) as IN2B.
    unfold to_ablock in IN1B, IN2B. cbn [fst snd] in IN1B, IN2B.
    assert (INFB : In (FKBa cf (ac_fr F)) (LBa F LA LBL)) by (apply In_LBa_fk; exact INF).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN1B IN2B
                  ltac:(intros E; injection E; lia)) as D12.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN1B INFB
                  ltac:(discriminate)) as D1F.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN2B INFB
                  ltac:(discriminate)) as D2F.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in D12, D1F, D2F.
    assert (SPU : bv_unsigned (wz (ac_sp F)) = ac_sp F)
      by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit by (unfold ARM_STACK_A in *; lia); reflexivity).
    assert (INC : forall b, In b (ac_lb F ++ LA) -> In (to_ablock b) (map to_ablock (ac_lb F ++ LA) ++ ac_fk F))
      by (intros b Hb; apply in_or_app; left; apply in_map; exact Hb).
    assert (U4 : u8ro psegs m (shadow_of (ac_fr F) + 4) [Z_to_bv 8 0]).
    { pose proof SH as [[_ B4] _]. cbn [cells_bytes cbytes] in B4. rewrite app_nil_r in B4. exact B4. }
    assert (AMB : amem_rng (ac_fr F) 512) by (unfold amem_rng, SHB, HIGHMEM_LO; lia).
    (* the fake frame in the fake region (AI_zone), the region's shadow writable (FKSHW) *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_zone AI _ _ _ _ _ HP) as (_ & ZN).
    destruct (ZN cf (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf) INFB)
      as (ZF1 & ZF2 & ZF3).
    pose proof (FKSHW _ _ _ _ _ HP) as WS.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shad_shadow_of in WS.
    replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ)
      with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ / 8) in WS by reflexivity.
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs with psegs in WS.
    unfold ZcStmtA.zc_cbufsA, ZcStmtA.zc_clientA. rewrite SPU.
    zl1c.
    split; [exact INB|]. split; [exact INR|]. split; [lia|]. split; [lia|].
    split; [exact J2|]. split; [lia|]. split; [lia|].
    split; [exact DL|]. split; [clear - FR32; Z.div_mod_to_equations; lia|].
    split.
    { intros x Hx. right; right; left. exists (to_ablock (p1, A1, 8208)).
      split; [apply INC; apply in_or_app; right; exact IN1| cbn; lia]. }
    split.
    { intros x Hx. right; right; left. exists (to_ablock (p2, A2, 16400)).
      split; [apply INC; apply in_or_app; right; exact IN2| cbn; lia]. }
    split.
    { intros x Hx. right; right; left. exists (FKBa cf (ac_fr F)).
      split; [apply in_or_app; right; exact INF| cbn; lia]. }
    split; [lia|]. split; [lia|]. split; [lia|].
    split; [lia|]. split; [lia|]. split; [lia|].
    split; [lia|]. split; [lia|]. split; [lia|].
    split.
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA. intros P n H1 H2 H3.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ m p1 A1 8208 P n HP IN1B); lia. }
    split.
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA. intros P n H1 H2 H3.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ m p2 A2 16400 P n HP IN2B); lia. }
    split.
    { apply (a1_dlc_sliceA RNG m (ac_fr F) (ac_L F) FR32 AMB ZF1 ZF3 WS U4).
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFR| lia| lia].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFRS| lia| lia]. }
    split; [exists p1, A1, 8208; split; [apply in_or_app; right; exact IN1| lia]|].
    split; [exists p2, A2, 16400; split; [apply in_or_app; right; exact IN2| lia]|].
    exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf).
    split; [exact INF| lia].
  Qed.

  (* ===================================================================== *)
  (** what the call keeps                                                   *)
  (* ===================================================================== *)
  (** [zkeepsA]: what compress2 / compress keep of the caller, per kind of address, from zc_postA's frame rule at the
      arm's sp: the stack at and above sp, every callers' fake frame but the destLen local, the shadow of every callers'
      fake frame, dsl.c's statics but the hook's counters, every block of the list but sc_out's, and sc_out's block
      outside the destination *)
  Lemma zkeepsA : forall (F : actxA) RNG (s : PStateA) (m m' : mem) LA LBL (LA0 : list ablk3)
      (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 dlen : Z),
    actx_siteA F ->
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m ->
    LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> 0 <= dlen <= 16384 ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) (ac_sp F) a ->
       ~ A1_zcloseA.zcX1 (A2 + 16) dlen (ac_fr F + 32) 8 a -> rk1A m m' a) ->
    (forall x, ac_sp F <= x < 2^47 -> rk1A m m' x)
    /\ (forall cl bA bn x, In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cl) bA bn) (ac_fk F) ->
          bA <= x < bA + bn -> ~ (ac_fr F + 32 <= x < ac_fr F + 40) -> rk1A m m' x)
    /\ (forall cl bA bn a', In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cl) bA bn) (ac_fk F) ->
          bA <= a' < bA + bn -> rk1A m m' (shadow_of a'))
    /\ (forall x, A_DSLC_LO <= x < A_DSLC_HI -> ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA x ->
          rk1A m m' x)
    /\ (forall b x, In b (ac_lb F ++ LA ++ LBL) -> to_ablock b <> to_ablock (p2, A2, 16400) ->
          ab3_addr b <= x < ab3_addr b + ab3_size b -> rk1A m m' x)
    /\ (forall x, A2 <= x < A2 + 16400 -> ~ (A2 + 16 <= x < A2 + 16 + dlen) -> rk1A m m' x).
  Proof.
    intros F RNG s m m' LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 dlen AOK HP ELA DLR ZP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct VFK as (cf & INF & VSZ). unfold A_V_OFF, A_V_SIZE in VSZ.
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (IN2 : In (p2, A2, 16400) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact IN2).
    pose proof (blkA_range AI _ _ _ F LA LBL m (p2, A2, 16400) HP IN2L) as (B2K & _ & B2T).
    unfold ab3_addr, ab3_size in B2K, B2T. cbn [fst snd] in B2K, B2T.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B2K.
    pose proof (In_LBa_l F LA LBL _ IN2L) as IN2B. unfold to_ablock in IN2B. cbn [fst snd] in IN2B.
    assert (INFB : In (FKBa cf (ac_fr F)) (LBa F LA LBL)) by (apply In_LBa_fk; exact INF).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN2B INFB
                  ltac:(discriminate)) as D2F.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in D2F.
    assert (XH : forall x, A1_zcloseA.zcX1 (A2 + 16) dlen (ac_fr F + 32) 8 x ->
              (A2 + 16 <= x < A2 + 16 + dlen) \/ (ac_fr F + 32 <= x < ac_fr F + 40)
              \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA x \/ (RERRNO_A <= x < RERRNO_A + 4)).
    { intros x [Hx|[Hx|[Hx|Hx]]]; [left; lia| right; left; lia| right; right; left; exact Hx| right; right; right; exact Hx]. }
    assert (HKI : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA x \/ (RERRNO_A <= x < RERRNO_A + 4) ->
                  AddrAU.d_fa_n <= x < (AddrAU.d_builtin_tls + 0x28)).
    { intros x [Hx|Hx]; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hx| unfold RERRNO_A in Hx];
        lia. }
    assert (XNS : forall a', 0 <= a' < 2^47 -> ~ A1_zcloseA.zcX1 (A2 + 16) dlen (ac_fr F + 32) 8 (shadow_of a')).
    { intros a' Ha' Xa.
      assert (SR : SHB <= shadow_of a' < HIGHMEM_LO).
      { unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      destruct (XH _ Xa) as [Hx|[Hx|Hx]]; [| | pose proof (HKI _ Hx)]; unfold SHB, HIGHMEM_LO in *; lia. }
    split; [| split; [| split; [| split; [| split]]]].
    - (* the stack at and above sp *)
      intros x Hx. unfold ARM_STACK_A in *. apply ZP; [lia| left; lia|]. intros Xa.
      destruct (XH x Xa) as [Hr|[Hr|Hr]]; [| | pose proof (HKI x Hr)]; lia.
    - (* a callers' fake frame but the destLen local *)
      intros cl bA bn x Hb Hx NL.
      pose proof (FKA _ Hb) as BK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in BK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
      assert (INb : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cl) bA bn) (LBa F LA LBL))
        by (apply In_LBa_fk; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN2B INb
                    ltac:(discriminate)) as D2b.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in D2b.
      apply ZP; [lia| right; right; left; eexists; split; [exact INb| cbn; lia]|].
      intros Xa. destruct (XH x Xa) as [Hr|[Hr|Hr]]; [lia| exact (NL Hr)| pose proof (HKI x Hr); lia].
    - (* the shadow of a callers' fake frame *)
      intros cl bA bn a' Hb Hx.
      pose proof (FKA _ Hb) as BK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in BK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
      apply ZP.
      + rewrite shadow_of_div. unfold SHB. clear - Hx BK AH. Z.div_mod_to_equations. lia.
      + right; right; right. exists a'. split.
        * right; right. exists cl, bA, bn. split; [apply In_LBa_fk; exact Hb| exact Hx].
        * symmetry. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shad_shadow_of.
      + apply XNS. lia.
    - (* dsl.c's statics but the hook's counters *)
      intros x Hx NH. pose proof ACI_DSLC as (iv & IN & L1 & H1).
      apply ZP; [unfold A_DSLC_LO, A_DSLC_HI in *; lia| right; left; exists iv; split; [exact IN| lia]|].
      intros Xa. destruct (XH x Xa) as [Hr|[Hr|[Hr|Hr]]]; [| | exact (NH Hr)| ]; unfold A_DSLC_LO, A_DSLC_HI, RERRNO_A in *; lia.
    - (* a block of the list other than sc_out's *)
      intros [[p A] k] x Hb NE Hx. unfold ab3_addr, ab3_size in Hx. cbn [fst snd] in Hx.
      assert (IN : In (to_ablock (p, A, k)) (LBa F LA LBL)) by (apply In_LBa_l; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (B0 & _ & BB).
      cbn in B0, BB. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN IN2B NE) as DJ1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN INFB
                    ltac:(discriminate)) as DJ2.
      cbn in DJ1, DJ2.
      apply ZP; [lia| right; right; left; exists (to_ablock (p, A, k)); split; [exact IN| cbn; lia]|].
      intros Xa. destruct (XH x Xa) as [Hr|[Hr|Hr]]; [lia| lia| pose proof (HKI x Hr); lia].
    - (* sc_out's block outside the destination *)
      intros x Hx ND.
      apply ZP; [lia| right; right; left; exists (to_ablock (p2, A2, 16400)); split; [exact IN2B| cbn; lia]|].
      intros Xa. destruct (XH x Xa) as [Hr|[Hr|Hr]]; [exact (ND Hr)| lia| pose proof (HKI x Hr); lia].
  Qed.

  (** [lib_zcA]: the library's representation rides through the call (LR_FRAMEs: the library blocks, the arena,
      dsl.c's allocator statics and the blocks' shadow are kept; LR_VM: only the tick counter moved) *)
  Lemma lib_zcA : forall (F : actxA) RNG RNG' (s s' : PStateA) (m m' : mem) (d d' : DS) ps LA LBL
      (LA0 : list ablk3) (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 dlen : Z),
    actx_siteA F ->
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m ->
    AHEAPa (ac_L F) RNG' (psa_m s') (LBa F LA LBL) m' ->
    LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> 0 <= dlen <= 16384 ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) (ac_sp F) a ->
       ~ A1_zcloseA.zcX1 (A2 + 16) dlen (ac_fr F + 32) 8 a -> rk1A m m' a) ->
    librep m d ps LA LBL -> arena_blocks_ofA d LA ->
    d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d -> d_arena d' = d_arena d ->
    librep m' d' ps LA LBL.
  Proof.
    intros F RNG RNG' s s' m m' d d' ps LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 dlen AOK HP HP' ELA DLR ZP LR AR
           Eh Et Eb Ea.
    destruct (zkeepsA F RNG s m m' LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 dlen AOK HP ELA DLR ZP)
      as (_ & _ & _ & KI & KB & _).
    pose proof (tl2A LA LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA) as TL2.
    assert (NB : forall b, In b (lib_arenaA LA ++ LBL) -> to_ablock b <> to_ablock (p2, A2, 16400)).
    { intros b Hb E. apply (scr_neqA AI _ _ _ F LA LBL m (p2, A2, 16400) (to_ablock b) HP TL2).
      - apply in_or_app; left. apply in_map. apply in_or_app; right. exact Hb.
      - symmetry. exact E. }
    assert (INB : forall b, In b (lib_arenaA LA ++ LBL) -> In b (ac_lb F ++ LA ++ LBL)).
    { intros b Hb. apply in_or_app; right. apply in_app_or in Hb as [Hb|Hb].
      - apply in_or_app; left. exact (In_lib_arenaA b LA Hb).
      - apply in_or_app; right. exact Hb. }
    apply (LR_VM m' d d' ps LA LBL); [| exact Eh| exact Et| exact Eb| exact Ea].
    apply (LR_FRAMEs m m' d ps LA LBL LR); [| exact AR].
    intros a Ha [(b & Hb & Hr)|[(b & Hb & Hr)|[Hs|[Hs|(a' & [(b & Hb & Hr)|(b & Hb & Hr)] & ->)]]]].
    - exact (KB b a (INB b (in_or_app _ _ _ (or_intror Hb))) (NB b (in_or_app _ _ _ (or_intror Hb))) Hr).
    - exact (KB b a (INB b (in_or_app _ _ _ (or_introl Hb))) (NB b (in_or_app _ _ _ (or_introl Hb))) Hr).
    - apply KI; [unfold A_DSLC_LO, A_DSLC_HI; lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK; lia].
    - apply KI; [unfold A_DSLC_LO, A_DSLC_HI; lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK; lia].
    - destruct b as [[p A] k]. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr.
      assert (IN : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A k) (LBa F LA LBL))
        by (apply (In_LBa_l F LA LBL (p, A, k)); exact (INB _ (in_or_app _ _ _ (or_intror Hb)))).
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A k a' HP IN HP' IN Hr)
        as [E W].
      split; [exact E| intros _; exact W].
    - destruct b as [[p A] k]. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr.
      assert (IN : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A k) (LBa F LA LBL))
        by (apply (In_LBa_l F LA LBL (p, A, k)); exact (INB _ (in_or_app _ _ _ (or_introl Hb)))).
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A k a' HP IN HP' IN Hr)
        as [E W].
      split; [exact E| intros _; exact W].
  Qed.

  (** sc_out's payload size, split at dlen (lia does not see through the 16384 nat literal: its Z value by computation) *)
  Lemma n16A : Z.of_nat 16384 = 16384.
  Proof. reflexivity. Qed.
  Lemma dln16A : forall dlen, 0 <= dlen <= 16384 -> (Z.to_nat dlen <= 16384)%nat.
  Proof. intros dlen H. apply Nat2Z.inj_le. rewrite Z2Nat.id by lia. rewrite n16A. lia. Qed.
  Lemma len3A : forall (lo : nat) (dlen : Z), 0 <= Z.of_nat lo <= dlen -> dlen <= 16384 ->
    (lo + (Z.to_nat (dlen - Z.of_nat lo) + (16384 - Z.to_nat dlen)))%nat = 16384%nat.
  Proof.
    intros lo dlen H1 H2. pose proof (dln16A dlen ltac:(lia)) as DLn.
    apply Nat2Z.inj. rewrite !Nat2Z.inj_add, (Nat2Z.inj_sub _ _ DLn), !Z2Nat.id by lia. rewrite n16A. lia.
  Qed.

  (** [scr_zcA]: the scratch blocks after the call: sc_out's payload is the output, the bytes compress2 left, then the
      untouched rest; every other cell is kept *)
  Lemma scr_zcA : forall (F : actxA) RNG (s : PStateA) (m m' : mem) (d d' : DS) LA LBL (LA0 : list ablk3)
      (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 dlen : Z) (out : list Z) (junk' : list byte),
    actx_siteA F ->
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m ->
    LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> 0 <= dlen <= 16384 ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) (ac_sp F) a ->
       ~ A1_zcloseA.zcX1 (A2 + 16) dlen (ac_fr F + 32) 8 a -> rk1A m m' a) ->
    scratch_okA m d LA -> d_t d' = d_t d -> zlength out <= dlen ->
    rw_cells psegs m' (A2 + 16) [CB (length out) (to_bytes out); CB (Z.to_nat (dlen - zlength out)) junk'] ->
    scratch_okA m' d' LA.
  Proof.
    intros F RNG s m m' d d' LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 dlen out junk' AOK HP ELA DLR ZP SCR Et OL DST.
    destruct (zkeepsA F RNG s m m' LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 dlen AOK HP ELA DLR ZP)
      as (_ & _ & _ & KI & KB & K2).
    destruct SCR as (Z1 & Z2 & Z3 & Z4 & LA0' & q1 & q2 & q3 & q4 & B1 & B2 & B3 & B4 & j1 & j2 & j3 & ELA' & CIN & COUT
                     & CDICT & CWIN & J1 & J2 & J3).
    pose proof ELA' as E'. rewrite ELA in E'.
    destruct (tail4A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E') as (_ & _ & <- & <-).
    assert (IN1 : In (q1, B1, 8208) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA'; apply in_or_app; right; cbn; tauto).
    assert (IN3 : In (q3, B3, 32784) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA'; apply in_or_app; right; cbn; tauto).
    (* sc_out's payload: the output and compress2's leftover bytes, then the rest of j2 *)
    pose proof (dln16A dlen DLR) as DLn.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookF.rw_cells_split_CBA m (A2 + 16) 16384 (Z.to_nat dlen) j2 DLn J2)
      as [_ JR].
    assert (JR' : rw_cells psegs m' (A2 + 16 + Z.of_nat (Z.to_nat dlen))
                    [CB (16384 - Z.to_nat dlen) (skipn (Z.to_nat dlen) j2)]).
    { apply (cells_rk1A m m' _ _ JR). intros x Hx. cbn [cells_size csize] in Hx.
      rewrite Nat.add_0_r, (Nat2Z.inj_sub _ _ DLn), n16A, Z2Nat.id in Hx by lia. apply K2; lia. }
    assert (CS1 : Z.of_nat (cells_size [CB (length out) (to_bytes out); CB (Z.to_nat (dlen - zlength out)) junk'])
                  = Z.of_nat (Z.to_nat dlen)) by (cbn [cells_size csize]; zl1c; lia).
    assert (DST' : rw_cells psegs m' (A2 + 16)
                     ([CB (length out) (to_bytes out); CB (Z.to_nat (dlen - zlength out)) junk']
                      ++ [CB (16384 - Z.to_nat dlen) (skipn (Z.to_nat dlen) j2)])).
    { apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m' (A2 + 16) _ _)).
      split; [exact DST| rewrite CS1; exact JR']. }
    pose proof DST' as [[W _] _]. cbn [cells_wf cell_wf app] in W. destruct W as (W1 & W2 & W3 & _).
    assert (NE1 : to_ablock (q1, B1, 8208) <> to_ablock (p2, A2, 16400)).
    { intros E. apply (f_equal OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size) in E. cbn in E. lia. }
    assert (NE3 : to_ablock (q3, B3, 32784) <> to_ablock (p2, A2, 16400)).
    { intros E. apply (f_equal OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size) in E. cbn in E. lia. }
    unfold scratch_okA. rewrite Et. split; [exact Z1|]. split; [exact Z2|]. split; [exact Z3|]. split; [exact Z4|].
    exists LA0', q1, p2, q3, q4, B1, A2, B3, B4, j1, (to_bytes out ++ junk' ++ skipn (Z.to_nat dlen) j2), j3.
    split; [exact ELA'|].
    split.
    { apply (cells_rk1A m m' _ _ CIN). intros x Hx. cbn [cells_size csize] in Hx.
      apply KI; [unfold A_DSLC_LO, A_DSLC_HI; lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK; lia]. }
    split.
    { apply (cells_rk1A m m' _ _ COUT). intros x Hx. cbn [cells_size csize] in Hx.
      apply KI; [unfold A_DSLC_LO, A_DSLC_HI; lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK; lia]. }
    split.
    { apply (cells_rk1A m m' _ _ CDICT). intros x Hx. cbn [cells_size csize] in Hx.
      apply KI; [unfold A_DSLC_LO, A_DSLC_HI; lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK; lia]. }
    split.
    { apply (cells_rk1A m m' _ _ CWIN). intros x Hx. cbn [cells_size csize] in Hx.
      apply KI; [unfold A_DSLC_LO, A_DSLC_HI; lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK; lia]. }
    split.
    { apply (cells_rk1A m m' _ _ J1). intros x Hx. cbn [cells_size csize] in Hx.
      rewrite Nat.add_0_r in Hx. change (Z.of_nat 8192) with 8192 in Hx.
      apply (KB (q1, B1, 8208) x IN1 NE1). unfold ab3_addr, ab3_size. cbn [fst snd]. lia. }
    split.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.InitMem.rw_cells_recast; [exact DST'| | |].
      - cbn [cells_wf cell_wf]. split; [| exact I]. rewrite !length_app, W1, W2, W3. zl1c. apply len3A; lia.
      - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. reflexivity.
      - cbn [cells_size csize app]. rewrite !Nat.add_0_r. zl1c. symmetry. apply len3A; lia. }
    { apply (cells_rk1A m m' _ _ J3). intros x Hx. cbn [cells_size csize] in Hx.
      rewrite Nat.add_0_r in Hx. change (Z.of_nat 32768) with 32768 in Hx.
      apply (KB (q3, B3, 32784) x IN3 NE3). unfold ab3_addr, ab3_size. cbn [fst snd]. lia. }
  Qed.

  (** [presF_locA]: the arm-level preservation across the call over the window of V and the destLen local only (the
      continuation's form): every client address of the arm outside that window is a client address of the call
      outside its write set. A1_zcloseA.zc_presF_armA's route, over the narrower window *)
  Lemma presF_locA : forall (F : actxA) RNG RNG' (s s' : PStateA) (m m' : mem) LA LBL (bs : ablk3) (D n B k : Z),
    actx_siteA F ->
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m ->
    AHEAPa (ac_L F) RNG' (psa_m s') (LBa F LA LBL) m' ->
    In bs (scr_tailA LA) -> ab3_addr bs + 16 <= D -> D + n <= ab3_addr bs + ab3_size bs ->
    ac_fr F + 32 <= B -> B + k <= ac_fr F + 480 ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) (ac_sp F) a ->
       ~ A1_zcloseA.zcX1 D n B k a ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    presFA AI F (fun a => winVA F a \/ B <= a < B + k) m m'.
  Proof.
    intros F RNG RNG' s s' m m' LA LBL bs D n B k AOK HP HP' BS1 BS2 BS3 FB1 FB2 ZP a Ha HC.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct VFK as (cf & INF & VSZ). unfold A_V_OFF, A_V_SIZE in VSZ.
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKF.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (INbs : In bs (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply In_scr_tailA; exact BS1).
    pose proof (blkA_range AI _ _ _ F LA LBL m bs HP INbs) as (BSK & BSZ & BST).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BSK.
    pose proof (In_LBa_l F LA LBL _ INbs) as INbsB.
    unfold ab3_addr, ab3_size in BS2, BS3, BSK, BSZ, BST.
    (* where X lies *)
    assert (XH : forall x, A1_zcloseA.zcX1 D n B k x ->
              (snd (fst bs) <= x < snd (fst bs) + snd bs) \/ (B <= x < B + k)
              \/ (A_DSLC_LO <= x < A_DSLC_HI) \/ (RERRNO_A <= x < RERRNO_A + 4)).
    { intros x [Hx|[Hx|[Hx|Hx]]]; [left; lia| right; left; exact Hx| right; right; left| right; right; right; exact Hx].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hx.
      unfold A_DSLC_LO, A_DSLC_HI. lia. }
    assert (XNS : forall a', 0 <= a' < 2^47 -> ~ A1_zcloseA.zcX1 D n B k (shadow_of a')).
    { intros a' Ha' Xa.
      assert (SR : SHB <= shadow_of a' < HIGHMEM_LO).
      { unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      unfold SHB, HIGHMEM_LO in SR.
      destruct (XH _ Xa) as [Hx|[Hx|[Hx|Hx]]]; unfold A_DSLC_LO, A_DSLC_HI, RERRNO_A in *; lia. }
    (* a block of the caller's list or a callers' frame, other than bs: none of its addresses outside the window is in X *)
    assert (APX : forall b, In b (LBa F LA LBL) -> b <> to_ablock bs ->
                  forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= x
                            < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                              + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b ->
                  ~ (winVA F x \/ B <= x < B + k) -> ~ A1_zcloseA.zcX1 D n B k x).
    { intros b Hb N2 x Hx NWx Xx.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hb) as (B0 & _ & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP Hb INbsB N2) as D2.
      cbn [to_ablock fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in D2.
      destruct (XH x Xx) as [Hr|[Hr|[Hr|Hr]]].
      - lia.
      - exact (NWx (or_intror Hr)).
      - unfold A_DSLC_LO, A_DSLC_HI in *; lia.
      - unfold RERRNO_A in *; lia. }
    (* bs is not a caller's block, nor a callers' frame *)
    assert (NB2 : forall b, In b (ac_lb F) -> to_ablock b <> to_ablock bs).
    { intros b Hb E. apply (scr_neqA AI _ _ _ F LA LBL m bs (to_ablock b) HP BS1).
      - apply in_or_app; left. apply in_map. apply in_or_app; left. exact Hb.
      - symmetry. exact E. }
    assert (NF2 : forall b, In b (ac_fk F) -> b <> to_ablock bs).
    { intros b Hb E. unfold LBa in ND.
      apply (nodup_app_neq _ _ _ _ ND (in_map to_ablock _ _ INbs) Hb). symmetry. exact E. }
    unfold aclientA in HC.
    destruct HC as [[Hs NW]|[(b & Hb & Hr)|[(b & Hb & Hr & NW)|[(Hci & NA)|(a' & Ha' & NW & ->)]]]].
    - (* the stack at or above the arm's sp: X lies below ATOP *)
      apply ZP; [exact Ha| left; lia|]. intros Xa.
      destruct (XH a Xa) as [Hr|[Hr|[Hr|Hr]]]; unfold A_DSLC_LO, A_DSLC_HI, RERRNO_A, ARM_STACK_A in *; lia.
    - (* a caller's heap block *)
      assert (INb : In (to_ablock b) (LBa F LA LBL)) by (apply In_LBa_l; apply in_or_app; left; exact Hb).
      apply ZP; [exact Ha| right; right; left; exists (to_ablock b); split; [exact INb| destruct b as [[??]?]; cbn; unfold ab3_addr, ab3_size in Hr; cbn in Hr; lia]|].
      intros Xa.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INb) as (B0 & _ & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INb INbsB (NB2 b Hb)) as D2.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INb
                    (In_LBa_fk F LA LBL _ INF) ltac:(destruct b as [[??]?]; discriminate)) as DF.
      destruct b as [[pb Ab] nb]. unfold ab3_addr, ab3_size in Hr.
      cbn [to_ablock fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in Hr, D2, DF, B0.
      destruct (XH a Xa) as [Hx|[Hx|[Hx|Hx]]]; unfold A_DSLC_LO, A_DSLC_HI, RERRNO_A in *; lia.
    - (* a callers' fake frame, outside the window *)
      assert (INb : In b (LBa F LA LBL)) by (apply In_LBa_fk; exact Hb).
      apply ZP; [exact Ha| right; right; left; exists b; split; [exact INb| exact Hr]|].
      exact (APX b INb (NF2 b Hb) a Hr NW).
    - (* the client image outside alib_w: errno is in alib_w, the hook's counters in dsl.c's statics *)
      apply ZP; [exact Ha| right; left; exact Hci|]. intros Xa.
      destruct (XH a Xa) as [Hr|[Hr|[Hr|Hr]]].
      + destruct Hci as (iv & IN & Hr').
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI. lia.
      + destruct Hci as (iv & IN & Hr').
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI. lia.
      + apply NA. left. exact Hr.
      + apply NA. unfold alib_w. right; right; right. exact Hr.
    - (* the shadow of the stack or of a callers' frame *)
      assert (A47 : 0 <= a' < 2^47).
      { destruct Ha' as [Ha'|(b & Hb & Hr)]; [unfold ARM_STACK_A in *; lia|].
        pose proof (FKA b Hb) as BK. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK. lia. }
      destruct Ha' as [Y|(bq & Hb & Hr)].
      + apply ZP; [exact Ha| | exact (XNS a' A47)]. right; right; right. exists a'.
        split; [left; unfold ARM_STACK_A in *; lia| symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shad_shadow_of].
      + destruct bq as [[pq|cl] bA bn]; cbn in Hr.
        * destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ pq bA bn a' HP (In_LBa_fk F LA LBL _ Hb) HP'
                      (In_LBa_fk F LA LBL _ Hb) Hr) as [E W].
          split; [exact E| intros _; exact W].
        * apply ZP; [exact Ha| | exact (XNS a' A47)]. right; right; right. exists a'.
          split; [right; right; exists cl, bA, bn; split; [apply In_LBa_fk; exact Hb| exact Hr]|].
          symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shad_shadow_of.
  Qed.

  (* ===================================================================== *)
  (** the D-state                                                           *)
  (* ===================================================================== *)
  (** the call's room: only the tick counter moves, by at most ZC_TICKS_A *)
  Lemma room_zcA : forall (d00 d : DS) K, arm_room d00 -> A_ksiteS.mfA K d00 d -> K <= 50 ->
    d_alloc_n d + ZcStmtA.ZC_TICKS_A < 2^31.
  Proof.
    intros d00 d K (R1 & R2 & R3) MF HK. pose proof (A_ksiteS.mfa_alloc_n _ _ _ MF) as MA.
    unfold ARM_TICKS_MAX, ZcStmtA.ZC_TICKS_A in *. lia.
  Qed.

  Lemma dpost_zcA : forall (d00 d d' : DS) K,
    dinv d -> arm_room d00 -> A_ksiteS.mfA K d00 d -> 0 <= K <= 50 -> d_pc d <= d_fe d ->
    d' = sd_alloc_n d (d_alloc_n d') -> d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZcStmtA.ZC_TICKS_A ->
    dinv d' /\ A_ksiteS.mfA (K + 5) d00 d'.
  Proof.
    intros d00 d d' K DI (R1 & R2 & R3) MF HK PCFE ED AN.
    pose proof (A_ksiteS.mfa_alloc_n _ _ _ MF) as MA.
    unfold ARM_TICKS_MAX, ARM_OUT_MAX, ARM_NOTES_MAX, ZcStmtA.ZC_TICKS_A in *.
    split.
    - rewrite ED. destruct DI as [W L Ar H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn in *; try assumption;
        try lia.
      eapply ids_ok_mono; [exact HID| lia].
    - rewrite ED. destruct MF. constructor; cbn; try assumption; try lia.
  Qed.

  (* ===================================================================== *)
  (** after the call                                                        *)
  (* ===================================================================== *)
  (** [a1A_callpostA]: AFTER THE CALL, as facts (no instruction is stepped): from compress2's / compress's return
      (ZcStmtA.zc_postA at the call site, the arm's sp) the machine state, the opened invariant closed by
      A1_zcloseA.minvc_close_zcA_fpk, the two preservations of the continuation, the length cell = the bytes written,
      sc_out's pointer cell, the output's bytes, destLen's shadow byte, and the D-state's facts *)
  Lemma a1A_callpostA : forall (F : actxA) (RNG RNG' : footprint) (m00 m : mem) (d00 d d' : DS)
      (s s' : PStateA) (c : vmc) (LA LBL : list ablk3) (errv : word) (dlen K : Z)
      (LA0 : list ablk3) (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z)
      (ra gp s0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (rcv : Z) (out : list Z) (dlen' : Z) (ms' : machine_state),
    actx_siteA F ->
    MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
    LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ->
    presFA AI F (winArmA F) m00 m ->
    0 <= dlen <= 16384 ->
    dinv d -> arm_room d00 -> A_ksiteS.mfA K d00 d -> 0 <= K <= 50 -> d_pc d <= d_fe d ->
    rw_cells psegs m (shadow_of (ac_fr F) + 4) [C1 (Z_to_bv 8 0)] ->
    ZcStmtA.zc_postA AI ra (wz (ac_sp F)) gp (wz RATP_A) s0 (wz (ac_sp F)) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      (ac_L F) RNG d s (ac_lb F ++ LA) LBL (ac_fk F) m (ac_lo F) (A2 + 16) dlen (ac_fr F + 32) 0
      rcv out dlen' 0 d' s' RNG' ms' ->
    exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR1 : bvmap 5 word) (fc1 : bv 32)
           (m1 : mem) (errv1 : word),
      ms' = MS (mkR ra (wz (ac_sp F)) gp (wz RATP_A) t0' t1' t2' s0 (wz (ac_sp F)) (wz rcv) a1' a2' a3' a4' a5' a6' a7'
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
               FR1 (ret_pc ra) fc1 None m1 (seg_rom psegs)
      /\ frm0 fc1
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
      /\ MemInvAo librep hp AI glob_shzA F RNG' d' s' m1 c LA LBL errv1
      /\ presFA AI F (fun a => winVA F a \/ ac_fr F + 32 <= a < ac_fr F + 40) m m1
      /\ presFA AI F (winArmA F) m00 m1
      /\ rw_cells psegs m1 (ac_fr F + 32) [C8 (wz (zlength out))]
      /\ bytes_at psegs m1 (A2 + 16) (to_bytes out)
      /\ rw_cells psegs m1 AddrAU.d_sc_out [C8 (wz (A2 + 16))]
      /\ zlength out <= dlen /\ Forall (fun b => 0 <= b < 256) out /\ -2^31 <= rcv < 2^31 /\ dlen' = zlength out
      /\ rw_cells psegs m1 (shadow_of (ac_fr F) + 4) [C1 (Z_to_bv 8 0)]
      /\ dinv d' /\ A_ksiteS.mfA (K + 5) d00 d'
      /\ d_prog d' = d_prog d /\ d_pc d' = d_pc d /\ d_fe d' = d_fe d.
  Proof.
    intros F RNG RNG' m00 m d00 d d' s s' c LA LBL errv dlen K LA0 p1 p2 p3 p4 A1 A2 A3 A4
           ra gp s0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rcv out dlen' ms'
           AOK MO ELA PR0 DLR DI ROOM MF K0 PCFE SH PO.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB0 & TOP & FKR & FKA & VFK & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (VE : V_A F = ac_fr F + 480) by reflexivity.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RTC & SZS & SW & SZV & GLOB & VH & PEN).
    fold (LBa F LA LBL) in HP.
    unfold ZcStmtA.zc_postA in PO.
    destruct PO as (FPLE1 & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR1 & fc1
                    & m1 & junk' & -> & FRM1 & ED1 & AN1 & HP1 & SO1 & AEF1 & MI1 & RT1 & (errv1 & ERR1) & ST1 & SZ1 & ZP
                    & Answer).
    apply Output.receive in Answer.
    destruct Answer as (OL & OB & DST1 & DLC1 & _ & _ & RCR & EDL & _ & _).
    cbn [Output.length_fact] in EDL.
    subst dlen'.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit in ST1, ZP by (unfold ARM_STACK_A in *; lia).
    assert (HP1' : AHEAPa (ac_L F) RNG' (psa_m s') (LBa F LA LBL) m1) by (rewrite <- app_assoc in HP1; exact HP1).
    assert (ZP' : forall a, 0 <= a < 2^64 ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) (ac_sp F) a ->
              ~ A1_zcloseA.zcX1 (A2 + 16) dlen (ac_fr F + 32) 8 a -> rk1A m m1 a).
    { intros a Ha HC NX. unfold rk1A. apply ZP; [exact Ha| rewrite <- app_assoc; exact HC|].
      intros Xa. apply NX. unfold ZcStmtA.zcXA in Xa. unfold A1_zcloseA.zcX1.
      destruct Xa as [X|[X|[[X _]|[X|X]]]]; [left; exact X| right; left; exact X| exfalso; exact (X eq_refl)
                                            | right; right; left; exact X| right; right; right; exact X]. }
    destruct (zkeepsA F RNG s m m1 LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 dlen AOK HP ELA DLR ZP')
      as (KS & KF & KFS & KI & KB & K2).
    (* ---- the D-state ---- *)
    destruct (dpost_zcA d00 d d' K DI ROOM MF K0 PCFE ED1 AN1) as (DI1 & MF1).
    assert (E1 : d_h d' = d_h d /\ d_t d' = d_t d /\ d_blocks d' = d_blocks d /\ d_arena d' = d_arena d
                 /\ d_prog d' = d_prog d /\ d_cfg d' = d_cfg d /\ d_pc d' = d_pc d /\ d_fe d' = d_fe d)
      by (rewrite ED1; repeat split; reflexivity).
    destruct E1 as (Eh1 & Et1 & Eb1 & Ea1 & Ep1 & Ec1 & Epc1 & Efe1).
    (* ---- the opened invariant after the call ---- *)
    assert (LR1 : librep m1 d' (pws c) LA LBL)
      by exact (lib_zcA F RNG RNG' s s' m m1 d d' (pws c) LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 dlen AOK HP HP1'
                  ELA DLR ZP' LR (arena_chain_blocks_ofA _ _ _ _ CH) Eh1 Et1 Eb1 Ea1).
    assert (SCR1 : scratch_okA m1 d' LA)
      by exact (scr_zcA F RNG s m m1 d d' LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 dlen out junk' AOK HP ELA DLR ZP'
                  SCR Et1 OL DST1).
    pose proof (tl2A LA LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA) as TL2.
    assert (MO1 : MemInvAo librep hp AI glob_shzA F RNG' d' s' m1 c LA LBL errv1).
    { eapply (A1_zcloseA.minvc_close_zcA_fpk librep hp AI glob_shzA LAWS ACI_GOTSTD ACI_STDC librep F RNG RNG' d d' s s' m m1 c
                LA LBL errv errv1 (ac_sp F) (A2 + 16) dlen (ac_fr F + 32) 8 (p2, A2, 16400));
        [ exact AOK | exact MO | unfold ARM_STACK_A in *; lia | lia | exact FPLE1 | exact ZP' | exact TL2
        | unfold ab3_addr; cbn; lia | unfold ab3_addr, ab3_size; cbn; lia
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS; lia | rewrite VE; lia
        | exact HP1' | exact SO1 | exact AEF1 | exact MI1 | exact RT1 | exact ST1 | exact ERR1 | exact SCR1
        | rewrite ED1; exact REL | exact (di_wf _ DI1) | exact Ea1 | exact Ep1 | exact Ec1 | exact LR1 ]. }
    (* ---- the two preservations ---- *)
    assert (PRL : presFA AI F (fun a => winVA F a \/ ac_fr F + 32 <= a < ac_fr F + 40) m m1).
    { apply (presFA_win_monoA F (fun a => winVA F a \/ ac_fr F + 32 <= a < ac_fr F + 32 + 8));
        [intros a [Ha|Ha]; [left; exact Ha| right; lia]|].
      exact (presF_locA F RNG RNG' s s' m m1 LA LBL (p2, A2, 16400) (A2 + 16) dlen (ac_fr F + 32) 8 AOK HP HP1' TL2
               ltac:(unfold ab3_addr; cbn; lia) ltac:(unfold ab3_addr, ab3_size; cbn; lia) ltac:(lia) ltac:(lia) ZP'). }
    assert (PR1 : presFA AI F (winArmA F) m00 m1).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA AI F); [exact PR0|].
      apply (presFA_win_monoA F (fun a => winVA F a \/ ac_fr F + 32 <= a < ac_fr F + 40) _ m m1); [| exact PRL].
      intros a [Ha|Ha]; [left; exact Ha|].
      right; right; right; right; right. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS. lia. }
    (* ---- what the tail reads, at m1 ---- *)
    destruct SCR as (_ & _ & _ & _ & LA0' & q1 & q2 & q3 & q4 & B1 & B2 & B3 & B4 & j1 & j2 & j3 & ELA' & _ & COUT & _).
    pose proof ELA' as E'. rewrite ELA in E'.
    destruct (tail4A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E') as (_ & _ & <- & <-).
    assert (SCO1 : rw_cells psegs m1 AddrAU.d_sc_out [C8 (wz (A2 + 16))]).
    { apply (cells_rk1A m m1 _ _ COUT). intros x Hx. cbn [cells_size csize] in Hx.
      apply KI; [unfold A_DSLC_LO, A_DSLC_HI; lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK; lia]. }
    assert (OUT1 : bytes_at psegs m1 (A2 + 16) (to_bytes out)).
    { pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m1 (A2 + 16)
                           [CB (length out) (to_bytes out)] [CB (Z.to_nat (dlen - zlength out)) junk']) DST1) as [D1 _].
      destruct D1 as [[_ B] _]. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B. }
    destruct VFK as (cf & INF & VSZ). unfold A_V_OFF, A_V_SIZE in VSZ.
    assert (SH1 : rw_cells psegs m1 (shadow_of (ac_fr F) + 4) [C1 (Z_to_bv 8 0)]).
    { apply (cells_rk1A m m1 _ _ SH). intros x Hx. cbn [cells_size csize] in Hx.
      replace x with (shadow_of (ac_fr F + 32))
        by (rewrite !shadow_of_div in Hx |- *; clear - Hx FR32; Z.div_mod_to_equations; lia).
      apply (KFS cf (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf) (ac_fr F + 32) INF).
      lia. }
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR1, fc1, m1, errv1.
    split; [reflexivity|]. split; [exact FRM1|]. split; [exact FPLE1|]. split; [exact MO1|].
    split; [exact PRL|]. split; [exact PR1|]. split; [exact DLC1|]. split; [exact OUT1|]. split; [exact SCO1|].
    split; [exact OL|]. split; [exact OB|]. split; [exact RCR|]. split; [reflexivity|]. split; [exact SH1|].
    split; [exact DI1|]. split; [exact MF1|].
    split; [exact Ep1|]. split; [exact Epc1| exact Efe1].
  Qed.

  (* ===================================================================== *)
  (** THE CALL (CUT EDITION 2)                                              *)
  (* ===================================================================== *)
  (** sc_in's / sc_out's pointer cells by the two bases' values (G2 (B)) *)
  Lemma sci_baseA : ASpFrame.A_SCI_BASE + 1192 = AddrAU.d_sc_in.
  Proof. unfold ASpFrame.A_SCI_BASE. reflexivity. Qed.
  Lemma sco_baseA : ASpFrame.A_SCO_BASE + 1216 = AddrAU.d_sc_out.
  Proof. unfold ASpFrame.A_SCO_BASE. reflexivity. Qed.

  (** [au01_call2] (compress2, the flag path): from au01_c2's START (pc AU1_RET_F2) to au01_r2's END (dsl_note's entry) *)
  Lemma au01_call2 : forall (F : actxA) (RNG : footprint) (m00 m : mem) (d00 d : DS) (s : PStateA) (c : vmc)
      (LA LBL : list ablk3) (errv : word) (lv : N) (fl lvb dlen K SCI SCO D DO : Z) (inb : list Z)
      Q (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    Seg.AU_A01_walk.au01_ctx RNG (ac_sp F) SCI SCO D DO (ac_fr F + 32) (shadow_of (ac_fr F)) ->
    0 <= fl < 2^64 -> fl <> 0 -> 0 <= lvb < 256 -> mem_inv psegs m ->
    rw_cells psegs m (ac_sp F + 440) [C8 (wz SCI)] -> rw_cells psegs m (SCI + 1192) [C8 (wz D)] ->
    rw_cells psegs m (ac_sp F + 424) [C8 (wz SCO)] -> rw_cells psegs m (SCO + 1216) [C8 (wz DO)] ->
    SCI = ASpFrame.A_SCI_BASE -> SCO = ASpFrame.A_SCO_BASE ->
    Z.of_N lv = lvb mod 11 ->
    actx_siteA F -> fpA F RNG -> MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
    presFA AI F (winArmA F) m00 m -> A_ksiteS.mfA K d00 d -> 0 <= K <= 50 -> dinv d -> arm_room d00 ->
    d_pc d <= d_fe d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 2 -> frm0 fc ->
    bytes_at psegs m D (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb <= 8192 ->
    0 <= dlen <= 16384 -> rw_cells psegs m (ac_fr F + 32) [C8 (wz dlen)] ->
    rw_cells psegs m (shadow_of (ac_fr F) + 4) [C1 (Z_to_bv 8 0)] ->
    (forall (rcv : Z) (out : list Z) (d' : DS) (s' : PStateA) (RNG' : footprint) (m1 : mem) (errv1 : word)
            (FR1 : bvmap 5 word) (fc1 : bv 32) (z5 z6 z7 z14 z15 z16 z17 z28 z29 z30 z31 : word),
       frm0 fc1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG' ->
       MemInvAo librep hp AI glob_shzA F RNG' d' s' m1 c LA LBL errv1 ->
       presFA AI F (fun a => winVA F a \/ ac_fr F + 32 <= a < ac_fr F + 40) m m1 ->
       presFA AI F (winArmA F) m00 m1 ->
       rw_cells psegs m1 (ac_fr F + 32) [C8 (wz (zlength out))] -> bytes_at psegs m1 DO (to_bytes out) ->
       rw_cells psegs m1 (SCO + 1216) [C8 (wz DO)] ->
       zlength out <= dlen -> Forall (fun b => 0 <= b < 256) out -> -2^31 <= rcv < 2^31 ->
       rw_cells psegs m1 (shadow_of (ac_fr F) + 4) [C1 (Z_to_bv 8 0)] ->
       dinv d' -> A_ksiteS.mfA (K + 5) d00 d' -> d_prog d' = d_prog d -> d_pc d' = d_pc d -> d_fe d' = d_fe d ->
       implMDA RNG' (A1_modelA.a1A_tailM RESV (-1 + Z.of_N lv) (zlength inb) rcv out (zlength out) d') s' Q
         (MS (mkR (wz Seg.AU_A01_walk.AU1_RET_N) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) z5 z6 z7 x8 (wz (ac_sp F))
                  (wz (V_A F)) (wz Seg.AU_A01_walk.AU1_FMT_C) (wz (lvb mod 11 - 1)) (wz (zlength inb)) z14 z15 z16 z17
                  (wz (zlength inb)) (wz rcv) (wz (lvb mod 11 - 1)) (wz (ac_fr F + 32)) x22 (wz (shadow_of (ac_fr F)))
                  x24 x25 (wz (V_A F)) x27 z28 z29 z30 z31)
             FR1 (wz AddrAU.f_dsl_note) fc1 None m1 (seg_rom psegs))) ->
    implMDA RNG (A1_modelA.a1A_callM RESV true lv dlen inb d) s Q
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 (wz (ac_sp F)) (wz fl) x11 x12 x13 x14 x15 x16
               x17 (wz (zlength inb)) (wz lvb) x20 (wz (ac_fr F + 32)) x22 (wz (shadow_of (ac_fr F))) x24 x25
               (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz Seg.AU_A01_walk.AU1_RET_F2) fc None m (seg_rom psegs)).
  Proof using LAWS ACI_GOTSTD ACI_STDC HCI ZCL GS_TT GS_CK VERSC LR_FRAMEs LR_VM LR_LBL FKSHW.
    intros F RNG m00 m d00 d s c LA LBL errv lv fl lvb dlen K SCI SCO D DO inb Q FR fc
           x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x25 x27 x28 x29 x30 x31
           CTX FLR FLN LVR MI0 S440 SCC S424 SOC ESCI ESCO LVE AOK FP MO PR0 MF K0 DI ROOM PCFE ARS SM2 FRM
           INB INR INL DLR DL SH KC.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof CTX as (SP0 & SPB & SCI0 & SCIB & SCO0 & SCOB & DR & DOR & _).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RTC & SZS & SW & SZV & GLOB & VH & PEN).
    fold (LBa F LA LBL) in HP.
    (* ---- the scratch blocks: sc_in's (p1, A1, 8208), sc_out's (p2, A2, 16400); D = A1 + 16, DO = A2 + 16 ---- *)
    pose proof SCR as (_ & _ & _ & _ & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & CIN & COUT
                       & _ & _ & _ & J2 & _).
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    pose proof (blkA_range AI _ _ _ F LA LBL m (p1, A1, 8208) HP IN1L) as (B1K & _ & B1T).
    pose proof (blkA_range AI _ _ _ F LA LBL m (p2, A2, 16400) HP IN2L) as (B2K & _ & B2T).
    unfold ab3_addr, ab3_size in B1K, B1T, B2K, B2T. cbn [fst snd] in B1K, B1T, B2K, B2T.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B1K, B2K.
    subst SCI SCO.
    assert (ED : D = A1 + 16).
    { pose proof SCC as SCC'. rewrite sci_baseA in SCC'.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.rw_cells_C8_eqHA m _ _ _ SCC' CIN) as EW.
      apply (f_equal (@bv_unsigned 64)) in EW.
      rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit in EW by lia. exact EW. }
    assert (EDO : DO = A2 + 16).
    { pose proof SOC as SOC'. rewrite sco_baseA in SOC'.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.rw_cells_C8_eqHA m _ _ _ SOC' COUT) as EW.
      apply (f_equal (@bv_unsigned 64)) in EW.
      rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit in EW by lia. exact EW. }
    subst D DO.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookF.rw_cells_split_CBA m (A2 + 16) 16384 (Z.to_nat dlen) j2
                (dln16A dlen DLR) J2) as [J2a _].
    assert (TK : d_alloc_n d + ZcStmtA.ZC_TICKS_A < 2^31) by exact (room_zcA d00 d K ROOM MF (proj2 K0)).
    pose proof (a1A_cbufsA F RNG d s m c LA LBL errv LA0 p1 p2 p3 p4 A1 A2 A3 A4 (firstn (Z.to_nat dlen) j2) inb dlen
                  AOK FP MO ELA INB INR INL J2a DLR DL SH) as CB.
    assert (LVE' : lvb mod 11 - 1 = -1 + Z.of_N lv) by lia.
    rewrite LVE' in KC.
    apply A_zallocA.implMDA_prefix.
    eapply (Seg.AU_A01_walk.au01_c2 FR fc (ac_sp F) (V_A F) (ac_fr F) ASpFrame.A_SCI_BASE ASpFrame.A_SCO_BASE (A1 + 16) (A2 + 16)
              (ac_fr F + 32) _ RNG m fl lvb);
      [exact CTX| exact FLR| exact FLN| exact LVR| exact MI0| exact S440| exact SCC| exact S424| exact SOC|].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    unfold A1_modelA.a1A_callM. apply A_hsiteA.implMDA_bindD_cps. cbv beta iota.
    rewrite LVE'.
    change (wz AddrAU.f_compress2) with (wz ZcStmtA.A_COMPRESS2).
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono RNG _ s _).
    { eapply (ZcStmtA.zc_compress2A _ _ _ ZCL (ac_L F) RNG d s (ac_lb F ++ LA) LBL (ac_fk F) m
                (wz Seg.AU_A01_walk.AU1_RET_C2) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8
                (wz (ac_sp F)) x15 x16 x17 (wz (zlength inb)) (wz lvb) (wz (-1 + Z.of_N lv)) (wz (ac_fr F + 32)) x22
                (wz (shadow_of (ac_fr F))) x24 x25 (wz (V_A F)) x27
                x28 x29 x30 x31 FR fc (ac_lo F) (A2 + 16) (ac_fr F + 32) (A1 + 16) dlen (-1 + Z.of_N lv) inb
                (firstn (Z.to_nat dlen) j2)).
      - exact (a1A_preA F RNG d s m c LA LBL errv (wz Seg.AU_A01_walk.AU1_RET_C2) fc AOK FP MO ARS SM2 TK DI
                 ltac:(unfold Seg.AU_A01_walk.AU1_RET_C2; vm_compute; reflexivity) FRM).
      - exact (GS_TT _ _ _ _ m HP GLOB).
      - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A01_lib.dcfg_heapA AI _ _ _ _ m HP).
      - exact (GS_CK m GLOB).
      - exact CB.
      - pose proof (Z.mod_pos_bound lvb 11 ltac:(lia)). lia. }
    intros [[[rcv out] dlen'] d'] s' RNG' ms' PO. cbv beta iota delta [fst snd] in PO |- *.
    destruct (a1A_callpostA F RNG RNG' m00 m d00 d d' s s' c LA LBL errv dlen K LA0 p1 p2 p3 p4 A1 A2 A3 A4
                _ _ _ _ _ _ _ _ _ _ _ _ _ rcv out dlen' ms' AOK MO ELA PR0 DLR DI ROOM MF K0 PCFE SH PO)
      as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR1 & fc1 & m1 & errv1
          & -> & FRM1 & FPK1 & MO1 & PRL1 & PR1 & DLC1 & OUT1 & SCO1 & OL & OB & RCR & -> & SH1 & DI1 & MF1
          & Ep1 & Epc1 & Efe1).
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even Seg.AU_A01_walk.AU1_RET_C2)
      by (unfold Seg.AU_A01_walk.AU1_RET_C2; first [lia | reflexivity]).
    apply A_zallocA.implMDA_prefix.
    eapply (Seg.AU_A01_walk.au01_r2 FR1 fc1 (ac_sp F) (V_A F) _ RNG' m1).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    rewrite <- sco_baseA in SCO1.
    exact (KC rcv out d' s' RNG' m1 errv1 FR1 fc1 t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6'
              FRM1 FPK1 MO1 PRL1 PR1 DLC1 OUT1 SCO1 OL OB RCR SH1 DI1 MF1 Ep1 Epc1 Efe1).
  Qed.

  (** [au01_call1] (compress, the flag 0 path): from au01_c1's START (pc AU1_RET_F2, a0 = 0) to au01_r1's END (dsl_note's
      entry, s4 = a2 = -1); the model a1A_callM RESV false (lv unused), the tail at Z_DEFAULT_COMPRESSION. au01_call2's
      premises and continuation without the flag, the level byte and its tie *)
  Lemma au01_call1 : forall (F : actxA) (RNG : footprint) (m00 m : mem) (d00 d : DS) (s : PStateA) (c : vmc)
      (LA LBL : list ablk3) (errv : word) (lv : N) (dlen K SCI SCO D DO : Z) (inb : list Z)
      Q (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    Seg.AU_A01_walk.au01_ctx RNG (ac_sp F) SCI SCO D DO (ac_fr F + 32) (shadow_of (ac_fr F)) -> mem_inv psegs m ->
    rw_cells psegs m (ac_sp F + 440) [C8 (wz SCI)] -> rw_cells psegs m (SCI + 1192) [C8 (wz D)] ->
    rw_cells psegs m (ac_sp F + 424) [C8 (wz SCO)] -> rw_cells psegs m (SCO + 1216) [C8 (wz DO)] ->
    SCI = ASpFrame.A_SCI_BASE -> SCO = ASpFrame.A_SCO_BASE ->
    actx_siteA F -> fpA F RNG -> MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
    presFA AI F (winArmA F) m00 m -> A_ksiteS.mfA K d00 d -> 0 <= K <= 50 -> dinv d -> arm_room d00 ->
    d_pc d <= d_fe d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 2 -> frm0 fc ->
    bytes_at psegs m D (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb <= 8192 ->
    0 <= dlen <= 16384 -> rw_cells psegs m (ac_fr F + 32) [C8 (wz dlen)] ->
    rw_cells psegs m (shadow_of (ac_fr F) + 4) [C1 (Z_to_bv 8 0)] ->
    (forall (rcv : Z) (out : list Z) (d' : DS) (s' : PStateA) (RNG' : footprint) (m1 : mem) (errv1 : word)
            (FR1 : bvmap 5 word) (fc1 : bv 32) (z5 z6 z7 z14 z15 z16 z17 z28 z29 z30 z31 : word),
       frm0 fc1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG' ->
       MemInvAo librep hp AI glob_shzA F RNG' d' s' m1 c LA LBL errv1 ->
       presFA AI F (fun a => winVA F a \/ ac_fr F + 32 <= a < ac_fr F + 40) m m1 ->
       presFA AI F (winArmA F) m00 m1 ->
       rw_cells psegs m1 (ac_fr F + 32) [C8 (wz (zlength out))] -> bytes_at psegs m1 DO (to_bytes out) ->
       rw_cells psegs m1 (SCO + 1216) [C8 (wz DO)] ->
       zlength out <= dlen -> Forall (fun b => 0 <= b < 256) out -> -2^31 <= rcv < 2^31 ->
       rw_cells psegs m1 (shadow_of (ac_fr F) + 4) [C1 (Z_to_bv 8 0)] ->
       dinv d' -> A_ksiteS.mfA (K + 5) d00 d' -> d_prog d' = d_prog d -> d_pc d' = d_pc d -> d_fe d' = d_fe d ->
       implMDA RNG' (A1_modelA.a1A_tailM RESV Z_DEFAULT_COMPRESSION (zlength inb) rcv out (zlength out) d') s' Q
         (MS (mkR (wz Seg.AU_A01_walk.AU1_RET_N) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) z5 z6 z7 x8 (wz (ac_sp F))
                  (wz (V_A F)) (wz Seg.AU_A01_walk.AU1_FMT_C) (wz (-1)) (wz (zlength inb)) z14 z15 z16 z17
                  (wz (zlength inb)) (wz rcv) (wz (-1)) (wz (ac_fr F + 32)) x22 (wz (shadow_of (ac_fr F)))
                  x24 x25 (wz (V_A F)) x27 z28 z29 z30 z31)
             FR1 (wz AddrAU.f_dsl_note) fc1 None m1 (seg_rom psegs))) ->
    implMDA RNG (A1_modelA.a1A_callM RESV false lv dlen inb d) s Q
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 (wz (ac_sp F)) (wz 0) x11 x12 x13 x14 x15 x16
               x17 (wz (zlength inb)) x19 x20 (wz (ac_fr F + 32)) x22 (wz (shadow_of (ac_fr F))) x24 x25
               (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz Seg.AU_A01_walk.AU1_RET_F2) fc None m (seg_rom psegs)).
  Proof using LAWS ACI_GOTSTD ACI_STDC HCI ZCL GS_TT GS_CK VERSC LR_FRAMEs LR_VM LR_LBL FKSHW.
    intros F RNG m00 m d00 d s c LA LBL errv lv dlen K SCI SCO D DO inb Q FR fc
           x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x24 x25 x27 x28 x29 x30 x31
           CTX MI0 S440 SCC S424 SOC ESCI ESCO AOK FP MO PR0 MF K0 DI ROOM PCFE ARS SM2 FRM
           INB INR INL DLR DL SH KC.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof CTX as (SP0 & SPB & SCI0 & SCIB & SCO0 & SCOB & DR & DOR & _).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RTC & SZS & SW & SZV & GLOB & VH & PEN).
    fold (LBa F LA LBL) in HP.
    (* ---- the scratch blocks: sc_in's (p1, A1, 8208), sc_out's (p2, A2, 16400); D = A1 + 16, DO = A2 + 16 ---- *)
    pose proof SCR as (_ & _ & _ & _ & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & CIN & COUT
                       & _ & _ & _ & J2 & _).
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    pose proof (blkA_range AI _ _ _ F LA LBL m (p1, A1, 8208) HP IN1L) as (B1K & _ & B1T).
    pose proof (blkA_range AI _ _ _ F LA LBL m (p2, A2, 16400) HP IN2L) as (B2K & _ & B2T).
    unfold ab3_addr, ab3_size in B1K, B1T, B2K, B2T. cbn [fst snd] in B1K, B1T, B2K, B2T.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B1K, B2K.
    subst SCI SCO.
    assert (ED : D = A1 + 16).
    { pose proof SCC as SCC'. rewrite sci_baseA in SCC'.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.rw_cells_C8_eqHA m _ _ _ SCC' CIN) as EW.
      apply (f_equal (@bv_unsigned 64)) in EW.
      rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit in EW by lia. exact EW. }
    assert (EDO : DO = A2 + 16).
    { pose proof SOC as SOC'. rewrite sco_baseA in SOC'.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.rw_cells_C8_eqHA m _ _ _ SOC' COUT) as EW.
      apply (f_equal (@bv_unsigned 64)) in EW.
      rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit in EW by lia. exact EW. }
    subst D DO.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookF.rw_cells_split_CBA m (A2 + 16) 16384 (Z.to_nat dlen) j2
                (dln16A dlen DLR) J2) as [J2a _].
    assert (TK : d_alloc_n d + ZcStmtA.ZC_TICKS_A < 2^31) by exact (room_zcA d00 d K ROOM MF (proj2 K0)).
    pose proof (a1A_cbufsA F RNG d s m c LA LBL errv LA0 p1 p2 p3 p4 A1 A2 A3 A4 (firstn (Z.to_nat dlen) j2) inb dlen
                  AOK FP MO ELA INB INR INL J2a DLR DL SH) as CB.
    apply A_zallocA.implMDA_prefix.
    eapply (Seg.AU_A01_walk.au01_c1 FR fc (ac_sp F) (V_A F) (ac_fr F) ASpFrame.A_SCI_BASE ASpFrame.A_SCO_BASE (A1 + 16) (A2 + 16)
              (ac_fr F + 32) _ RNG m);
      [exact CTX| exact MI0| exact S440| exact SCC| exact S424| exact SOC|].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    unfold A1_modelA.a1A_callM. apply A_hsiteA.implMDA_bindD_cps. cbv beta iota.
    change (wz AddrAU.f_compress) with (wz ZcStmtA.A_COMPRESS).
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono RNG _ s _).
    { eapply (ZcStmtA.zc_compressA _ _ _ ZCL (ac_L F) RNG d s (ac_lb F ++ LA) LBL (ac_fk F) m
                (wz Seg.AU_A01_walk.AU1_RET_C1) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8
                (wz (ac_sp F)) x14 x15 x16 x17 (wz (zlength inb)) x19 x20 (wz (ac_fr F + 32)) x22
                (wz (shadow_of (ac_fr F))) x24 x25 (wz (V_A F)) x27
                x28 x29 x30 x31 FR fc (ac_lo F) (A2 + 16) (ac_fr F + 32) (A1 + 16) dlen inb
                (firstn (Z.to_nat dlen) j2)).
      - exact (a1A_preA F RNG d s m c LA LBL errv (wz Seg.AU_A01_walk.AU1_RET_C1) fc AOK FP MO ARS SM2 TK DI
                 ltac:(unfold Seg.AU_A01_walk.AU1_RET_C1; vm_compute; reflexivity) FRM).
      - exact (GS_TT _ _ _ _ m HP GLOB).
      - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A01_lib.dcfg_heapA AI _ _ _ _ m HP).
      - exact (GS_CK m GLOB).
      - exact CB. }
    intros [[[rcv out] dlen'] d'] s' RNG' ms' PO. cbv beta iota delta [fst snd] in PO |- *.
    destruct (a1A_callpostA F RNG RNG' m00 m d00 d d' s s' c LA LBL errv dlen K LA0 p1 p2 p3 p4 A1 A2 A3 A4
                _ _ _ _ _ _ _ _ _ _ _ _ _ rcv out dlen' ms' AOK MO ELA PR0 DLR DI ROOM MF K0 PCFE SH PO)
      as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR1 & fc1 & m1 & errv1
          & -> & FRM1 & FPK1 & MO1 & PRL1 & PR1 & DLC1 & OUT1 & SCO1 & OL & OB & RCR & -> & SH1 & DI1 & MF1
          & Ep1 & Epc1 & Efe1).
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even Seg.AU_A01_walk.AU1_RET_C1)
      by (unfold Seg.AU_A01_walk.AU1_RET_C1; first [lia | reflexivity]).
    apply A_zallocA.implMDA_prefix.
    eapply (Seg.AU_A01_walk.au01_r1 FR1 fc1 (ac_sp F) (V_A F) _ RNG' m1).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    rewrite <- sco_baseA in SCO1.
    exact (KC rcv out d' s' RNG' m1 errv1 FR1 fc1 t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6'
              FRM1 FPK1 MO1 PRL1 PR1 DLC1 OUT1 SCO1 OL OB RCR SH1 DI1 MF1 Ep1 Epc1 Efe1).
  Qed.
End A1CallAU.
