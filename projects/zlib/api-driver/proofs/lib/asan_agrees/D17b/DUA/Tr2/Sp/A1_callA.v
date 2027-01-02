(*                      (api r2         , ASan pin         , lps         ; row A_A01): THE CALL OF ARM 1 (compress /
   compress2) on the r2 ASan target_run, ported from           's e12 base of the 11-15                             
   (      ): the same lemmas over my r2 A1_segA, with r2's registers in a1A_callwalkA (s6 = SHB, s7 = SB, s10 = V;
   11-15: s8 = SHB, s11 = V), &dlen in the frame word 208 (11-15: 192), and r2's actx_okA (three conjuncts after
   VAB). It cites A1_zcloseA (         , placed in      ). The 11-15 header follows. *)
(*        (                ),            / 15 (G2, the ASan ORIGINAL image; arm 1 [compress]): Orig/DUA/Sp/A1_callA.v,
   DRAFT r4, A        NOT THE ROW OWNER's EDITION; UNREAD (the owner tool names            for this rel; arm 1 on the
   original is       's by             's split, its word of                  ). Nothing here is called proved.
   THE CALL OF ARM 1 FOR THE ORIGINAL, where dsl_step is inlined in target_run: the call's context is F itself (no
   frame of dsl_step is pushed), the stack pointer is target_run's (ac_s1 F), and the length cell *destLen is
   target_run's first local dlen.i at ac_fr F + 32, in target_run's own fake frame (a callers' frame of F, below V).
   The twin of the patched text (       's,         ) is about dsl_step's frame F' and is not kept.
   IT HOLDS: the call site's four facts: [dlen_slice1A] (the length cell as a slice), [a1A_preA] (ZcStmtA.zc_preA),
   [a1A_cbufsA] (ZcStmtA.zc_cbufsA), [presF_zcA] (the arm-level preservation across the call, over the contract's
   window winArmA: the call WRITES the local, so the window of V alone does not hold); what the call keeps
   ([zkeepsA], [lib_zcA], [scr_zcA], [scr_outA], [room_zcA], [dpost_zcA]); the facts after the call
   ([a1A_callpostA]); and THE WALK THROUGH THE CALL, [a1A_callwalkA], in continuation form: from the head's call
   point (A1_segA.a1A_c2 / a1A_c, compress2 / compress through unit-d's ZcStmtA.zc_libDA, a1A_rc2 / a1A_rc) to the
   note's entry + 0x4560 with every fact of [a1A_callpostA]. THE CALL's STATEMENT FOR THE ORIGINAL IS
   [a1A_callwalkA]'s (RULING-PENDING; the patched one is DUA/Sp/A1_callS.a1A_call_stmtA over dsl_step's frame F').
   THE ONE PREMISE THE CONTRACT DID NOT HOLD (my note -2313; ruled by             , the spine supplies it): the four
   shadow bytes of the frame's 32-byte header are mapped, [wr_at psegs m (shadow_of (ac_fr F)) 4]: a premise of
   [a1A_cbufsA] and so of [a1A_callwalkA]. It cites my A1_zcloseA r1 (RULING-PENDING). *)
(* Modified by Theorem Labs, 2026-12. Share the output cells and reported lengths. *)
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Stream Require Output.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA LibRepFullA FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdStmtA A_d2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA A_hookStmt ZiBackStmtA A_hookF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit FrameA FrameOccA Callee6a CalleeF6a Segs6a TreesApiF6a DeflPremA GlobRelroA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA ArmKit25A ArmFrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA A_hsiteA A_zallocA A_sitesA A_nsiteSo A_rsiteSo A_ksiteS A_ksiteA RelroLawsA ShadowKitA A1_segA A1_zcloseA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require A1_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFpZone.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation FKBa c F' := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake c) F'
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize c)).
Ltac zl1c := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength,
               OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength in *.

Section A1CallA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable INF_IMG : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  Hypothesis HCI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_ciA CI.
  (** compress.c's version string (A_new3TA's VERS at ZcStmtA.ZC_VER_C) *)
  Hypothesis VERSC : forall m, mem_inv psegs m -> glob_shzA m ->
    bytes_at psegs m ZcStmtA.ZC_VER_C [Z_to_bv 8 49]
    /\ exists vk, u8ro psegs m (shadow_of ZcStmtA.ZC_VER_C) [Z_to_bv 8 vk] /\ addr_ok ZcStmtA.ZC_VER_C vk /\ 0 <= vk < 256.

  (** the destLen local (FB + 32, 8 bytes; FB = target_run's fake frame) as the call's length slice: its shadow byte 0
      (a1A_s1 cleared it), the shadow of its 64-byte window writable. The frame is 32-aligned, so the window is
      stated by its floor (      's A7_getdictA.dlen_slice7); when it starts at the frame's base its shadow begins
      with the header's four bytes: the premise [wr_at .. (shadow_of FB) 4] (CONTRACT QUESTION, note -2313) *)
  Lemma dlen_slice1A : forall RNG (m : mem) FB,
    FB mod 32 = 0 -> amem_rng FB 512 ->
    u8ro psegs m (shadow_of FB + 4) [Z_to_bv 8 0] ->
    wr_at psegs m (shadow_of FB) 4 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m (shadow_of FB + 4) 8 ->
    rng RNG (FB + 32) 8 -> rng RNG (shadow_of FB) 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.slice_okA RNG m (FB + 32) 8.
  Proof.
    intros RNG m FB F32 AMB U4 HW4 MAP RD RS. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.slice_okA.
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
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win. split; [unfold amem_rng in *; lia|]. split; [lia|].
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
      assert (SR : shadow_of FB <= shadow_of R /\ shadow_of R + 8 <= shadow_of FB + 12)
        by (rewrite !shadow_of_div; clear - RB F32 F47; Z.div_mod_to_equations; lia).
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs.
      assert (SFR : 0 <= shadow_of FB /\ shadow_of FB + 64 <= 2 ^ 60)
        by (rewrite shadow_of_div; unfold SHB; clear - F47; Z.div_mod_to_equations; lia).
      split; [lia|]. split; [lia|].
      intros i Hi. destruct (Z_lt_ge_dec (shadow_of R + i) (shadow_of FB + 4)) as [L|G].
      + destruct HW4 as (_ & _ & W4). specialize (W4 (shadow_of R + i - shadow_of FB) ltac:(lia)).
        replace (shadow_of FB + (shadow_of R + i - shadow_of FB)) with (shadow_of R + i) in W4 by lia. exact W4.
      + unfold wview. destruct (m (Mem.wa (shadow_of R + i))) eqn:E; [discriminate|].
        exfalso. refine (MAP (Mem.wa (shadow_of R + i)) _ E).
        rewrite Mem.wa_unsigned; lia.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RD| lia| lia].
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RS| |];
        rewrite shadow_of_div; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, SHB;
        rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - H1 H2 H3 F32 F47; Z.div_mod_to_equations; lia.
  Qed.

  (** the call site's zc_preA from the opened invariant at F (the twin's a1A_preA, without dsl_step's frame: the
      callers' frames are ac_fk F as they stand, the stack pointer is target_run's) *)
  Lemma a1A_preA : forall (F : actxA) RNG (d : DS) s (m : mem) c LA LBL errv (ra : word) (fc : bv 32),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG ->
    MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG d s m c LA LBL errv ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 2 ->
    d_alloc_n d + ZcStmtA.ZC_TICKS_A < 2^31 -> dinv d -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
    ZcStmtA.zc_preA AI RESV (ac_L F) RNG d s (ac_lb F ++ LA) LBL (ac_fk F) m ra
      (wz (ac_s1 F)) (wz RATP_A) fc (ac_lo F) ZcStmtA.ZC_DMALLOCS A_d2wStmt.D2W_FREE_RAS ZcStmtA.ZC_VER_C.
  Proof.
    intros F RNG d s m c LA LBL errv ra fc AOK ESP FP MO ARS SM2 TK DI RA FRM.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof VAB as (VAB1 & SMF0 & SMF32 & ATR).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RTC & SZS & SW & SZV & GLOB & VH & PEN).
    fold (LBa F LA LBL) in HP.
    destruct LR as (HA & LX). pose proof LX as (_ & _ & LRL & _).
    pose proof RTC as (SHB0 & UAR0 & _).
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in UAR0.
    destruct (stk_split psegs m (ac_lo F) (ac_s1 F) (ac_sp F) STK ltac:(unfold ARM_STACK_A in *; lia)) as [STL _].
    pose proof (VERSC m MI GLOB) as (VB & VS).
    assert (SPU : bv_unsigned (wz (ac_s1 F)) = ac_s1 F)
      by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.MState.unsigned_lit by (unfold ARM_STACK_A in *; lia); reflexivity).
    unfold ZcStmtA.zc_preA. rewrite SPU.
    split; [rewrite <- app_assoc; exact HP|].
    split; [exact ARS|]. split; [exact HCI|]. split; [exact LRL|]. split; [exact AEF|].
    split; [exact (vw_sched32 _ WF)|]. split; [pose proof (vw_alloc_n _ WF); lia|]. split; [exact TK|].
    split; [exact (vw_cfg _ WF)|]. split; [exact (di_ids _ DI)|]. split; [exact FAKR|]. split; [exact UAR0|].
    split; [rewrite <- app_assoc; exact (ArmFrameA.sm_free_LBa F LA LBL 2 SM2)|].
    split; [exact MI|]. split; [exact RTC|]. split; [exists errv; exact ERR|].
    split; [exact STL|]. split; [exact ALO|]. split; [unfold HIGHMEM_LO; lia|].
    split; [unfold ZcStmtA.ZC_STACK_A, ARM_STACK_A in *; lia|]. split; [lia|].
    split; [clear - A32 ESPn; Z.div_mod_to_equations; lia|].
    split.
    { unfold stk_shz0 in *.
      eapply (ShadowKitA.shz0_sub psegs m (ac_sp F - ARM_STACK_A) ARM_STACK_A); [| | | | | exact SZS];
        unfold ARM_STACK_A, ZcStmtA.ZC_STACK_A in *; lia. }
    split.
    { unfold stk_shw in *.
      eapply (ShadowKitA.shw_sub psegs m (ac_sp F - ARM_STACK_A) ARM_STACK_A); [| | | | | exact SW];
        unfold ARM_STACK_A, ZcStmtA.ZC_STACK_A in *; lia. }
    split; [reflexivity|]. split; [exact RA|]. split; [exact FRM|].
    split.
    { unfold ZcStmtA.ZC_DMALLOCS.
      repeat (apply Forall_cons; [apply atraces_inA; [exact ATR| unfold ATRACES_A; repeat first [left; reflexivity| right]]|]). apply Forall_nil. }
    split; [exact UZ1|].
    split.
    { unfold A_d2wStmt.D2W_FREE_RAS.
      repeat (apply Forall_cons; [apply atraces_inA; [exact ATR| unfold ATRACES_A; repeat first [left; reflexivity| right]]|]). apply Forall_nil. }
    split; [exact VB|]. split; [exact VS|].
    split; [exact FSTK|]. split; [exact FSTKS|]. split; [exact FIMG| exact FIMGS].
  Qed.

  (** the call site's buffers (zc_cbufsA): the staged input at sc_in's payload, the destination at sc_out's, the
      destLen local in target_run's fake frame *)
  Lemma a1A_cbufsA : forall (F : actxA) RNG (d : DS) s (m : mem) c LA LBL errv
      (LA0 : list ablk3) (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z) (junk : list byte) (inb : list Z) (dlen : Z),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG ->
    MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG d s m c LA LBL errv ->
    LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ->
    bytes_at psegs m (A1 + 16) (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb <= 8192 ->
    rw_cells psegs m (A2 + 16) [CB (Z.to_nat dlen) junk] -> 0 <= dlen <= 16384 ->
    rw_cells psegs m (ac_fr F + 32) [C8 (wz dlen)] ->
    rw_cells psegs m (Z.shiftr (ac_fr F) 3 + SHB + 4) [C1 (Z_to_bv 8 0)] ->
    wr_at psegs m (shadow_of (ac_fr F)) 4 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m (shadow_of (ac_fr F) + 4) 8 ->
    ZcStmtA.zc_cbufsA AI RNG m (ac_lb F ++ LA) (ac_fk F) (wz (ac_s1 F))
      (A2 + 16) (ac_fr F + 32) (A1 + 16) dlen inb junk.
  Proof.
    intros F RNG d s m c LA LBL errv LA0 p1 p2 p3 p4 A1 A2 A3 A4 junk inb dlen AOK ESP FP MO ELA INB INR INL J2 DLR
           DL SH HW4 MAP8.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB0 & TOP & FKR & FKA & VFK & _).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    fold (LBa F LA LBL) in HP.
    destruct VFK as (cf & INF & VSZ). unfold A_V_OFF, A_V_SIZE in VSZ.
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (IN1 : In (p1, A1, 8208) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (IN2 : In (p2, A2, 16400) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact IN1).
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact IN2).
    pose proof (blkA_range AI _ _ _ F LA LBL m (p1, A1, 8208) HP IN1L) as (B1K & _ & B1T).
    pose proof (blkA_range AI _ _ _ F LA LBL m (p2, A2, 16400) HP IN2L) as (B2K & _ & B2T).
    unfold ab3_addr, ab3_size in B1K, B1T, B2K, B2T. cbn [fst snd] in B1K, B1T, B2K, B2T.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B1K, B2K.
    pose proof (In_LBa_l F LA LBL _ IN1L) as IN1B. pose proof (In_LBa_l F LA LBL _ IN2L) as IN2B.
    unfold to_ablock in IN1B, IN2B. cbn [fst snd] in IN1B, IN2B.
    assert (INFB : In (FKBa cf (ac_fr F)) (LBa F LA LBL)) by (apply In_LBa_fk; exact INF).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN1B IN2B
                  ltac:(intros E; injection E; lia)) as D12.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN1B INFB
                  ltac:(discriminate)) as D1F.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN2B INFB
                  ltac:(discriminate)) as D2F.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in D12, D1F, D2F.
    assert (SPU : bv_unsigned (wz (ac_s1 F)) = ac_s1 F)
      by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.MState.unsigned_lit by (unfold ARM_STACK_A in *; lia); reflexivity).
    assert (INC : forall b, In b (ac_lb F ++ LA) -> In (to_ablock b) (map to_ablock (ac_lb F ++ LA) ++ ac_fk F))
      by (intros b Hb; apply in_or_app; left; apply in_map; exact Hb).
    assert (U4 : u8ro psegs m (shadow_of (ac_fr F) + 4) [Z_to_bv 8 0]).
    { pose proof SH as [[_ B4] _]. cbn [cells_bytes cbytes] in B4. rewrite app_nil_r in B4.
      unfold shadow_of. exact B4. }
    assert (AMB : amem_rng (ac_fr F) 512) by (unfold amem_rng, SHB, HIGHMEM_LO; lia).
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
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.slice_okA. intros P n H1 H2 H3.
      eapply (A_ksiteA.blk_factsK AI _ _ _ _ m p1 A1 8208 P n HP IN1B); lia. }
    split.
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.slice_okA. intros P n H1 H2 H3.
      eapply (A_ksiteA.blk_factsK AI _ _ _ _ m p2 A2 16400 P n HP IN2B); lia. }
    split.
    { apply dlen_slice1A; [exact FR32| exact AMB| exact U4| exact HW4| exact MAP8| |].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFR| lia| lia].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFRS| lia| lia]. }
    split; [exists p1, A1, 8208; split; [apply in_or_app; right; exact IN1| lia]|].
    split; [exists p2, A2, 16400; split; [apply in_or_app; right; exact IN2| lia]|].
    exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf).
    split; [exact INF| lia].
  Qed.

  (** errno is alib_w's last disjunct (ArmStmtA r25) *)
  Lemma ALW : forall a, RERRNO_A <= a < RERRNO_A + 4 -> alib_w a.
  Proof. intros a Ha. unfold alib_w. right; right; right. exact Ha. Qed.

  (** the arm-level preservation across the call, over the contract's window: every client address of the arm outside
      the window (aclientA F (winArmA F)) is a client address of the call at target_run's sp, outside the call's
      write set (the destination is sc_out's payload, the local is inside the window, errno is in alib_w, the hook's
      counters in dsl.c's statics) *)
  Lemma presF_zcA : forall (F : actxA) RNG RNG' (s s' : PStateA) (m m' : mem) LA LBL (LA0 : list ablk3)
      (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 dlen : Z),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m ->
    AHEAPa (ac_L F) RNG' (psa_m s') (LBa F LA LBL) m' ->
    LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> 0 <= dlen <= 16384 ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) (ac_s1 F) a ->
       ~ A1_zcloseA.zcX1 (A2 + 16) dlen (ac_fr F + 32) 8 a ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    presFA AI F (winArmA F) m m'.
  Proof.
    intros F RNG RNG' s s' m m' LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 dlen AOK ESP HP HP' ELA DLR ZP a Ha HC.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    destruct VFK as (cf & INF & VSZ). unfold A_V_OFF, A_V_SIZE in VSZ.
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (VE : V_A F = ac_fr F + 480) by reflexivity.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (IN2 : In (p2, A2, 16400) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact IN2).
    pose proof (blkA_range AI _ _ _ F LA LBL m (p2, A2, 16400) HP IN2L) as (B2K & _ & B2T).
    unfold ab3_addr, ab3_size in B2K, B2T. cbn [fst snd] in B2K, B2T.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B2K.
    pose proof (In_LBa_l F LA LBL _ IN2L) as IN2B. unfold to_ablock in IN2B. cbn [fst snd] in IN2B.
    assert (TL2 : In (p2, A2, 16400) (scr_tailA LA)).
    { unfold scr_tailA. rewrite ELA, length_app. cbn [length].
      replace (length LA0 + 4 - 3)%nat with (S (length LA0)) by lia.
      rewrite skipn_app, skipn_all2 by lia. replace (S (length LA0) - length LA0)%nat with 1%nat by lia. cbn. tauto. }
    (* where X lies *)
    assert (XH : forall x, A1_zcloseA.zcX1 (A2 + 16) dlen (ac_fr F + 32) 8 x ->
              (A2 <= x < A2 + 16400) \/ (ac_fr F + 32 <= x < ac_fr F + 40)
              \/ (A_DSLC_LO <= x < A_DSLC_HI) \/ (RERRNO_A <= x < RERRNO_A + 4)).
    { intros x [Hx|[Hx|[Hx|Hx]]]; [left; lia| right; left; lia| right; right; left| right; right; right; exact Hx].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hx. unfold A_DSLC_LO, A_DSLC_HI. lia. }
    assert (XNS : forall a', 0 <= a' < 2^47 -> ~ A1_zcloseA.zcX1 (A2 + 16) dlen (ac_fr F + 32) 8 (shadow_of a')).
    { intros a' Ha' Xa.
      assert (SR : SHB <= shadow_of a' < HIGHMEM_LO).
      { unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      destruct (XH _ Xa) as [Hx|[Hx|[Hx|Hx]]]; unfold SHB, HIGHMEM_LO, A_DSLC_LO, A_DSLC_HI, RERRNO_A in *; lia. }
    (* a block of the caller's list or a callers' frame, other than sc_out's block: no address of it is in X outside
       the window *)
    assert (APX : forall b, In b (LBa F LA LBL) -> b <> to_ablock (p2, A2, 16400) ->
                  forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b <= x
                            < OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b
                              + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b ->
                  ~ winArmA F x ->
                  ~ A1_zcloseA.zcX1 (A2 + 16) dlen (ac_fr F + 32) 8 x).
    { intros b Hb N2 x Hx NWx Xx.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hb) as (B0 & _ & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B0.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP Hb IN2B N2) as D2.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in D2.
      unfold winArmA, A_FK_LOC, A_V_SIZE in NWx.
      destruct (XH x Xx) as [Hr|[Hr|[Hr|Hr]]]; unfold A_DSLC_LO, A_DSLC_HI, RERRNO_A in *; lia. }
    (* sc_out's block is not the caller's, nor a callers' frame *)
    assert (NB2 : forall b, In b (ac_lb F) -> to_ablock b <> to_ablock (p2, A2, 16400)).
    { intros b Hb E. apply (scr_neqA AI _ _ _ F LA LBL m (p2, A2, 16400) (to_ablock b) HP TL2).
      - apply in_or_app; left. apply in_map. apply in_or_app; left. exact Hb.
      - symmetry. exact E. }
    assert (NF2 : forall b, In b (ac_fk F) -> b <> to_ablock (p2, A2, 16400)).
    { intros b Hb E. unfold LBa in ND.
      apply (nodup_app_neq _ _ _ _ ND (in_map to_ablock _ _ IN2L) Hb). symmetry. exact E. }
    unfold aclientA in HC.
    destruct HC as [[Hs NW]|[(b & Hb & Hr)|[(b & Hb & Hr & NW)|[(Hci & NA)|(a' & Ha' & NW & ->)]]]].
    - (* the stack at or above the arm's sp *)
      apply ZP; [exact Ha| left; lia|]. intros Xa.
      unfold winArmA, A_FK_LOC, A_V_SIZE in NW.
      destruct (XH a Xa) as [Hr|[Hr|[Hr|Hr]]]; unfold A_DSLC_LO, A_DSLC_HI, RERRNO_A, ARM_STACK_A in *; lia.
    - (* a caller's heap block *)
      assert (INb : In (to_ablock b) (LBa F LA LBL)) by (apply In_LBa_l; apply in_or_app; left; exact Hb).
      apply ZP; [exact Ha| right; right; left; exists (to_ablock b); split; [exact INb| destruct b as [[??]?]; cbn; unfold ab3_addr, ab3_size in Hr; cbn in Hr; lia]|].
      intros Xa.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INb) as (B0 & _ & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B0.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INb IN2B (NB2 b Hb)) as D2.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INb
                    (In_LBa_fk F LA LBL _ INF) ltac:(destruct b as [[??]?]; discriminate)) as DF.
      destruct b as [[pb Ab] nb]. unfold ab3_addr, ab3_size in Hr.
      cbn [to_ablock fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in Hr, D2, DF, B0.
      destruct (XH a Xa) as [Hx|[Hx|[Hx|Hx]]]; unfold A_DSLC_LO, A_DSLC_HI, RERRNO_A in *; lia.
    - (* a callers' fake frame, outside the window *)
      assert (INb : In b (LBa F LA LBL)) by (apply In_LBa_fk; exact Hb).
      apply ZP; [exact Ha| right; right; left; exists b; split; [exact INb| exact Hr]|].
      exact (APX b INb (NF2 b Hb) a Hr NW).
    - (* the client image outside alib_w: errno is in alib_w (ALW), the hook's counters in dsl.c's statics *)
      apply ZP; [exact Ha| right; left; exact Hci|]. intros Xa.
      destruct (XH a Xa) as [Hr|[Hr|[Hr|Hr]]].
      + destruct Hci as (iv & IN & Hr').
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI. lia.
      + destruct Hci as (iv & IN & Hr').
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI. lia.
      + apply NA. left. exact Hr.
      + apply NA. exact (ALW a Hr).
    - (* the shadow of the stack or of a callers' frame *)
      assert (A47 : 0 <= a' < 2^47).
      { destruct Ha' as [Ha'|(b & Hb & Hr)]; [unfold ARM_STACK_A in *; lia|].
        pose proof (FKA b Hb) as BK. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK. lia. }
      destruct Ha' as [Y|(bq & Hb & Hr)].
      + apply ZP; [exact Ha| | exact (XNS a' A47)]. right; right; right. exists a'.
        split; [left; unfold ARM_STACK_A in *; lia| symmetry; apply A_sitesA.shad_shadow_of].
      + destruct bq as [[pq|cl] bA bn]; cbn in Hr.
        * destruct (A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ pq bA bn a' HP (In_LBa_fk F LA LBL _ Hb) HP'
                      (In_LBa_fk F LA LBL _ Hb) Hr) as [E W].
          split; [exact E| intros _; exact W].
        * apply ZP; [exact Ha| | exact (XNS a' A47)]. right; right; right. exists a'.
          split; [right; right; exists cl, bA, bn; split; [apply In_LBa_fk; exact Hb| exact Hr]|].
          symmetry; apply A_sitesA.shad_shadow_of.
  Qed.

  (* ===================================================================== *)
  (** r1 (ADDED): what the call keeps                                       *)
  (* ===================================================================== *)
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.

  (** the raw keep of one address across the call (its byte and its writability), as zc_postA's frame rule gives it *)
  Definition rk1 (m m' : mem) (x : Z) : Prop :=
    m' (Mem.wa x) = m (Mem.wa x) /\ (wview psegs m (Mem.wa x) <> None -> wview psegs m' (Mem.wa x) <> None).

  Lemma rk1_rd : forall (m m' : mem) x, rk1 m m' x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m' x.
  Proof. intros m m' x [E W]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.rd_keep_eq; assumption. Qed.

  Lemma cells_rk1 : forall (m m' : mem) A cs, rw_cells psegs m A cs ->
    (forall x, A <= x < A + Z.of_nat (cells_size cs) -> rk1 m m' x) -> rw_cells psegs m' A cs.
  Proof.
    intros m m' A cs C K. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact C|].
    intros x Hx. apply rk1_rd, K, Hx.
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

  (** what compress2 / compress keep of the caller, per kind of address, from zc_postA's frame rule at target_run's
      sp: the stack at and above sp, every callers' fake frame but the destLen local, the shadow of every callers'
      fake frame, dsl.c's statics but the hook's counters, every block of the list but sc_out's, and sc_out's block
      outside the destination *)
  Lemma zkeepsA : forall (F : actxA) RNG (s : PStateA) (m m' : mem) LA LBL (LA0 : list ablk3)
      (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 dlen : Z),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m ->
    LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> 0 <= dlen <= 16384 ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) (ac_s1 F) a ->
       ~ A1_zcloseA.zcX1 (A2 + 16) dlen (ac_fr F + 32) 8 a -> rk1 m m' a) ->
    (forall x, ac_s1 F <= x < 2^47 -> rk1 m m' x)
    /\ (forall cl bA bn x, In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cl) bA bn) (ac_fk F) ->
          bA <= x < bA + bn -> ~ (ac_fr F + 32 <= x < ac_fr F + 40) -> rk1 m m' x)
    /\ (forall cl bA bn a', In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cl) bA bn) (ac_fk F) ->
          bA <= a' < bA + bn -> rk1 m m' (shadow_of a'))
    /\ (forall x, A_DSLC_LO <= x < A_DSLC_HI -> ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA x ->
          rk1 m m' x)
    /\ (forall b x, In b (ac_lb F ++ LA ++ LBL) -> to_ablock b <> to_ablock (p2, A2, 16400) ->
          ab3_addr b <= x < ab3_addr b + ab3_size b -> rk1 m m' x)
    /\ (forall x, A2 <= x < A2 + 16400 -> ~ (A2 + 16 <= x < A2 + 16 + dlen) -> rk1 m m' x).
  Proof.
    intros F RNG s m m' LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 dlen AOK ESP HP ELA DLR ZP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    destruct VFK as (cf & INF & VSZ). unfold A_V_OFF, A_V_SIZE in VSZ.
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (IN2 : In (p2, A2, 16400) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact IN2).
    pose proof (blkA_range AI _ _ _ F LA LBL m (p2, A2, 16400) HP IN2L) as (B2K & _ & B2T).
    unfold ab3_addr, ab3_size in B2K, B2T. cbn [fst snd] in B2K, B2T.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B2K.
    pose proof (In_LBa_l F LA LBL _ IN2L) as IN2B. unfold to_ablock in IN2B. cbn [fst snd] in IN2B.
    assert (INFB : In (FKBa cf (ac_fr F)) (LBa F LA LBL)) by (apply In_LBa_fk; exact INF).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN2B INFB
                  ltac:(discriminate)) as D2F.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in D2F.
    assert (XH : forall x, A1_zcloseA.zcX1 (A2 + 16) dlen (ac_fr F + 32) 8 x ->
              (A2 + 16 <= x < A2 + 16 + dlen) \/ (ac_fr F + 32 <= x < ac_fr F + 40)
              \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA x \/ (RERRNO_A <= x < RERRNO_A + 4)).
    { intros x [Hx|[Hx|[Hx|Hx]]]; [left; lia| right; left; lia| right; right; left; exact Hx| right; right; right; exact Hx]. }
    assert (HKI : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA x \/ (RERRNO_A <= x < RERRNO_A + 4) ->
                  AddrA.d_fa_n <= x < (AddrA.d_builtin_tls + 0x28)).
    { intros x [Hx|Hx]; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hx| unfold RERRNO_A in Hx];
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
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in BK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
      assert (INb : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cl) bA bn) (LBa F LA LBL))
        by (apply In_LBa_fk; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN2B INb
                    ltac:(discriminate)) as D2b.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in D2b.
      apply ZP; [lia| right; right; left; eexists; split; [exact INb| cbn; lia]|].
      intros Xa. destruct (XH x Xa) as [Hr|[Hr|Hr]]; [lia| exact (NL Hr)| pose proof (HKI x Hr); lia].
    - (* the shadow of a callers' fake frame *)
      intros cl bA bn a' Hb Hx.
      pose proof (FKA _ Hb) as BK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in BK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
      apply ZP.
      + rewrite shadow_of_div. unfold SHB. clear - Hx BK AH. Z.div_mod_to_equations. lia.
      + right; right; right. exists a'. split.
        * right; right. exists cl, bA, bn. split; [apply In_LBa_fk; exact Hb| exact Hx].
        * symmetry. apply A_sitesA.shad_shadow_of.
      + apply XNS. lia.
    - (* dsl.c's statics but the hook's counters *)
      intros x Hx NH. pose proof ACI_DSLC as (iv & IN & L1 & H1).
      apply ZP; [unfold A_DSLC_LO, A_DSLC_HI in *; lia| right; left; exists iv; split; [exact IN| lia]|].
      intros Xa. destruct (XH x Xa) as [Hr|[Hr|[Hr|Hr]]]; [| | exact (NH Hr)| ]; unfold A_DSLC_LO, A_DSLC_HI, RERRNO_A in *; lia.
    - (* a block of the list other than sc_out's *)
      intros [[p A] k] x Hb NE Hx. unfold ab3_addr, ab3_size in Hx. cbn [fst snd] in Hx.
      assert (IN : In (to_ablock (p, A, k)) (LBa F LA LBL)) by (apply In_LBa_l; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (B0 & _ & BB).
      cbn in B0, BB. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B0.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN IN2B NE) as DJ1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN INFB
                    ltac:(discriminate)) as DJ2.
      cbn in DJ1, DJ2.
      apply ZP; [lia| right; right; left; exists (to_ablock (p, A, k)); split; [exact IN| cbn; lia]|].
      intros Xa. destruct (XH x Xa) as [Hr|[Hr|Hr]]; [lia| lia| pose proof (HKI x Hr); lia].
    - (* sc_out's block outside the destination *)
      intros x Hx ND.
      apply ZP; [lia| right; right; left; exists (to_ablock (p2, A2, 16400)); split; [exact IN2B| cbn; lia]|].
      intros Xa. destruct (XH x Xa) as [Hr|[Hr|Hr]]; [exact (ND Hr)| lia| pose proof (HKI x Hr); lia].
  Qed.

  (** the library's representation rides through the call (LibRepA.ll_frame_sA: the library blocks, the arena, dsl.c's
      allocator statics and the blocks' shadow are kept; ll_vmA: only the tick counter moved) *)
  Lemma lib_zcA : forall (F : actxA) RNG RNG' (s s' : PStateA) (m m' : mem) (d d' : DS) ps LA LBL
      (LA0 : list ablk3) (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 dlen : Z),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m ->
    AHEAPa (ac_L F) RNG' (psa_m s') (LBa F LA LBL) m' ->
    LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> 0 <= dlen <= 16384 ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) (ac_s1 F) a ->
       ~ A1_zcloseA.zcX1 (A2 + 16) dlen (ac_fr F + 32) 8 a -> rk1 m m' a) ->
    LIB m d ps LA LBL -> arena_blocks_ofA d LA ->
    d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d -> d_arena d' = d_arena d ->
    LIB m' d' ps LA LBL.
  Proof.
    intros F RNG RNG' s s' m m' d d' ps LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 dlen AOK ESP HP HP' ELA DLR ZP LR AR
           Eh Et Eb Ea.
    destruct (zkeepsA F RNG s m m' LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 dlen AOK ESP HP ELA DLR ZP)
      as (_ & _ & _ & KI & KB & _).
    assert (TL2 : In (p2, A2, 16400) (scr_tailA LA)).
    { unfold scr_tailA. rewrite ELA, length_app. cbn [length].
      replace (length LA0 + 4 - 3)%nat with (S (length LA0)) by lia.
      rewrite skipn_app, skipn_all2 by lia. replace (S (length LA0) - length LA0)%nat with 1%nat by lia. cbn. tauto. }
    assert (NB : forall b, In b (lib_arenaA LA ++ LBL) -> to_ablock b <> to_ablock (p2, A2, 16400)).
    { intros b Hb E. apply (scr_neqA AI _ _ _ F LA LBL m (p2, A2, 16400) (to_ablock b) HP TL2).
      - apply in_or_app; left. apply in_map. apply in_or_app; right. exact Hb.
      - symmetry. exact E. }
    assert (INB : forall b, In b (lib_arenaA LA ++ LBL) -> In b (ac_lb F ++ LA ++ LBL)).
    { intros b Hb. apply in_or_app; right. apply in_app_or in Hb as [Hb|Hb].
      - apply in_or_app; left. exact (In_lib_arenaA b LA Hb).
      - apply in_or_app; right. exact Hb. }
    eapply (LibRepA.ll_vmA _ _ LibRepFullA.lib_lawsA_full); [| exact Eh| exact Et| exact Eb| exact Ea].
    eapply (LibRepA.ll_frame_sA _ _ LibRepFullA.lib_lawsA_full); [exact LR| | exact AR].
    intros a Ha [(b & Hb & Hr)|[(b & Hb & Hr)|[Hs|[Hs|(a' & [(b & Hb & Hr)|(b & Hb & Hr)] & ->)]]]].
    - exact (KB b a (INB b (in_or_app _ _ _ (or_intror Hb))) (NB b (in_or_app _ _ _ (or_intror Hb))) Hr).
    - exact (KB b a (INB b (in_or_app _ _ _ (or_introl Hb))) (NB b (in_or_app _ _ _ (or_introl Hb))) Hr).
    - apply KI; [unfold A_DSLC_LO, A_DSLC_HI; lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK; lia].
    - apply KI; [unfold A_DSLC_LO, A_DSLC_HI; lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK; lia].
    - destruct b as [[p A] k]. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr.
      assert (IN : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A k) (LBa F LA LBL))
        by (apply (In_LBa_l F LA LBL (p, A, k)); exact (INB _ (in_or_app _ _ _ (or_intror Hb)))).
      destruct (A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A k a' HP IN HP' IN Hr) as [E W].
      split; [exact E| intros _; exact W].
    - destruct b as [[p A] k]. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr.
      assert (IN : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A k) (LBa F LA LBL))
        by (apply (In_LBa_l F LA LBL (p, A, k)); exact (INB _ (in_or_app _ _ _ (or_introl Hb)))).
      destruct (A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A k a' HP IN HP' IN Hr) as [E W].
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

  (** the scratch blocks after the call: sc_out's payload is the output, the bytes compress2 left, then the untouched
      rest; every other cell is kept (the twin's words; the context is F) *)
  Lemma scr_zcA : forall (F : actxA) RNG (s : PStateA) (m m' : mem) (d d' : DS) LA LBL (LA0 : list ablk3)
      (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 dlen : Z) (out : list Z) (junk' : list byte),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m ->
    LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> 0 <= dlen <= 16384 ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) (ac_s1 F) a ->
       ~ A1_zcloseA.zcX1 (A2 + 16) dlen (ac_fr F + 32) 8 a -> rk1 m m' a) ->
    scratch_okA m d LA -> d_t d' = d_t d -> zlength out <= dlen ->
    rw_cells psegs m' (A2 + 16) [CB (length out) (to_bytes out); CB (Z.to_nat (dlen - zlength out)) junk'] ->
    scratch_okA m' d' LA.
  Proof.
    intros F RNG s m m' d d' LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 dlen out junk' AOK ESP HP ELA DLR ZP SCR Et OL DST.
    destruct (zkeepsA F RNG s m m' LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 dlen AOK ESP HP ELA DLR ZP)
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
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookF.rw_cells_split_CBA m (A2 + 16) 16384 (Z.to_nat dlen) j2 DLn J2)
      as [_ JR].
    assert (JR' : rw_cells psegs m' (A2 + 16 + Z.of_nat (Z.to_nat dlen))
                    [CB (16384 - Z.to_nat dlen) (skipn (Z.to_nat dlen) j2)]).
    { apply (cells_rk1 m m' _ _ JR). intros x Hx. cbn [cells_size csize] in Hx.
      rewrite Nat.add_0_r, (Nat2Z.inj_sub _ _ DLn), n16A, Z2Nat.id in Hx by lia. apply K2; lia. }
    assert (CS1 : Z.of_nat (cells_size [CB (length out) (to_bytes out); CB (Z.to_nat (dlen - zlength out)) junk'])
                  = Z.of_nat (Z.to_nat dlen)) by (cbn [cells_size csize]; zl1c; lia).
    assert (DST' : rw_cells psegs m' (A2 + 16)
                     ([CB (length out) (to_bytes out); CB (Z.to_nat (dlen - zlength out)) junk']
                      ++ [CB (16384 - Z.to_nat dlen) (skipn (Z.to_nat dlen) j2)])).
    { apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m' (A2 + 16) _ _)).
      split; [exact DST| rewrite CS1; exact JR']. }
    pose proof DST' as [[W _] _]. cbn [cells_wf cell_wf app] in W. destruct W as (W1 & W2 & W3 & _).
    assert (NE1 : to_ablock (q1, B1, 8208) <> to_ablock (p2, A2, 16400)).
    { intros E. apply (f_equal OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size) in E. cbn in E. lia. }
    assert (NE3 : to_ablock (q3, B3, 32784) <> to_ablock (p2, A2, 16400)).
    { intros E. apply (f_equal OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size) in E. cbn in E. lia. }
    unfold scratch_okA. rewrite Et. split; [exact Z1|]. split; [exact Z2|]. split; [exact Z3|]. split; [exact Z4|].
    exists LA0', q1, p2, q3, q4, B1, A2, B3, B4, j1, (to_bytes out ++ junk' ++ skipn (Z.to_nat dlen) j2), j3.
    split; [exact ELA'|].
    split.
    { apply (cells_rk1 m m' _ _ CIN). intros x Hx. cbn [cells_size csize] in Hx.
      apply KI; [unfold A_DSLC_LO, A_DSLC_HI; lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK; lia]. }
    split.
    { apply (cells_rk1 m m' _ _ COUT). intros x Hx. cbn [cells_size csize] in Hx.
      apply KI; [unfold A_DSLC_LO, A_DSLC_HI; lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK; lia]. }
    split.
    { apply (cells_rk1 m m' _ _ CDICT). intros x Hx. cbn [cells_size csize] in Hx.
      apply KI; [unfold A_DSLC_LO, A_DSLC_HI; lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK; lia]. }
    split.
    { apply (cells_rk1 m m' _ _ CWIN). intros x Hx. cbn [cells_size csize] in Hx.
      apply KI; [unfold A_DSLC_LO, A_DSLC_HI; lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK; lia]. }
    split.
    { apply (cells_rk1 m m' _ _ J1). intros x Hx. cbn [cells_size csize] in Hx.
      rewrite Nat.add_0_r in Hx. change (Z.of_nat 8192) with 8192 in Hx.
      apply (KB (q1, B1, 8208) x IN1 NE1). unfold ab3_addr, ab3_size. cbn [fst snd]. lia. }
    split.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.InitMem.rw_cells_recast; [exact DST'| | |].
      - cbn [cells_wf cell_wf]. split; [| exact I]. rewrite !length_app, W1, W2, W3. zl1c. apply len3A; lia.
      - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. reflexivity.
      - cbn [cells_size csize app]. rewrite !Nat.add_0_r. zl1c. symmetry. apply len3A; lia. }
    { apply (cells_rk1 m m' _ _ J3). intros x Hx. cbn [cells_size csize] in Hx.
      rewrite Nat.add_0_r in Hx. change (Z.of_nat 32768) with 32768 in Hx.
      apply (KB (q3, B3, 32784) x IN3 NE3). unfold ab3_addr, ab3_size. cbn [fst snd]. lia. }
  Qed.

  (** sc_in's and sc_out's pointer cells and sc_out's payload, at the names of a decomposition of the list *)
  Lemma scr_outA : forall (m : mem) (d : DS) LA (LA0 : list ablk3) (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z),
    scratch_okA m d LA -> LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ->
    rw_cells psegs m AddrA.d_sc_out [C8 (wz (A2 + 16))] /\ rw_cells psegs m AddrA.d_sc_in [C8 (wz (A1 + 16))]
    /\ exists j2, rw_cells psegs m (A2 + 16) [CB 16384 j2].
  Proof.
    intros m d LA LA0 p1 p2 p3 p4 A1 A2 A3 A4 SCR ELA.
    destruct SCR as (_ & _ & _ & _ & LA0' & q1 & q2 & q3 & q4 & B1 & B2 & B3 & B4 & j1 & j2 & j3 & ELA' & CIN & COUT
                     & _ & _ & _ & J2 & _).
    rewrite ELA in ELA'. destruct (tail4A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ELA') as (<- & <- & <- & <-).
    split; [exact COUT|]. split; [exact CIN| exists j2; exact J2].
  Qed.

  (** the D-state after the call: only the tick counter moved, by at most ZC_TICKS_A *)
  Lemma room_zcA : forall (d00 d : DS) K, arm_room d00 -> mf K d00 d -> K <= 50 -> d_alloc_n d + ZcStmtA.ZC_TICKS_A < 2^31.
  Proof.
    intros d00 d K (R1 & R2 & R3) MF HK. pose proof (mf_alloc_n _ _ _ MF) as MA.
    unfold ARM_TICKS_MAX, ZcStmtA.ZC_TICKS_A in *. lia.
  Qed.

  Lemma dpost_zcA : forall (d00 d d' : DS) K,
    dinv d -> arm_room d00 -> mf K d00 d -> 0 <= K <= 50 -> d_pc d <= d_fe d ->
    d' = sd_alloc_n d (d_alloc_n d') -> d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZcStmtA.ZC_TICKS_A ->
    dinv d' /\ mf (K + 5) d00 d' /\ d_out_bytes d' + 478 < 2^63.
  Proof.
    intros d00 d d' K DI (R1 & R2 & R3) MF HK PCFE ED AN.
    pose proof (mf_alloc_n _ _ _ MF) as MA. pose proof (mf_out_bytes _ _ _ MF) as MO.
    unfold ARM_TICKS_MAX, ARM_OUT_MAX, ARM_NOTES_MAX, ZcStmtA.ZC_TICKS_A in *.
    split; [| split].
    - rewrite ED. destruct DI as [W L Ar H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn in *; try assumption;
        try lia.
      eapply ids_ok_mono; [exact HID| lia].
    - apply (mf_trans K 5 d00 d d'); [exact MF| | lia| lia].
      rewrite ED. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
    - rewrite ED. cbn. lia.
  Qed.

  (* ===================================================================== *)
  (** r3 (ADDED): after the call                                            *)
  (* ===================================================================== *)
  (** the laws A1_zcloseA's close reads (the twin's words) *)
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrA.d___stack_chk_guard /\ AddrA.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrA.d_ofl_lock /\ (AddrA.d_stdin__buf + 0x20) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrA.img_lo /\ (AddrA.seg1_lo + 0x1000) <= snd iv.

  (** AFTER THE CALL (the first half of the twin's a1A_postA, as FACTS; no instruction is stepped): from compress2's /
      compress's return (ZcStmtA.zc_postA at the call site, the context F, target_run's sp) the machine state, the
      opened invariant closed by A1_zcloseA r1 (the local inside V's own fake frame), target_run's frame cells, the
      arm-level preservation over the contract's window, what the callers' fake frames and their shadow keep (the
      locals' rest, the unpoisoned shadow byte), the length cell = the bytes written, sc_out's pointer cell, the
      output's bytes, and the D-state's facts *)
  Lemma a1A_callpostA : forall (F : actxA) (RNG RNG' : footprint) (m00 m : mem) (d00 d d' : DS)
      (s s' : PStateA) (c : vmc) (LA LBL : list ablk3) (errv : word) (dlen K : Z)
      (LA0 : list ablk3) (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z) (frame : list cell)
      (ra gp s0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (rcv : Z) (out : list Z) (dlen' : Z) (ms' : machine_state),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG d s m c LA LBL errv ->
    LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ->
    rw_cells psegs m (ac_s1 F) frame -> Z.of_nat (cells_size frame) = 704 ->
    presFA AI F (winArmA F) m00 m ->
    0 <= dlen <= 16384 ->
    dinv d -> arm_room d00 -> mf K d00 d -> 0 <= K <= 50 -> d_pc d <= d_fe d ->
    ZcStmtA.zc_postA AI ra (wz (ac_s1 F)) gp (wz RATP_A) s0 (wz (ac_s1 F)) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      (ac_L F) RNG d s (ac_lb F ++ LA) LBL (ac_fk F) m (ac_lo F) (A2 + 16) dlen (ac_fr F + 32) 0
      rcv out dlen' 0 d' s' RNG' ms' ->
    exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR1 : bvmap 5 word) (fc1 : bv 32)
           (m1 : mem) (errv1 : word),
      ms' = MS (mkR ra (wz (ac_s1 F)) gp (wz RATP_A) t0' t1' t2' s0 (wz (ac_s1 F)) (wz rcv) a1' a2' a3' a4' a5' a6' a7'
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
               FR1 (ret_pc ra) fc1 None m1 (seg_rom psegs)
      /\ frm0 fc1
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
      /\ MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG' d' s' m1 c LA LBL errv1
      /\ rw_cells psegs m1 (ac_s1 F) frame
      /\ presFA AI F (winArmA F) m00 m1
      /\ (forall cl bA bn x, In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cl) bA bn) (ac_fk F) ->
            bA <= x < bA + bn -> ~ (ac_fr F + 32 <= x < ac_fr F + 40) -> rk1 m m1 x)
      /\ (forall cl bA bn a', In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cl) bA bn) (ac_fk F) ->
            bA <= a' < bA + bn -> rk1 m m1 (shadow_of a'))
      /\ rw_cells psegs m1 (ac_fr F + 32) [C8 (wz (zlength out))]
      /\ rw_cells psegs m1 AddrA.d_sc_out [C8 (wz (A2 + 16))]
      /\ bytes_at psegs m1 (A2 + 16) (to_bytes out)
      /\ zlength out <= dlen /\ Forall (fun b => 0 <= b < 256) out /\ -2^31 <= rcv < 2^31 /\ dlen' = zlength out
      /\ dinv d' /\ mf (K + 5) d00 d' /\ d_out_bytes d' + 478 < 2^63
      /\ d_prog d' = d_prog d /\ d_pc d' = d_pc d /\ d_fe d' = d_fe d.
  Proof.
    intros F RNG RNG' m00 m d00 d d' s s' c LA LBL errv dlen K LA0 p1 p2 p3 p4 A1 A2 A3 A4 frame
           ra gp s0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rcv out dlen' ms'
           AOK ESP MO ELA FRC FSZ PR0 DLR DI ROOM MF K0 PCFE PO.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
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
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.MState.unsigned_lit in ST1, ZP by (unfold ARM_STACK_A in *; lia).
    assert (HP1' : AHEAPa (ac_L F) RNG' (psa_m s') (LBa F LA LBL) m1) by (rewrite <- app_assoc in HP1; exact HP1).
    assert (ZP' : forall a, 0 <= a < 2^64 ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) (ac_s1 F) a ->
              ~ A1_zcloseA.zcX1 (A2 + 16) dlen (ac_fr F + 32) 8 a -> rk1 m m1 a).
    { intros a Ha HC NX. unfold rk1. apply ZP; [exact Ha| rewrite <- app_assoc; exact HC|].
      intros Xa. apply NX. unfold ZcStmtA.zcXA in Xa. unfold A1_zcloseA.zcX1.
      destruct Xa as [X|[X|[[X _]|[X|X]]]]; [left; exact X| right; left; exact X| exfalso; exact (X eq_refl)
                                            | right; right; left; exact X| right; right; right; exact X]. }
    destruct (zkeepsA F RNG s m m1 LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 dlen AOK ESP HP ELA DLR ZP')
      as (KS & KF & KFS & KI & KB & K2).
    (* ---- the D-state ---- *)
    destruct (dpost_zcA d00 d d' K DI ROOM MF K0 PCFE ED1 AN1) as (DI1 & MF1 & OB1).
    assert (E1 : d_h d' = d_h d /\ d_t d' = d_t d /\ d_blocks d' = d_blocks d /\ d_arena d' = d_arena d
                 /\ d_prog d' = d_prog d /\ d_cfg d' = d_cfg d /\ d_pc d' = d_pc d /\ d_fe d' = d_fe d)
      by (rewrite ED1; repeat split; reflexivity).
    destruct E1 as (Eh1 & Et1 & Eb1 & Ea1 & Ep1 & Ec1 & Epc1 & Efe1).
    (* ---- the opened invariant after the call ---- *)
    assert (LR1 : LIB m1 d' (pws c) LA LBL)
      by exact (lib_zcA F RNG RNG' s s' m m1 d d' (pws c) LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 dlen AOK ESP HP HP1'
                  ELA DLR ZP' LR (arena_chain_blocks_ofA _ _ _ _ CH) Eh1 Et1 Eb1 Ea1).
    assert (SCR1 : scratch_okA m1 d' LA)
      by exact (scr_zcA F RNG s m m1 d d' LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 dlen out junk' AOK ESP HP ELA DLR ZP'
                  SCR Et1 OL DST1).
    assert (TL2 : In (p2, A2, 16400) (scr_tailA LA)).
    { unfold scr_tailA. rewrite ELA, length_app. cbn [length].
      replace (length LA0 + 4 - 3)%nat with (S (length LA0)) by lia.
      rewrite skipn_app, skipn_all2 by lia. replace (S (length LA0) - length LA0)%nat with 1%nat by lia. cbn. tauto. }
    assert (MO1 : MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG' d' s' m1 c LA LBL errv1).
    { eapply (A1_zcloseA.minvc_close_zcA_fpk LIB LibRepA.hpA AI glob_shzA GS_ACI ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF
                ACI_SSP ACI_BUFH ACI_RSEG LIB F RNG RNG' d d' s s' m m1 c LA LBL errv errv1 (ac_s1 F) (A2 + 16) dlen
                (ac_fr F + 32) 8 (p2, A2, 16400));
        [ exact AOKs | exact MO | unfold ARM_STACK_A in *; lia | lia | exact FPLE1 | exact ZP' | exact TL2
        | unfold ab3_addr; cbn; lia | unfold ab3_addr, ab3_size; cbn; lia
        | unfold A_FK_LOC; lia | rewrite VE; lia
        | exact HP1' | exact SO1 | exact AEF1 | exact MI1 | exact RT1 | exact ST1 | exact ERR1 | exact SCR1
        | rewrite ED1; exact REL | exact (di_wf _ DI1) | exact Ea1 | exact Ep1 | exact Ec1 | exact LR1 ]. }
    (* ---- what the tail reads, at m1 ---- *)
    assert (FRC1 : rw_cells psegs m1 (ac_s1 F) frame).
    { apply (cells_rk1 m m1 _ _ FRC). rewrite FSZ. intros x Hx. apply KS. unfold ARM_STACK_A in *. lia. }
    assert (PR1 : presFA AI F (winArmA F) m00 m1).
    { eapply (A_hsiteA.presFA_transA AI F); [exact PR0|].
      exact (presF_zcA F RNG RNG' s s' m m1 LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 dlen AOK ESP HP HP1' ELA DLR ZP'). }
    destruct (scr_outA m d LA LA0 p1 p2 p3 p4 A1 A2 A3 A4 SCR ELA) as (SCO & _ & _).
    assert (SCO1 : rw_cells psegs m1 AddrA.d_sc_out [C8 (wz (A2 + 16))]).
    { apply (cells_rk1 m m1 _ _ SCO). intros x Hx. cbn [cells_size csize] in Hx.
      apply KI; [unfold A_DSLC_LO, A_DSLC_HI; lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK; lia]. }
    assert (OUT1 : bytes_at psegs m1 (A2 + 16) (to_bytes out)).
    { pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m1 (A2 + 16)
                           [CB (length out) (to_bytes out)] [CB (Z.to_nat (dlen - zlength out)) junk']) DST1) as [D1 _].
      destruct D1 as [[_ B] _]. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B. }
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR1, fc1, m1, errv1.
    split; [reflexivity|]. split; [exact FRM1|]. split; [exact FPLE1|]. split; [exact MO1|]. split; [exact FRC1|].
    split; [exact PR1|]. split; [exact KF|]. split; [exact KFS|]. split; [exact DLC1|]. split; [exact SCO1|].
    split; [exact OUT1|]. split; [exact OL|]. split; [exact OB|]. split; [exact RCR|]. split; [reflexivity|].
    split; [exact DI1|]. split; [exact MF1|]. split; [exact OB1|].
    split; [exact Ep1|]. split; [exact Epc1| exact Efe1].
  Qed.

  (* ===================================================================== *)
  (** r4 (ADDED): the walk through the call                                 *)
  (* ===================================================================== *)
  Hypothesis GS_TT : forall L RNG st LB m, AHEAPa L RNG st LB m -> glob_shzA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.TreesApiF6a.trees_tab_shz m.
  Hypothesis GS_CK : forall m, glob_shzA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 m.
  (** unit-d's compress2 / compress contracts *)
  Hypothesis ZCL : ZcStmtA.zc_libDA AI RESV INF_IMG.

  (** THE CALL OF ARM 1, FROM THE HEAD's CALL POINT TO THE NOTE's ENTRY (CPS): A1_segA.a1A_c2 / a1A_c (the arguments
      and the jal), compress2 / compress through [ZCL] (the call site's zc_preA and zc_cbufsA from the opened
      invariant), [a1A_callpostA], A1_segA.a1A_rc2 / a1A_rc. The continuation is at + 0x4560 (the note) with
      s4 = rc, s3 = the level - 1 (compress2) or - 1 (compress), every fact of [a1A_callpostA], and the model's tail *)
  Lemma a1A_callwalkA : forall (F : actxA) (RNG : footprint) (m00 m : mem) (d00 d : DS) (s : PStateA) (c : vmc)
      (LA LBL : list ablk3) (errv : word) (f2 : bool) (lv : N) (dlen K : Z) (inb : list Z)
      (LA0 : list ablk3) (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z) (frame : list cell)
      Q (FR : bvmap 5 word) (fc : bv 32)
      (y1 gp s0 x5 x6 x7 x11 x13 x14 x15 x16 x17 x20 x21 x24 x25 x27 x28 x29 x30 x31 : word),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG ->
    MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG d s m c LA LBL errv ->
    LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ->
    rw_cells psegs m (ac_s1 F) frame -> Z.of_nat (cells_size frame) = 704 ->
    rw_cells psegs m (ac_s1 F + 208) [C8 (wz (ac_fr F + 32))] ->
    presFA AI F (winArmA F) m00 m ->
    bytes_at psegs m (A1 + 16) (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb <= 8192 ->
    0 <= dlen <= 16384 -> (lv < 11)%N ->
    rw_cells psegs m (ac_fr F + 32) [C8 (wz dlen)] ->
    rw_cells psegs m (Z.shiftr (ac_fr F) 3 + SHB + 4) [C1 (Z_to_bv 8 0)] ->
    wr_at psegs m (shadow_of (ac_fr F)) 4 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m (shadow_of (ac_fr F) + 4) 8 ->
    dinv d -> arm_room d00 -> mf K d00 d -> 0 <= K <= 50 -> d_pc d <= d_fe d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 2 ->
    frm0 fc ->
    (forall (rcv : Z) (out : list Z) (d' : DS) (s' : PStateA) (RNG' : footprint) (m1 : mem) (errv1 : word)
            (FR1 : bvmap 5 word) (fc1 : bv 32) (z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
       frm0 fc1 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG' ->
       MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG' d' s' m1 c LA LBL errv1 ->
       rw_cells psegs m1 (ac_s1 F) frame ->
       presFA AI F (winArmA F) m00 m1 ->
       (forall cl bA bn x, In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cl) bA bn) (ac_fk F) ->
          bA <= x < bA + bn -> ~ (ac_fr F + 32 <= x < ac_fr F + 40) -> rk1 m m1 x) ->
       (forall cl bA bn a', In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cl) bA bn) (ac_fk F) ->
          bA <= a' < bA + bn -> rk1 m m1 (shadow_of a')) ->
       rw_cells psegs m1 (ac_fr F + 32) [C8 (wz (zlength out))] ->
       rw_cells psegs m1 AddrA.d_sc_out [C8 (wz (A2 + 16))] ->
       bytes_at psegs m1 (A2 + 16) (to_bytes out) ->
       zlength out <= dlen -> Forall (fun b => 0 <= b < 256) out -> -2^31 <= rcv < 2^31 ->
       dinv d' -> mf (K + 5) d00 d' -> d_out_bytes d' + 478 < 2^63 ->
       d_prog d' = d_prog d -> d_pc d' = d_pc d -> d_fe d' = d_fe d ->
       implMDA RNG' (A1_modelA.a1A_tailM RESV (if f2 then -1 + Z.of_N lv else Z_DEFAULT_COMPRESSION) (zlength inb) rcv out
                       (zlength out) d') s' Q
         (MS (mkR (wz (if f2 then A1_segA.A_A1_RET_C2 else A1_segA.A_A1_RET_C)) (wz (ac_s1 F)) gp (wz RATP_A) z5 z6 z7 s0
                  (wz (ac_s1 F)) (wz rcv) z11 z12 z13 z14 z15 z16 z17
                  (wz (zlength inb)) (wz (if f2 then -1 + Z.of_N lv else -1)) (wz rcv) x21 (wz SHB)
                  (wz (Z.shiftr (ac_fr F) 3 + SHB)) x24 x25 (wz (V_A F)) x27 z28 z29 z30 z31)
             FR1 (wz A1_segA.A_A1_NOTE) fc1 None m1 (seg_rom psegs))) ->
    implMDA RNG (A1_modelA.a1A_callM RESV f2 lv dlen inb d) s Q
      (MS (mkR y1 (wz (ac_s1 F)) gp (wz RATP_A) x5 x6 x7 s0 (wz (ac_s1 F)) (wz (A2 + 16)) x11 (wz (A1 + 16)) x13 x14
               x15 x16 x17
               (wz (zlength inb)) (wz (-1 + Z.of_N lv)) x20 x21 (wz SHB)
               (wz (Z.shiftr (ac_fr F) 3 + SHB)) x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz (if f2 then A1_segA.A_A1_C2 else A1_segA.A_A1_C)) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m00 m d00 d s c LA LBL errv f2 lv dlen K inb LA0 p1 p2 p3 p4 A1 A2 A3 A4 frame Q FR fc
           y1 gp s0 x5 x6 x7 x11 x13 x14 x15 x16 x17 x20 x21 x24 x25 x27 x28 x29 x30 x31
           AOK ESP FP MO ELA FRC FSZ C192 PR0 INB INR INL DLR LV DL SH HW4 MAP8 DI ROOM MF K0 PCFE ARS SM2 FRM KC.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB0 & TOP & _).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn. unfold ARM_STACK_A in ALS.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RTC & SZS & SW & SZV & GLOB & VH & PEN).
    fold (LBa F LA LBL) in HP.
    destruct (scr_outA m d LA LA0 p1 p2 p3 p4 A1 A2 A3 A4 SCR ELA) as (COUT & CIN & j2 & J2).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookF.rw_cells_split_CBA m (A2 + 16) 16384 (Z.to_nat dlen) j2
                (dln16A dlen DLR) J2) as [J2a _].
    assert (TK : d_alloc_n d + ZcStmtA.ZC_TICKS_A < 2^31) by exact (room_zcA d00 d K ROOM MF (proj2 K0)).
    assert (DCFG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.DeflPremA.dcfg_okA m).
    { split.
      - intros i Hi. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ m HP i Hi).
      - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.GlobRelroA.cfg_shz_artA m
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_rtcells AI _ _ _ _ m HP)). }
    pose proof (a1A_cbufsA F RNG d s m c LA LBL errv LA0 p1 p2 p3 p4 A1 A2 A3 A4 (firstn (Z.to_nat dlen) j2) inb dlen
                  AOK ESP FP MO ELA INB INR INL J2a DLR DL SH HW4 MAP8) as CB.
    assert (S0 : 0 <= ac_s1 F) by lia.
    assert (S1H : ac_s1 F + 704 <= 2 ^ 47) by lia.
    assert (R192 : rng RNG (ac_s1 F + 208) 8)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]).
    apply A_zallocA.implMDA_prefix.
    destruct f2; cbv beta iota.
    - (* ======== compress2(sc_out, &dlen, sc_in, n, level) ======== *)
      eapply (A1_segA.a1A_c2 FR fc (ac_s1 F) (V_A F) (ac_fr F) _ RNG m (wz (zlength inb)) (wz (-1 + Z.of_N lv)));
        [exact S0| exact S1H| exact C192| exact R192|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      unfold A1_modelA.a1A_callM. apply A_hsiteA.implMDA_bindD_cps. cbv beta iota.
      change (wz AddrA.f_compress2) with (wz ZcStmtA.A_COMPRESS2).
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono RNG _ s _).
      { eapply (ZcStmtA.zc_compress2A _ _ _ ZCL (ac_L F) RNG d s (ac_lb F ++ LA) LBL (ac_fk F) m
                  (wz A1_segA.A_A1_RET_C2) (wz (ac_s1 F)) gp (wz RATP_A) x5 x6 x7 s0
                  (wz (ac_s1 F)) x15 x16 x17 (wz (zlength inb)) (wz (-1 + Z.of_N lv)) x20 x21 (wz SHB)
                  (wz (Z.shiftr (ac_fr F) 3 + SHB)) x24 x25 (wz (V_A F)) x27
                  x28 x29 x30 x31 FR fc (ac_lo F) (A2 + 16) (ac_fr F + 32) (A1 + 16) dlen (-1 + Z.of_N lv) inb
                  (firstn (Z.to_nat dlen) j2));
          [ exact (a1A_preA F RNG d s m c LA LBL errv (wz A1_segA.A_A1_RET_C2) fc AOK ESP FP MO ARS SM2 TK DI
                     ltac:(unfold A1_segA.A_A1_RET_C2; vm_compute; reflexivity) FRM)
          | exact (GS_TT _ _ _ _ m HP GLOB) | exact DCFG | exact (GS_CK m GLOB) | exact CB | lia ]. }
      intros [[[rcv out] dlen'] d'] s' RNG' ms' PO. cbv beta iota delta [fst snd] in PO |- *.
      destruct (a1A_callpostA F RNG RNG' m00 m d00 d d' s s' c LA LBL errv dlen K LA0 p1 p2 p3 p4 A1 A2 A3 A4 frame
                  _ _ _ _ _ _ _ _ _ _ _ _ _ rcv out dlen' ms'
                  AOK ESP MO ELA FRC FSZ PR0 DLR DI ROOM MF K0 PCFE PO)
        as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR1 & fc1 & m1 & errv1
            & -> & FRM1 & FPK1 & MO1 & FRC1 & PR1 & KF & KFS & DLC1 & SCO1 & OUT1 & OL & OB & RCR & -> & DI1 & MF1
            & OB1 & Ep1 & Epc1 & Efe1).
      apply A_zallocA.implMDA_prefix.
      eapply (A1_segA.a1A_rc2 FR1 fc1 (ac_s1 F) (V_A F) (ac_fr F) _ RNG' m1 (wz rcv)).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      eapply KC; eassumption.
    - (* ======== compress(sc_out, &dlen, sc_in, n) ======== *)
      eapply (A1_segA.a1A_c FR fc (ac_s1 F) (V_A F) (ac_fr F) _ RNG m (wz (zlength inb)));
        [exact S0| exact S1H| exact C192| exact R192|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      unfold A1_modelA.a1A_callM. apply A_hsiteA.implMDA_bindD_cps. cbv beta iota.
      change (wz AddrA.f_compress) with (wz ZcStmtA.A_COMPRESS).
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono RNG _ s _).
      { eapply (ZcStmtA.zc_compressA _ _ _ ZCL (ac_L F) RNG d s (ac_lb F ++ LA) LBL (ac_fk F) m
                  (wz A1_segA.A_A1_RET_C) (wz (ac_s1 F)) gp (wz RATP_A) x5 x6 x7 s0
                  (wz (ac_s1 F)) x14 x15 x16 x17 (wz (zlength inb)) (wz (-1 + Z.of_N lv)) x20 x21 (wz SHB)
                  (wz (Z.shiftr (ac_fr F) 3 + SHB)) x24 x25 (wz (V_A F)) x27
                  x28 x29 x30 x31 FR fc (ac_lo F) (A2 + 16) (ac_fr F + 32) (A1 + 16) dlen inb (firstn (Z.to_nat dlen) j2));
          [ exact (a1A_preA F RNG d s m c LA LBL errv (wz A1_segA.A_A1_RET_C) fc AOK ESP FP MO ARS SM2 TK DI
                     ltac:(unfold A1_segA.A_A1_RET_C; vm_compute; reflexivity) FRM)
          | exact (GS_TT _ _ _ _ m HP GLOB) | exact DCFG | exact (GS_CK m GLOB) | exact CB ]. }
      intros [[[rcv out] dlen'] d'] s' RNG' ms' PO. cbv beta iota delta [fst snd] in PO |- *.
      destruct (a1A_callpostA F RNG RNG' m00 m d00 d d' s s' c LA LBL errv dlen K LA0 p1 p2 p3 p4 A1 A2 A3 A4 frame
                  _ _ _ _ _ _ _ _ _ _ _ _ _ rcv out dlen' ms'
                  AOK ESP MO ELA FRC FSZ PR0 DLR DI ROOM MF K0 PCFE PO)
        as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR1 & fc1 & m1 & errv1
            & -> & FRM1 & FPK1 & MO1 & FRC1 & PR1 & KF & KFS & DLC1 & SCO1 & OUT1 & OL & OB & RCR & -> & DI1 & MF1
            & OB1 & Ep1 & Epc1 & Efe1).
      apply A_zallocA.implMDA_prefix.
      eapply (A1_segA.a1A_rc FR1 fc1 (ac_s1 F) (V_A F) (ac_fr F) _ RNG' m1 (wz rcv)).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      eapply KC; eassumption.
  Qed.
End A1CallA.
