(*                      (api r2         , ASan pin         , lps         ; row A_A01): THE HEAD OF ARM 1 on the r2 ASan
   target_run, ported from           's e12 base of the 11-15                              (      ): the same six
   pieces over my r2 A1_segA, with r2's registers (s6 = SHB, s8 = rc, s10 = V; 11-15: s8, s6, s11), the scratch
   pointers through the frame words 488 / 472 (AddrA.p_target_run__514 / __51c), &dlen in the word 208 (11-15 464 /
   448 / 192), and r2's actx_okA (SMF3 after VFK; SMF0 / SMF32 / ATR after VAB). The 11-15 header follows. *)
(*        (                ),            / 15 (G2, the ASan ORIGINAL image; arm 1 [compress]): Orig/DUA/Sp/A1_headA.v,
   DRAFT r6, A        NOT THE ROW OWNER's EDITION; UNREAD (the owner tool names            for this rel; arm 1 on the
   original is       's by             's split). Nothing here is called proved: a build in my trial tree.
   THE HEAD OF ARM 1 for the original, where dsl_step is inlined in target_run. A NEW text: the patched
                   walks dsl_step's entry and its own fake frame and has no twin.
   It steps NO instruction: the machine pieces are Orig/DUA/Sp/A1_segA's segments; the phase invariant is the kit's
   [axLA] (A_inlrdS: the contract's window, the locals and V), at sp := ac_s1 F with target_run's frame cells.
   SIX PIECES, each in continuation form (the caller's Q is free):
     [a1A_h_stage]  the arm's entry to compressBound's return: a1A_s1 (destLen's shadow byte := 0 ; the scratch
                    pointers ; the stage call), the shadow store kept by the kit's lw_close, stage_bytes by
                    A26_axA.ax26A_stage re-based at V's window, a1A_s2, compressBound by A_leavesA. r6: its
                    continuation also gets the pointwise keep of the locals and of their shadow bytes but destLen's;
     [a1A_h_flag1]  flag 1 (a1A_f1, a1A_t1; the kit's flag_fill_close / flag_take_close);
     [a1A_h_clamp]  flag 1 = 1: dlen := min(the bound, SC_OUT) (a1A_clamp);
     [a1A_h_u16]    flag 1 = 0: the bounded read as two program bytes (a1A_u16a / b / c; the kit's u8_close);
     [a1A_h_dl]     the store into the destLen local (a1A_dl; the kit's lw_close);
     [a1A_h_lv_f2]  the level byte and flag 2, to the call point (a1A_lv, a1A_f2, a1A_t2).
   r5: over the contract set (ArmStmtA r4): the stage call owes one bullet.
   LOCAL, TO BE REPLACED BY A_inlrdA's next draft: [flag_refill_nbits1], [u8DA_prog1].
   Texts it cites that are not ruled or read yet (RULING-PENDING / UNREAD): A_inlrdS r3, A_inlrdA r3c, A_inllwA r3,
   A_inlrdPA r0, A_leavesA r0, A26_axA r2, A1_segA r2 (all mine). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import A8_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_hsiteS A_hsiteA ArmReadA ArmKit25A A_stageSo A_sitesA A_ksiteA ShadowKitA RelroLawsA A8_axA A26_axA A_inlrdA A_inlrdPA A_inllwA A_leavesA A1_segA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_inlrdV A_inlrdS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require H_flagP.   (* r2: flag_ok's home (dsl_flag_spec_r2, exported) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation dkeepA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.dkeepA.
#[local] Abbreviation cbound := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Deflate.compressBound_m.
Local Notation wz z := (Z_to_bv 64 z).

(* a shadow address against app memory and the stack: open the shift, then linear arithmetic *)
Local Ltac sh8 :=
  rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; unfold SHB, HIGHMEM_LO in *; Z.div_mod_to_equations; lia.

Section Arm1HA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  (* the kit's Section hypotheses (A8_axA's words) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrA.d___stack_chk_guard /\ AddrA.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrA.d_ofl_lock /\ (AddrA.d_stdin__buf + 0x20) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrA.img_lo /\ (AddrA.seg1_lo + 0x1000) <= snd iv.
  (* the stage site (A_stageSo's statement; A26_axA proves its form at the phase invariant from it) *)
  Hypothesis STAGE : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_stageSo.stage_siteAo_stmt librep hp AI glob_shzA.

  (** FROM THE ARM's ENTRY TO compressBound's RETURN. The continuation gets: the phase invariant at the staged
      state, the staged bytes, the unpoisoned shadow byte, the locals' cells kept, and the machine at the return
      of compressBound with a0 = the bound and s2 = the staged count *)
  Lemma a1A_h_stage : forall (F : actxA) (RNG : footprint) (m0 : mem) (d0 d2 : DS) LA2 LBL ps frame K (d : DS) s
      (m : mem) (c : vmc) errv (DI DO : Z) (b4 : byte)
      {B} (k : list Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj B) Q
      (FR : bvmap 5 word) (fc : bv 32)
      (y1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    axLA librep hp AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) frame K d s m c [] errv ->
    actx_siteA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG -> 0 < zlength (d_prog d) -> 0 <= K -> frm0 fc ->
    rw_cells psegs m (ac_s1 F + 488) [C8 (wz AddrA.p_target_run__514)] ->
    rw_cells psegs m (ac_s1 F + 472) [C8 (wz AddrA.p_target_run__51c)] ->
    rw_cells psegs m AddrA.d_sc_in [C8 (wz DI)] -> rw_cells psegs m AddrA.d_sc_out [C8 (wz DO)] ->
    0 < DI -> DI + 8192 <= ATOP -> 0 < DO < 2^64 -> scr_ivsA LA2 [(DI, DI + 8192)] ->
    rw_cells psegs m (shadow_of (ac_fr F) + 4) [C1 b4] ->
    (forall (inb : list Z) (d' : DS) (RNG' : footprint) (m' : mem) (c' : vmc) (FR' : bvmap 5 word) (fc' : bv 32)
            (z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
       fpk (ac_L F) RNG RNG' ->
       axLA librep hp AI glob_shzA F RNG' m0 d0 d2 LA2 LBL ps (ac_s1 F) frame K d' s m' c' [] errv ->
       mv_h c' = mv_h c -> mv_arena c' = mv_arena c -> dkeepA d d' ->
       zlength inb <= 8192 -> Forall (fun b => 0 <= b < 256) inb -> bytes_at psegs m' DI (to_bytes inb) -> frm0 fc' ->
       rw_cells psegs m' (shadow_of (ac_fr F) + 4) [C1 (Z_to_bv 8 0)] ->
       (forall A cs, rw_cells psegs m A cs -> ac_fr F + A_FK_LOC <= A -> A + Z.of_nat (cells_size cs) <= V_A F ->
          rw_cells psegs m' A cs) ->
       (* r6: the locals' cells and the locals' shadow bytes but destLen's own, point by point *)
       (forall a, ac_fr F + 32 <= a < ac_fr F + 480 \/ shadow_of (ac_fr F) + 5 <= a < shadow_of (ac_fr F) + 60 ->
          m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.wa a)) ->
       implMDA RNG' (k inb d') s Q
         (MS (mkR (wz A1_segA.A_A1_RET_CB) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) z5 z6 z7 x8 (wz (ac_s1 F))
                  (wz (cbound (zlength inb))) z11 z12 z13 z14 z15 z16 z17
                  (wz (zlength inb)) x19 x20 x21 x22 (wz (shadow_of (ac_fr F))) (wz 2) x25 (wz (V_A F)) x27
                  z28 z29 z30 z31)
             FR' (ret_pc (wz A1_segA.A_A1_RET_CB)) fc' None m' (seg_rom psegs))) ->
    implMDA RNG (bindD (stageD (St:=PStateA) (ptr:=aptrA) SC_IN K_RAW) k d) s Q
      (MS (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 (wz (shadow_of (ac_fr F))) x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz A1_segA.A_A1_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps frame K d s m c errv DI DO b4 B k Q FR fc
           y1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31
           AX AOK ESP FP PLP K0 FC C464 C448 CIN COUT DI0 DIT DOR SIN SH4 KC.
    assert (LWC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inllwA.lw_close_stmt librep hp AI glob_shzA)
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inllwA.lw_close; assumption).
    assert (AXR : ax_rebase_stmt librep hp AI glob_shzA)
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inlrdA.ax_rebase; assumption).
    assert (AXB : ax_back_stmt librep hp AI glob_shzA)
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inlrdA.ax_back; assumption).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB & _).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    unfold A_V_OFF, A_V_SIZE in VSZ. unfold A_TRF_SIZE in ESP. unfold ARM_STACK_A in ALS.
    assert (VE : V_A F = ac_fr F + 480) by reflexivity.
    assert (LOC32 : A_FK_LOC = 32) by reflexivity.
    pose proof AX as (MO & _).
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _).
    (* from here the fake frame's shadow address is written as the segments write it *)
    change (shadow_of (ac_fr F)) with (Z.shiftr (ac_fr F) 3 + SHB) in *.
    assert (AMB : amem_rng (ac_fr F) 512) by (unfold amem_rng, SHB, HIGHMEM_LO; lia).
    assert (WIN : forall a, winVA F a -> winArmA F a) by (intros a Ha; unfold winVA, winArmA in *; lia).
    assert (S0 : 0 <= ac_s1 F) by lia.
    assert (S1H : ac_s1 F + 704 <= 2 ^ 47) by lia.
    (* ==== a1A_s1: the shadow byte := 0 ; sc_in, sc_out non-NULL ; stage_bytes(V, sc_in, 8192, 1) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (A1_segA.a1A_s1 FR fc (ac_s1 F) (V_A F) (ac_fr F) _ RNG m DI DO b4);
      [ lia | exact DOR | exact AMB | exact S0 | exact S1H | exact MI | exact SH4 | exact C464 | exact C448
      | exact (proj1 CIN) | exact (proj1 COUT)
      | sh8
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFRS| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
      | exact FIMG | ].
    intros m1 MU01 WM01 MI1 SH41.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    (* ---- the invariant after the shadow store (the kit's lw_close) ---- *)
    assert (LP : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inllwA.lw_piecesA F
                   [(Z.shiftr (ac_fr F) 3 + SHB + 4, Z.shiftr (ac_fr F) 3 + SHB + 5)]).
    { constructor; [| constructor]. right. cbn [fst snd]. unfold A_FK_LSH_LO, A_FK_LSH_HI.
      change (shadow_of (ac_fr F)) with (Z.shiftr (ac_fr F) 3 + SHB). lia. }
    destruct (LWC (winArmA F) F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) frame K d s m m1 c [] errv
                  _ (fun a H => H) AX AOK MI1 MU01 WM01 LP) as [AX1 KS1].
    assert (CIN1 : rw_cells psegs m1 AddrA.d_sc_in [C8 (wz DI)]).
    { eapply rw_cells_transport; [exact CIN| exact MU01| exact WM01|]. cbn [disjoint_from cells_size csize].
      split; [left; sh8| exact I]. }
    (* ==== stage_bytes at V's window (A26_axA.ax26A_stage), re-based at m1 ==== *)
    pose proof (AXR (winArmA F) F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) frame K d s m1 c [] errv AX1) as AXV1.
    pose proof AX1 as (_ & _ & _ & _ & PR01 & _).
    change (wz AddrA.f_stage_bytes) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_stageSo.A_STAGE).
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A26_axA.ax26A_stage librep hp AI glob_shzA LR_FRAME STAGE
              F RNG m1 d0 d2 LA2 LBL ps (ac_s1 F) frame K d s m1 c errv DI);
      [ exact AXV1 | lia | exact AOK | exact FP | exact PLP | exact K0 | exact CIN1 | lia | exact DIT | exact SIN
      | unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_stageSo.STAGE_STACK_A; lia
      | clear - A32 ESP; Z.div_mod_to_equations; lia
      | unfold A1_segA.A_A1_RET_STG; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.MState.unsigned_lit by (cbn; lia); reflexivity
      | exact FC |].
    intros inb d3 RNG3 m3 c3 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR3 fc3 FPLE3 AX3 MVH MVA DK INL INB3 BY3 FC3.
    cbv beta zeta.
    pose proof AX3 as (_ & _ & _ & _ & PR13 & _).
    assert (AX3L : axLA librep hp AI glob_shzA F RNG3 m0 d0 d2 LA2 LBL ps (ac_s1 F) frame K d3 s m3 c3 [] errv)
      by exact (AXB (winArmA F) F RNG3 m0 d0 d2 LA2 LBL ps (ac_s1 F) frame K d3 s m1 m3 c3 [] errv WIN PR01 AX3).
    assert (SH43 : rw_cells psegs m3 (Z.shiftr (ac_fr F) 3 + SHB + 4) [C1 (Z_to_bv 8 0)]).
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inllwA.lw_keepVA AI F m1 m3 _ _ AOK PR13 SH41). right.
      change (shadow_of (ac_fr F)) with (Z.shiftr (ac_fr F) 3 + SHB). unfold A_FK_LSH_LO, A_FK_LSH_HI.
      change (Z.of_nat (cells_size [C1 (Z_to_bv 8 0)])) with 1. lia. }
    assert (LK : forall A cs, rw_cells psegs m A cs -> ac_fr F + A_FK_LOC <= A ->
                   A + Z.of_nat (cells_size cs) <= V_A F -> rw_cells psegs m3 A cs).
    { intros A cs H HA HB.
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inllwA.lw_keepVA AI F m1 m3 A cs AOK PR13);
        [| left; split; assumption].
      eapply rw_cells_transport; [exact H| exact MU01| exact WM01|].
      cbn [disjoint_from]. split; [| exact I]. sh8. }
    (* r6: the locals' cells and the locals' shadow bytes but destLen's own, point by point (a1A_s1's one store is
       destLen's shadow byte; the stage site keeps the callers' frames) *)
    assert (KXp : forall a, ac_fr F + 32 <= a < ac_fr F + 480
                            \/ Z.shiftr (ac_fr F) 3 + SHB + 5 <= a < Z.shiftr (ac_fr F) 3 + SHB + 60 ->
                    m3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.wa a)).
    { intros a Ha.
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inllwA.loc_keepVA AI F m1 m3 a AOK PR13)
        by (unfold A_FK_LSH_LO, A_FK_LSH_HI; change (shadow_of (ac_fr F)) with (Z.shiftr (ac_fr F) 3 + SHB); lia).
      rewrite Z.shiftr_div_pow2 in Ha by lia. change (2 ^ 3) with 8 in Ha. apply MU01. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.wa_unsigned by sh8.
      cbn [outside]. split; [| exact I]. sh8. }
    (* ==== a1A_s2 ; compressBound (A_leavesA) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (A1_segA.a1A_s2 FR3 fc3 (ac_s1 F) (V_A F) (ac_fr F) _ RNG3 m3 (wz (zlength inb))).
    change (wz AddrA.f_compressBound) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_leavesA.A_COMPRESSBOUND).
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_leavesA.compressBound_segA _ RNG3 (zlength inb) m3 FR3 fc3);
      [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength in *; lia|].
    intros z11 z12 z13.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    eapply KC; eassumption.
  Qed.

  (* ===================================================================== *)
  (** r1 (ADDED): THE SECOND PIECE, FLAG 1                                  *)
  (* ===================================================================== *)
  #[local] Abbreviation flagDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.flagD.
  #[local] Abbreviation flag_refillA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.flag_refill.

  (** after the refill the reservoir holds a bit. TO BE REPLACED BY A_inlrdA's (its next draft takes it) *)
  Lemma flag_refill_nbits1 : forall d : DS, 0 <= d_nbits d -> 0 < d_nbits (flag_refillA d).
  Proof.
    intros d NB. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.flag_refill,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteS.u8DA.
    destruct (Z.eqb_spec (d_nbits d) 0) as [E|NE]; [| lia].
    destruct (d_fe d <=? d_pc d); destruct d; cbn; lia.
  Qed.

  (** FLAG 1 (dsl_flag inlined in two halves with nothing between them): a1A_f1 (the fill) with the kit's close 7,
      a1A_t1 (the take) with the kit's close 8; the machine premises by A_inlrdPA.rd_mach_ofA. The continuation
      gets the phase invariant after the flag, the two steps' write set (inside V) and the machine at the clamp
      (flag = 1) or at the 16-bit read (flag = 0); a0 (the bound) is kept *)
  Lemma a1A_h_flag1 : forall (F : actxA) (RNG : footprint) (m0 : mem) (d0 d2 : DS) LA2 LBL ps frame K (d : DS) s
      (m : mem) (c : vmc) errv
      {B} (k : bool -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj B) Q
      (FR : bvmap 5 word) (fc : bv 32) (cbw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    axLA librep hp AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) frame K d s m c [] errv ->
    actx_siteA F -> fpA F RNG -> 0 < zlength (d_prog d) -> 0 <= K ->
    (forall (m' : mem) (y12 y13 : word),
       axLA librep hp AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) frame K (snd (flagDA d)) s m'
         (flag_take_vmc (flag_fill_vmc c (to_bytes (d_prog d)))) [] errv ->
       munch [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584)] m m' -> wmono psegs m m' ->
       implMDA RNG (k (fst (flagDA d)) (snd (flagDA d))) s Q
         (MS (mkR y1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 (wz (ac_s1 F)) cbw (wz (mv_nbits (flag_fill_vmc c (to_bytes (d_prog d))) - 1)) y12 y13 x14 x15 x16 x17
                  x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
             FR (wz (if fst (flagDA d) then A1_segA.A_A1_CLAMP else A1_segA.A_A1_U16)) fc None m' (seg_rom psegs))) ->
    implMDA RNG (bindD DslPrimD.dsl_flag k d) s Q
      (MS (mkR y1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 (wz (ac_s1 F)) cbw x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (ret_pc (wz A1_segA.A_A1_RET_CB)) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps frame K d s m c errv B k Q FR fc cbw
           y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31
           AX AOK FP PLP K0 KC.
    assert (FFC : flag_fill_close_stmt librep hp AI glob_shzA)
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inlrdA.flag_fill_close; assumption).
    assert (FTC : flag_take_close_stmt librep hp AI glob_shzA)
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inlrdA.flag_take_close; assumption).
    assert (VE : V_A F = ac_fr F + 480) by reflexivity.
    assert (LOC32 : A_FK_LOC = 32) by reflexivity.
    assert (WIN : forall a, winVA F a -> winArmA F a) by (intros a Ha; unfold winVA, winArmA in *; lia).
    pose proof AX as (MO & _).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inlrdPA.rd_mach_ofA librep hp AI glob_shzA
                F RNG d s m c _ LBL errv AOK FP MO PLP)
      as (V & PB & MI & PRE & PL0 & SZP & RV & RP & FV & FPG & FPS & FOK & VIM).
    pose proof MO as (_ & _ & WF & _).
    pose proof (flag_refill_nbits1 d (proj1 (vw_nbits _ WF))) as NB1.
    assert (FOK1 : 0 <= mv_bits (flag_fill_vmc c (to_bytes (d_prog d))) < 256
                   /\ 1 <= mv_nbits (flag_fill_vmc c (to_bytes (d_prog d))) <= 8).
    { unfold flag_fill_vmc. destruct FOK as [Rb Rn].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp.U_u8.u8_val_range c (to_bytes (d_prog d))) as BR8.
      destruct (Z.eqb_spec (mv_nbits c) 0) as [E|NE]; [cbn [mv_bits mv_nbits set_bits]; lia| lia]. }
    assert (RP1 : rd_piecesA F [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584)]).
    { constructor; [left; cbn [fst snd]; lia|]. constructor; [right; cbn [fst snd]; lia| constructor]. }
    assert (RP2 : rd_piecesA F [(V_A F + 576, V_A F + 584)]).
    { constructor; [right; cbn [fst snd]; lia| constructor]. }
    (* ==== the model: f1 <- dsl_flag = the refill, then the take ==== *)
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG DslPrimD.dsl_flag flagDA);
      [intros st0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.dsl_flag_run|].
    change (flagDA d) with (flag_takeD (flag_refillA d)) in KC |- *.
    (* ==== a1A_f1: the fill ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (A1_segA.a1A_f1 FR fc (ac_s1 F) (V_A F) (ac_fr F) _ RNG m cbw c (to_bytes (d_prog d)));
      [ exact V | exact PB | exact MI | exact PRE | exact PL0 | exact SZP | exact RV | exact RP | exact FV | exact FPG
      | exact FPS | exact FOK | ].
    intros m1 y11 y12 y13 V1 PB1 MI1 SZP1 MU1 WM1.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    destruct (FFC (winArmA F) F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) frame K d s m m1 c [] errv _
                  WIN AX AOK K0 V1 MI1 MU1 WM1 RP1) as [AX1 KS1].
    set (d1 := flag_refillA d) in *.
    set (c1 := flag_fill_vmc c (to_bytes (d_prog d))) in *.
    (* ==== a1A_t1: the take, and the branch on the flag ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (A1_segA.a1A_t1 FR fc (ac_s1 F) (V_A F) (ac_fr F) _ RNG m1 c1);
      [ exact V1 | exact MI1 | exact (proj1 FOK1) | exact (proj2 FOK1) | exact RV | exact FV | | ].
    all: intros m2 y12' y13' BIT V2 MI2 MU2 WM2;
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done;
      destruct (FTC (winArmA F) F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) frame K d1 s m1 m2 c1 [] errv _
                    WIN AX1 AOK K0 NB1 V2 MI2 MU2 WM2 RP2) as (BV & AX2 & KS2);
      destruct (fst (flag_takeD d1)) eqn:EB; try rewrite EB in BV; cbn [Z.b2z] in BV; try (exfalso; lia);
      try rewrite EB in KC; eapply KC; [exact AX2| | intros x Hx; apply WM2, WM1, Hx];
      intros x Hx; rewrite (MU2 x ltac:(cbn [outside] in Hx |- *; tauto)); exact (MU1 x Hx).
  Qed.

  (** FLAG 1 = 1: dlen := min(the bound, SC_OUT): the model's step is a [ret]; a1A_clamp. No invariant is read *)
  Lemma a1A_h_clamp : forall (RNG : footprint) (d : DS) s (m : mem) (cb S1 vA FB : Z)
      {B} (k : Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj B) Q
      (FR : bvmap 5 word) (fc : bv 32)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= cb < 2^64 ->
    (forall (y12 : word),
       implMDA RNG (k (if Z.of_N SC_OUT <? cb then Z.of_N SC_OUT else cb) d) s Q
         (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (if Z.of_N SC_OUT <? cb then Z.of_N SC_OUT else cb))
                  x11 y12 x13 x14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
             FR (wz A1_segA.A_A1_DL) fc None m (seg_rom psegs))) ->
    implMDA RNG (bindD (DslPrimD.ret (if Z.of_N SC_OUT <? cb then Z.of_N SC_OUT else cb)) k d) s Q
      (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz cb) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
          FR (wz A1_segA.A_A1_CLAMP) fc None m (seg_rom psegs)).
  Proof.
    intros RNG d s m cb S1 vA FB B k Q FR fc
           y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 CR KC.
    assert (E : Z.min cb 16384 = (if Z.of_N SC_OUT <? cb then Z.of_N SC_OUT else cb)).
    { change (Z.of_N SC_OUT) with 16384. destruct (Z.ltb_spec 16384 cb); lia. }
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG
             (DslPrimD.ret (if Z.of_N SC_OUT <? cb then Z.of_N SC_OUT else cb))
             (fun d0 : DS => ((if Z.of_N SC_OUT <? cb then Z.of_N SC_OUT else cb), d0)));
      [intros st0; reflexivity|].
    cbv beta. cbn [fst snd].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (A1_segA.a1A_clamp FR fc S1 vA FB _ RNG m cb); [exact CR|].
    intros y12. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. rewrite E. exact (KC y12).
  Qed.

  (** dlen := a0 (the arm's one local, destLen, at ac_fr F + 32, through the frame's slot 192): a1A_dl, kept by the
      kit's lw_close. No model step *)
  Lemma a1A_h_dl : forall (F : actxA) (RNG : footprint) (m0 : mem) (d0 d2 : DS) LA2 LBL ps frame K (d : DS) s
      (m : mem) (c : vmc) errv (lenw : word) (j8 : list byte)
      {B} (k : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj B) Q
      (FR : bvmap 5 word) (fc : bv 32)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    axLA librep hp AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) frame K d s m c [] errv ->
    actx_siteA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG ->
    rw_cells psegs m (ac_s1 F + 208) [C8 (wz (ac_fr F + 32))] -> rw_cells psegs m (ac_fr F + 32) [CB 8 j8] ->
    (forall (m' : mem),
       axLA librep hp AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) frame K d s m' c [] errv ->
       munch [(ac_fr F + 32, ac_fr F + 32 + 8)] m m' -> wmono psegs m m' ->
       rw_cells psegs m' (ac_fr F + 32) [C8 lenw] ->
       implMDA RNG (k d) s Q
         (MS (mkR y1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 (wz (ac_s1 F)) lenw x11 (wz (ac_fr F + 32)) x13 x14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
             FR (wz A1_segA.A_A1_LV) fc None m' (seg_rom psegs))) ->
    implMDA RNG (k d) s Q
      (MS (mkR y1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 (wz (ac_s1 F)) lenw x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz A1_segA.A_A1_DL) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps frame K d s m c errv lenw j8 B k Q FR fc
           y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31
           AX AOK ESP FP C192 CDL KC.
    assert (LWC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inllwA.lw_close_stmt librep hp AI glob_shzA)
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inllwA.lw_close; assumption).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB & _).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    unfold A_V_OFF, A_V_SIZE in VSZ. unfold A_TRF_SIZE in ESP. unfold ARM_STACK_A in ALS.
    assert (VE : V_A F = ac_fr F + 480) by reflexivity.
    assert (LOC32 : A_FK_LOC = 32) by reflexivity.
    pose proof AX as (MO & _).
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _).
    assert (AMB : amem_rng (ac_fr F) 512) by (unfold amem_rng, SHB, HIGHMEM_LO; lia).
    assert (S0 : 0 <= ac_s1 F) by lia.
    assert (S1H : ac_s1 F + 704 <= 2 ^ 47) by lia.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (A1_segA.a1A_dl FR fc (ac_s1 F) (V_A F) (ac_fr F) _ RNG m lenw j8);
      [ exact AMB | exact S0 | exact S1H | exact MI | exact C192 | exact CDL
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFR| lia| lia] | ].
    intros m1 MU1 WM1 MI1 CDL1.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    assert (LP : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inllwA.lw_piecesA F [(ac_fr F + 32, ac_fr F + 32 + 8)]).
    { constructor; [| constructor]. left. cbn [fst snd]. lia. }
    destruct (LWC (winArmA F) F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) frame K d s m m1 c [] errv
                  _ (fun a H => H) AX AOK MI1 MU1 WM1 LP) as [AX1 KS1].
    exact (KC m1 AX1 MU1 WM1 CDL1).
  Qed.

  #[local] Abbreviation u8DAx := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteS.u8DA.
  #[local] Abbreviation boundedDAx := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.boundedDA.
  #[local] Abbreviation u8_pc := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp.U_u8.u8_pc.
  #[local] Abbreviation u8_val := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp.U_u8.u8_val.

  (** a program byte read keeps the program. TO BE REPLACED BY A_inlrdA's (its next draft takes it) *)
  Lemma u8DA_prog1 : forall d : DS, d_prog (snd (u8DAx d)) = d_prog d.
  Proof.
    intros d. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteS.u8DA.
    destruct (d_fe d <=? d_pc d); [reflexivity| destruct d; reflexivity].
  Qed.

  (** FLAG 1 = 0: dlen := dsl_bounded(SC_OUT), inlined as two program bytes and the compiler's mod 16385:
      a1A_u16a, a1A_u16b (each with the kit's close 3, one byte), a1A_u16c (arithmetic only). The model's bounded
      read is the two byte reads and the clamp (ArmKitM1A.boundedDA) *)
  Lemma a1A_h_u16 : forall (F : actxA) (RNG : footprint) (m0 : mem) (d0 d2 : DS) LA2 LBL ps frame K (d : DS) s
      (m : mem) (c : vmc) errv
      {B} (k : Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj B) Q
      (FR : bvmap 5 word) (fc : bv 32)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    axLA librep hp AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) frame K d s m c [] errv ->
    actx_siteA F -> fpA F RNG -> 0 < zlength (d_prog d) -> 0 <= K ->
    (forall (m' : mem) (y12 y13 y14 : word),
       axLA librep hp AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) frame K (snd (boundedDAx SC_OUT d)) s m'
         (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c)))) [] errv ->
       munch [(V_A F + 16, V_A F + 24)] m m' -> wmono psegs m m' ->
       implMDA RNG (k (Z.of_N (fst (boundedDAx SC_OUT d))) (snd (boundedDAx SC_OUT d))) s Q
         (MS (mkR y1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 (wz (ac_s1 F)) (wz (Z.of_N (fst (boundedDAx SC_OUT d))))
                  x11 y12 y13 y14 x15 x16 x17
                  x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
             FR (wz A1_segA.A_A1_DL) fc None m' (seg_rom psegs))) ->
    implMDA RNG (bindD (bindD (DslPrimD.dsl_bounded Lz SC_OUT) (fun b => DslPrimD.ret (Z.of_N b))) k d) s Q
      (MS (mkR y1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz A1_segA.A_A1_U16) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps frame K d s m c errv B k Q FR fc
           y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31
           AX AOK FP PLP K0 KC.
    assert (U8C : u8_close_stmt librep hp AI glob_shzA)
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inlrdA.u8_close; assumption).
    assert (VE : V_A F = ac_fr F + 480) by reflexivity.
    assert (LOC32 : A_FK_LOC = 32) by reflexivity.
    assert (WIN : forall a, winVA F a -> winArmA F a) by (intros a Ha; unfold winVA, winArmA in *; lia).
    pose proof AX as (MO & _).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inlrdPA.rd_mach_ofA librep hp AI glob_shzA
                F RNG d s m c _ LBL errv AOK FP MO PLP)
      as (V & PB & MI & PRE & PL0 & SZP & RV & RP & FV & FPG & FPS & FOK & VIM).
    assert (RP1 : rd_piecesA F [(V_A F + 16, V_A F + 24)]).
    { constructor; [left; cbn [fst snd]; lia| constructor]. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp.U_u8.u8_val_range c (to_bytes (d_prog d))) as BR0.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp.U_u8.u8_val_range (set_pc c (u8_pc c)) (to_bytes (d_prog d)))
      as BR1.
    (* the model's bounded read, as the two byte reads *)
    assert (BE : boundedDAx SC_OUT d
                 = ((Z.to_N (fst (u8DAx d) + 256 * fst (u8DAx (snd (u8DAx d)))) mod 16385)%N,
                    snd (u8DAx (snd (u8DAx d))))).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.boundedDA,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.u16DA.
      destruct (u8DAx d) as [a d1]. cbn [fst snd]. destruct (u8DAx d1) as [b d3]. reflexivity. }
    (* ==== the model: b <- dsl_bounded Lz SC_OUT ;; ret (Z.of_N b) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG
             (DslPrimD.dsl_bounded Lz SC_OUT) (boundedDAx SC_OUT));
      [intros st0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.dsl_bounded_runA|].
    cbv beta.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_retD'.
    (* ==== a1A_u16a: the first byte ==== *)
    eapply (A1_segA.a1A_u16a FR fc (ac_s1 F) (V_A F) (ac_fr F) _ RNG m c (to_bytes (d_prog d)));
      [ exact V | exact PB | exact MI | exact PRE | exact PL0 | exact SZP | exact RV | exact RP | exact FV | exact FPG
      | exact FPS | ].
    intros m1 y10 y14 V1 PB1 MI1 SZP1 MU1 WM1.
    destruct (U8C (winArmA F) F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) frame K d s m m1 c [] errv _
                  WIN AX AOK K0 V1 MI1 MU1 WM1 RP1) as (UV1 & AX1 & KS1).
    pose proof AX1 as (MO1 & _).
    assert (PLP1 : 0 < zlength (d_prog (snd (u8DAx d)))) by (rewrite u8DA_prog1; exact PLP).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inlrdPA.rd_mach_ofA librep hp AI glob_shzA
                F RNG (snd (u8DAx d)) s m1 (set_pc c (u8_pc c)) _ LBL errv AOK FP MO1 PLP1)
      as (Va & PBa & MIa & PREa & PLa & SZPa & RVa & RPa & FVa & FPGa & FPSa & FOKa & VIMa).
    rewrite u8DA_prog1 in PBa, PREa.
    (* ==== a1A_u16b: the second byte ==== *)
    eapply (A1_segA.a1A_u16b FR fc (ac_s1 F) (V_A F) (ac_fr F) _ RNG m1 (wz (u8_val c (to_bytes (d_prog d))))
              (set_pc c (u8_pc c)) (to_bytes (d_prog d)));
      [ exact Va | exact PBa | exact MIa | exact PREa | exact PLa | exact SZPa | exact RVa | exact RPa | exact FVa
      | exact FPGa | exact FPSa | ].
    intros m2 y13 y14' V2 PB2 MI2 SZP2 MU2 WM2.
    destruct (U8C (winArmA F) F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) frame K (snd (u8DAx d)) s m1 m2
                  (set_pc c (u8_pc c)) [] errv _ WIN AX1 AOK K0 V2 MI2 MU2 WM2 RP1) as (UV2 & AX2 & KS2).
    rewrite u8DA_prog1 in UV2.
    (* ==== a1A_u16c: the two bytes mod 16385 ==== *)
    eapply (A1_segA.a1A_u16c FR fc (ac_s1 F) (V_A F) _ RNG m2 (u8_val c (to_bytes (d_prog d)))
              (u8_val (set_pc c (u8_pc c)) (to_bytes (d_prog d)))); [exact BR0| exact BR1|].
    intros y12 y13'.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbv beta. cbn [fst snd].
    assert (VE2 : Z.of_N (Z.to_N (fst (u8DAx d) + 256 * fst (u8DAx (snd (u8DAx d)))) mod 16385)
                  = (u8_val (set_pc c (u8_pc c)) (to_bytes (d_prog d)) * 256 + u8_val c (to_bytes (d_prog d))) mod 16385).
    { rewrite UV1, UV2. rewrite N2Z.inj_mod, Z2N.id by lia. change (Z.of_N 16385) with 16385. f_equal. lia. }
    rewrite BE in KC |- *. cbn [fst snd] in KC |- *. rewrite VE2 in KC |- *.
    eapply KC; [exact AX2| | intros x Hx; apply WM2, WM1, Hx].
    intros x Hx. rewrite (MU2 x Hx). exact (MU1 x Hx).
  Qed.

  #[local] Abbreviation choiceDAx := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA.

  (** THE LEVEL AND FLAG 2, TO THE CALL POINT: lv <- dsl_choice 11 (one inlined byte: a1A_lv with the kit's close 3),
      then dsl_flag: its fill only when the reservoir is empty (a1A_f2 with close 7; else the refill is the identity
      and close 7 is used at the same memory), its take with the two scratch pointers loaded between (a1A_t2 with
      close 8). The frame's slots 464 / 448 are read off the invariant's frame cells by [FSL]; the two image cells
      ride the readers' writes (inside V, above the image). The continuation is at the compress2 call (flag 2 = 1)
      or the compress call (flag 2 = 0): a0 = sc_out, a2 = sc_in, s3 = the level - 1 *)
  Lemma a1A_h_lv_f2 : forall (F : actxA) (RNG : footprint) (m0 : mem) (d0 d2 : DS) LA2 LBL ps frame K (d : DS) s
      (m : mem) (c : vmc) errv (DI DO : Z)
      {B} (k : bool -> N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj B) Q
      (FR : bvmap 5 word) (fc : bv 32)
      (y1 x3 x4 x5 x6 x7 x8 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    axLA librep hp AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) frame K d s m c [] errv ->
    actx_siteA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG -> 0 < zlength (d_prog d) -> 0 <= K ->
    (forall m', rw_cells psegs m' (ac_s1 F) frame ->
       rw_cells psegs m' (ac_s1 F + 488) [C8 (wz AddrA.p_target_run__514)]
       /\ rw_cells psegs m' (ac_s1 F + 472) [C8 (wz AddrA.p_target_run__51c)]) ->
    rw_cells psegs m AddrA.d_sc_in [C8 (wz DI)] -> rw_cells psegs m AddrA.d_sc_out [C8 (wz DO)] ->
    0 < DI < 2^64 -> 0 < DO < 2^64 ->
    (forall (m' : mem) (c' : vmc) (y11 y13 y14 : word),
       axLA librep hp AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) frame K (snd (flagDA (snd (u8DAx d)))) s m'
         c' [] errv ->
       munch [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584)] m m' -> wmono psegs m m' ->
       implMDA RNG (k (fst (flagDA (snd (u8DAx d)))) (Z.to_N (fst (u8DAx d)) mod 11)%N (snd (flagDA (snd (u8DAx d))))) s Q
         (MS (mkR y1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 (wz (ac_s1 F)) (wz DO) y11 (wz DI) y13 y14 x15 x16 x17
                  x18 (wz (Z.of_N (Z.to_N (fst (u8DAx d)) mod 11) + -1)) x20 x20 (wz SHB) x23 x24 x25 (wz (V_A F)) x27
                  x28 x29 x30 x31)
             FR (wz (if fst (flagDA (snd (u8DAx d))) then A1_segA.A_A1_C2 else A1_segA.A_A1_C)) fc None m'
             (seg_rom psegs))) ->
    implMDA RNG (bindD (DslPrimD.dsl_choice 11) (fun lv => bindD DslPrimD.dsl_flag (fun f2 => k f2 lv)) d) s Q
      (MS (mkR y1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 (wz (ac_s1 F)) x10 (wz (mv_nbits c)) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz A1_segA.A_A1_LV) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps frame K d s m c errv DI DO B k Q FR fc
           y1 x3 x4 x5 x6 x7 x8 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31
           AX AOK ESP FP PLP K0 FSL CIN COUT DIR DOR KC.
    assert (U8C : u8_close_stmt librep hp AI glob_shzA)
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inlrdA.u8_close; assumption).
    assert (FFC : flag_fill_close_stmt librep hp AI glob_shzA)
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inlrdA.flag_fill_close; assumption).
    assert (FTC : flag_take_close_stmt librep hp AI glob_shzA)
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inlrdA.flag_take_close; assumption).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV0 & VIM0 & VAB & _).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV0 & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    unfold A_V_OFF, A_V_SIZE in VSZ. unfold A_TRF_SIZE in ESP. unfold ARM_STACK_A in ALS.
    assert (VE : V_A F = ac_fr F + 480) by reflexivity.
    assert (LOC32 : A_FK_LOC = 32) by reflexivity.
    assert (WIN : forall a, winVA F a -> winArmA F a) by (intros a Ha; unfold winVA, winArmA in *; lia).
    assert (S0 : 0 <= ac_s1 F) by lia.
    assert (S1H : ac_s1 F + 704 <= 2 ^ 47) by lia.
    assert (DSI : AddrA.d_sc_in + 8 <= AddrA.img_hi /\ AddrA.d_sc_out + 8 <= AddrA.img_hi)
      by (vm_compute; split; intro X; discriminate X).
    pose proof AX as (MO & _).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inlrdPA.rd_mach_ofA librep hp AI glob_shzA
                F RNG d s m c _ LBL errv AOK FP MO PLP)
      as (V & PB & MI & PRE & PL0 & SZP & RV & RP & FV & FPG & FPS & FOK & VIM).
    set (P := to_bytes (d_prog d)) in *.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp.U_u8.u8_val_range c P) as BR8.
    assert (RP1 : rd_piecesA F [(V_A F + 16, V_A F + 24)]).
    { constructor; [left; cbn [fst snd]; lia| constructor]. }
    assert (RPW : rd_piecesA F [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584)]).
    { constructor; [left; cbn [fst snd]; lia|]. constructor; [right; cbn [fst snd]; lia| constructor]. }
    assert (RP2 : rd_piecesA F [(V_A F + 576, V_A F + 584)]).
    { constructor; [right; cbn [fst snd]; lia| constructor]. }
    (* ==== the model: lv <- dsl_choice 11 ;; f2 <- dsl_flag ==== *)
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG (DslPrimD.dsl_choice 11)
             (choiceDAx 11));
      [intros st0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.dsl_choice_runA|].
    assert (ECH : choiceDAx 11 d = ((Z.to_N (fst (u8DAx d)) mod 11)%N, snd (u8DAx d)))
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA; destruct (u8DAx d); reflexivity).
    rewrite ECH. cbn [fst snd]. cbv beta.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG DslPrimD.dsl_flag flagDA);
      [intros st0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.dsl_flag_run|].
    cbv beta.
    change (flagDA (snd (u8DAx d))) with (flag_takeD (flag_refillA (snd (u8DAx d)))) in KC |- *.
    (* ==== from flag 2's take on (both ways of a1A_lv end here) ==== *)
    assert (T2K : forall (m7 : mem) (z10 z11 z12 z13 z14 : word),
              fst (u8DAx d) = u8_val c P -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sites.dsl_flag_spec_r2.flag_ok (set_pc c (u8_pc c)) -> 0 <= d_nbits (snd (u8DAx d)) ->
              axLA librep hp AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) frame K
                (flag_refillA (snd (u8DAx d))) s m7 (flag_fill_vmc (set_pc c (u8_pc c)) P) [] errv ->
              munch [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584)] m m7 -> wmono psegs m m7 ->
              implMDA RNG (k (fst (flag_takeD (flag_refillA (snd (u8DAx d))))) (Z.to_N (fst (u8DAx d)) mod 11)%N
                             (snd (flag_takeD (flag_refillA (snd (u8DAx d)))))) s Q
                (MS (mkR y1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 (wz (ac_s1 F)) z10 z11 z12 z13 z14 x15 x16 x17
                         x18 (wz (u8_val c P mod 11 + -1)) x20 x21 (wz SHB) x23 x24 x25 (wz (V_A F)) x27
                         x28 x29 x30 x31)
                    FR (wz A1_segA.A_A1_T2) fc None m7 (seg_rom psegs))).
    { intros m7 z10 z11 z12 z13 z14 UV FOKa NBd AX7 MU7 WM7.
      pose proof AX7 as (MO7 & FRM7 & _).
      pose proof MO7 as (V7 & _).
      pose proof MO7 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI7 & _).
      destruct (FSL m7 FRM7) as [C464' C448'].
      pose proof (flag_refill_nbits1 _ NBd) as NB7.
      assert (FOK7 : 0 <= mv_bits (flag_fill_vmc (set_pc c (u8_pc c)) P) < 256
                     /\ 1 <= mv_nbits (flag_fill_vmc (set_pc c (u8_pc c)) P) <= 8).
      { unfold flag_fill_vmc. destruct FOKa as [Rb Rn].
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp.U_u8.u8_val_range (set_pc c (u8_pc c)) P) as BRa.
        destruct (Z.eqb_spec (mv_nbits (set_pc c (u8_pc c))) 0) as [E|NE]; [cbn [mv_bits mv_nbits set_bits]; lia| lia]. }
      assert (CIN7 : rw_cells psegs m7 AddrA.d_sc_in [C8 (wz DI)]).
      { eapply rw_cells_transport; [exact CIN| exact MU7| exact WM7|]. cbn [disjoint_from cells_size csize].
        repeat split; try exact I; lia. }
      assert (COUT7 : rw_cells psegs m7 AddrA.d_sc_out [C8 (wz DO)]).
      { eapply rw_cells_transport; [exact COUT| exact MU7| exact WM7|]. cbn [disjoint_from cells_size csize].
        repeat split; try exact I; lia. }
      assert (LVE : Z.of_N (Z.to_N (fst (u8DAx d)) mod 11) = u8_val c P mod 11).
      { rewrite UV. rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. }
      rewrite <- LVE.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
      eapply (A1_segA.a1A_t2 FR fc (ac_s1 F) (V_A F) (ac_fr F) _ RNG m7 (flag_fill_vmc (set_pc c (u8_pc c)) P) DI DO);
        [ exact V7 | exact MI7 | exact (proj1 FOK7) | exact (proj2 FOK7) | exact RV | exact FV | exact DIR | exact DOR
        | exact S0 | exact S1H | exact C464' | exact C448' | exact (proj1 CIN7) | exact (proj1 COUT7)
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
        | exact FIMG | | ].
      (*           speed (    ): the two continuations (flag 2 = 1, = 0) in one sentence each *)
      1: (intros m8 y11' y13' y14' BIT V8 MI8 MU8 WM8;
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done;
        destruct (FTC (winArmA F) F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) frame K (flag_refillA (snd (u8DAx d))) s m7 m8
                      (flag_fill_vmc (set_pc c (u8_pc c)) P) [] errv _
                      WIN AX7 AOK K0 NB7 V8 MI8 MU8 WM8 RP2) as (BV & AX8 & KS8);
        destruct (fst (flag_takeD (flag_refillA (snd (u8DAx d))))) eqn:EB; try rewrite EB in BV; cbn [Z.b2z] in BV;
        try (exfalso; lia);
        try rewrite EB in KC; eapply KC; [exact AX8| | intros x Hx; apply WM8, WM7, Hx];
        intros x Hx; rewrite (MU8 x ltac:(cbn [outside] in Hx |- *; tauto)); exact (MU7 x Hx)).
      1: (intros m8 y11' y13' y14' BIT V8 MI8 MU8 WM8;
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done;
        destruct (FTC (winArmA F) F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) frame K (flag_refillA (snd (u8DAx d))) s m7 m8
                      (flag_fill_vmc (set_pc c (u8_pc c)) P) [] errv _
                      WIN AX7 AOK K0 NB7 V8 MI8 MU8 WM8 RP2) as (BV & AX8 & KS8);
        destruct (fst (flag_takeD (flag_refillA (snd (u8DAx d))))) eqn:EB; try rewrite EB in BV; cbn [Z.b2z] in BV;
        try (exfalso; lia);
        try rewrite EB in KC; eapply KC; [exact AX8| | intros x Hx; apply WM8, WM7, Hx];
        intros x Hx; rewrite (MU8 x ltac:(cbn [outside] in Hx |- *; tauto)); exact (MU7 x Hx)). }
    (* ==== a1A_lv: the level byte, and the branch on the reservoir's count ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (A1_segA.a1A_lv FR fc (ac_s1 F) (V_A F) (ac_fr F) _ RNG m (mv_nbits c) c P);
      [ exact V | exact PB | exact MI | exact PRE | exact PL0 | exact SZP | exact RV | exact RP | exact FV | exact FPG
      | exact FPS | exact (proj2 FOK) | | ].
    - (* the reservoir is empty: flag 2's fill reads a byte *)
      intros m1 y10 y13 y14 NB0 V1 PB1 MI1 SZP1 MU1 WM1.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      destruct (U8C (winArmA F) F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) frame K d s m m1 c [] errv _
                    WIN AX AOK K0 V1 MI1 MU1 WM1 RP1) as (UV & AX1 & KS1).
      pose proof AX1 as (MO1 & _).
      assert (PLP1 : 0 < zlength (d_prog (snd (u8DAx d)))) by (rewrite u8DA_prog1; exact PLP).
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inlrdPA.rd_mach_ofA librep hp AI glob_shzA
                  F RNG (snd (u8DAx d)) s m1 (set_pc c (u8_pc c)) _ LBL errv AOK FP MO1 PLP1)
        as (Va & PBa & MIa & PREa & PLa & SZPa & RVa & RPa & FVa & FPGa & FPSa & FOKa & VIMa).
      pose proof MO1 as (_ & _ & WF1 & _).
      pose proof (proj1 (vw_nbits _ WF1)) as NBd.
      rewrite u8DA_prog1 in PBa, PREa. fold P in PBa, PREa.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
      eapply (A1_segA.a1A_f2 FR fc (ac_s1 F) (V_A F) (ac_fr F) _ RNG m1 (set_pc c (u8_pc c)) P);
        [ exact Va | exact PBa | exact MIa | exact PREa | exact PLa | exact SZPa | exact RVa | exact RPa | exact FVa
        | exact FPGa | exact FPSa | exact FOKa | exact NB0 | ].
      intros m2 z10 z11 z12 V2 PB2 MI2 SZP2 MU2 WM2.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      unfold P in V2. rewrite <- (u8DA_prog1 d) in V2.
      destruct (FFC (winArmA F) F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) frame K (snd (u8DAx d)) s m1 m2
                    (set_pc c (u8_pc c)) [] errv _ WIN AX1 AOK K0 V2 MI2 MU2 WM2 RPW) as [AX2 KS2].
      rewrite u8DA_prog1 in AX2. fold P in AX2.
      eapply (T2K m2); [exact UV| exact FOKa| exact NBd| exact AX2| | intros x Hx; apply WM2, WM1, Hx].
      intros x Hx. rewrite (MU2 x Hx). apply MU1. cbn [outside] in Hx |- *. tauto.
    - (* the reservoir holds bits: the refill is the identity *)
      intros m1 y10 y12' y13 y14 NBN V1 PB1 MI1 SZP1 MU1 WM1.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      destruct (U8C (winArmA F) F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) frame K d s m m1 c [] errv _
                    WIN AX AOK K0 V1 MI1 MU1 WM1 RP1) as (UV & AX1 & KS1).
      pose proof AX1 as (MO1 & _).
      assert (PLP1 : 0 < zlength (d_prog (snd (u8DAx d)))) by (rewrite u8DA_prog1; exact PLP).
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inlrdPA.rd_mach_ofA librep hp AI glob_shzA
                  F RNG (snd (u8DAx d)) s m1 (set_pc c (u8_pc c)) _ LBL errv AOK FP MO1 PLP1)
        as (Va & PBa & MIa & PREa & PLa & SZPa & RVa & RPa & FVa & FPGa & FPSa & FOKa & VIMa).
      pose proof MO1 as (_ & _ & WF1 & _).
      pose proof (proj1 (vw_nbits _ WF1)) as NBd.
      assert (EQF : flag_fill_vmc (set_pc c (u8_pc c)) (to_bytes (d_prog (snd (u8DAx d)))) = set_pc c (u8_pc c)).
      { unfold flag_fill_vmc. destruct (Z.eqb_spec (mv_nbits (set_pc c (u8_pc c))) 0) as [E|NE];
          [exfalso; apply NBN; exact E| reflexivity]. }
      assert (Vf : VAT psegs m1 (V_A F) (flag_fill_vmc (set_pc c (u8_pc c)) (to_bytes (d_prog (snd (u8DAx d))))))
        by (rewrite EQF; exact Va).
      destruct (FFC (winArmA F) F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) frame K (snd (u8DAx d)) s m1 m1
                    (set_pc c (u8_pc c)) [] errv _ WIN AX1 AOK K0 Vf MIa
                    (munch_refl [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584)] m1) (wmono_refl psegs m1) RPW)
        as [AX2 KS2].
      rewrite u8DA_prog1 in AX2. fold P in AX2.
      eapply (T2K m1); [exact UV| exact FOKa| exact NBd| exact AX2| | exact WM1].
      intros x Hx. apply MU1. cbn [outside] in Hx |- *. tauto.
  Qed.
End Arm1HA.
