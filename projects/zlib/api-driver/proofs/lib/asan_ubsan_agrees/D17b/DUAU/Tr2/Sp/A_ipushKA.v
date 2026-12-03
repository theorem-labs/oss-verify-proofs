(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(*                      (                   ;                   ): D17b/DUAU/Tr2/Sp/A_ipushKA.v, the AU A_ipushKA =
   ax20A_stage ONLY (stage_bytes(V, sc_in, 8192, K_ZBUF) at the allocation-phase invariant, no new block), STATEMENT
   UNCHANGED but for the names: the Section hypothesis STAGE is typed by the published r2 site Sites.stage_siteAo_r2
   (         ; A_STAGE, STAGE_STACK_A from it). DROPPED: ax20A_choice (the r2 AU arm 20 calls dsl_u8 three times; A1_axA's
   ax8A_u8cM covers it) and ax20A_bnd (the r2 AU image has no dsl_bounded function: two dsl_u8 calls and an inline mod).
   Proof change: ax8A's arm-level preservation (winArmA in the AU A8_axA) composed through A8_axA.presFA_armA_of_VA. *)
(*                             (      ): over                                                                4 border Require(s) re-pointed at the twin's D17b/ texts, 5 line(s) changed; nothing else differs *)
(* b6 DRAFT, UNBUILT: both twin of                    (template md5         ); made by                         *)
(*         (ASan arm 20 [inf_push], r0           ): arm 20's kit over mmap-port's allocation-phase invariant
   (A8_axA.ax8A, with no new block: pre = []): [ax20A_choice], dsl_choice 5 by the inlined dsl_u8 (A_tr_20A.a20A_u8,
   A8_axA.ax8A_u8_close, as A8_axA.ax8A_u8a for arm 8); [ax20A_stage], stage_bytes(V, sc_in, 8192, K_ZBUF) at the
   invariant (       's stage site A_stageSo, a Section hypothesis; the invariant re-closed over its writes: V's two
   cells, sc_in's payload (a scratch interval), the site's stack); [ax20A_bnd], A_hdrKA.ax18A_bnd with the call's
   writes (V's pc cell, the callee's 16 bytes) also given to the continuation, which carries the staged bytes across. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpVm. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_u16. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_bounded.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A8_lemA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import A8_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A8_axA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmReadA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmKit25A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_csiteA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require stage_siteAo_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFpZone.
Local Coercion OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le >-> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le.
Local Notation wz z := (Z_to_bv 64 z).

Section P20K.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  (**        's stage site *)
  Hypothesis STAGE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.stage_siteAo_r2_stmt librep hp AI glob_shzA.

  (** stage_bytes(V, sc_in, 8192, K_ZBUF) at the invariant (no new block): the site's post, the invariant re-closed *)
  Lemma ax20A_stage : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d : DS) s m c errv (DI : Z)
      {B} (k : list Z -> MD PStateA aptrA zt zobj B) Q (FR : bvmap 5 word) (fc : bv 32)
      (ra x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    ax8A librep hp AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c [] errv ->
    actx_siteA F -> fpA F RNG -> 0 < zlength (d_prog d) -> 0 <= K ->
    rw_cells psegs m AddrAU.d_sc_in [C8 (wz DI)] -> 0 <= DI -> DI + 8192 <= ATOP -> scr_ivsA LA2 [(DI, DI + 8192)] ->
    ac_sp F - ARM_STACK_A + 4096 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.STAGE_STACK_A <= sp -> sp mod 16 = 0 -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
    (forall (inb : list Z) (d' : DS) (RNG' : footprint) (m' : mem) (c' : vmc)
            (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG' ->
       ax8A librep hp AI glob_shzA F RNG' m0 d0 d2 LA2 LBL ps sp frame K d' s m' c' [] errv ->
       mv_h c' = mv_h c -> mv_arena c' = mv_arena c -> A_hsiteA.dkeepA d d' ->
       zlength inb <= 8192 -> Forall (fun b => 0 <= b < 256) inb -> bytes_at psegs m' DI (to_bytes inb) -> frm0 fc' ->
       implMDA RNG' (k inb d') s Q
         (MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 (wz (zlength inb)) a1 a2 a3 a4 a5 a6 a7
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
             FR' (ret_pc ra) fc' None m' (seg_rom psegs))) ->
    implMDA RNG (bindD (stageD (St:=PStateA) (ptr:=aptrA) SC_IN K_ZBUF) k d) s Q
      (MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) (wz DI) (wz 8192) (wz 2) x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.A_STAGE) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c errv DI B k Q FR fc
           ra x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           AX AOK FP PLP K0 CIN DI0 DIT SIN SPW SP16 RA2 FC KC.
    pose proof AX as (MO & FRM & FSZ & SPL4 & PR0 & EH & ET & EB & EA & MF & DIV & PWS & LR2 & ABO2).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F ([] ++ LA2) LBL) in HP. cbn [app] in HP, MO0.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.STAGE_STACK_A in *.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FRB.
    assert (VT : V_A F + VSIZE <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FKk.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKk.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKk.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
    (* ==== the site ==== *)
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { exact (STAGE F RNG d s m c LA2 LBL errv 0%nat DI K_ZBUF sp ra x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                   x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK FP MO0 DIV PLP ltac:(lia) CIN ltac:(lia) (or_intror eq_refl)
                   ltac:(unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.STAGE_STACK_A; lia) ltac:(lia) SP16 RA2 FC). }
    cbv beta. intros [inb d'] s' RNG' ms' (FPLE & -> & PO).
    destruct PO as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m' & c' & -> & FC' & MO'
                    & MH & MA & DK & MF' & DI' & LEN & BY & DB & PR & MU & WM).
    cbn [fst snd].
    pose proof DK as (KP & KC' & KF & KH & KT & KA & KB & _).
    match type of MU with munch ?W _ _ => set (W0 := W) in MU end.
    assert (EW : W0 = [(V_A F + 16, V_A F + 24); (V_A F + 168, V_A F + 176); (DI, DI + 8192); (sp - (48 + 4096), sp)])
      by (subst W0; reflexivity).
    clearbody W0. subst W0.
    assert (WA : warmA F [(V_A F + 16, V_A F + 24); (V_A F + 168, V_A F + 176); (DI, DI + 8192); (sp - (48 + 4096), sp)]
                   [(DI, DI + 8192)]).
    { apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|]. apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|].
      apply warmA_cons_scr; [left; reflexivity|]. apply warmA_cons_stk; [lia| lia|]. apply warmA_nil. }
    eapply KC; [exact FPLE| | exact MH| exact MA| exact DK| exact LEN| exact BY| exact DB| exact FC'].
    (* ==== the invariant at the new state ==== *)
    split; [exact MO'|]. split.
    { eapply rw_cells_transport; [exact FRM| exact MU| exact WM|]. cbn [disjoint_from].
      unfold VSIZE in *. repeat split; lia. }
    split; [exact FSZ|]. split; [exact SPL4|].
    split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR0| apply presFA_armA_of_VA; exact PR]. }
    split; [rewrite KH; exact EH|]. split; [rewrite KT; exact ET|]. split; [rewrite KB; exact EB|].
    split; [rewrite KA; exact EA|].
    split; [replace K with (K + 0) by lia; eapply mfA_trans; [exact MF| exact MF'| lia| lia]|].
    split; [exact DI'|]. split; [unfold pws; rewrite MH; exact PWS|].
    split; [| exact ABO2].
    eapply (librep_frame_armA librep AI LR_FRAME F RNG _ [(DI, DI + 8192)] s LA2 LBL m m'); try eassumption.
  Qed.
End P20K.
