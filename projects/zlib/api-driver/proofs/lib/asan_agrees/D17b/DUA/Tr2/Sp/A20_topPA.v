(*                      (row A_A20;    ): the r2 text, from           's e11 base of         D17b/DUA/Sp/A20_topPA.v, over
   my r2 walk                          (        , placed): the part ends at A_tr_20A.A20_ZS = target_run + 0x32a0 (the
   stream cursors' set-up after the three inlined byte reads; 11-15: A20_K3); the frame slots 488 / 472 hold
   p_target_run__514 / __51c (11-15: 464 / 448, __508 / __510); a20A_s2 has the two scratch globals' NULL exits as
   branches (closed here by 0 < DI and 0 < DO) and reads sc_out as an rw cell (the premise is rw_cells; 11-15: ro_cells);
   registers: s6 = SHB, s7 = the shadow of the fake frame's base FB (a20A_s1 / s2 carry it), s10 = V; at A20_ZS s5 = the
   stream, s8 = 2, t0 = n_in, a1 = b0, a2 = b1 * 256, a5 = the third byte % 5. The walk lemmas take F fc S1 vA FB.
   Everything else as the 11-15 text. *)
(*                   (            's lane, the tops of arms 18-21 on the NO-PATCH ASan image): ARM 20 [inf_push]
   OF THE ORIGINAL ASan IMAGE (dsl_step inlined in target_run), THE TOP's FIRST PART: from want_inf's return with a
   stream to target_run + 0x355c (A_tr_20A.A20_K3, after the three inlined byte reads), at the phase invariant with
   no new block (      's A8_axA.ax8A, pre = []; sp = s1 = ac_s1 F, the invariant's frame = target_run's whole frame).
   UNREAD. Nothing is called proved.
   It is       's A10_topPA.p10o_preA (arm 10, the deflate twin) restated for arm 20's segments (      's
   A_tr_20A r9 defe30e6):
     a20A_s2 (the NULL test of the stream, the scratch globals' two tests; stage_bytes' call) and [ax20A_stage]
       (      's /        's A26_axA.ax26A_stage with the kind K_ZBUF, as        's patched A_ipushKA.ax20A_stage;
       the stage site takes either kind);
     dsl_bounded SC_OUT: the two inlined byte reads (a20A_s3a, a20A_s3b) and ONE close,       's
       A_inlrdA.bounded_close (u16_two_u8A20: the record after two byte reads is the record after the 16-bit read);
     dsl_choice 5: the third inlined byte read with % 5 (a20A_s3c) and A_inlrdA.u8_close.
   The continuation takes over at A20_K3 with        's model piece [A_ipushMA.p20A_callM] (hd_get, inflate, the
   re-file, the tail). Generic in librep / hp; Section hypotheses: the kit's laws and the stage site.
   Every proof is closed; nothing is assumed beyond the named Section hypotheses. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import USpVm U_u8 U_u32 H_u16 H_bounded.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import A8_modelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_axA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA A_zallocA A_hsiteS A_hsiteA ArmKitM1A A_stageSo A_tr_20A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require A_ipushMA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_inlrdS A_inlrdA A_inlrdPA.   (*       's kit *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import AFpkTacA.   (*         release path *)
Local Coercion OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le >-> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le.
Local Notation wz z := (Z_to_bv 64 z).

(** two inlined byte reads are the 16-bit read: the value, and the VM record after them (A10_topPA.u16_two_u8A10) *)
Lemma u16_two_u8A20 : forall (c : vmc) (P : list byte),
  u16_val c P = u8_val c P + 256 * u8_val (set_pc c (u8_pc c)) P
  /\ set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c))) = set_pc c (u16_pc c P).
Proof.
  intros c P. unfold u16_val, u16_pc, u16_fun, obyte, u8_val, u8_pc, set_pc. cbn.
  destruct (mv_pc c <? mv_frame_end c) eqn:E1; cbn.
  - destruct (mv_pc c + 1 <? mv_frame_end c) eqn:E2; cbn; split; reflexivity.
  - rewrite ?E1. cbn. split; reflexivity.
Qed.

Section P20P.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable RESV : list (Z * Z).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation AX8 := (ax8A librep hp AI glob_shzA).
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
  (**        's stage site *)
  Hypothesis STAGE : A_stageSo.stage_siteAo_stmt librep hp AI glob_shzA.

  (** stage_bytes(V, sc_in, 8192, K_ZBUF) at the invariant (A26_axA.ax26A_stage's proof with the kind K_ZBUF) *)
  Lemma ax20A_stage : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d : DS) s m c errv (DI : Z)
      {B} (k : list Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj B) Q (FR : bvmap 5 word) (fc : bv 32)
      (ra x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    ax8A librep hp AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c [] errv ->
    actx_siteA F -> fpA F RNG -> 0 < zlength (d_prog d) -> 0 <= K ->
    rw_cells psegs m AddrA.d_sc_in [C8 (wz DI)] -> 0 <= DI -> DI + 8192 <= ATOP -> scr_ivsA LA2 [(DI, DI + 8192)] ->
    ac_sp F - ARM_STACK_A + 4096 + A_stageSo.STAGE_STACK_A <= sp -> sp <= ac_sp F - 32 -> sp mod 16 = 0 ->
    bv_unsigned ra mod 2 = 0 -> frm0 fc ->
    (forall (inb : list Z) (d' : DS) (RNG' : footprint) (m' : mem) (c' : vmc)
            (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG' ->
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
          FR (wz A_stageSo.A_STAGE) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c errv DI B k Q FR fc
           ra x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           AX AOK FP PLP K0 CIN DI0 DIT SIN SPW SP32 SP16 RA2 FC KC.
    pose proof AX as (MO & FRM & FSZ & SPL4 & PR0 & EH & ET & EB & EA & MF & DIV & PWS & LR2 & ABO2).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F ([] ++ LA2) LBL) in HP. cbn [app] in HP, MO0.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A, A_stageSo.STAGE_STACK_A in *.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FRB.
    assert (VT : V_A F + VSIZE <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FKk.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKk.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKk.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
    (* ==== the site ==== *)
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { exact (STAGE F RNG d s m c LA2 LBL errv 0%nat DI K_ZBUF sp ra x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                   x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK FP MO0 DIV PLP ltac:(lia) CIN ltac:(lia) (or_intror eq_refl)
                   ltac:(unfold ARM_STACK_A, A_stageSo.STAGE_STACK_A; lia) ltac:(lia) SP16 RA2 FC). }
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
    split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR0| exact PR]. }
    split; [rewrite KH; exact EH|]. split; [rewrite KT; exact ET|]. split; [rewrite KB; exact EB|].
    split; [rewrite KA; exact EA|].
    split; [replace K with (K + 0) by lia; eapply mfA_trans; [exact MF| exact MF'| lia| lia]|].
    split; [exact DI'|]. split; [unfold pws; rewrite MH; exact PWS|].
    split; [| exact ABO2].
    eapply (librep_frame_armA librep AI LR_FRAME F RNG _ [(DI, DI + 8192)] s LA2 LBL m m'); try eassumption.
  Qed.

  (** from want_inf's return with a stream to A20_ZS (target_run + 0x32a0) *)
  Lemma p20o_preA : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps frame K (d : DS) s m c errv
      (slot : N) (hn : Z) (z : zstrm) (st : inflate_state) (pv DI DO FB : Z) Q (FR : bvmap 5 word) (fc : bv 32)
      (y1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 x25 x27 x28 x29 x30 x31 : word),
    AX8 F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) frame K d s m c [] errv ->
    actx_siteA F -> fpA F RNG -> 0 < zlength (d_prog d) -> 0 <= K ->
    ac_sp F - ARM_STACK_A + 4096 + A_stageSo.STAGE_STACK_A <= ac_s1 F -> ac_s1 F <= ac_sp F - 32 -> ac_s1 F mod 16 = 0 ->
    0 <= ac_s1 F -> ac_s1 F + 704 <= 2 ^ 47 ->
    0 < pv < 2^64 ->
    rw_cells psegs m (ac_s1 F + 488) [C8 (wz A_tr_20A.A20_P514)] ->
    rw_cells psegs m (ac_s1 F + 472) [C8 (wz A_tr_20A.A20_P51C)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (ac_s1 F + 488) 8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (ac_s1 F + 472) 8 ->
    rw_cells psegs m AddrA.d_sc_in [C8 (wz DI)] ->
    0 < DI -> DI + 8192 <= ATOP -> scr_ivsA LA2 [(DI, DI + 8192)] ->
    rw_cells psegs m AddrA.d_sc_out [C8 (wz DO)] -> 0 < DO < 2^64 -> frm0 fc ->
    (forall (inb : list Z) (d3 : DS) (RNG3 : footprint) (m3 : mem) (c3 : vmc) (b0 b1 bb : Z) (FR3 : bvmap 5 word)
            (fc3 : bv 32) (y1' y6 y7 y10 y13 y14 y16 y17 y28 y29 y30 y31 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG3 ->
       AX8 F RNG3 m0 d0 d2 LA2 LBL ps (ac_s1 F) frame K d3 s m3 c3 [] errv ->
       zlength inb <= 8192 -> Forall (fun b => 0 <= b < 256) inb -> bytes_at psegs m3 DI (to_bytes inb) ->
       0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= bb < 256 -> frm0 fc3 -> mv_h c3 = mv_h c ->
       implMDA RNG3
         (A_ipushMA.p20A_callM RESV slot hn z st inb (Z.to_N ((b0 + 256 * b1) mod 16385)) (Z.to_N bb mod 5)%N d3) s Q
         (MS (mkR y1' (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) (wz (zlength inb)) y6 y7 x8 (wz (ac_s1 F))
                  y10 (wz b0) (wz (b1 * 256)) y13 y14 (wz (bb mod 5)) y16 y17
                  x18 x19 x20 (wz pv) (wz SHB) (wz (Z.shiftr FB 3 + SHB)) (wz 2) x25 (wz (V_A F)) x27 y28 y29 y30 y31)
             FR3 (wz A_tr_20A.A20_ZS) fc3 None m3 (seg_rom psegs))) ->
    implMDA RNG (A_ipushMA.p20A_bodyM RESV slot hn z st d) s Q
      (MS (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 (wz (ac_s1 F)) (wz pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 (wz SHB) (wz (Z.shiftr FB 3 + SHB)) x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (ret_pc (wz A_tr_20A.A20_RET_WI)) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps frame K d s m c errv slot hn z st pv DI DO FB Q FR fc
           y1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 x25 x27 x28 x29 x30 x31
           AX AOK FP PLP K0 SPW SP32 SP16 S0 S1H PVR C488 C472 R488 R472 CIN DI0 DIT SIN CO DOR FC KK.
    pose proof FP as (FSTK & FSTKS & FIMG & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof AX as (MO & FRM & FSZ & SPL4 & _).
    (* ==== the stream's and the scratch globals' NULL tests ; stage_bytes(V, sc_in, 8192, K_ZBUF) ==== *)
    unfold A_ipushMA.p20A_bodyM.
    apply A_zallocA.implMDA_prefix.
    eapply (A_tr_20A.a20A_s2 FR fc (ac_s1 F) (V_A F) FB _ RNG m pv DI DO);
      [ lia| lia| lia| exact S0| exact S1H| exact C488| exact C472| exact CIN| exact CO| exact R488| exact R472
      | exact FIMG| intros P0; exfalso; lia| intros _ I0; exfalso; lia| intros _ _ O0; exfalso; lia| intros _ _ _].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    change (wz AddrA.f_stage_bytes) with (wz A_stageSo.A_STAGE).
    eapply (ax20A_stage F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) frame K d s m c errv DI _ Q FR fc);
      [ exact AX| exact AOK| exact FP| exact PLP| exact K0| exact CIN| lia| exact DIT| exact SIN| exact SPW| exact SP32| exact SP16
      | unfold A_tr_20A.A20_RET_STAGE; rewrite unsigned_lit by (cbn; lia); reflexivity| exact FC|].
    intros inb d1 RNG1 m1 c1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR1 fc1 FPLE1 AX1 MH1 MA1 DK1 LEN1 BY1 DB1 FC1.
    cbv beta.
    assert (FP1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.fpA F RNG1) by (fpAk FPLE1; exact FP).
    assert (PLP1 : 0 < zlength (d_prog d1)) by (destruct DK1 as (KP & _); rewrite KP; exact PLP).
    assert (RDP : A_inlrdS.rd_piecesA F [(V_A F + 16, V_A F + 24)])
      by (unfold A_inlrdS.rd_piecesA; constructor; [left; cbn [fst snd]; lia| constructor]).
    (* ==== dsl_bounded SC_OUT: the model, then the two inlined byte reads, then ONE close ==== *)
    apply (A_hsiteA.implMDA_run_bind RNG1 (DslPrimD.dsl_bounded DslZlib.Lz SC_OUT) (ArmKitM1A.boundedDA SC_OUT));
      [intros st0; apply ArmKitM1A.dsl_bounded_runA|].
    pose proof AX1 as (MO1 & _). cbn [app] in MO1.
    pose proof (A_inlrdPA.rd_mach_ofA librep hp AI glob_shzA F RNG1 d1 s m1 c1 LA2 LBL errv AOK FP1 MO1 PLP1)
      as (V1 & PB1 & MI1 & PRE1 & PL1 & SZP1 & RV1 & RP1 & FV1 & FPg1 & FPS1 & _).
    set (P1 := to_bytes (d_prog d1)) in *.
    apply A_zallocA.implMDA_prefix.
    eapply (A_tr_20A.a20A_s3a FR1 fc1 (ac_s1 F) (V_A F) FB _ RNG1 m1 (wz (zlength inb)) c1 P1);
      [ exact V1| exact PB1| exact MI1| exact PRE1| exact PL1| exact SZP1| exact RV1| exact RP1| exact FV1| exact FPg1
      | exact FPS1|].
    intros ma y10 y12 Va PBa MIa SZPa MUa WMa.
    set (c1a := set_pc c1 (u8_pc c1)) in *.
    eapply (A_tr_20A.a20A_s3b FR1 fc1 (ac_s1 F) (V_A F) FB _ RNG1 ma (wz (zlength inb)) (wz (u8_val c1 P1)) c1a P1);
      [ exact Va| exact PBa| exact MIa| exact (u8_pre_next _ _ _ PRE1)| exact PL1| exact SZPa| exact RV1| exact RP1
      | exact FV1| exact FPg1| exact FPS1|].
    intros m2 y10b y14 V2 PB2 MI2 SZP2 MUb WMb.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbv beta.
    destruct (u16_two_u8A20 c1 P1) as (EU16 & EC2). fold c1a in EU16, EC2.
    assert (MU2 : munch [(V_A F + 16, V_A F + 24)] m1 m2) by (eapply munch_trans; [exact MUa| exact MUb]).
    assert (WM2 : wmono psegs m1 m2) by (eapply wmono_trans; [exact WMa| exact WMb]).
    rewrite EC2 in V2.
    destruct (A_inlrdA.bounded_close librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF
                (winVA F) SC_OUT F RNG1 m0 d0 d2 LA2 LBL ps (ac_s1 F) frame K d1 s m1 m2 c1 [] errv
                [(V_A F + 16, V_A F + 24)] (fun a H => H) AX1 AOK K0 V2 MI2 MU2 WM2 RDP) as (UV & AX2 & KS2).
    set (d1b := snd (ArmKitM1A.boundedDA SC_OUT d1)) in *.
    set (c1b := set_pc c1 (u16_pc c1 P1)) in *.
    assert (PLP2 : 0 < zlength (d_prog d1b)).
    { pose proof AX2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & MF2 & _). rewrite (mfa_prog _ _ _ MF2).
      pose proof AX1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & MF1 & _). rewrite <- (mfa_prog _ _ _ MF1). exact PLP1. }
    (* ==== dsl_choice 5: the model, the third inlined byte read (% 5), its close ==== *)
    apply (A_hsiteA.implMDA_run_bind RNG1 (DslPrimD.dsl_choice 5) (A_hsiteA.choiceDA 5));
      [intros st0; apply A_hsiteA.dsl_choice_runA|].
    assert (ECH : A_hsiteA.choiceDA 5 d1b = ((Z.to_N (fst (A_hsiteS.u8DA d1b)) mod 5)%N, snd (A_hsiteS.u8DA d1b)))
      by (unfold A_hsiteA.choiceDA; destruct (A_hsiteS.u8DA d1b); reflexivity).
    rewrite ECH. cbn [fst snd].
    pose proof AX2 as (MO2 & _). cbn [app] in MO2.
    pose proof (A_inlrdPA.rd_mach_ofA librep hp AI glob_shzA F RNG1 d1b s m2 c1b LA2 LBL errv AOK FP1 MO2 PLP2)
      as (V2' & PB2' & MI2' & PRE2 & PL2 & SZP2' & RV2 & RP2 & FV2 & FPg2 & FPS2 & _).
    set (P2 := to_bytes (d_prog d1b)) in *.
    apply A_zallocA.implMDA_prefix.
    eapply (A_tr_20A.a20A_s3c FR1 fc1 (ac_s1 F) (V_A F) FB _ RNG1 m2 (wz (zlength inb)) (wz (u8_val c1 P1))
              (wz (u8_val c1a P1 * 256)) c1b P2);
      [ exact V2'| exact PB2'| exact MI2'| exact PRE2| exact PL2| exact SZP2'| exact RV2| exact RP2| exact FV2| exact FPg2
      | exact FPS2|].
    intros m3 y10c y13 y14c V3 PB3 MI3 SZP3 MU3 WM3.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbv beta.
    destruct (A_inlrdA.u8_close librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF
                (winVA F) F RNG1 m0 d0 d2 LA2 LBL ps (ac_s1 F) frame K d1b s m2 m3 c1b [] errv
                [(V_A F + 16, V_A F + 24)] (fun a H => H) AX2 AOK K0 V3 MI3 MU3 WM3 RDP) as (UV3 & AX3 & KS3).
    (* ==== A20_ZS (11-15: A20_K3) ==== *)
    assert (CAP : cap_clamp (Z.of_N SC_OUT) + 1 = 16385) by reflexivity.
    assert (EOC : fst (ArmKitM1A.boundedDA SC_OUT d1) = Z.to_N ((u8_val c1 P1 + 256 * u8_val c1a P1) mod 16385)).
    { rewrite <- (N2Z.id (fst (ArmKitM1A.boundedDA SC_OUT d1))). rewrite UV. unfold bounded_val. rewrite CAP, EU16.
      reflexivity. }
    rewrite EOC. rewrite UV3.
    pose proof (u8_val_range c1 P1) as B0R. pose proof (u8_val_range c1a P1) as B1R.
    pose proof (u8_val_range c1b P2) as BBR.
    (* the staged bytes survive the three reads (V's cursor cell only) *)
    assert (BY3 : bytes_at psegs m3 DI (to_bytes inb)).
    { pose proof MO as (_ & _ & _ & _ & _ & HP & _). fold (LBa F ([] ++ LA2) LBL) in HP. cbn [app] in HP.
      destruct (SIN (DI, DI + 8192) (or_introl eq_refl)) as (bs & Hbs & B1 & B2 & B3). cbn [fst snd] in B1, B2, B3.
      assert (HbL : In bs (ac_lb F ++ LA2 ++ LBL)).
      { apply in_or_app; right; apply in_or_app; left. unfold scr_tailA in Hbs.
        rewrite <- (firstn_skipn (length LA2 - 3) LA2). apply in_or_app; right; exact Hbs. }
      pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & FKA & VFK & _).
      destruct VFK as (cf & INF & VSZ). destruct bs as [[pbs Abs] nbs].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (In_LBa_l _ _ _ _ HbL) (In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as DV.
      unfold ab3_addr, ab3_size in B1, B3. cbn in DV, B1, B3.
      pose proof (FKA _ INF) as FKk.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKk.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKk.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *.
      assert (LTB : length (to_bytes inb) = length inb) by (unfold to_bytes; apply length_map).
      unfold zlength in LEN1.
      eapply bytes_at_transport; [| exact MU3|].
      - eapply bytes_at_transport; [exact DB1| exact MU2|]. rewrite LTB. cbn [disjoint_from].
        unfold VSIZE in *. repeat split; lia.
      - rewrite LTB. cbn [disjoint_from]. unfold VSIZE in *. repeat split; lia. }
    eapply (KK inb _ RNG1 m3 _ (u8_val c1 P1) (u8_val c1a P1) (u8_val c1b P2) FR1 fc1);
      [ exact FPLE1| exact AX3| exact LEN1| exact BY1| exact BY3| exact B0R| exact B1R| exact BBR| exact FC1| ].
    unfold c1b. transitivity (mv_h c1); [destruct c1; reflexivity| exact MH1].
  Qed.
End P20P.
