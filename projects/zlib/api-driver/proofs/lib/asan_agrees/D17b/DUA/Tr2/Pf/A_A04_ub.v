(*           (               )            (row A_A04): D17b/DUA/Tr2/Pf/A_A04_ub.v = THE ROUTE PART of the 11-15        
   D17b/DUA/Sp/A4_ubA.v (          's relabel e11 base) on the r2 ASan pin, restated over the r2 walk
   Tr2/Pf/A_A04_walk (7933957c):
   - disj_ofF4u, aframe_keep4A, minvc_vw4u are the LIBRARY text               ed.2 (          f93b73da, placed), imported;
   - aframe_slots4A and aframe_b4A (the 11-15 frame words 152 / 160 / 224 / 240 / 496 and the shadow base at 512) are NOT
     carried: the r2 frame (ArmStmtA.aflo_cells) has no words 224 / 240 / 496 and the shadow base sits at 456; the frame
     reads and stores go through the r2 kit AFrameWA (aframe_wordA by index, aframe_setsA for several words at once);
   - [ub4_closeA] is RESTATED over the r2 walk: a4A_r3 (the low byte; the shadow base from the frame word 456),
     a4A_r4a (TWO frame stores: s + 24 at 168, its shadow address at 160; 11-15: one at 224), a4A_r4 (the high byte),
     a4A_b (the frame words 424 (the op index), 176 (s + 32), 152 (the level), 248 (the strategy) and the stream's
     avail_out in ONE segment; 11-15: 160 / 496 / 240 / 152) up to deflateParams' entry; the r2 register file (s6 = SHB,
     s7 = SB, s10 = V; a4 = s + 24, a5 = its shadow address from NF).
   The invariant is closed as in 11-15: minvc_vw4u after the low byte and r4a, after the high byte, cur_closeA after
   a4A_b. The 11-15 header follows (UNREAD there; this edition is built). *)
(* r0 (      ,                 ,           ; G2, the ASan ORIGINAL image; arm 4's own helper text, MINE). UNREAD.
   THE ORIGINAL's EDITION of the patched               (       ). [disj_ofF4u] and [minvc_vw4u] are the patched
   text's, byte for byte under the Orig module paths (they name no code point and no frame). [ub4_closeA] IS
   RESTATED over my Orig/DUA/Sp/A4_segA r1           the original has no dsl_u16 call: the 16-bit read is two
   inlined byte reads (a4A_r3 the low byte, a4A_r4 the high byte) with one frame store between them, then a4A_b up to
   deflateParams' entry. It runs in target_run's own frame (sp = s1 = ac_s1 F), so it takes the contract's [aframeA] and
   gives it back with its scratch words set. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA ZtRepA ZtLawsA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import H_u16 H_bounded U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA ArmKit25A ArmFrameA LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA LibRepAP A_hsiteS A_hsiteA A_refileS A_refileA ArmReadA ArmKitM1A A8_tailA ASegKitA A_tr_closeA AFrameWA A_inlrdPA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A4_ubA.   (* the library part (          f93b73da) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_A04_walk A_A04_cur.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation rngF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.
Local Notation wz z := (Z_to_bv 64 z).

(** the r2 scratch record after arm 4's two frame-store segments: r4a (168, 160), then a4A_b (424, 176, 152, 248) *)
Definition ascr_r4a4 (X : ascrA) (pv : Z) : ascrA :=
  AFrameWA.ascr_set160 (AFrameWA.ascr_set168 X (pv + 24)) (Z.shiftr (pv + 24) 3 + SHB).
Definition ascr_b4 (X : ascrA) (pv opk lv stv : Z) : ascrA :=
  AFrameWA.ascr_set248 (AFrameWA.ascr_set152 (AFrameWA.ascr_set176 (AFrameWA.ascr_set424 (ascr_r4a4 X pv) opk) (pv + 32))
                         lv) stv.

Section Ub4A.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation hp := LibRepA.hpA.
  #[local] Abbreviation srep_defA := ZdRepA.srep_defA.
  #[local] Abbreviation srep_infA := ZiRepA.srep_infA.
  #[local] Abbreviation trepA := ZtRepA.trepA.
  #[local] Abbreviation tfpA := ZtRepA.tfpA.
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis REFILE : A_refileS.refile_defA_stmt srep_defA srep_infA trepA tfpA hp AI glob_shzA.

  (** [ub4_closeA] (r2): A4_R3 (a1 = frame_end, a4 = s + 24, a5 = its shadow address, s2 = s, s4 = the op index, a7 = the
      level, t0 = the strategy) to deflateParams' entry; the invariant at the model's bounded read (oc = u16 % 16385,
      the two bytes read one by one); target_run's frame given back with its words 168, 160 (r4a) and 424, 176, 152,
      248 (a4A_b) set (ascr_b4). FB (the fake frame's base) is read by s7 only *)
  Lemma ub4_closeA : forall (F : actxA) (FR : bvmap 5 word) (fc : bv 32) (FB : Z) (RNG : footprint) (d : DS)
      (s : PStateA) (m : mem) (c : vmc) (LA LBL : list ablk3) (errv : word) (slot : N) (z : zstrm)
      (ds : deflate_state) (hn pv DO opk lv stv : Z) (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell)
      (Q : machine_state -> Prop)
      (y1 x3 x4 x6 x7 x8 x10 x12 x13 x16 x19 x21 x24 x25 x27 x28 x29 x30 x31 : word),
    actx_siteA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG ->
    MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv -> dinv d -> 0 < zlength (d_prog d) ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    nthN slot (pws c) 0 = pv ->
    cells_size fsv = 104%nat -> aframeA F T X hv sn st h2 fsv m ->
    rw_cells psegs m pv [C8 (wz 0); C4 (wz 0)] -> rw_cells psegs m (pv + 24) [C8 (wz DO)] ->
    (forall m' : mem,
       MemInvAc LIB hp AI glob_shzA F RNG (snd (ArmKitM1A.boundedDA SC_OUT d)) s m'
                (set_pc c (u16_pc c (to_bytes (d_prog d)))) ->
       dinv (snd (ArmKitM1A.boundedDA SC_OUT d)) -> mem_inv psegs m' -> presFA AI F (winVA F) m m' ->
       (forall A cs, 0 <= A -> A + Z.of_nat (cells_size cs) <= AddrA.img_hi -> rw_cells psegs m A cs ->
                     rw_cells psegs m' A cs) ->
       aframeA F T (ascr_b4 X pv opk lv stv) hv sn st h2 fsv m' ->
       rw_cells psegs m' pv [C8 (wz 0); C4 (wz 0)] -> rw_cells psegs m' (pv + 24) [C8 (wz DO)] ->
       rw_cells psegs m' (pv + 32) [C4 (wz (Z.of_N (fst (ArmKitM1A.boundedDA SC_OUT d))))] ->
       0 <= Z.of_N (fst (ArmKitM1A.boundedDA SC_OUT d)) <= 16384 ->
       forall y13 : word,
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF psegs RNG Q
         (MS (mkR (wz A_A04_walk.A4_RET_PARAMS) (wz (ac_s1 F)) x3 x4 (wz stv) x6 x7 x8 (wz (ac_s1 F)) (wz pv) (wz lv)
                  (wz stv) y13 (wz (pv + 24)) (wz (Z.shiftr (pv + 24) 3 + SHB)) x16 (wz lv) (wz pv)
                  (wz (Z.of_N (fst (ArmKitM1A.boundedDA SC_OUT d)))) (wz opk) (wz (Z.shiftr (pv + 32) 3 + SHB))
                  (wz SHB) (wz (Z.shiftr FB 3 + SHB)) x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
             FR (wz AddrA.f_deflateParams) fc None m' (seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF psegs RNG Q
      (MS (mkR y1 (wz (ac_s1 F)) x3 x4 (wz stv) x6 x7 x8 (wz (ac_s1 F)) x10 (wz (mv_frame_end c)) x12 x13
               (wz (pv + 24)) (wz (Z.shiftr (pv + 24) 3 + SHB)) x16 (wz lv) (wz pv) x19 (wz opk) x21 (wz SHB)
               (wz (Z.shiftr FB 3 + SHB)) x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz A_A04_walk.A4_R3) fc None m (seg_rom psegs)).
  Proof.
    intros F FR fc FB RNG d s m c LA LBL errv slot z ds hn pv DO opk lv stv T X hv sn st h2 fsv Q
           y1 x3 x4 x6 x7 x8 x10 x12 x13 x16 x19 x21 x24 x25 x27 x28 x29 x30 x31
           AOK ESP0 FP MO DI PLP SLT NTH PWSL FSV AF C0 C24 K.
    pose proof ESP0 as ESP. unfold A_TRF_SIZE in ESP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in ALS.
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    set (P := to_bytes (d_prog d)) in *.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & _).
    fold (LBa F LA LBL) in HP.
    assert (LO : ac_lo F <= ac_s1 F) by lia.
    (* ---- V lies below ATOP (the fake frame's block), so below the stack ---- *)
    pose proof VFK as (cf & INF & VSZ).
    assert (VT : V_A F + VSIZE <= ATOP).
    { pose proof (FKA _ INF) as FKk.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKk.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKk.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
    (* ---- the stream's block at m, apart from V's ---- *)
    destruct (A_A04_cur.slot_blk4A AI glob_shzA F RNG d s m c LA LBL errv slot z ds hn pv MO SLT NTH PWSL)
      as (HA0 & p0 & A0' & k0 & _ & _ & INL0 & EPV0 & BSZ0 & ABR0 & _).
    pose proof ABR0 as (BK0 & _ & BT0 & _).
    assert (VB0 : A0' + k0 <= V_A F \/ V_A F + A_V_SIZE <= A0').
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (In_LBa_l _ _ _ _ (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl INL0)))))
                    (In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as D.
      cbn in D. unfold V_A, A_V_OFF, A_V_SIZE in *. lia. }
    (* ---- what the inlined reads take, at m ---- *)
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG d s m c LA LBL errv AOK FP MO PLP)
      as (V0 & PB0 & MI0 & PRE0 & PL0 & SZP0 & RV0 & RP0 & FV0 & FP0 & FPS0 & _ & VIM0).
    fold P in PB0, PRE0.
    (* ---- the model's bounded read = two byte reads: oc = (hi * 256 + lo) % 16385 ---- *)
    pose proof (A_hsiteA.u8_simA hp (ac_pay F) (ac_cfg F) d c REL WF) as (_ & REL1 & WF1 & K1).
    set (d1 := snd (A_hsiteS.u8DA d)) in *.
    set (c1 := set_pc c (u8_pc c)) in *.
    pose proof (A_hsiteA.u8_simA hp (ac_pay F) (ac_cfg F) d1 c1 REL1 WF1) as (_ & REL2 & WF2 & K2).
    set (d2 := snd (A_hsiteS.u8DA d1)) in *.
    set (c2 := set_pc c1 (u8_pc c1)) in *.
    assert (EPG : d_prog d1 = d_prog d) by (destruct K1 as [E _]; exact E).
    pose proof (ArmKit25A.dkeepA_trans d d1 d2 K1 K2) as K12.
    assert (ED : snd (ArmKitM1A.boundedDA SC_OUT d) = d2).
    { subst d2 d1. unfold ArmKitM1A.boundedDA, ArmKitM1A.u16DA.
      destruct (A_hsiteS.u8DA d) as [a da]. cbn [fst snd]. destruct (A_hsiteS.u8DA da) as [b db]. reflexivity. }
    assert (EC : set_pc c (u16_pc c P) = c2).
    { subst c2 c1. rewrite (proj2 (ArmKitM1A.u16_two_u8 c P)). reflexivity. }
    pose proof (ArmKitM1A.bounded_sim hp (ac_pay F) (ac_cfg F) SC_OUT d c REL WF) as (BB & _ & _ & _).
    assert (EOC0 : Z.of_N (fst (ArmKitM1A.boundedDA SC_OUT d)) = u16_val c P mod 16385).
    { rewrite BB. unfold bounded_val, cap_clamp, DSL_BUF_MAX. reflexivity. }
    assert (EOC : Z.of_N (fst (ArmKitM1A.boundedDA SC_OUT d)) = (u8_val c1 P * 256 + u8_val c P) mod 16385).
    { rewrite EOC0, (proj1 (ArmKitM1A.u16_two_u8 c P)). subst c1. f_equal. lia. }
    pose proof (ArmKitM1A.boundedD_prstep SC_OUT d) as PS.
    pose proof (vw_cur _ WF) as (_ & PCFE' & _).
    pose proof (ArmKit25A.prstep_dinv d _ PS PCFE' DI) as DI'.
    assert (DI2 : dinv d2) by (rewrite <- ED; exact DI').
    (* the frame word 456 (the shadow base): ArmStmtA.aflo_cells' word 57 *)
    assert (R456 : rngF RNG (ac_s1 F + 456) 8)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]).
    (* ==== the low byte (a4A_r3; the shadow base from the frame word 456) ==== *)
    assert (C456_0 : rw_cells psegs m (ac_s1 F + 456) [C8 (wz SHB)])
      by exact (AFrameWA.aframe_wordA F T X hv sn st h2 fsv m 57 ltac:(lia) AF).
    eapply (A_A04_walk.a4A_r3 FR fc (ac_s1 F) (V_A F) FB Q RNG m c P);
      [ exact V0 | exact PB0 | exact MI0 | exact PRE0 | exact PL0 | exact SZP0 | exact RV0 | exact RP0 | exact FV0
      | exact FP0 | exact FPS0 | lia | lia | left; unfold VSIZE in VT |- *; lia | exact C456_0 | exact R456 | ].
    intros m1 y10 y13 V1 PB1 MI1 SZP1 MU1 WM1.
    assert (AF1 : aframeA F T X hv sn st h2 fsv m1).
    { apply (A4_ubA.aframe_keep4A F T X hv sn st h2 fsv [(V_A F + 16, V_A F + 24)] m m1 FSV AF MU1 WM1).
      cbn [disjoint_from]. split; [right; unfold VSIZE in VT; lia| exact I]. }
    assert (C160_1 : rw_cells psegs m1 (ac_s1 F + 160) [C8 (wz (ax_160 X))])
      by exact (AFrameWA.aframe_wordA F T X hv sn st h2 fsv m1 20 ltac:(lia) AF1).
    assert (C168_1 : rw_cells psegs m1 (ac_s1 F + 168) [C8 (wz (ax_168 X))])
      by exact (AFrameWA.aframe_wordA F T X hv sn st h2 fsv m1 21 ltac:(lia) AF1).
    (* ==== the two frame stores (a4A_r4a: s + 24 at 168, its shadow address at 160) ==== *)
    eapply (A_A04_walk.a4A_r4a FR fc (ac_s1 F) (V_A F) FB Q RNG m1 c1 (wz (ax_160 X)) (wz (ax_168 X)));
      [ exact V1 | exact MI1 | exact RV0 | exact FV0 | lia | lia | left; unfold VSIZE in VT |- *; lia | exact C160_1
      | exact C168_1 | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia] | ].
    intros m2 V2 MI2 MU2 WM2 C160' C168'.
    set (W02 := [(V_A F + 16, V_A F + 24); (ac_s1 F + 168, ac_s1 F + 176); (ac_s1 F + 160, ac_s1 F + 168)]).
    assert (MU02 : munch W02 m m2).
    { eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]];
        intros x Hx; subst W02; cbn [outside] in Hx |- *; tauto. }
    assert (WM02 : wmono psegs m m2) by exact (wmono_trans psegs _ _ _ WM1 WM2).
    assert (AF2 : aframeA F T (ascr_r4a4 X pv) hv sn st h2 fsv m2).
    { apply (AFrameWA.aframe_setsA F T X (ascr_r4a4 X pv) hv sn st h2 fsv [(ac_s1 F + 168, ac_s1 F + 176);
               (ac_s1 F + 160, ac_s1 F + 168)] m1 m2 [(21%nat, pv + 24); (20%nat, Z.shiftr (pv + 24) 3 + SHB)]
               FSV AF1 MU2 WM2).
      - clear - FSV. repeat constructor; cbn; intuition lia.
      - constructor; [split; [cbn; lia| exact C168']|]. constructor; [split; [cbn; lia| exact C160']| constructor].
      - intros i Hi NI. cbn [map fst In] in NI. cbn [disjoint_from]. clear - NI Hi. repeat split; try exact I; lia.
      - cbn [disjoint_from]. repeat split; try exact I; lia.
      - reflexivity. }
    assert (STK2 : stk psegs m2 (ac_lo F) (ac_sp F)).
    { apply (AFrameWA.stk_frame_wA F T (ascr_r4a4 X pv) hv sn st h2 fsv W02 m m2 FSV ESP0 LO STK MU02 WM02);
        [| exact AF2].
      subst W02. cbn [disjoint_from]. unfold VSIZE in VT. repeat split; try exact I; lia. }
    (* ---- the invariant at the model's first byte read ---- *)
    destruct (A4_ubA.minvc_vw4u AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG d d1 s m m2 W02 c c1 LA LBL errv MO AOK
                MU02 WM02) as (MC2 & P02).
    { subst W02. apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|].
      apply warmA_cons_stk; [lia| lia|]. apply warmA_cons_stk; [lia| lia|]. apply warmA_nil. }
    { subst W02. constructor; [left; cbn [fst snd]; lia|].
      constructor; [right; cbn [fst snd]; lia|]. constructor; [right; cbn [fst snd]; lia| constructor]. }
    { exact MI2. }
    { exact STK2. }
    { exact V2. }
    { exact REL1. }
    { exact WF1. }
    { exact K1. }
    { reflexivity. }
    { reflexivity. }
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d1 s m2 c1) MC2) as (LA2 & LBL2 & errv2 & MO2).
    assert (PLP1 : 0 < zlength (d_prog d1)) by (rewrite EPG; exact PLP).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG d1 s m2 c1 LA2 LBL2 errv2 AOK FP MO2 PLP1)
      as (_ & PB2 & _ & PRE2 & PL2 & SZP2 & RV2 & RP2 & FV2 & FP2 & FPS2 & _).
    rewrite EPG in PB2, PRE2. fold P in PB2, PRE2.
    (* ==== the high byte (a4A_r4; the shadow base from the frame word 456) ==== *)
    assert (C456_2 : rw_cells psegs m2 (ac_s1 F + 456) [C8 (wz SHB)])
      by exact (AFrameWA.aframe_wordA F T (ascr_r4a4 X pv) hv sn st h2 fsv m2 57 ltac:(lia) AF2).
    change (wz (mv_frame_end c)) with (wz (mv_frame_end c1)).
    eapply (A_A04_walk.a4A_r4 FR fc (ac_s1 F) (V_A F) FB Q RNG m2 c1 P);
      [ exact V2 | exact PB2 | exact MI2 | exact PRE2 | exact PL2 | exact SZP2 | exact RV2 | exact RP2 | exact FV2
      | exact FP2 | exact FPS2 | lia | lia | left; unfold VSIZE in VT |- *; lia | exact C456_2 | exact R456 | ].
    intros m3 y11 y13' V3 PB3 MI3 SZP3 MU3 WM3.
    assert (AF3 : aframeA F T (ascr_r4a4 X pv) hv sn st h2 fsv m3).
    { apply (A4_ubA.aframe_keep4A F T (ascr_r4a4 X pv) hv sn st h2 fsv [(V_A F + 16, V_A F + 24)] m2 m3 FSV AF2 MU3 WM3).
      cbn [disjoint_from]. split; [right; unfold VSIZE in VT; lia| exact I]. }
    assert (STK3 : stk psegs m3 (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact STK2| exact MU3| exact WM3|]. cbn [disjoint_from].
      split; [right; unfold VSIZE in VT; lia| exact I]. }
    (* ---- the invariant at the model's second byte read = the bounded read ---- *)
    destruct (A4_ubA.minvc_vw4u AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG d1 d2 s m2 m3 [(V_A F + 16, V_A F + 24)] c1 c2
                LA2 LBL2 errv2 MO2 AOK MU3 WM3) as (MC3 & P23).
    { apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|]. apply warmA_nil. }
    { constructor; [left; cbn [fst snd]; lia| constructor]. }
    { exact MI3. }
    { exact STK3. }
    { exact V3. }
    { exact REL2. }
    { exact WF2. }
    { exact K2. }
    { reflexivity. }
    { reflexivity. }
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d2 s m3 c2) MC3) as (LA3 & LBL3 & errv3 & MO3).
    pose proof K12 as (_ & _ & _ & KH & _).
    assert (NTH3 : nthN slot (d_h d2) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |})
      by (rewrite KH; exact NTH).
    assert (PWS3 : nthN slot (pws c2) 0 = pv) by exact PWSL.
    (* ---- the stream's avail_out cell and its shadow byte at m3 ---- *)
    destruct (A_A04_cur.slot_blk4A AI glob_shzA F RNG d2 s m3 c2 LA3 LBL3 errv3 slot z ds hn pv MO3 SLT NTH3 PWS3)
      as (HA3 & p & A & k & LX3 & SREP3 & INL3 & EPV & BSZ & ABR & R1 & R2 & SH).
    pose proof ABR as (BK & K0 & BT & A16).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in BK.
    destruct (ZdRepLawsA.srep_defA_cur _ _ _ _ _ _ SREP3) as (ni & ai & no & ao & CN & CA & CO & CAO).
    assert (SH32 : u8ro psegs m3 (Z.shiftr (pv + 32) 3 + SHB) [Z_to_bv 8 0]).
    { rewrite EPV. replace (A + 16 + 32) with (A + 48) by lia.
      exact (A_A04_cur.blk_shz_field4 m3 A k 48 SH A16 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)). }
    assert (RPa : rngF RNG pv 40) by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact R1| lia| lia]).
    assert (RPSa : rngF RNG (Z.shiftr pv 3 + SHB) 14).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact R2| |];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, SHB;
        rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - EPV BSZ A16 K0 BK; Z.div_mod_to_equations; lia. }
    (* the frame words a4A_b reads or stores: 152, 176, 248, 424 (scratch) and 456 (the shadow base) *)
    assert (C152 : rw_cells psegs m3 (ac_s1 F + 152) [C8 (wz (ax_152 (ascr_r4a4 X pv)))])
      by exact (AFrameWA.aframe_wordA F T (ascr_r4a4 X pv) hv sn st h2 fsv m3 19 ltac:(lia) AF3).
    assert (C176 : rw_cells psegs m3 (ac_s1 F + 176) [C8 (wz (ax_176 (ascr_r4a4 X pv)))])
      by exact (AFrameWA.aframe_wordA F T (ascr_r4a4 X pv) hv sn st h2 fsv m3 22 ltac:(lia) AF3).
    assert (C248 : rw_cells psegs m3 (ac_s1 F + 248) [C8 (wz (ax_248 (ascr_r4a4 X pv)))])
      by exact (AFrameWA.aframe_wordA F T (ascr_r4a4 X pv) hv sn st h2 fsv m3 31 ltac:(lia) AF3).
    assert (C424 : rw_cells psegs m3 (ac_s1 F + 424) [C8 (wz (ax_424 (ascr_r4a4 X pv)))])
      by exact (AFrameWA.aframe_wordA F T (ascr_r4a4 X pv) hv sn st h2 fsv m3 53 ltac:(lia) AF3).
    assert (C456_3 : rw_cells psegs m3 (ac_s1 F + 456) [C8 (wz SHB)])
      by exact (AFrameWA.aframe_wordA F T (ascr_r4a4 X pv) hv sn st h2 fsv m3 57 ltac:(lia) AF3).
    (* ==== a4A_b: the clamp, avail_out, four frame words, deflateParams' entry ==== *)
    eapply (A_A04_walk.a4A_b FR fc (ac_s1 F) (V_A F) FB Q RNG m3 pv (u8_val c1 P) (u8_val c P) ao (wz lv) (wz stv)
              (wz (ax_152 (ascr_r4a4 X pv))) (wz (ax_176 (ascr_r4a4 X pv))) (wz (ax_248 (ascr_r4a4 X pv)))
              (wz (ax_424 (ascr_r4a4 X pv))));
      [ | lia | lia | apply u8_val_range | apply u8_val_range | exact MI3 | exact CAO | exact SH32 | exact C152
      | exact C176 | exact C248 | exact C424 | exact C456_3 | exact RPa | exact RPSa
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia] | ].
    { unfold ASegKitA.zsblkS. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB.
      clear - EPV BSZ BK BT AL AH ALO ALS AAB AB47 ESP. Z.div_mod_to_equations. lia. }
    intros m4 MU4 WM4 MI4 C32' C152' C176' C248' C424'.
    set (W34 := [(ac_s1 F + 424, ac_s1 F + 432); (ac_s1 F + 176, ac_s1 F + 184); (pv + 32, pv + 36);
                 (ac_s1 F + 152, ac_s1 F + 160); (ac_s1 F + 248, ac_s1 F + 256)]) in MU4.
    assert (PVD : pv + 36 <= ac_s1 F) by lia.
    (* ---- the frame, the stack and the cursors at m4 ---- *)
    assert (AF4 : aframeA F T (ascr_b4 X pv opk lv stv) hv sn st h2 fsv m4).
    { apply (AFrameWA.aframe_setsA F T (ascr_r4a4 X pv) (ascr_b4 X pv opk lv stv) hv sn st h2 fsv W34 m3 m4
               [(53%nat, opk); (22%nat, pv + 32); (19%nat, lv); (31%nat, stv)] FSV AF3 MU4 WM4).
      - clear - FSV. repeat constructor; cbn; intuition lia.
      - constructor; [split; [cbn; lia| exact C424']|]. constructor; [split; [cbn; lia| exact C176']|].
        constructor; [split; [cbn; lia| exact C152']|]. constructor; [split; [cbn; lia| exact C248']| constructor].
      - intros i Hi NI. cbn [map fst In] in NI. subst W34. cbn [disjoint_from]. clear - NI Hi PVD.
        repeat split; try exact I; lia.
      - subst W34. cbn [disjoint_from]. repeat split; try exact I; lia.
      - reflexivity. }
    assert (STK4 : stk psegs m4 (ac_lo F) (ac_sp F)).
    { apply (AFrameWA.stk_frame_wA F T (ascr_b4 X pv opk lv stv) hv sn st h2 fsv W34 m3 m4 FSV ESP0 LO STK3 MU4 WM4);
        [| exact AF4].
      subst W34. cbn [disjoint_from]. repeat split; try exact I; lia. }
    assert (C0_4 : rw_cells psegs m4 pv [C8 (wz 0); C4 (wz 0)]).
    { eapply rw_cells_transport; [| exact MU4| exact WM4|].
      - eapply rw_cells_transport; [| exact MU3| exact WM3|].
        + eapply rw_cells_transport; [exact C0| exact MU02| exact WM02|]. subst W02.
          cbn [disjoint_from cells_size csize]. unfold A_V_SIZE in VB0. repeat split; try exact I; lia.
        + cbn [disjoint_from cells_size csize]. unfold A_V_SIZE in VB0. repeat split; try exact I; lia.
      - subst W34. cbn [disjoint_from cells_size csize]. repeat split; try exact I; lia. }
    assert (C24_4 : rw_cells psegs m4 (pv + 24) [C8 (wz DO)]).
    { eapply rw_cells_transport; [| exact MU4| exact WM4|].
      - eapply rw_cells_transport; [| exact MU3| exact WM3|].
        + eapply rw_cells_transport; [exact C24| exact MU02| exact WM02|]. subst W02.
          cbn [disjoint_from cells_size csize]. unfold A_V_SIZE in VB0. repeat split; try exact I; lia.
        + cbn [disjoint_from cells_size csize]. unfold A_V_SIZE in VB0. repeat split; try exact I; lia.
      - subst W34. cbn [disjoint_from cells_size csize]. repeat split; try exact I; lia. }
    assert (FW : Forall (fun iv : Z * Z => fst iv < snd iv /\
                           ((forall a, fst iv <= a < snd iv -> cur_ivlA pv a)
                            \/ (ac_lo F <= fst iv /\ snd iv <= ac_sp F))) W34).
    { subst W34.
      constructor; [cbn [fst snd]; split; [lia| right; lia]|].
      constructor; [cbn [fst snd]; split; [lia| right; lia]|].
      constructor; [cbn [fst snd]; split; [lia| left; intros a Ha; unfold cur_ivlA; lia]|].
      constructor; [cbn [fst snd]; split; [lia| right; lia]|].
      constructor; [cbn [fst snd]; split; [lia| right; lia]|].
      constructor. }
    assert (CW : exists ni ai no ao : word, zs_curwA m4 pv ni ai no ao).
    { exists (wz 0), (wz 0), (wz DO), (wz ((u8_val c1 P * 256 + u8_val c P) mod 16385)). unfold zs_curwA.
      pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m4 pv [C8 (wz 0)] [C4 (wz 0)])
                    C0_4) as [X1 X2].
      rewrite Z.add_0_r. split; [exact X1|]. split; [exact X2|]. split; [exact C24_4| exact C32']. }
    (* ---- the invariant after a4A_b: the cursor close at sp = ac_sp F (the frame's words are stack) ---- *)
    destruct (A_A04_cur.cur_closeA AI glob_shzA REFILE F RNG d2 s m3 m4 c2 LA3 LBL3 errv3 slot z ds hn pv (ac_sp F) W34
                AOK MO3 DI2 SLT NTH3 PWS3 ltac:(lia) ltac:(lia) MU4 WM4 MI4 FW CW STK4) as (MC4 & P34).
    assert (P04 : presFA AI F (winVA F) m m4).
    { eapply (A_hsiteA.presFA_transA AI F); [| exact P34].
      eapply (A_hsiteA.presFA_transA AI F); [exact P02| exact P23]. }
    assert (OCR : 0 <= (u8_val c1 P * 256 + u8_val c P) mod 16385 <= 16384)
      by (pose proof (Z.mod_pos_bound (u8_val c1 P * 256 + u8_val c P) 16385 eq_refl) as XB; clear - XB; lia).
    (* an image cell rides all the stores (V's cursor cell, the frame, the stream: all above the image) *)
    assert (IMGK : forall A0 cs, 0 <= A0 -> A0 + Z.of_nat (cells_size cs) <= AddrA.img_hi -> rw_cells psegs m A0 cs ->
                                 rw_cells psegs m4 A0 cs).
    { intros A0 cs A00 AH0 CC.
      eapply rw_cells_transport; [| exact MU4| exact WM4|].
      - eapply rw_cells_transport; [| exact MU3| exact WM3|].
        + eapply rw_cells_transport; [exact CC| exact MU02| exact WM02|]. subst W02. cbn [disjoint_from].
          clear - AH0 VIM0 LO ALO AL. repeat split; try exact I; lia.
        + cbn [disjoint_from]. clear - AH0 VIM0. repeat split; try exact I; lia.
      - subst W34. cbn [disjoint_from]. clear - AH0 EPV BK LO ALO AL. repeat split; try exact I; lia. }
    rewrite EOC, ED, EC in K.
    exact (K m4 MC4 DI2 MI4 P04 IMGK AF4 C0_4 C24_4 C32' OCR y13').
  Qed.
End Ub4A.
