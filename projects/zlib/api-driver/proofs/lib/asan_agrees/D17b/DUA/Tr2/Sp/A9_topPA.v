(*           (row A_A09 route file)             the r2 ASan pin's A9_topPA, from 11-15         D17b/DUA/Sp/A9_topPA.v
   (md5                                 ) by           's recipe (relabel: no change; repath; strmap: no change), names
   kept; LAY mirrors         's r2 layout38A ((ARM_STACK_A - 704), AddrA.img_hi); the 11-15 Require of A10_segA dropped
   (none of its names is used;                  ). RE-STATED over my r2 walk A9_segA (                   the tops are
   walk-internal; their premises follow the r2 walk; the fixed row statement does not change):
   REGISTER / SLOT MAP, 11-15 -> r2 (from A9_segA's header; symbol plus offset only):
   (a) at the entry (want_def's return, ret_pc A9_RET_WD): the op index kv s5 (x21) -> s4 (x20); SHB s8 (x24) -> s6 (x22);
       V s11 (x27) -> s10 (x26);
   (b) at A9_LOC: s3 = b0 mod 18, s4 = b1, s5 = b2 * 256 as in 11-15; NEW: a4 (x14) = &l2 = ac_fr F + 192 (q9_r1 loads it
       from the frame word 200); SHB s6, V s10 as at the entry;
   (c) the op index is parked in the frame word 424 (11-15: 496), right AFTER the first read (11-15: between the second and
       the third), so the walk's order is q9_r1, q9_park, q9_r2, q9_r3; the frame word 424 is aflo_cells' word 53 (11-15's
       496: word 62), the frame word 200 (= &l2) its word 25 (r2 ArmStmtA.aflo_cells l.265).
   Built over the shared frozen                              *)
(*                   (G2 piece 4): ARM 9 [def_prime] OF THE ORIGINAL ASan IMAGE (dsl_step inlined in target_run),
   THE TOP's FIRST PIECE, at the CONCRETE representation (the     's word of       ): from want_def's return to
   A9_LOC, at       's phase invariant: the model's `b <- dsl_choice 18 ;; value <- dsl_u16`
   against the image's three inlined byte reads (A9_segA.q9_r1 / q9_r2 / q9_r3) and the op index's park in a
   frame word (A9_segA.q9_park). So the 16-bit read is closed
   as TWO byte reads (      's A_inlrdA.u8_close twice; the model's u16 is two u8 steps by ArmKitM1A.u16DA's
   definition, no extensionality) with the frame word's close (      's A8_axA.ax8A_wrW with the AFrameWA one-word
   setter). The invariant is re-based at this memory and V's window for the
   walk (A_inlrdA.ax_rebase) and brought back at the end (ax_back), so the continuation also gets the kept-outside-V
   fact from the entry memory. The form is my A10_topPA's / A11_topPA's.
   No unproved lemma and no assumed constant (r2 port: the 11-15 sentence reworded for the forbidden-word gate). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA A_zallocA A_hsiteS A_hsiteA ArmKitM1A A_stageSo.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require A10_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_inlrdS A_inlrdA A_inlrdPA A26_axA.   (*       's kit *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A9_segA A38_kitA AFrameWA A_libfullA ASegKitA A_tr_closeA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.

Section P9P.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation AXW := (A_inlrdS.axWA LIB LibRepA.hpA AI glob_shzA).
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  (** from want_def's return to A9_LOC: the model's choice and 16-bit read are run; [k] is what follows them.
      [kv]: the op index the arm holds in s4 (parked in the frame word 424 here); a4 = &l2 at A9_LOC *)
  Lemma p9_preA : forall {B : Type} (k : N -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj B)
      (win : Z -> Prop) F RNG m0 (d0 d2 : DS) LA2 LBL ps K (d : DS) s m c errv
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (kv : Z) (pw : word)
      (Q : B * DS -> PStateA -> footprint -> machine_state -> Prop) (FR : bvmap 5 word) (fc : bv 32)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    (forall a, winVA F a -> win a) ->
    AXW win F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) (aframe_cells (ac_fr F) T X hv sn st h2 fsv) K d s m c [] errv ->
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG -> cells_size fsv = 104%nat ->
    0 < zlength (d_prog d) -> 0 <= K ->
    (forall (d5 : DS) (m5 : mem) (c5 : vmc) (b0 b1 b2 : Z) (y1' y10 y11 y12 y13 : word),
       AXW win F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F)
         (aframe_cells (ac_fr F) T (AFrameWA.ascr_set424 X kv) hv sn st h2 fsv) K d5 s m5 c5 [] errv ->
       0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 ->
       mv_h c5 = mv_h c -> presFA AI F (winVA F) m m5 ->
       implMDA RNG (k (Z.to_N b0 mod 18)%N (b1 + 256 * b2) d5) s Q
         (MS (mkR y1' (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 (wz (ac_s1 F)) y10 y11 y12 y13 (wz (ac_fr F + 192)) x15 x16 x17
                  pw (wz (b0 mod 18)) (wz b1) (wz (b2 * 256)) (wz SHB) x23 x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
             FR (wz A9_segA.A9_LOC) fc None m5 (seg_rom psegs))) ->
    implMDA RNG (bindD (DslPrimD.dsl_choice 18) (fun b => bindD DslPrimD.dsl_u16 (fun v => k b v)) d) s Q
      (MS (mkR y1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 (wz (ac_s1 F)) pw x11 x12 x13 x14 x15 x16 x17
               x18 x19 (wz kv) x21 (wz SHB) x23 x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (ret_pc (wz A9_segA.A9_RET_WD)) fc None m (seg_rom psegs)).
  Proof.
    intros B k win F RNG m0 d0 d2 LA2 LBL ps K d s m c errv T X hv sn st h2 fsv kv pw Q FR fc
           y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x23 x24 x25 x27 x28 x29 x30 x31
           WIN AX AOK ESP FP FSV PLP K0 KK.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    (*           (r2): LAY mirrors         's r2 A38_kitA.layout38A word for word (      ) *)
    assert (LAY : (ac_lo F + (ARM_STACK_A - 704) <= ac_s1 F /\ ac_s1 F + 704 <= 2^47 /\ ATOP + 4096 <= ac_lo F /\ 0 <= ac_s1 F)
                  /\ (AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= ATOP) /\ V_A F + VSIZE <= ac_lo F)
      by (eapply A38_kitA.layout38A; eassumption).
    destruct LAY as ((S1a & S1b & S1c & S1d) & (FBa & FBb) & VLO). unfold ARM_STACK_A in S1a.   (* r2: ARM_STACK_A is an atom to lia *)
    pose proof FP as (FSTK & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & _).
    assert (RDP : A_inlrdS.rd_piecesA F [(V_A F + 16, V_A F + 24)])
      by (unfold A_inlrdS.rd_piecesA; constructor; [left; cbn [fst snd]; lia| constructor]).
    pose proof AX as (_ & _ & _ & _ & PR0 & _).
    (* ---- re-base the invariant at this memory, over V's window ---- *)
    pose proof (A_inlrdA.ax_rebase LIB LibRepA.hpA AI glob_shzA win F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) _ K d s m c [] errv
                  AX) as AXb.
    (* ==== the model: b <- dsl_choice 18 ; value <- dsl_u16 (two byte steps) ==== *)
    apply (A_hsiteA.implMDA_run_bind RNG (DslPrimD.dsl_choice 18) (A_hsiteA.choiceDA 18));
      [intros st0; apply A_hsiteA.dsl_choice_runA|].
    assert (ECH : A_hsiteA.choiceDA 18 d = ((Z.to_N (fst (A_hsiteS.u8DA d)) mod 18)%N, snd (A_hsiteS.u8DA d)))
      by (unfold A_hsiteA.choiceDA; destruct (A_hsiteS.u8DA d); reflexivity).
    rewrite ECH. cbn [fst snd].
    set (da := snd (A_hsiteS.u8DA d)) in *.
    apply (A_hsiteA.implMDA_run_bind RNG DslPrimD.dsl_u16 ArmKitM1A.u16DA); [intros st0; apply ArmKitM1A.dsl_u16_runA|].
    assert (EU16 : ArmKitM1A.u16DA da
                   = (fst (A_hsiteS.u8DA da) + 256 * fst (A_hsiteS.u8DA (snd (A_hsiteS.u8DA da))),
                      snd (A_hsiteS.u8DA (snd (A_hsiteS.u8DA da)))))
      by (unfold ArmKitM1A.u16DA; destruct (A_hsiteS.u8DA da) as [a0 dq]; cbn [fst snd]; destruct (A_hsiteS.u8DA dq);
          reflexivity).
    rewrite EU16. cbn [fst snd].
    set (db := snd (A_hsiteS.u8DA da)) in *.
    set (dc := snd (A_hsiteS.u8DA db)) in *.
    (* ==== THE FIRST read (the choice's byte): q9_r1 (r2: a4 = &l2 from the frame word 200) ==== *)
    pose proof AXb as (MO & FRM0 & _). cbn [app] in MO.
    pose proof (A_inlrdPA.rd_mach_ofA LIB LibRepA.hpA AI glob_shzA F RNG d s m c LA2 LBL errv AOKs FP MO PLP)
      as (V1 & PB1 & MI1 & PRE1 & PL1 & SZP1 & RV1 & RP1 & FV1 & FPg1 & FPS1 & _).
    set (P1 := to_bytes (d_prog d)) in *.
    pose proof FRM0 as FRM0u. unfold aframe_cells in FRM0u.
    assert (C200 : rw_cells psegs m (ac_s1 F + 200) [C8 (wz (ac_fr F + 192))])
      by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 25 FRM0u)).
    apply A_zallocA.implMDA_prefix.
    eapply (A9_segA.q9_r1 FR fc (ac_s1 F) (V_A F) (ac_fr F) _ RNG m pw c P1);
      [ exact V1| exact PB1| exact MI1| exact PRE1| exact PL1| exact SZP1| exact RV1| exact RP1| exact FV1| exact FPg1
      | exact FPS1| exact C200
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| unfold ARM_STACK_A in *; lia| lia] |].
    intros ma y10 y12 y13 Va PBa MIa SZPa MUa WMa.
    set (ca := set_pc c (u8_pc c)) in *.
    destruct (A_inlrdA.u8_close LIB LibRepA.hpA AI glob_shzA A_libfullA.lr_frame_full A_libfullA.lr_vm_full GS_FRAME
                ACI_FILE ACI_BUF (winVA F) F RNG m d0 d2 LA2 LBL ps (ac_s1 F) _ K d s m ma c [] errv
                [(V_A F + 16, V_A F + 24)] (fun a H => H) AXb AOKs K0 Va MIa MUa WMa RDP) as (UVa & AXa & KSa).
    fold da in AXa.
    assert (PLPa : 0 < zlength (d_prog da)).
    { pose proof AXa as (_ & _ & _ & _ & _ & _ & _ & _ & _ & MFa & _). rewrite (mfa_prog _ _ _ MFa).
      pose proof AXb as (_ & _ & _ & _ & _ & _ & _ & _ & _ & MFb & _). rewrite <- (mfa_prog _ _ _ MFb). exact PLP. }
    (* ==== the park (r2: right after the first read): a0 = the position ; 424(s1) := s4 ; the frame word's close ==== *)
    pose proof AXa as (MOa & FRMa & _). cbn [app] in MOa.
    pose proof MOa as (_ & _ & _ & _ & _ & _ & LRa & _).
    assert (LEN4 : (4 <= length LA2)%nat).
    { destruct LRa as (HAa & LXa). pose proof LXa as (_ & _ & _ & _ & _ & L4 & _). exact L4. }
    pose proof FRMa as FRMau. unfold aframe_cells in FRMau.
    assert (C424 : rw_cells psegs ma (ac_s1 F + 424) [C8 (wz (ax_424 X))])
      by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 53 FRMau)).
    eapply (A9_segA.q9_park FR fc (ac_s1 F) (V_A F) (ac_fr F) _ RNG ma ca (le8 (wz (ax_424 X))));
      [ exact Va | exact MIa | exact RV1 | exact FV1 | clear - S1a S1c AL; lia | exact S1b
      | left; clear - VLO S1a; lia
      | exact (ASegKitA.c8_cb8S psegs ma _ _ C424)
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| unfold ARM_STACK_A in *; lia| lia] | ].
    intros mp Vp MIp MUp WMp N424.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    assert (AFp : aframeA F T (AFrameWA.ascr_set424 X kv) hv sn st h2 fsv mp)
      by (apply (AFrameWA.aframe_set424A F T X hv sn st h2 fsv ma mp kv); [exact FRMa | exact MUp | exact WMp | exact N424]).
    assert (AXp : ax8A LIB LibRepA.hpA AI glob_shzA F RNG m d0 d2 LA2 LBL ps (ac_s1 F)
                    (aframe_cells (ac_fr F) T (AFrameWA.ascr_set424 X kv) hv sn st h2 fsv) K da s mp ca [] errv).
    { eapply (ax8A_wrW LIB LibRepA.hpA AI glob_shzA A_libfullA.lr_frame_full A_libfullA.lr_vm_full A_libfullA.lr_arena_full
                GS_FRAME ACI_FILE ACI_BUF F RNG m d0 d2 LA2 LBL ps (ac_s1 F) _ _ K da s ma mp ca [] errv _ []);
        [exact AXa| exact AOKs| exact LEN4| exact MUp| exact WMp| exact MIp| | intros iv []| exact AFp| ].
      - constructor; [left; cbn [fst snd]; lia|]. constructor.
      - rewrite !(aframe_cells_size _ _ _ _ _ _ _ _ FSV). reflexivity. }
    (* ==== THE SECOND read (the value's low byte): q9_r2, closed ==== *)
    pose proof AXp as (MOp & _). cbn [app] in MOp.
    pose proof (A_inlrdPA.rd_mach_ofA LIB LibRepA.hpA AI glob_shzA F RNG da s mp ca LA2 LBL errv AOKs FP MOp PLPa)
      as (V2 & PB2 & MI2 & PRE2 & PL2 & SZP2 & RV2 & RP2 & FV2 & FPg2 & FPS2 & _).
    set (P2 := to_bytes (d_prog da)) in *.
    apply A_zallocA.implMDA_prefix.
    eapply (A9_segA.q9_r2 FR fc (ac_s1 F) (V_A F) (ac_fr F) _ RNG mp ca P2);
      [ exact V2| exact PB2| exact MI2| exact PRE2| exact PL2| exact SZP2| exact RV2| exact RP2| exact FV2| exact FPg2
      | exact FPS2|].
    intros mb y10b y12b y13b Vb PBb MIb SZPb MUb WMb.
    set (cb := set_pc ca (u8_pc ca)) in *.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbv beta.
    destruct (A_inlrdA.u8_close LIB LibRepA.hpA AI glob_shzA A_libfullA.lr_frame_full A_libfullA.lr_vm_full GS_FRAME
                ACI_FILE ACI_BUF (winVA F) F RNG m d0 d2 LA2 LBL ps (ac_s1 F) _ K da s mp mb ca [] errv
                [(V_A F + 16, V_A F + 24)] (fun a H => H) AXp AOKs K0 Vb MIb MUb WMb RDP) as (UVb & AXb2 & KSb).
    fold db in AXb2.
    assert (PLPb : 0 < zlength (d_prog db)).
    { pose proof AXb2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & MFq & _). rewrite (mfa_prog _ _ _ MFq).
      pose proof AXb as (_ & _ & _ & _ & _ & _ & _ & _ & _ & MFb & _). rewrite <- (mfa_prog _ _ _ MFb). exact PLP. }
    (* ==== THE THIRD read (the value's high byte): q9_r3, closed ==== *)
    pose proof AXb2 as (MOb & _). cbn [app] in MOb.
    pose proof (A_inlrdPA.rd_mach_ofA LIB LibRepA.hpA AI glob_shzA F RNG db s mb cb LA2 LBL errv AOKs FP MOb PLPb)
      as (V4 & PB4 & MI4 & PRE4 & PL4 & SZP4 & RV4 & RP4 & FV4 & FPg4 & FPS4 & _).
    set (P3 := to_bytes (d_prog db)) in *.
    apply A_zallocA.implMDA_prefix.
    eapply (A9_segA.q9_r3 FR fc (ac_s1 F) (V_A F) (ac_fr F) _ RNG mb cb P3);
      [ exact V4| exact PB4| exact MI4| exact PRE4| exact PL4| exact SZP4| exact RV4| exact RP4| exact FV4| exact FPg4
      | exact FPS4|].
    intros m5 y10c y11c y12c V5 PB5 MI5 SZP5 MU5 WM5.
    set (cc := set_pc cb (u8_pc cb)) in *.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbv beta.
    destruct (A_inlrdA.u8_close LIB LibRepA.hpA AI glob_shzA A_libfullA.lr_frame_full A_libfullA.lr_vm_full GS_FRAME
                ACI_FILE ACI_BUF (winVA F) F RNG m d0 d2 LA2 LBL ps (ac_s1 F) _ K db s mb m5 cb [] errv
                [(V_A F + 16, V_A F + 24)] (fun a H => H) AXb2 AOKs K0 V5 MI5 MU5 WM5 RDP) as (UVc & AX5 & KS5).
    fold dc in AX5.
    (* ==== A9_LOC: the invariant back at the caller's base and window ==== *)
    pose proof AX5 as (_ & _ & _ & _ & PR5 & _).
    pose proof (A_inlrdA.ax_back LIB LibRepA.hpA AI glob_shzA win F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) _ K dc s m m5 cc [] errv
                  WIN PR0 AX5) as AX5w.
    pose proof (u8_val_range c P1) as B0R. pose proof (u8_val_range ca P2) as B1R. pose proof (u8_val_range cb P3) as B2R.
    rewrite UVa, UVb, UVc.
    refine (KK dc m5 cc (u8_val c P1) (u8_val ca P2) (u8_val cb P3) _ _ _ _ _ AX5w B0R B1R B2R _ PR5).
    unfold cc, cb, ca. destruct c; reflexivity.
  Qed.
End P9P.
