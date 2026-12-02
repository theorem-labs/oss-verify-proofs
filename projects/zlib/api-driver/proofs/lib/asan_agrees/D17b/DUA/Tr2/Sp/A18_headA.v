(*        (                ),            (G2, the ASan ORIGINAL image; arm 18 [inf_header], MINE by             's
   word after          ). UNREAD. Nothing is called proved. DRAFT r0.
   ARM 18's HEAD: from the arm's entry in target_run (the contract's register file, s5 = 18) to target_run + 0x151c
   (A18_segA.A18_CAP: an inflate stream in hand, the node's inlined dsl_zalloc next), with THE REST OF THE ARM AS ONE
   CONTINUATION PREMISE [KZ] (the model's A_hdrMA.h18A_bodyM, to       's walk post A_tr_closeA.arm_clampQA).
   The one exit before A18_CAP is closed here (want_inf gave no stream): it reaches the arm's last instruction
   + 0x58e4 with s6 = 2 (DSL_SKIP) and goes to the clamp entry (lemma [skip18A], which the later stages cite for
   their own refusals: the live cap of the node, the node's malloc).
   A LEMMA WITH A PREMISE, NOT THE CONTRACT's STATEMENT. Concrete library representation (LibRepA.librepA at the four
   concrete predicates).
   THE PATH (the shape of       's Orig/DUA/Sp/A8_headA.arm8_headA, the same site form; the model glue of the
   patched DUA/Sp/A_hdrA l.293-330): a18A_s0 (the out slot := 0) ; the invariant closed over that stack word
   (A4_ubA.minvc_vw4u) ; want_inf (WSITE, the out-slot site) ; a18A_s1 (NULL -> the end | A18_CAP).
   CITED:       's A18_segA (the walks),       's A38_kitA (layout38A, frame_rngs38A, endR38) and A4_ubA
   (minvc_vw4u),       's AFrameWA (aframe_slots38A, rw_cells_set_cellS, stk_frame_wA) and ATopKitA (mf_of_mfA),
         's A_tr_closeA (arm_clampQA, arm_clampQ_introA).
   WHAT CAME FROM "THE REFUSAL ENDED THE RUN": nothing in this text (no ASan report path is walked here).
   No watched word. *)
(*                     (row A_A18; r2 ASan pin         ): the e12 base (           relabel/e12 A18_headA) moved onto
           's r2 walk Tr2/Sp/A18_segA (        ) and r2's contract (Tr2/ArmStmtA.arm_regsA: the op index in s4, s6 = the
   shadow base, s7 = the fake frame's shadow, s8 = fr + 160, s9 = V + 576, s10 = V, s11 = V + 192; A_tr_closeA.arm_clampQA
   at arm_regs8A, s8 = rc). Same lemmas, same path, what moved:
   - a18A_s1 parks s4 (= 18) in the frame's scratch word 424 (AFrameWA.ascr_set424) and sets s8 = 2: the head closes the
     invariant over that second frame store as over the out slot's (A4_ubA.minvc_vw4u, edition 2), and the rest of the
     arm [KZ] gets the frame with ax_424 = 18 and r2's register file at A18_CAP (s8 = 2, the arm's s2 s3 s5 kept);
   - [skip18A] is r2's shared exit: a18A_x reloads s4 from the word 424 (no frame word 512 on r2), then the clamp; it asks
     ax_424 X = 18 and the exit state's s6 .. s11 as arm_regs8A fixes them. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA ZtRepA ZtLawsA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit CalleeF6a FrameA FrameOccA Callee6a Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD DslZlibD ZHooksD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen DslRunD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA ArmKit25A ArmFrameA A_ksiteS LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import A_hdrMA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA A_hsiteS A_hsiteA A_zallocA A_wisiteS ShadowKitA ASegKitA A_tr_tailA A_tr_closeA AFrameWA ASpPres ASpKitS AFpZoneA ATopKitA A38_kitA A4_ubA A18_segA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Local Notation rngF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.
Local Notation rw_app := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app.
Local Notation evt_done := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
Local Notation evtF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF.
Local Notation im_prefix := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
Local Notation im_mono := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
Local Notation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.

Section Arm18HeadA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation hp := LibRepA.hpA.
  (** the arm family has op_inf_header at index 18: THE SAME MODEL as the patched arm's *)
  Hypothesis Z18 : zstepD 18%N = ZArmsGen.op_inf_header (amallocD RESV) afreeD psa_so set_so_psa.
  (** the image ranges the close of the frame stores reads *)
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  (** the want_inf site *)
  Hypothesis WSITE : A_wisiteS.want_inf_siteA_stmt RESV LIB hp AI glob_shzA.

  (** THE ARM's SHARED EXIT WITH s8 = 2 (DSL_SKIP): from + 0x565c (a18A_x: s4 := the frame's word 424, the op index ;
      then the clamp entry) to the walk post, r = DSL_SKIP. The refusing paths join here (no stream ; the node's live
      cap ; the node's malloc gave NULL), with s6 .. s11 as the contract fixes them *)
  Lemma skip18A : forall (F : actxA) (RNG0 RNGe : footprint) (d00 de : DS) (se : PStateA) (m00 me : mem) (ce : vmc)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (n : Z) (FR : bvmap 5 word) (fc : bv 32)
      (s0 y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y28 y29 y30 y31 : word),
    fpk (ac_L F) RNG0 RNGe -> fpA F RNGe -> ac_sp F = ac_s1 F + A_TRF_SIZE -> actx_okA F ->
    MemInvAc LIB hp AI glob_shzA F RNGe de se me ce ->
    cells_size fsv = 104%nat ->
    rw_cells psegs me (ac_s1 F) (aframe_cells (ac_fr F) T X hv sn st h2 fsv) -> afkA F me -> ax_424 X = 18 ->
    presFA AI F (winVA F) m00 me -> dinv de -> mf n d00 de -> 239 * n <= ARM_OUT_MAX -> frm0 fc ->
    evtF psegs RNGe
      (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG0 18%N d00 m00 T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0
         (DSL_SKIP, de) se RNGe)
      (MS (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 s0 (wz (ac_s1 F)) y10 y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 (wz SHB) (wz (shadow_of (ac_fr F))) (wz 2) (wz (V_A F + 576)) (wz (V_A F))
               (wz (V_A F + 192)) y28 y29 y30 y31)
          FR (wz A18_segA.A18_X) fc None me (seg_rom psegs)).
  Proof.
    intros until y31. intros FPK FPe ESP AOK MC FSV FRC AFK X424 PR DI MF NB FC.
    destruct (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO).
    destruct (A38_kitA.frame_rngs38A F RNGe AOK ESP FPe) as (RSo & RIMG).
    assert (C424 : rw_cells psegs me (ac_s1 F + 424) [C8 (wz (ax_424 X))])
      by exact (AFrameWA.aframe_wordA F T X hv sn st h2 fsv me 53 ltac:(lia) FRC).
    rewrite X424 in C424.
    eapply (A18_segA.a18A_x FR fc (ac_s1 F) (V_A F) _ RNGe me (wz 18));
      [ clear - S1R; lia | clear - S1R; lia | exact C424 | apply RSo; lia | ].
    apply evt_done.
    eapply (A_tr_closeA.arm_clampQ_introA LIB hp AI glob_shzA F RNG0 RNGe 18%N DSL_SKIP d00 de se T X hv sn st h2 fsv
              m00 me);
      [unfold DSL_SKIP; lia|].
    eapply (A38_kitA.endR38 AI glob_shzA F RNG0 RNGe d00 de se m00 me ce T X hv sn st h2 fsv n);
      [ exact FPK | exact FPe | exact ESP | exact AOK | exact MC | exact FRC | exact AFK
      | eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR|];
        intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia
      | exact DI | exact MF | exact NB | exact FC ].
  Qed.

  (** THE HEAD: the arm's entry to A18_CAP; [KZ] = the rest of the arm with an inflate stream in hand: the slot's
      entry (z1, st1, hn) as want_inf filed it, [hn] the n it wrote to the frame's out slot, [pv] the stream; the frame's
      scratch word 424 holds the op index *)
  Lemma arm18_headA : forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell)
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32) (m : mem),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG -> MemInvA LIB hp AI glob_shzA F RNG d s m ->
    cells_size fsv = 104%nat -> aframeA F T X hv sn st h2 fsv m -> afkA F m ->
    dinv d -> arm_roomA d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV -> frm0 fc ->
    (forall (RNG1 : footprint) (d1 : DS) (s1 : PStateA) (mZ : mem) (c1 : vmc) (LA LBL : list ablk3) (errv : word)
            (slot : N) (hn : Z) (st1 : inflate_state) (z1 : zstrm) (pv : Z)
            (FR1 : bvmap 5 word) (fc1 : bv 32)
            (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       fpk (ac_L F) RNG RNG1 -> fpA F RNG1 -> presFA AI F (winVA F) m mZ -> mfA 1 d d1 -> dinv d1 ->
       MemInvAo LIB hp AI glob_shzA F RNG1 d1 s1 mZ c1 LA LBL errv ->
       rw_cells psegs mZ (ac_s1 F) (aframe_cells (ac_fr F) T (AFrameWA.ascr_set424 X 18) (wz hn) sn st h2 fsv) ->
       afkA F mZ ->
       (slot < 16)%N ->
       nthN slot (d_h d1) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z1 st1); h_n := hn |} ->
       nthN slot (pws c1) 0 = pv -> 0 < pv < 2^64 -> 0 <= hn < 2^64 -> frm0 fc1 ->
       implMDA RNG1 (h18A_bodyM RESV slot hn z1 st1 d1) s1
         (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG 18%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0)
         (MS (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 s0 (wz (ac_s1 F))
                  (wz pv) y11 y12 y13 y14 y15 y16 y17 s2 s3 (wz (Z.of_N 18%N)) s5 (wz SHB) (wz (shadow_of (ac_fr F)))
                  (wz 2) (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) y28 y29 y30 y31)
             FR1 (wz A18_segA.A18_CAP) fc1 None mZ (seg_rom psegs))) ->
    implMDA RNG (zstepD 18%N d) s
      (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG 18%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0)
      (MS (arm_regsA F ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz (Z.of_N 18%N)) s5
                     t3 t4 t5 t6)
          FR (wz (A_ARM_ENTRY 18%N)) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG d s T X hv sn st h2 fsv ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 FR fc m
           AOK ESP FP [c MC] FSV AF AK DI [ROOM PLP] ARS FRM KZ.
    (* ---- open the invariant ---- *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM & VAB
                       & SMF0 & SMF32 & ATR).
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    destruct VFK as (cf & INF & VSZ).
    destruct (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO).
    unfold ARM_STACK_A in S1R.   (* r2's layout38A states the frame's floor through ARM_STACK_A *)
    assert (LO1 : ac_lo F <= ac_s1 F) by (clear - S1R; lia).
    destruct (A38_kitA.frame_rngs38A F RNG AOK ESP FP) as (RSo & RIMG).
    rewrite Z18, (op_inf_headerA_split RESV).
    (* ---- target_run's frame, split at the out slot (the form want_inf's site takes) ---- *)
    pose proof AF as AF0. unfold aframeA, aframe_cells in AF0.
    set (flo := aflo_cells (ac_fr F) T X) in *.
    set (fhi := afhi_cells sn st h2 fsv) in *.
    assert (FSZw : forall w, Z.of_nat (cells_size (flo ++ C8 w :: fhi)) = 704).
    { intros w. change (flo ++ C8 w :: fhi) with (aframe_cells (ac_fr F) T X w sn st h2 fsv).
      rewrite (AFrameWA.aframe_sizeA _ _ _ _ _ _ _ _ FSV). reflexivity. }
    assert (EFL : Z.of_nat (cells_size flo) = 568) by reflexivity.
    (* ==== a18A_s0: the out slot := 0 ; a1 = its address ; a0 = V ; jal want_inf ==== *)
    pose proof (proj1 (rw_app psegs m (ac_s1 F) flo (C8 hv :: fhi)) AF0) as [FLO0 FHI0].
    rewrite EFL in FHI0.
    pose proof (proj1 (rw_app psegs m (ac_s1 F + 568) [C8 hv] fhi) FHI0) as [C568 _].
    apply im_prefix.
    unfold arm_regsA. change (A_ARM_ENTRY 18%N) with A18_segA.A18_ENTRY.
    eapply (A18_segA.a18A_s0 FR fc (ac_s1 F) (V_A F) _ RNG m hv);
      [ exact C568 | exact MI | clear - S1R; lia | clear - S1R; lia | apply RSo; lia | ].
    intros m1 C568' MI1 MU01 WM01.
    (* ---- the invariant at m1 (one word of target_run's frame was written) ---- *)
    assert (FRC1 : rw_cells psegs m1 (ac_s1 F) (flo ++ C8 (wz 0) :: fhi)).
    { apply (AFrameWA.rw_cells_set_cellS m m1 (ac_s1 F) flo fhi (C8 hv) (C8 (wz 0)) AF0 eq_refl); [| exact WM01|].
      - rewrite EFL. change (Z.of_nat (csize (C8 hv))) with 8. replace (ac_s1 F + 568 + 8) with (ac_s1 F + 576) by lia.
        exact MU01.
      - rewrite EFL. exact C568'. }
    assert (AF1 : aframeA F T X (wz 0) sn st h2 fsv m1) by exact FRC1.
    assert (STK1 : stk psegs m1 (ac_lo F) (ac_sp F)).
    { apply (AFrameWA.stk_frame_wA F T X (wz 0) sn st h2 fsv [(ac_s1 F + 568, ac_s1 F + 576)] m m1 FSV ESP LO1 STK MU01
               WM01); [| exact AF1].
      cbn [disjoint_from]. split; [left; lia| exact I]. }
    assert (V1 : VAT psegs m1 (V_A F) c).
    { unfold VAT in V |- *. eapply rw_cells_transport; [exact V| exact MU01| exact WM01|]. rewrite vcells_size.
      cbn [disjoint_from]. split; [left; clear - VLO S1R; unfold ARM_STACK_A, VSIZE in *; lia| exact I]. }
    destruct (A4_ubA.minvc_vw4u AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG d d s m m1 [(ac_s1 F + 568, ac_s1 F + 576)] c c
                LA LBL errv MO0 AOKs MU01 WM01) as (MC1 & P01).
    { apply warmA_cons_stk; [clear - S1R; lia| clear - ESPn; lia| apply warmA_nil]. }
    { constructor; [right; cbn [fst snd]; clear - S1R ESPn; lia| constructor]. }
    { exact MI1. }
    { exact STK1. }
    { exact V1. }
    { exact REL. }
    { exact WF. }
    { exact (dkeepA_refl d). }
    { reflexivity. }
    { reflexivity. }
    assert (AK1 : afkA F m1) by exact (ASpKitS.afk_keepVA AI F m m1 AOK P01 AK).
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m1 c) MC1) as (LA1 & LBL1 & errv1 & MO1).
    (* ==== w <- want_inf (WSITE, hn's address = the out slot) ==== *)
    apply evt_done.
    apply A_hsiteA.implMDA_bindD_cps.
    eapply im_mono.
    { eapply (WSITE F RNG d s m1 c LA1 LBL1 errv1 (ac_s1 F + 568) (ac_s1 F) flo fhi (wz 0)).
      (* THE WANT_INF SITE's SIDE GOALS, ONE NAMED BULLET EACH, in the order of A_wisiteS.want_inf_siteA_stmt's premises *)
      - (* W1  actx_siteA F *) exact AOKs.
      - (* W2  fpA F RNG *) exact FP.
      - (* W3  MemInvAo *) exact MO1.
      - (* W4  dinv d *) exact DI.
      - (* W5  the note's fake-frame slot, class 0 *) exact SMF0.
      - (* W6  the note's fake-frame slot, class 3 *) exact SMF3.
      - (* W7  the zalloc hook's malloc trace is one of the run's *)
        apply atraces_inA; [exact ATR| unfold ATRACES_A; left; reflexivity].
      - (* W8  0 < zlength (d_prog d) *) exact PLP.
      - (* W9  arm_room d *) exact ROOM.
      - (* W10 aresv_ok *) exact ARS.
      - (* W11 FRAME: the arm's cells at sp, the out slot among them *) exact FRC1.
      - (* W12 FRAME-SIZE: sp + |frame| = ac_sp F *) rewrite (FSZw (wz 0)); lia.
      - (* W13 OUT-SLOT (the contract set): sp + |flo| + 8 <= ac_sp F - 32 *) clear - EFL ESPn; lia.
      - (* W14 SP-ALIGN: sp mod 16 = 0 *) clear - A32 ESPn; Z.div_mod_to_equations; lia.
      - (* W15 SP-LOW: room below for want_inf *) unfold ARM_STACK_A, A_wisiteS.WI_STACK_A, KILL_STACK_A; lia.
      - (* W16 HN: 0 or the out slot's address *) right; rewrite EFL; reflexivity.
      - (* W17 the slot is a word *) rewrite EFL; reflexivity.
      - (* W18 RA: even *) unfold A18_segA.A18_RET_W; rewrite unsigned_lit by (cbn; lia); reflexivity.
      - (* W19 frm0 fc *) exact FRM. }
    cbv beta. intros [w d1] s1' RNG1 ms1 (FPLE1 & PO1).
    cbv beta iota delta [A_wisiteS.wiA_postA] in PO1.
    destruct PO1 as (u0 & u1 & u2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & FR1 & fc1 & m3 & c1 & pv & hv'
                     & -> & FRM1 & MC3 & FRC3 & PR13 & DI1 & MF1 & WV13 & WR).
    cbn [fst snd]. cbv beta iota.
    assert (FP1 : fpA F RNG1)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG1 RNG _ _ m AOKs HP FPLE1 FP).
    assert (PVR : 0 <= pv < 2^64)
      by (destruct w as [[[[slot hnv] z] ist]|]; [destruct WR as (X0 & _); lia| destruct WR as [-> _]; lia]).
    assert (PR03 : presFA AI F (winVA F) m m3) by (eapply (ASpPres.presFA_trans AI F); [exact P01| exact PR13]).
    assert (AK3 : afkA F m3) by exact (ASpKitS.afk_keepVA AI F m1 m3 AOK PR13 AK1).
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d1 s1' m3 c1) MC3) as (LA3 & LBL3 & errv3 & MO3).
    pose proof MO3 as MO3'.
    destruct MO3' as (V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & SPC3
                      & MI3 & STK3 & AUX3 & RTC3 & SZ03 & SW3 & SHZV3 & GLOB3 & VHU3 & PEN3).
    destruct (A38_kitA.frame_rngs38A F RNG1 AOK ESP FP1) as (RSo1 & RIMG1).
    (* ==== a18A_s1: s8 = 2 ; 424(s1) := s4 (the op index) ; NULL -> the shared exit | A18_CAP ==== *)
    apply im_prefix.
    assert (C424 : rw_cells psegs m3 (ac_s1 F + 424) [C8 (wz (ax_424 X))])
      by exact (AFrameWA.aframe_wordA F T X hv' sn st h2 fsv m3 53 ltac:(lia) FRC3).
    eapply (A18_segA.a18A_s1 FR1 fc1 (ac_s1 F) (V_A F) _ RNG1 m3 pv (wz (ax_424 X)));
      [ exact PVR | exact C424 | exact MI3 | clear - S1R; lia | clear - S1R; lia | apply RSo1; lia | ].
    intros m4 C424' MI4 MU34 WM34.
    (* ---- the frame with the op index parked at 424, and the invariant at m4 ---- *)
    assert (FRC4 : aframeA F T (AFrameWA.ascr_set424 X 18) hv' sn st h2 fsv m4)
      by exact (AFrameWA.aframe_set424A F T X hv' sn st h2 fsv m3 m4 18 FRC3 MU34 WM34 C424').
    assert (STK4 : stk psegs m4 (ac_lo F) (ac_sp F)).
    { apply (AFrameWA.stk_frame_wA F T (AFrameWA.ascr_set424 X 18) hv' sn st h2 fsv [(ac_s1 F + 424, ac_s1 F + 432)] m3 m4
               FSV ESP LO1 STK3 MU34 WM34); [| exact FRC4].
      cbn [disjoint_from]. split; [left; lia| exact I]. }
    assert (V4 : VAT psegs m4 (V_A F) c1).
    { unfold VAT in V3 |- *. eapply rw_cells_transport; [exact V3| exact MU34| exact WM34|]. rewrite vcells_size.
      cbn [disjoint_from]. split; [left; clear - VLO S1R; unfold ARM_STACK_A, VSIZE in *; lia| exact I]. }
    destruct (A4_ubA.minvc_vw4u AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG1 d1 d1 s1' m3 m4 [(ac_s1 F + 424, ac_s1 F + 432)]
                c1 c1 LA3 LBL3 errv3 MO3 AOKs MU34 WM34) as (MC4 & P34).
    { apply warmA_cons_stk; [clear - S1R ESPn; lia| clear - ESPn; lia| apply warmA_nil]. }
    { constructor; [right; cbn [fst snd]; clear - S1R ESPn; lia| constructor]. }
    { exact MI4. }
    { exact STK4. }
    { exact V4. }
    { exact REL3. }
    { exact WF3. }
    { exact (dkeepA_refl d1). }
    { reflexivity. }
    { reflexivity. }
    assert (AK4 : afkA F m4) by exact (ASpKitS.afk_keepVA AI F m3 m4 AOK P34 AK3).
    assert (PR04 : presFA AI F (winVA F) m m4) by (eapply (ASpPres.presFA_trans AI F); [exact PR03| exact P34]).
    split.
    - (* ===== want_inf gave NULL: SKIP ===== *)
      intros PV0.
      destruct w as [[[[slot hnv] z] ist]|]; [destruct WR as (X0 & _); exfalso; clear - X0 PV0; lia|].
      apply evt_done. cbv beta iota.
      apply A_hsiteA.implMDA_retD'.
      eapply (skip18A F RNG RNG1 d d1 s1' m m4 c1 T (AFrameWA.ascr_set424 X 18) hv' sn st h2 fsv 1);
        [ exact FPLE1 | exact FP1 | exact ESP | exact AOK | exact MC4 | exact FSV | exact FRC4 | exact AK4 | reflexivity
        | exact PR04 | exact DI1 | exact (ATopKitA.mf_of_mfA _ _ _ MF1) | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia
        | exact FRM1 ].
    - (* ===== a stream: the rest of the arm ===== *)
      intros PNZ.
      destruct w as [[[[slot hnv] z] ist]|]; [| destruct WR as [PV0 _]; exfalso; clear - PV0 PNZ; lia].
      destruct WR as (PVP & SLT & HNR & NTH & PWSL & HVE).
      assert (HV' : hv' = wz hnv)
        by (rewrite HVE; destruct (Z.eqb_spec (ac_s1 F + 568) 0) as [E0|N0]; [exfalso; clear - E0 S1R; lia| reflexivity]).
      clear HVE. subst hv'.
      apply evt_done. cbv beta iota zeta.
      destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d1 s1' m4 c1) MC4) as (LA4 & LBL4 & errv4 & MO4).
      eapply (KZ RNG1 d1 s1' m4 c1 LA4 LBL4 errv4 slot hnv ist z pv FR1 fc1);
        [ exact FPLE1 | exact FP1 | exact PR04 | exact MF1 | exact DI1 | exact MO4 | exact FRC4 | exact AK4
        | exact SLT | exact NTH | exact PWSL | exact PVP | exact HNR | exact FRM1 ].
  Qed.
End Arm18HeadA.
