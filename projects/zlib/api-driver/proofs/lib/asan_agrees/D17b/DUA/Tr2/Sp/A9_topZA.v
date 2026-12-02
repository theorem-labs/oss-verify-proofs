(*                     (row A_A09, SECOND WRITER on           's word          ; split agreed with                 ): THE r2
   RE-STATEMENT of A9_topZA over the r2 walk Sp/A9_segA (         , published         ). Base:          's retarget
            (frozen in                              ) of 11-15         D17b/DUA/Sp/A9_topZA.v (md5
                                   ); the r2 ASan pin (api r2         , ASan         , lps         ); names kept (   (c)).
   Row A_A09's head (want_def .. the reads .. the locals). A walk-internal lemma: A9_topA (         ) uses arm9_headA.
   Its statement = a09/drafts/headA.stmt md5          (                        ,                    ), word for word.
   HEADER MAP (11-15 -> r2; target_run + offset only; the walk's own map: A9_segA l.10-20):
   (a) the entry (arm_regsA, ArmStmtA l.745): op index s5 (x21) -> s4 (x20); SHB s8 (x24) -> s6 (x22); V s11 (x27) ->
       s10 (x26); r2 also fixes s7 = shadow_of FB, s8 = FB + 160, s9 = V + 576, s11 = V + 192 (11-15: s7, s8 = SHB, s9 = 1,
       s11 = V fixed; s6 and s10 binders).
   (b) frame words (aflo_cells, ArmStmtA l.256): the op index parked at 424 (word 53; 11-15: 496, word 62); l1's address
       at 240 (word 30; 11-15: 232, word 29); l2's address at 200 (word 25), loaded into a4 by the first read (q9_r1;
       11-15: 184, word 23, into a2 at the locals).
   (c) deflatePending's entry (ra = + 0x1e68): a4 = FB + 192 (new), s6 = SHB, s7 = shadow_of FB, s8 = 2 (the rc preset;
       11-15: s6), s9 = V + 576, s10 = V, s11 = V + 192 (11-15: a4 free, s7 shadow, s8 SHB, s9 1, s10 free, s11 V).
   (d) no stream (SKIP): + 0x4818 (A9_TAIL) -> + 0x565c (A9_OUT: s4 := [424]) -> falls into + 0x5660 (A9_ACCT = A_T_CLAMP)
       with s8 = 2 = DSL_SKIP (11-15: s5 := [496], s6 = 2, a jump to the clamp + 0x58e8).
   CHANGED STATEMENT (old -> new), arm9_headA: register binders `.. s2 s3 s4 s6 s10 ..` -> `.. s2 s3 s5 ..`; the entry
   `arm_regsA F .. s2 s3 s4 (wz 9) s6 s10 ..` -> `arm_regsA F .. s2 s3 (wz 9) s5 ..`; `A_tr_closeA.arm_clampQA .. s0 s10`
   -> `.. s0` (r2's signature, A_tr_closeA l.491); the continuation [KZ]: binder y14 dropped, its machine state as (c).
   No premise added or removed. PROOF (r2 edits): the intros; C240 (word 30), C184 /      dropped; q9_loc's r2 premise
   list; q9_out from word 53; arm_clampQ_introA's 24 holes; two Forall proofs given their disjuncts (      2.011 s u). *)
(*                   (G2 piece 4): ARM 9 [def_prime] OF THE ORIGINAL ASan IMAGE (dsl_step inlined in target_run),
   THE TOP's HEAD, at the CONCRETE representation (the     's word of       ): from the arm's entry (the contract's
   register file, s5 = 9) to deflatePending's entry (a stream in hand, the two int locals in scope and zeroed, the op
   index parked in the frame word 496), with THE REST OF THE ARM AS ONE CONTINUATION PREMISE [KZ] (the model's
   A9_modelA.p9A_someM, to       's post A_tr_closeA.arm_clampQA); the exit without a stream (SKIP) is closed here.
   A lemma with a premise, NOT the contract's statement. UNREAD.
   THE PATH: q9_s0 (the out slot := 0), the invariant closed over that stack window, want_def (WSITE): my arm 11
   head's lines (A11_topZA r1 763a7bc9), spliced by line range;       's phase invariant at the memory after
   want_def; the model's choice and 16-bit read against the three inlined reads and the park (A9_topPA.p9_preA);
   the LOCALS: the contract's locals fact afkA is opened at the two ints (fake frame + 176 with shadow byte 22,
   + 192 with shadow byte 24) by       's A_inllwA.afk_split2A, q9_loc's write closes by A_inllwA.lw_close over the
   contract's window winArmA F, the rest of the locals rides by loc_rest2_lwA; no stream: q9_tail poisons the two
   shadow bytes again, afk_join2A gives afkA back, q9_out reloads the op index, the clamp entry with s6 = 2 (SKIP).
   Every proof ends in Qed; no stand-in declarations. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2 DeflateHpk.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem SysStep Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2 Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA CalleeF6a ImplA ImplAKit FrameOccA Callee6a Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZHooksD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen DslRunD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA ArmKit25A LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hsiteS A_hsiteA A_zallocA A_sitesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA A_nsiteS A_copyCS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_wdsiteS A_ksiteS LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpPres AFpZoneA A_tr_tailA A_tr_closeA ASpKitS ATopKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_copyTA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require A10_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_ksiteS A8_lemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import A8_modelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_axA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_d2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Printf_model Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require A_copyL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.   (* H35: the RELRO cells' laws *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtAS.   (*       's: arm_stmtAxTS *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A9_segA A9_topPA A9_modelA A_inllwA A_inlrdS ASegKitA AFrameWA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.

Section Arm9HeadA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation hp := LibRepA.hpA.

  (** the arm-family equation, at the ASan allocator and stdout *)
  Hypothesis Z9 : zstepD 9%N = ZArmsGen.op_def_prime (amallocD RESV) afreeD psa_so set_so_psa.
  Hypothesis LR_FRAMEc : forall m m' d ps LA LBL, LIB m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> LIB m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, LIB m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> LIB m d' ps LA LBL.
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  (** the site: want_def *)
  Hypothesis WSITE : A_wdsiteS.want_def_siteA_stmt RESV LIB hp AI glob_shzA.

  (** THE HEAD: the arm's entry to deflatePending's entry; [KZ] = the rest of the arm with a stream *)
  Lemma arm9_headA : forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell)
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32) (m : mem),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG -> MemInvA LIB hp AI glob_shzA F RNG d s m ->
    cells_size fsv = 104%nat -> aframeA F T X hv sn st h2 fsv m -> afkA F m ->
    dinv d -> arm_roomA d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV -> frm0 fc ->
    (forall (RNG1 : footprint) (d1 d3 : DS) (s1 : PStateA) (mZ m5 : mem) (c1 c3 : vmc) (LA LBL : list ablk3)
            (errv : word) (slot : N) (hn : Z) (z : zstrm) (ds : deflate_state) (pv b0 b1 b2 : Z)
            (FR3 : bvmap 5 word) (fc3 : bv 32) (y5 y6 y7 y13 y15 y16 y17 y28 y29 y30 y31 : word),
       fpk (ac_L F) RNG RNG1 -> fpA F RNG1 ->
       presFA AI F (winVA F) m mZ -> mf 6 d d1 -> dinv d1 ->
       A_inlrdS.axWA LIB hp AI glob_shzA (winArmA F) F RNG1 mZ d1 d1 LA LBL (pws c1) (ac_s1 F)
         (aframe_cells (ac_fr F) T (AFrameWA.ascr_set424 X (Z.of_N 9%N)) (wz hn) sn st h2 fsv) 0 d3 s1 m5 c3 [] errv ->
       A_inllwA.loc_rest2A (ac_fr F) 144 4 18 160 4 20 m5 ->
       rw_cells psegs m5 (Z.shiftr (ac_fr F) 3 + SHB + 22) [C1 (Z_to_bv 8 4)] ->
       rw_cells psegs m5 (Z.shiftr (ac_fr F) 3 + SHB + 24) [C1 (Z_to_bv 8 4)] ->
       rw_cells psegs m5 (ac_fr F + 176) [C4 (wz 0)] -> rw_cells psegs m5 (ac_fr F + 192) [C4 (wz 0)] ->
       (slot < 16)%N -> nthN slot (d_h d1) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
       nthN slot (pws c1) 0 = pv -> 0 < pv < 2^64 -> 0 <= hn < 2^64 ->
       0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 ->
       frm0 fc3 -> mv_h c3 = mv_h c1 ->
       implMDA RNG1 (A9_modelA.p9A_someM slot hn z ds (Z.to_N b0 mod 18)%N (b1 + 256 * b2) d3) s1
         (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG 9%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0)
         (MS (mkR (wz A9_segA.A9_RET_PEND) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 s0 (wz (ac_s1 F))
                  (wz pv) (wz (ac_fr F + 176)) (wz (ac_fr F + 192)) y13 (wz (ac_fr F + 192)) y15 y16 y17
                  (wz pv) (wz (b0 mod 18)) (wz b1) (wz (b2 * 256)) (wz SHB) (wz (Z.shiftr (ac_fr F) 3 + SHB)) (wz 2)
                  (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) y28 y29 y30 y31)
             FR3 (wz AddrA.f_deflatePending) fc3 None m5 (seg_rom psegs))) ->
    implMDA RNG (zstepD 9%N d) s
      (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG 9%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0)
      (MS (arm_regsA F ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz (Z.of_N 9%N)) s5
                     t3 t4 t5 t6)
          FR (wz (A_ARM_ENTRY 9%N)) fc None m (seg_rom psegs)).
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
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ROOM as (RM1 & RM2 & RM3).
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    destruct VFK as (cf & INF & VSZ).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    assert (WVA : forall a, winVA F a -> winArmA F a)
      by (intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia).
    rewrite Z9, A9_modelA.op_def_primeA_split.
    (* ---- target_run's frame, split at the out slot ---- *)
    unfold aframeA, aframe_cells in AF.
    set (flo := aflo_cells (ac_fr F) T X) in *.
    set (fhi := afhi_cells sn st h2 fsv) in *.
    assert (FLO : Z.of_nat (cells_size flo) = 568) by (subst flo; rewrite aflo_cells_size; reflexivity).
    assert (FSZw : forall w, Z.of_nat (cells_size (flo ++ C8 w :: fhi)) = 704).
    { intros w. change (flo ++ C8 w :: fhi) with (aframe_cells (ac_fr F) T X w sn st h2 fsv).
      rewrite (aframe_cells_size _ _ _ _ _ _ _ _ FSV). reflexivity. }
    assert (FHI : Z.of_nat (cells_size fhi) = 128).
    { pose proof (FSZw hv) as E. rewrite cells_size_app in E. cbn [cells_size csize] in E. lia. }
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m (ac_s1 F) flo (C8 hv :: fhi)) AF)
      as [FLO1 FR568].
    rewrite FLO in FR568.
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m (ac_s1 F + 568) [C8 hv] fhi)
                  FR568) as [S568 FHI1].
    change (Z.of_nat (cells_size [C8 hv])) with 8 in FHI1.
    replace (ac_s1 F + 568 + 8) with (ac_s1 F + 576) in FHI1 by lia.
    (* ==== q11_s0: the out slot := 0 ; want_def(V, &out) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    unfold arm_regsA. change (A_ARM_ENTRY 9%N) with A9_segA.A9_ENTRY.
    eapply (A9_segA.q9_s0 FR fc (ac_s1 F) (V_A F) (ac_fr F) _ RNG m hv);
      [ exact S568 | exact MI | unfold ARM_STACK_A in *; lia | unfold ARM_STACK_A in *; lia
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| unfold ARM_STACK_A in *; lia| lia] | ].
    intros m2 C568' MI2 MU2 WM2.
    (* ---- the invariant after the store (A_minvA.minvc_close_armA, a stack-window footprint) ---- *)
    set (W0 := [(ac_s1 F + 568, ac_s1 F + 576)]) in MU2.
    assert (WA0 : warmA F W0 []).
    { subst W0. apply warmA_cons_stk; [unfold ARM_STACK_A in *; lia| lia|]. apply warmA_nil. }
    assert (DW0 : forall A0 n0, A0 + n0 <= ac_s1 F + 568 \/ ac_s1 F + 576 <= A0 -> disjoint_from W0 A0 n0).
    { intros A0 n0 H. subst W0. cbn [disjoint_from]. split; [lia| exact I]. }
    assert (FRC2 : rw_cells psegs m2 (ac_s1 F) (flo ++ C8 (wz 0) :: fhi)).
    { apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m2 (ac_s1 F) flo
                      (C8 (wz 0) :: fhi))). split.
      - eapply rw_cells_transport; [exact FLO1| exact MU2| exact WM2|]. apply DW0. rewrite FLO. left; lia.
      - rewrite FLO. apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m2
                                     (ac_s1 F + 568) [C8 (wz 0)] fhi)). split; [exact C568'|].
        change (Z.of_nat (cells_size [C8 (wz 0)])) with 8. replace (ac_s1 F + 568 + 8) with (ac_s1 F + 576) by lia.
        eapply rw_cells_transport; [exact FHI1| exact MU2| exact WM2|]. apply DW0. right; lia. }
    destruct (stk_split psegs m (ac_lo F) (ac_s1 F) (ac_sp F) STK ltac:(unfold ARM_STACK_A in *; lia)) as [STLm _].
    assert (ST2lo : stk psegs m2 (ac_lo F) (ac_s1 F)).
    { eapply stk_transport_disjoint; [exact STLm| exact MU2| exact WM2|]. apply DW0. left. lia. }
    assert (ST2F : stk psegs m2 (ac_lo F) (ac_sp F)).
    { pose proof (stk_release psegs m2 (ac_lo F) (ac_s1 F) _ ST2lo FRC2 ltac:(unfold ARM_STACK_A in *; lia)) as X0.
      rewrite (FSZw (wz 0)) in X0. replace (ac_s1 F + 704) with (ac_sp F) in X0 by lia. exact X0. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (In_LBa_fk _ _ _ _ INF))
      as (VB0 & _ & VBB).
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in VB0, VBB.
    assert (V2 : VAT psegs m2 (V_A F) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU2| exact WM2|]. rewrite vcells_size. apply DW0. left.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A in *. lia. }
    assert (SO2 : stdout_file m2 (psa_so s)).
    { eapply (A_hsiteA.stdout_file_munchA W0 m m2); [exact SO| exact MU2| exact WM2| |]; apply DW0; left;
        unfold ARM_STACK_A in *; lia. }
    assert (SZ2 : stk_shz0 psegs m2 (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0, shz0, u8ro in *.
      eapply bytes_at_transport; [exact SZ0| exact MU2|]. rewrite repeat_length, nshz_val by (unfold ARM_STACK_A in *; lia).
      apply DW0. left. rewrite shadow_of_div. unfold ARM_STACK_A, SHB in *. clear - AL AH ALO ALS AAB AB47 ESPn.
      Z.div_mod_to_equations; lia. }
    assert (SCR2 : scratch_okA m2 d LA).
    { eapply (A_hsiteA.scratch_okA_munchA W0 m m2 d d LA); [exact SCR| reflexivity| exact MU2| exact WM2| | | | |].
      1-4: apply DW0; left; unfold ARM_STACK_A in *; lia.
      intros b Hb. pose proof (blkA_range AI _ _ _ F LA LBL m b HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb))
        as (_ & _ & BT). apply DW0. left. unfold ARM_STACK_A in *. lia. }
    assert (MC2 : MemInvAc LIB hp AI glob_shzA F RNG d s m2 c).
    { apply (A_minvA.minvc_close_armA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
               F RNG d d s s m m2 W0 [] c c LA LBL errv MO0 AOKs MU2 WM2 WA0);
        [ intros iv [] | exact MI2 | exact ST2F | exact SO2 | reflexivity | exact SZ2 | exact SCR2 | exact V2 | exact REL
        | exact WF | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
        | reflexivity | reflexivity | reflexivity ]. }
    assert (P02 : presFA AI F (winVA F) m m2)
      by exact (A_minvA.presF_armA AI F RNG s LA LBL m m2 W0 [] HP AOKs MU2 WM2 WA0 (fun iv H => match H with end)).
    assert (AK2 : afkA F m2) by exact (ASpKitS.afk_keepVA AI F m m2 AOK P02 AK).
    (* ==== want_def(V, &out) (WSITE) ==== *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m2 c) MC2) as (LA2 & LBL2 & errv2 & MO2).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (WSITE F RNG d s m2 c LA2 LBL2 errv2 (ac_s1 F + 568) (ac_s1 F) flo fhi (wz 0));
        [ exact AOKs | exact FP | exact MO2 | exact DI | exact SMF0 | exact SMF3
        | apply atraces_inA; [exact ATR| unfold ATRACES_A; left; reflexivity]
        | unfold A_d2wStmt.D2W_FREE_RAS;
          repeat (apply Forall_cons; [apply atraces_inA; [exact ATR| unfold ATRACES_A; cbn [In]; tauto]|]); apply Forall_nil
        | exact PLP | exact ROOM | exact ARS | exact FRC2
        | rewrite (FSZw (wz 0)); lia
        | clear - FLO ESPn; lia   (* r1: the contract set r4 (board                  ): the out slot below ac_sp F - 32 *)
        | clear - A32 ESPn; Z.div_mod_to_equations; lia
        | unfold ARM_STACK_A, A_wdsiteS.WD_STACK_A, KILL_STACK_A; lia
        | right; rewrite FLO; reflexivity
        | unfold A9_segA.A9_RET_WD; rewrite unsigned_lit by (cbn; lia); reflexivity
        | exact FRM ]. }
    cbv beta. intros [w d1] s1' RNG1 ms1 (FPLE1 & PO1).
    cbv beta iota delta [A_wdsiteS.wdA_postA] in PO1.
    destruct PO1 as (u0 & u1 & u2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & FR1 & fc1 & m3 & c1 & pv & hv'
                     & -> & FRM1 & MC3 & FRC3 & PR23 & DI1 & MF1 & WV23 & WR).
    cbn [fst snd]. cbv beta iota.
    pose proof (ATopKitA.mf_of_mfA _ _ _ MF1) as MF1'.
    assert (PR03 : presFA AI F (winVA F) m m3) by (eapply (ASpPres.presFA_trans AI F); [exact P02| exact PR23]).
    assert (AK3 : afkA F m3) by exact (ASpKitS.afk_keepVA AI F m2 m3 AOK PR23 AK2).
    assert (FP1 : fpA F RNG1)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG1 RNG _ _ m AOKs HP FPLE1 FP).
    (* ---- where the fake frame lies (as       's A38_kitA.layout38A derives it) ---- *)
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    assert (FS : 1128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    assert (FBL : AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= ATOP).
    { clear - FKF FS AL. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
      lia. }
    assert (AMB : amem_rng (ac_fr F) 512).
    { clear - FKF FS AL AH. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
      unfold amem_rng, SHB, HIGHMEM_LO. lia. }
    assert (SHD : Z.shiftr (ac_fr F) 3 = ac_fr F / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    assert (S1R : 0 <= ac_s1 F /\ ac_s1 F + 704 <= 2 ^ 47 /\ ATOP + 4096 <= ac_s1 F)
      by (unfold ARM_STACK_A in ALS; clear - ALO ALS AAB AB47 ESPn AL AH; lia).
    (* ---- the invariant after want_def, opened; the phase invariant with no new block, based at this memory ---- *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d1 s1' m3 c1) MC3) as (LA3 & LBL3 & errv3 & MO3).
    pose proof FP1 as (FSTK1 & _ & _ & _ & _ & _ & _ & FFR1 & FFRS1).
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m3 (ac_s1 F) flo
                         (C8 hv' :: fhi)) FRC3) as [FLO3 _].
    assert (PC1 : d_pc d1 <= d_fe d1) by (pose proof (mfa_pc _ _ _ MF1); pose proof (mfa_fe _ _ _ MF1); lia).
    assert (AX0 : ax8A LIB hp AI glob_shzA F RNG1 m3 d1 d1 LA3 LBL3 (pws c1) (ac_s1 F) (flo ++ C8 hv' :: fhi) 0 d1
                    s1' m3 c1 [] errv3).
    { pose proof MO3 as (_ & _ & _ & CH3 & _ & _ & LR3 & _).
      split; [exact MO3|]. split; [exact FRC3|]. split; [rewrite (FSZw hv'); lia|].
      split; [unfold ARM_STACK_A in *; lia|].
      split; [intros a Ha HC; split; [reflexivity| auto]|].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [constructor; try reflexivity; try lia; exists []; reflexivity|].
      split; [exact DI1|]. split; [reflexivity|]. split; [exact LR3|].
      exact (arena_chain_blocks_ofA _ _ _ _ CH3). }
    (* ==== the model's choice and 16-bit read against the three inlined reads and the park (A9_topPA.p9_preA), at
            V's window ==== *)
    eapply (A9_topPA.p9_preA AI glob_shzA GS_ACI ACI_FILE ACI_BUF
              (fun b v => A9_modelA.p9A_restM w b v) (winVA F) F RNG1 m3 d1 d1 LA3 LBL3 (pws c1) 0 d1 s1' m3 c1 errv3
              T X hv' sn st h2 fsv (Z.of_N 9%N) (wz pv));
      [ intros a Ha; exact Ha | exact AX0 | exact AOK | exact ESP | exact FP1 | exact FSV
      | rewrite (mfa_prog _ _ _ MF1); exact PLP | lia | ].
    intros d3 m4 c3 b0 b1 b2 y1' y10 y11 y12 y13 AX3 B0R B1R B2R MVH PR34.
    cbv beta.
    assert (AK4 : afkA F m4) by exact (ASpKitS.afk_keepVA AI F m3 m4 AOK PR34 AK3).
    set (X9 := AFrameWA.ascr_set424 X (Z.of_N 9%N)) in *.
    (* the invariant over the contract's window (the arm writes locals from here on) *)
    assert (AXL4 : A_inlrdS.axWA LIB hp AI glob_shzA (winArmA F) F RNG1 m3 d1 d1 LA3 LBL3 (pws c1) (ac_s1 F)
                     (aframe_cells (ac_fr F) T X9 hv' sn st h2 fsv) 0 d3 s1' m4 c3 [] errv3).
    { destruct AX3 as (X1 & X2 & X3 & X4 & X5 & X6).
      split; [exact X1|]. split; [exact X2|]. split; [exact X3|]. split; [exact X4|]. split; [| exact X6].
      eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact X5| exact WVA]. }
    pose proof AXL4 as (MO4 & FRM4 & _). cbn [app] in MO4.
    pose proof MO4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI4 & _).
    (* the frame word that holds l1's address: r2 240 (aflo_cells word 30; 11-15: 232, word 29); l2's address (r2: the
       frame word 200) was loaded into a4 by the first read (A9_segA.q9_r1, inside A9_topPA.p9_preA), so the 11-15
       frame word 184 (into a2 at the locals) is gone *)
    pose proof FRM4 as FRM4u. unfold aframe_cells in FRM4u.
    assert (C240 : rw_cells psegs m4 (ac_s1 F + 240) [C8 (wz (ac_fr F + 176))])
      by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 30 FRM4u)).
    assert (R240 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG1 (ac_s1 F + 240) 8)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK1| unfold ARM_STACK_A in *; lia| lia]).
    (* ==== THE LOCALS: afkA opened at the two ints (+ 176, shadow byte 22 ; + 192, shadow byte 24) ==== *)
    destruct (A_inllwA.afk_split2A F m4 144%nat 4%nat 18%nat 160%nat 4%nat 20%nat (-8) (-8)
                ltac:(lia) ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) eq_refl eq_refl AK4)
      as (REST4 & (j1 & L1) & (j2 & L2) & SH1 & SH2).
    replace (ac_fr F + A_FK_LOC + Z.of_nat 144) with (ac_fr F + 176) in L1 by (unfold A_FK_LOC; lia).
    replace (ac_fr F + A_FK_LOC + Z.of_nat 160) with (ac_fr F + 192) in L2 by (unfold A_FK_LOC; lia).
    replace (shadow_of (ac_fr F) + 4 + Z.of_nat 18) with (Z.shiftr (ac_fr F) 3 + SHB + 22) in SH1
      by (unfold shadow_of; lia).
    replace (shadow_of (ac_fr F) + 4 + Z.of_nat 20) with (Z.shiftr (ac_fr F) 3 + SHB + 24) in SH2
      by (unfold shadow_of; lia).
    assert (R22 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG1 (Z.shiftr (ac_fr F) 3 + SHB + 22) 1)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFRS1| unfold shadow_of; lia| unfold shadow_of; lia]).
    assert (R24 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG1 (Z.shiftr (ac_fr F) 3 + SHB + 24) 1)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFRS1| unfold shadow_of; lia| unfold shadow_of; lia]).
    assert (RL1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG1 (ac_fr F + 176) 4)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFR1| lia| lia]).
    assert (RL2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG1 (ac_fr F + 192) 4)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFR1| lia| lia]).
    set (W4 := [(Z.shiftr (ac_fr F) 3 + SHB + 22, Z.shiftr (ac_fr F) 3 + SHB + 23); (ac_fr F + 176, ac_fr F + 180);
                (Z.shiftr (ac_fr F) 3 + SHB + 24, Z.shiftr (ac_fr F) 3 + SHB + 25); (ac_fr F + 192, ac_fr F + 196)]).
    assert (LWP : A_inllwA.lw_piecesA F W4).
    { unfold A_inllwA.lw_piecesA. subst W4.
      repeat (apply Forall_cons;
              [cbn [fst snd]; unfold A_FK_LOC, A_FK_LSH_LO, A_FK_LSH_HI, V_A, A_V_OFF, shadow_of;
               first [left; lia| right; lia]|]).
      apply Forall_nil. }
    assert (LWR : Forall (fun iv : Z * Z =>
                (ac_fr F + A_FK_LOC + Z.of_nat 144 <= fst iv /\ snd iv <= ac_fr F + A_FK_LOC + Z.of_nat (144 + 4))
                \/ (ac_fr F + A_FK_LOC + Z.of_nat 160 <= fst iv /\ snd iv <= ac_fr F + A_FK_LOC + Z.of_nat (160 + 4))
                \/ (shadow_of (ac_fr F) + 4 + Z.of_nat 18 <= fst iv
                    /\ snd iv <= shadow_of (ac_fr F) + 4 + Z.of_nat (S 18))
                \/ (shadow_of (ac_fr F) + 4 + Z.of_nat 20 <= fst iv
                    /\ snd iv <= shadow_of (ac_fr F) + 4 + Z.of_nat (S 20))
                \/ (V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE)) W4).
    { (*      (        ): each piece's own disjunct (the 11-15 `first [..]` search took 2.011 s u) *)
      subst W4.
      apply Forall_cons; [cbn [fst snd]; unfold A_FK_LOC, shadow_of; right; right; left; lia|].
      apply Forall_cons; [cbn [fst snd]; unfold A_FK_LOC, shadow_of; left; lia|].
      apply Forall_cons; [cbn [fst snd]; unfold A_FK_LOC, shadow_of; right; right; right; left; lia|].
      apply Forall_cons; [cbn [fst snd]; unfold A_FK_LOC, shadow_of; right; left; lia|].
      apply Forall_nil. }
    destruct w as [[[[slot hnv] z] ds0]|].
    2: { (* ======== no stream: SKIP ======== *)
      destruct WR as (-> & _).
      cbv beta iota delta [A9_modelA.p9A_restM].
      apply A_hsiteA.implMDA_retD'.
      eapply (A9_segA.q9_loc FR1 fc1 (ac_s1 F) (V_A F) (ac_fr F) _ RNG1 m4 0 (Z_to_bv 8 (-8)) (Z_to_bv 8 (-8)) j1 j2);
        [ lia | exact AMB | lia | lia | lia | left; rewrite SHD; unfold SHB; clear - S1R FBL AL AH; Z.div_mod_to_equations; lia
        | exact MI4 | exact C240 | exact SH1 | exact SH2 | exact L1 | exact L2
        | exact R240 | exact R22 | exact R24 | exact RL1 | exact RL2
        | | intros m5 P0; exfalso; apply P0; reflexivity ].
      intros m5 _ MU5 WM5 MI5 C22 C24 CL1 CL2. fold W4 in MU5.
      destruct (A_inllwA.lw_close LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF (winArmA F) F RNG1 m3 d1 d1
                  LA3 LBL3 (pws c1) (ac_s1 F) _ 0 d3 s1' m4 m5 c3 [] errv3 W4 (fun a H => H) AXL4 AOKs MI5 MU5 WM5 LWP)
        as (AX5 & KS5).
      pose proof (A_inllwA.loc_rest2_lwA F 144%nat 4%nat 18%nat 160%nat 4%nat 20%nat m4 m5 W4 AOKs
                    ltac:(lia) ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) ltac:(lia) MU5 LWR REST4) as REST5.
      (* ---- q9_tail: the two shadow bytes poisoned again ---- *)
      eapply (A9_segA.q9_tail FR1 fc1 (ac_s1 F) (V_A F) (ac_fr F) _ RNG1 m5 (Z_to_bv 8 4) (Z_to_bv 8 4));
        [ exact AMB | exact MI5 | exact C22 | exact C24 | exact R22 | exact R24 | ].
      intros m6 MU6 WM6 MI6 C22' C24'.
      set (W2 := [(Z.shiftr (ac_fr F) 3 + SHB + 22, Z.shiftr (ac_fr F) 3 + SHB + 23);
                  (Z.shiftr (ac_fr F) 3 + SHB + 24, Z.shiftr (ac_fr F) 3 + SHB + 25)]) in MU6.
      assert (LWP2 : A_inllwA.lw_piecesA F W2).
      { unfold A_inllwA.lw_piecesA. subst W2.
        repeat (apply Forall_cons;
                [cbn [fst snd]; unfold A_FK_LOC, A_FK_LSH_LO, A_FK_LSH_HI, V_A, A_V_OFF, shadow_of;
                 first [left; lia| right; lia]|]).
        apply Forall_nil. }
      assert (LWR2 : Forall (fun iv : Z * Z =>
                  (ac_fr F + A_FK_LOC + Z.of_nat 144 <= fst iv /\ snd iv <= ac_fr F + A_FK_LOC + Z.of_nat (144 + 4))
                  \/ (ac_fr F + A_FK_LOC + Z.of_nat 160 <= fst iv /\ snd iv <= ac_fr F + A_FK_LOC + Z.of_nat (160 + 4))
                  \/ (shadow_of (ac_fr F) + 4 + Z.of_nat 18 <= fst iv
                      /\ snd iv <= shadow_of (ac_fr F) + 4 + Z.of_nat (S 18))
                  \/ (shadow_of (ac_fr F) + 4 + Z.of_nat 20 <= fst iv
                      /\ snd iv <= shadow_of (ac_fr F) + 4 + Z.of_nat (S 20))
                  \/ (V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE)) W2).
      { (*      (        ): each piece's own disjunct *)
        subst W2.
        apply Forall_cons; [cbn [fst snd]; unfold A_FK_LOC, shadow_of; right; right; left; lia|].
        apply Forall_cons; [cbn [fst snd]; unfold A_FK_LOC, shadow_of; right; right; right; left; lia|].
        apply Forall_nil. }
      destruct (A_inllwA.lw_close LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF (winArmA F) F RNG1 m3 d1 d1
                  LA3 LBL3 (pws c1) (ac_s1 F) _ 0 d3 s1' m5 m6 c3 [] errv3 W2 (fun a H => H) AX5 AOKs MI6 MU6 WM6 LWP2)
        as (AX6 & KS6).
      pose proof (A_inllwA.loc_rest2_lwA F 144%nat 4%nat 18%nat 160%nat 4%nat 20%nat m5 m6 W2 AOKs
                    ltac:(lia) ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) ltac:(lia) MU6 LWR2 REST5) as REST6.
      pose proof (ASegKitA.frameA_facts (ac_fr F) AMB) as (FB0 & FB1 & SB0 & SB1 & SEP).
      assert (CL1_6 : rw_cells psegs m6 (ac_fr F + 176) [C4 (wz 0)]).
      { apply (ShadowKitA.rw_cells_munch psegs _ m5 m6 _ _ CL1 MU6). intros x Hx. subst W2. cbn [outside].
        cbn [cells_size csize] in Hx. clear - Hx SEP. repeat split; try exact I; lia. }
      assert (CL2_6 : rw_cells psegs m6 (ac_fr F + 192) [C4 (wz 0)]).
      { apply (ShadowKitA.rw_cells_munch psegs _ m5 m6 _ _ CL2 MU6). intros x Hx. subst W2. cbn [outside].
        cbn [cells_size csize] in Hx. clear - Hx SEP. repeat split; try exact I; lia. }
      assert (AK6 : afkA F m6).
      { apply (A_inllwA.afk_join2A F m6 144%nat 4%nat 18%nat 160%nat 4%nat 20%nat (-8) (-8) [C4 (wz 0)] [C4 (wz 0)]
                 ltac:(lia) ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) eq_refl eq_refl eq_refl eq_refl REST6).
        - replace (ac_fr F + A_FK_LOC + Z.of_nat 144) with (ac_fr F + 176) by (unfold A_FK_LOC; lia). exact CL1_6.
        - replace (ac_fr F + A_FK_LOC + Z.of_nat 160) with (ac_fr F + 192) by (unfold A_FK_LOC; lia). exact CL2_6.
        - replace (shadow_of (ac_fr F) + 4 + Z.of_nat 18) with (Z.shiftr (ac_fr F) 3 + SHB + 22)
            by (unfold shadow_of; lia). exact C22'.
        - replace (shadow_of (ac_fr F) + 4 + Z.of_nat 20) with (Z.shiftr (ac_fr F) 3 + SHB + 24)
            by (unfold shadow_of; lia). exact C24'. }
      (* ---- q9_out: the op index back in s4 (r2; 11-15: s5) from the frame word 424 (aflo_cells word 53; 11-15: 496,
              word 62) ; the clamp entry with s8 = 2 = DSL_SKIP (r2; 11-15: s6) ---- *)
      pose proof AX6 as (MO6 & FRM6 & _ & _ & PR6 & _ & _ & _ & _ & MF6 & DI6 & _). cbn [app] in MO6.
      pose proof FRM6 as FRM6u. unfold aframe_cells in FRM6u.
      assert (C424_6 : rw_cells psegs m6 (ac_s1 F + 424) [C8 (wz (Z.of_N 9%N))])
        by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 53 FRM6u)).
      eapply (A9_segA.q9_out FR1 fc1 (ac_s1 F) (V_A F) (ac_fr F) _ RNG1 m6 (wz (Z.of_N 9%N)));
        [ lia | lia | exact C424_6
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK1| unfold ARM_STACK_A in *; lia| lia] | ].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      assert (MFA : mfA (6 + 0) d d3) by (eapply A8_axA.mfA_trans; [exact MF1| exact MF6| lia| lia]).
      assert (RBX : 0 <= DSL_SKIP < 2 ^ 64) by (unfold DSL_SKIP; lia).
      change (wz A9_segA.A9_ACCT) with (wz A_tr_tailA.A_T_CLAMP).   (*           r2: 11-15's A9_EXIT = r2's A9_ACCT (+0x5660 = A_T_CLAMP) *)
      refine (A_tr_closeA.arm_clampQ_introA LIB hp AI glob_shzA F RNG RNG1 9%N DSL_SKIP d d3 s1' T X9 hv' sn st h2 fsv m m6
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RBX _).
      eapply (A_copyTA.endR_of_mfA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA hp AI glob_shzA F RNG RNG1
                d d3 s1' m m6 c3 T X9 hv' sn st h2 fsv (6 + 0));
        [ exact FPLE1 | exact FP1 | exact ESP | exact AOK
        | apply (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d3 s1' m6 c3)); exists LA3, LBL3, errv3; exact MO6
        | exact FRM6 | exact AK6
        | eapply (ASpPres.presFA_trans AI F);
            [ eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR03| exact WVA] | exact PR6 ]
        | exact DI6 | exact (ATopKitA.mf_of_mfA _ _ _ MFA) | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FRM1 ]. }
    (* ======== a stream: the locals in scope, deflatePending's entry, then [KZ] ======== *)
    destruct WR as (PVR & SLT & HNR & NTH1 & PWS1 & HV).
    assert (HV' : hv' = wz hnv) by (rewrite HV; destruct (Z.eqb_spec (ac_s1 F + 568) 0); [lia| reflexivity]).
    clear HV. subst hv'.
    cbv beta iota delta [A9_modelA.p9A_restM].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (A9_segA.q9_loc FR1 fc1 (ac_s1 F) (V_A F) (ac_fr F) _ RNG1 m4 pv (Z_to_bv 8 (-8)) (Z_to_bv 8 (-8)) j1 j2);
      [ lia | exact AMB | lia | lia | lia | left; rewrite SHD; unfold SHB; clear - S1R FBL AL AH; Z.div_mod_to_equations; lia
      | exact MI4 | exact C240 | exact SH1 | exact SH2 | exact L1 | exact L2
      | exact R240 | exact R22 | exact R24 | exact RL1 | exact RL2
      | intros m5 P0; exfalso; lia | ].
    intros m5 _ MU5 WM5 MI5 C22 C24 CL1 CL2. fold W4 in MU5.
    destruct (A_inllwA.lw_close LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF (winArmA F) F RNG1 m3 d1 d1
                LA3 LBL3 (pws c1) (ac_s1 F) _ 0 d3 s1' m4 m5 c3 [] errv3 W4 (fun a H => H) AXL4 AOKs MI5 MU5 WM5 LWP)
      as (AX5 & KS5).
    pose proof (A_inllwA.loc_rest2_lwA F 144%nat 4%nat 18%nat 160%nat 4%nat 20%nat m4 m5 W4 AOKs
                  ltac:(lia) ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) ltac:(lia) MU5 LWR REST4) as REST5.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    eapply (KZ RNG1 d1 d3 s1' m3 m5 c1 c3 LA3 LBL3 errv3 slot hnv z ds0 pv b0 b1 b2 FR1 fc1);
      [ exact FPLE1 | exact FP1 | exact PR03 | exact MF1' | exact DI1 | exact AX5 | exact REST5 | exact C22 | exact C24
      | exact CL1 | exact CL2 | exact SLT | exact NTH1 | exact PWS1 | exact PVR | exact HNR | exact B0R | exact B1R | exact B2R
      | exact FRM1 | exact MVH ].
  Qed.
End Arm9HeadA.
