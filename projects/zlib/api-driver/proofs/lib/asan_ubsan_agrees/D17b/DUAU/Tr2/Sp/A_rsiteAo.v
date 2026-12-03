(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                        (                       ,            's YES       ): the AU proof of the OPENED report site, by tool r8
   (port_r4 +            , retarget_r5 +              no image literal; .str: none named here). Edits: the NRSITE redirects
   Sp.A_nsiteS -> Sites.note_siteA_r2 and Sp.A_rsiteS -> Sites.report_siteGP_r2 (         's way; R3 /     ). Nothing else. *)
(* g-residue (               ),           ;                        (a copy of       's s3g_twin         , with Require join / split and the body's whole paths): the both twin of                    (md5         ): rule 2; split partly twinned statements (DUA: Both:DAImg StdioFilesA RTlsA | shared:ModelA | Both:ShadowA StackA ShadowWrA LayoutA; DslSpec: shared:KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD DslZlibD | Both:PenvA); body whole paths to twinned texts given `Both.`: AsanW.ABase 6, AsanW.AMalloc_iface 4, D6A.ImplAKit 1, DUA.Sp.A_hsiteA 3, DUA.Sp.A_ksiteA 1, DUA.Sp.A_minvA 15, DUA.Sp.A_reportWA 2, DUA.Sp.A_rsiteA 5, DUA.Sp.A_zallocA 1. EDITION r1 (g-residue           ,        's cascade of       ): the site statement's added `(0 < zlength p -> 0 < P)` (                       ) is named PNZ and handed to the LAID both A_reportWA.rpA_run_g (its R-1, form (a)); x29 / x30 freed at dsl_note's entry (its R-3): proof only. *)
(*         (          ,                  item 2): the proof of the OPENED report site A_rsiteSo.report_siteAo_stmt: A_rsiteA's
   proof with the invariant kept open at the caller's LA / LBL / errv. dsl_report's walk (A_reportWA.rpA_run) is
   unchanged; the invariant rides through dsl_report's 16 bytes below sp by minvo_closeR (A_minvA.minvc_close_armA's
   conjuncts, the witnesses kept: pc-inflate's A_wisiteA.minvo_closeW at d' = d, c' = c);       's opened note site
   (A_nsiteSo.note_siteAo_stmt, a Section hypothesis) prints the line. The line's facts are A_rsiteA's. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_lines Printf_fmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import note_siteA_r2.   (* REDIRECT (NRSITE): Sp.A_nsiteS is the AU site note_siteA_r2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_nsiteSo. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_rsiteSo.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require report_siteGP_r2.   (* REDIRECT (NRSITE): Sp.A_rsiteS is the AU site report_siteGP_r2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_rsiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_reportWA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_ksiteA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Module PL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.

Section RsiteAo.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  (** A_rsiteA's Section hypotheses, word for word, with the opened note site for NOTE *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegs m (wa (shadow_of a)) <> None -> wview psegs m' (wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  (**       's opened note site *)
  Hypothesis NOTE : note_siteAo_stmt librep hp AI glob_shzA.

  (** A_minvA.minvc_close_armA with the opened invariant's witnesses kept, for an arm's own window (pc-inflate's
      A_wisiteA.minvo_closeW, at the same D-state and V record) *)
  Lemma minvo_closeR : forall F RNG (d : DS) s m m' W S (c : vmc) LA LBL errv,
    MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv -> actx_siteA F ->
    munch W m m' -> wmono psegs m m' -> warmA F W S -> scr_ivsA LA S ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s) ->
    stk_shz0 psegs m' (ac_sp F) ARM_STACK_A -> scratch_okA m' d LA -> VAT psegs m' (V_A F) c ->
    MemInvAo librep hp AI glob_shzA F RNG d s m' c LA LBL errv.
  Proof.
    intros F RNG d s m m' W S c LA LBL errv MO AOK MU WM WA SI MI' ST' SO' SZ' SCR' V'.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VH & (PENm & PENr)).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & UZ2 & UZ1 & RV & VIM & VAB).
    assert (INBr : In (ac_buf F) (ac_lb F ++ lib_arenaA LA ++ LBL)) by (apply in_or_app; left; exact INB).
    split; [exact V'|]. split; [exact REL|]. split; [exact WF|].
    split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.arena_chain_frame_armA; try eassumption.
             intros b Hb; exact Hb. }
    split; [exact SCR'|].
    split. { fold (LBa F LA LBL). eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.AHEAP_frame_armA; eassumption. }
    split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.librep_frame_armA; try eassumption.
             eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.arena_chain_blocks_ofA. exact CH. }
    split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.aef_cells_frame_armA; eassumption. }
    split; [exact SO'|].
    split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.bytes_at_blk_frame_armA; try eassumption;
             unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.bytes_at_blk_frame_armA; try eassumption;
             unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.errno_frame_armA; eassumption|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.astdout_ptr_cells_frame_armA; eassumption|].
    split; [exact MI'|]. split; [exact ST'|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.rauxv_ok_frame_armA; eassumption|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.rt_cells_frame_armA; eassumption|].
    split; [exact SZ'|].
    split. { unfold stk_shw, shw in *. eapply wr_at_transport; [exact SW| exact WM]. }
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shz0_V_frame_armA; eassumption|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.glob_shz_frame_armA; eassumption|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.vhull_okA_mono;
            [exact VH| exact WM| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_refl]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.penvA_m_frame_armA; eassumption| exact PENr].
  Qed.

  Theorem report_siteAo : report_siteAo_stmt librep hp AI glob_shzA.
  Proof.
    unfold report_siteAo_stmt.
    intros F RNG d s m c LA LBL errv what p W P rv sp rcw x1 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
      x27 x28 x29 x30 x31 FR fc AOK FP MO SF0 SF3 SPL SPH SP16 WS WL RV RCW FB PB SZ P0 PNZ PE PAP RP RS OB FRM0.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RVA & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A, NOTE_STACK_A in *.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    destruct (stk_split psegs m (ac_lo F) sp (ac_sp F) STK ltac:(lia)) as [STL STH].
    (* V in target_run's fake frame, below ATOP *)
    assert (VT : V_A F + 648 <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
      unfold V_A, A_V_OFF, A_V_SIZE in *. lia. }
    assert (LEN : Z.of_nat (length (to_bytes p)) = zlength p) by (unfold to_bytes, zlength; rewrite length_map; reflexivity).
    (* the model: zreport = znote of the report's line *)
    change (zreport psa_so set_so_psa what rv p d) with (znote psa_so set_so_psa (report_line what rv p) d).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    (* ==== dsl_report's walk, to dsl_note's entry ==== *)
    rewrite <- LEN.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_reportWA.rpA_run_g FR fc P (to_bytes p)) with (lo := ac_lo F).
    - exact P0.
    - rewrite LEN. exact PE.
    - exact STL.
    - lia.
    - unfold HIGHMEM_LO. lia.
    - lia.
    - exact MEMI.
    - exact (proj1 RTC).
    - exact PB.
    - rewrite LEN. exact SZ.
    - rewrite LEN. exact PNZ.
    - rewrite LEN. exact PAP.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia].
    - exact FIMG.
    - rewrite LEN. exact RP.
    - rewrite LEN. exact RS.
    - intros m' y5 y6 y7 y16 y17 y28 y29 y30 MU WM MI' ST'.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      (* ==== the invariant at dsl_note's call, opened: dsl_report wrote only its 16 bytes below sp ==== *)
      assert (DJS : forall A0 n0, A0 + n0 <= sp - 16 \/ sp <= A0 -> disjoint_from [(sp - 16, sp)] A0 n0)
        by (intros A0 n0 H; cbn [disjoint_from]; split; [lia| exact I]).
      assert (WA : warmA F [(sp - 16, sp)] []) by (apply warmA_cons_stk; [lia| lia| apply warmA_nil]).
      assert (SI : scr_ivsA LA []) by (intros iv []).
      assert (STA' : stk psegs m' (ac_lo F) (ac_sp F)).
      { eapply stk_merge; [exact ST'| eapply stk_transport_disjoint; [exact STH| exact MU| exact WM| apply DJS; lia]| lia]. }
      assert (SZ0' : stk_shz0 psegs m' (ac_sp F) 131072).
      { unfold stk_shz0, shz0 in *. eapply u8ro_transport; [exact SZ0| exact MU|]. rewrite repeat_length.
        apply DJS. left. unfold shadow_of, nshz, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
      assert (V' : VAT psegs m' (V_A F) c).
      { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size. apply DJS.
        unfold VSIZE. lia. }
      assert (MOC : MemInvAo librep hp AI glob_shzA F RNG d s m' c LA LBL errv).
      { eapply minvo_closeR; [exact MO| exact AOK| exact MU| exact WM| exact WA| exact SI| exact MI'| exact STA'| | exact SZ0'
                             | | exact V'].
        - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU| exact WM| |];
            apply DJS; lia.
        - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
            [exact SCR| reflexivity| exact MU| exact WM| | | | |]; try (apply DJS; lia).
          intros b Hb. apply DJS. left.
          assert (INb : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_belowK AI F RNG m s LA LBL b HP INb). lia. }
      (* ==== dsl_note(V, the format, what, rc, n, h) (      's opened note site) ==== *)
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_rsiteA.rpt_bytes_map p FB).
      assert (LNp : Z.of_N (lengthN p) = Z.of_nat (length (to_bytes p)))
        by (rewrite lengthN_length; unfold to_bytes; rewrite length_map; apply nat_N_Z).
      pose proof (fnv_fold_range p fnv_basis ltac:(unfold fnv_basis; lia)) as RH. fold (fnv64 p) in RH.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_rsiteA.rpt_strs_has_range W what WS) as WR.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (NOTE F RNG d s m' c LA LBL errv Printf_fmts.FMT_report (report_line what rv p)
                 [PL.PA_s what; PL.PA_i rv; PL.PA_lu (Z.of_N (lengthN p)); PL.PA_lu (fnv64 p)]
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_reportWA.A_RP_FMT sp []).
        - exact AOK.
        - exact FP.
        - exact MOC.
        - exact SF0.
        - exact SF3.
        - unfold ARM_STACK_A, NOTE_STACK_A. lia.
        - replace (8 * zlength (@nil word)) with 0 by reflexivity. lia.
        - exact SP16.
        - cbn [u64s]. unfold bytes_at. cbn [length]. split; [lia| split; [lia| intros i Hi; lia]].
        - vm_compute. reflexivity.
        - cbn [args_staticA app arg_staticA].
          rewrite !unsigned_lit by (rewrite <- ?LNp; unfold zlength in *; lia).
          split; [exact WS|]. split; [split; [exact RV| exact RCW]|].
          split; [split; [lia| exact (eq_sym LNp)]|]. split; [split; [exact RH| reflexivity]| exact I].
        - exact (Printf_lines.line_report what rv (lengthN p) (fnv64 p) WL RV ltac:(rewrite LNp; unfold zlength in *; lia) RH).
        - reflexivity.
        - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_rsiteA.rpt_line_length. exact WL.
        - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_rsiteA.rpt_line_bytes.
          exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_rsiteA.rpt_strs_bytes W what WS).
        - exact OB.
        - exact FRM0. }
      intros r s' RNG' ms' [FPLE POST]. split; [exact FPLE|].
      unfold note_postAo in POST |- *.
      destruct POST as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m'' & -> & FRM'
                        & ESND & MC'' & PR & MU2 & WM2 & KEEP).
      exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m''.
      split; [reflexivity|]. split; [exact FRM'|]. split; [exact ESND|]. split; [exact MC''|].
      split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [| exact PR].
               eapply (presF_armA AI);
                 first [ exact ACI_FILE | exact ACI_BUF | exact HP | exact AOK | exact MU | exact WM | exact WA | exact SI ]. }
      split. { eapply munch_trans; [eapply munch_weaken; [| exact MU]| exact MU2].
               unfold sub_fp, noteWA. intros x Ox. cbn [outside] in Ox |- *. destruct Ox as [O1 _]. split; [lia| exact I]. }
      split. { eapply wmono_trans; [exact WM| exact WM2]. }
      intros a Ha. rewrite (KEEP a Ha). apply MU. rewrite Mem.wa_unsigned by lia. cbn [outside]. split; [lia| exact I].
  Qed.
End RsiteAo.
