(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import OpenFrameAU.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState ZApiMisc.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit FrameOccA Callee6a CalleeF6a CalleeI6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require U_zlinesD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require note_msg_siteOSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_nsiteS A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpKitSAU A_nsiteA A_notemsgWA A_zallocA A_hsiteSA A_strlenA ShadowKitA ASpPresSAU A_rkzsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require Import note_msg_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation in_ablk3 L a := (exists b, In b L /\ ab3_addr b <= a < ab3_addr b + ab3_size b).
Local Notation wz z := (Z_to_bv 64 z).

 
Local Lemma shz_frameNM : forall Wl (m m' : mem) P n, 0 <= P -> 0 < n -> shz psegsAUS m P n -> munch Wl m m' ->
  disjoint_from Wl (shadow_of P) (Z.of_nat (nshz P n)) -> shz psegsAUS m' P n.
Proof.
  intros Wl m m' P n P0 N (r & RL & U) MU DJ. exists r. split; [exact RL|].
  unfold u8ro in *. eapply bytes_at_transport; [exact U| exact MU|].
  unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
  replace (Nat.pred (nshz P n) + 1)%nat with (nshz P n); [exact DJ|].
  unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  assert (P / 8 <= (P + n - 1) / 8) by (apply Z.div_le_mono; lia). lia.
Qed.

 
Local Lemma bytes_at_of_rdnNM : forall (M : mem) n a bs,
  rdn psegsAUS M (Mem.wa a) n = Some bs -> 0 <= a -> a + Z.of_nat n <= 2^64 -> bytes_at psegsAUS M a bs.
Proof.
  intros M n. induction n as [|n IH]; intros a bs H Ha Hn.
  - cbn in H. injection H as <-. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  - rewrite Mem.rdn_unfold in H.
    destruct (Mem.mrd psegsAUS M (Mem.wa a)) as [b|] eqn:E; [|discriminate].
    rewrite Mem.wa_succ in H.
    destruct (rdn psegsAUS M (Mem.wa (a + 1)) n) as [r|] eqn:E2; [|discriminate]. injection H as <-.
    pose proof (IH (a + 1) r E2 ltac:(lia) ltac:(lia)) as (_ & L & B).
    split; [lia|]. split; [cbn [length]; lia|].
    intros [|i] Hi; cbn [nth_error].
    + rewrite Z.add_0_r. exact E.
    + replace (a + Z.of_nat (S i)) with (a + 1 + Z.of_nat i) by lia. apply B. cbn in Hi. lia.
Qed.



Local Lemma bytes_at_zero_patchNM : forall (m m' : mem) W A N B K,
  bytes_at psegsAUS m A (repeat (Z_to_bv 8 0) N) -> bytes_at psegsAUS m' B (repeat (Z_to_bv 8 0) K) -> munch W m m' ->
  (forall x, A <= x < A + Z.of_nat N -> ~ (B <= x < B + Z.of_nat K) -> outside W x) ->
  bytes_at psegsAUS m' A (repeat (Z_to_bv 8 0) N).
Proof.
  intros m m' W A N B K (A0 & A1 & HA) (B0 & B1 & HB) MU OUT. rewrite repeat_length in A1, B1.
  split; [exact A0|]. split; [rewrite repeat_length; exact A1|]. intros i Hi. rewrite repeat_length in Hi.
  rewrite nth_error_repeat by exact Hi.
  destruct (Z.le_gt_cases B (A + Z.of_nat i)) as [L1|L1];
    [destruct (Z.lt_ge_cases (A + Z.of_nat i) (B + Z.of_nat K)) as [L2|L2]|].
  - pose proof (HB (Z.to_nat (A + Z.of_nat i - B)) ltac:(rewrite repeat_length; lia)) as E.
    rewrite nth_error_repeat in E by lia. rewrite Z2Nat.id in E by lia.
    replace (B + (A + Z.of_nat i - B)) with (A + Z.of_nat i) in E by ring. exact E.
  - assert (Ex : m' (Mem.wa (A + Z.of_nat i)) = m (Mem.wa (A + Z.of_nat i))).
    { apply MU. rewrite Mem.wa_unsigned by lia. apply OUT; lia. }
    pose proof (HA i ltac:(rewrite repeat_length; lia)) as E. rewrite nth_error_repeat in E by lia.
    unfold Mem.mrd in *. rewrite Ex. exact E.
  - assert (Ex : m' (Mem.wa (A + Z.of_nat i)) = m (Mem.wa (A + Z.of_nat i))).
    { apply MU. rewrite Mem.wa_unsigned by lia. apply OUT; lia. }
    pose proof (HA i ltac:(rewrite repeat_length; lia)) as E. rewrite nth_error_repeat in E by lia.
    unfold Mem.mrd in *. rewrite Ex. exact E.
Qed.

Section NoteMsgSiteSAProof.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).

   
  Hypothesis LR_FRAMEc : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a) <> None -> wview psegsAUS m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_ACI : forall m m', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegsAUS m (Mem.wa (shadow_of a)) <> None -> wview psegsAUS m' (Mem.wa (shadow_of a)) <> None)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.glob_shzSAU m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RelroLawsAS.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RelroLawsAS.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis GS_SHO : forall L RNG st LB m, AHEAPa L RNG st LB m -> u8ro psegsAUS m (shadow_of AddrAUS.d_stdout) [Z_to_bv 8 0].
  Hypothesis FREL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis RTMS : forall L RNG st LB m, AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.rt_real_memset m.
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  Hypothesis HSM : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 3.
  Hypothesis VSN : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.vsnprintf_run6a.
  Hypothesis FWR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeFw6a.fwrite_run6a psa_so set_so_psa.
  Hypothesis FFLAG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FrameFlagA.fake_flag_a AI.
   
  Hypothesis RTSL : forall L RNG st LB m, AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeI6a.rt_real_slots m.
   
  Hypothesis REPORT : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_rkzsiteS.report_siteA_stmt librep hp AI.

  #[local] Abbreviation MINVO := (MemInvAo librep hp AI).

  

  Lemma strlen_closeNMS : forall F RNG (d : DS) s m m' c LA LBL errv sp',
    actx_siteA F -> MINVO F RNG d s m c LA LBL errv ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_strlenA.strlen_keptA m m' sp' ->
    sp' mod 8 = 0 -> ac_sp F - ARM_STACK_A + 8192 <= sp' -> sp' <= ac_sp F ->
    MemInvAc librep hp AI F RNG d s m' c /\ presFA AI F (winVA F) m m'
    /\ munch [(sp' - 4096, sp'); (shadow_of (sp' - 4096), shadow_of (sp' - 4096) + 512)] m m'
    /\ wmono psegsAUS m m'.
  Proof.
    intros F RNG d s m m' c LA LBL errv sp AOK MO (AG & SZ' & GR & MI') S8 SPLO SPHI.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VH & PEN & ERRV & SYSC & SBUF & GZT).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in *.
    assert (SHS : shadow_of (sp - 4096) = (sp - 4096) / 8 + SHB) by apply shadow_of_div.
    set (W := [(sp - 4096, sp); (shadow_of (sp - 4096), shadow_of (sp - 4096) + 512)]).
    assert (MU : munch W m m').
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.agree_out_munch _ m m' AG) as X.
      unfold StackA.stk_out, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.fr_ivs in X.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in X.
      rewrite nshz_val in X by lia. replace (sp - 4096 + 4096) with sp in X by lia.
      replace ((sp - 1) / 8 - (sp - 4096) / 8 + 1) with 512 in X by (clear - S8; Z.div_mod_to_equations; lia).
      exact X. }
    assert (WM : wmono psegsAUS m m') by (apply (ShadowKitA.wmono_grow psegsAUS); exact GR).
    assert (WA : warmA F W []).
    { subst W. apply warmA_cons_stk; [lia| lia|].
      apply warmA_cons_stksh; [| |apply warmA_nil]; rewrite ?SHS, !shadow_of_div;
        unfold SHB in *; clear - S8 SPLO SPHI A32 ALS ALO AL; Z.div_mod_to_equations; lia. }
     
    assert (DIMG : forall A0 n0, 0 <= A0 -> A0 + n0 <= AddrAUS.img_hi -> 0 <= n0 -> disjoint_from W A0 n0).
    { intros A0 n0 H1 H2 H3. subst W. cbn [disjoint_from]. rewrite SHS. unfold SHB in *.
      repeat split; Z.div_mod_to_equations; lia. }
    assert (DBLK : forall A0 n0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk A0 (A0 + n0) -> 0 <= n0 ->
                   disjoint_from W A0 n0).
    { intros A0 n0 H1 H2. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in H1.
      subst W. cbn [disjoint_from]. rewrite SHS. unfold SHB in *.
      repeat split; Z.div_mod_to_equations; lia. }
    destruct VFK as (cf & INF & VSZ).
    pose proof (FKA _ INF) as VBK.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in VBK.
    assert (V' : VAT psegsAUS m' (V_A F) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size. apply DBLK; [| unfold VSIZE; lia].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_sub; [exact VBK| |]; unfold V_A, SAU_V_OFF, SAU_V_SIZE, VSIZE in *; lia. }
    assert (IMG0 : 0 <= AddrAUS.img_lo) by (apply Z.leb_le; vm_compute; reflexivity).
    assert (IMG1 : AddrAUS.img_lo <= AddrAUS.img_hi) by (apply Z.leb_le; vm_compute; reflexivity).
    split.
    { apply (minvc_close_armA librep hp AI LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF F RNG d d s s m m' W [] c c LA LBL errv MO AOK MU WM WA).
      - intros iv [].
      - exact MI'.
      - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dkitF.stk_wmonoA m m' _ _ STK ltac:(lia) WM).
      - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.stdout_file_munchA W m m'); [exact SO| exact MU| |];
          apply DIMG; lia.
      - reflexivity.
      - unfold stk_shz0, shz0, u8ro in SZ0, SZ' |- *.
        eapply (bytes_at_zero_patchNM m m' W); [exact SZ0| exact SZ'| exact MU|].
        intros x Hx Hn. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, ARM_STACK_A in Hx, Hn |- *.
        rewrite nshz_val in Hx, Hn by lia. rewrite !shadow_of_div in Hx, Hn.
        subst W. cbn [outside]. rewrite SHS. unfold SHB in *.
        repeat split; try exact I; Z.div_mod_to_equations; lia.
      - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.scratch_okA_munchD W m m' d d LA);
          [exact SCR| reflexivity| exact MU| | | | |].
        1-4: apply DIMG; lia.
        intros b Hb. pose proof (blkA_range AI _ _ _ F LA LBL m b HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb))
          as (BK & BS & BT).
        apply DBLK; [exact BK| lia].
      - exact V'.
      - exact REL.
      - exact WF.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - eapply ASpPresSAU.sys_cells_imgSAU; [exact SYSC| exact MU|]. apply DIMG; lia.
      - eapply ASpPresSAU.sbufs_cellsA_img; [exact SBUF| exact MU|]. apply DIMG; lia.
      - exact GZT. }
    split; [exact (presF_armA AI F RNG s LA LBL m m' W [] HP AOK MU WM WA (fun iv H => match H with end))|].
    split; [exact MU| exact WM].
  Qed.

  Theorem note_msg_siteSA_proof : note_msg_siteSA_stmt librep hp AI.
  Proof.
    unfold note_msg_siteSA_stmt.
    intros F RNG d s m c z pv ma sp x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
      x26 x27 x28 x29 x30 x31 FR fc AOK FP MIc SF0 SF3 SPL SPH SP16 MC MC8 PV0 PVS PVH MSH RMC RMS MN MS OB FRM0.
    assert (NOTE : note_siteA_stmt librep hp AI) by (apply A_nsiteA.note_siteA; assumption).
    pose proof MIc as MIo. apply MemInvAc_iff in MIo. destruct MIo as (LA & LBL & errv & MO).
    pose proof MO as MO0.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK
                      & AUX & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN & ERRV & SYSC & SBUF & GZT).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RVA & VIM & VAB & ATR).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold MSG_OFF_SA in *. change AddrAUS.o_z_stream__msg with 48 in *.
    unfold ARM_STACK_A, NOTE_STACK_A in *.
    destruct (stk_split psegsAUS m (ac_lo F) sp (ac_sp F) STK ltac:(lia)) as [STL STH].
    assert (IMG0 : 0 <= AddrAUS.img_lo) by (apply Z.leb_le; vm_compute; reflexivity).
    assert (IMG1 : AddrAUS.img_lo <= AddrAUS.img_hi) by (apply Z.leb_le; vm_compute; reflexivity).
     
    assert (DJS : forall A0 n0, A0 + n0 <= sp - 32 \/ sp <= A0 -> disjoint_from [(sp - 32, sp)] A0 n0)
      by (intros A0 n0 H; cbn [disjoint_from]; split; [lia| exact I]).
    assert (WA : warmA F [(sp - 32, sp)] []) by (apply warmA_cons_stk; [lia| lia| apply warmA_nil]).
    assert (SI : scr_ivsA LA []) by (intros iv []).
    assert (FRAME : forall m1, munch [(sp - 32, sp)] m m1 -> wmono psegsAUS m m1 -> mem_inv psegsAUS m1 ->
                    stk psegsAUS m1 (ac_lo F) sp ->
                    MINVO F RNG d s m1 c LA LBL errv /\ presFA AI F (winVA F) m m1).
    { intros m1 MU WM MI1 ST1.
      assert (STA1 : stk psegsAUS m1 (ac_lo F) (ac_sp F)).
      { eapply stk_merge; [exact ST1| eapply stk_transport_disjoint; [exact STH| exact MU| exact WM| apply DJS; lia]| lia]. }
      assert (SZ01 : stk_shz0 psegsAUS m1 (ac_sp F) 131072).
      { unfold stk_shz0, shz0 in *. eapply u8ro_transport; [exact SZ0| exact MU|]. rewrite repeat_length.
        apply DJS. left. unfold shadow_of, nshz, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
      assert (V1 : VAT psegsAUS m1 (V_A F) c).
      { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size. apply DJS.
        unfold VSIZE. destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FK.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FK.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in FK.
        unfold V_A, SAU_V_OFF, SAU_V_SIZE in *. lia. }
      assert (DIMGS : disjoint_from [(sp - 32, sp)] AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)) by (apply DJS; left; lia).
      split.
      - eapply (minvo_close_armA librep hp AI LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF F RNG d d s s m m1 [(sp - 32, sp)] [] c c LA LBL errv
                  MO0 AOK MU WM WA SI MI1 STA1);
          [ | reflexivity| exact SZ01| | exact V1| exact REL| exact WF| reflexivity| reflexivity| reflexivity| reflexivity
          | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| | | exact GZT].
        + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.stdout_file_munchA; [exact SO| exact MU| |];
            apply DJS; lia.
        + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.scratch_okA_munchD;
            [exact SCR| reflexivity| exact MU| | | | |]; try (apply DJS; lia).
          intros b Hb. apply DJS. left.
          assert (INb : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
          pose proof (blkA_range AI _ _ _ F LA LBL m b HP INb) as (_ & _ & BT). lia.
        + eapply ASpPresSAU.sys_cells_imgSAU; [exact SYSC| exact MU| exact DIMGS].
        + eapply ASpPresSAU.sbufs_cellsA_img; [exact SBUF| exact MU| exact DIMGS].
      - exact (presF_armA AI F RNG s LA LBL m m1 [(sp - 32, sp)] [] HP AOK MU WM WA SI). }
    destruct (Z.eqb_spec (zs_msg z) MSG_NULL) as [EN|NEN].
    -  
      pose proof (MN EN) as M0. subst ma.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.note_msg, nm_lineSA,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.note_msg_siteOSU.nm_linePSU.
      rewrite EN, Z.eqb_refl.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
      unfold A_NOTE_MSG_SA.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_notemsgWA.nmA_run FR fc _ RNG m (ac_lo F) sp (V_A F) pv 0 [] []).
      + exact STL.
      + lia.
      + unfold HIGHMEM_LO. lia.
      + lia.
      + exact SP16.
      + exact MEMI.
      + exact (proj1 RTC).
      + exact MC.
      + exact MC8.
      + exact PV0.
      + clear - PVS. lia.
      + clear - PVH. lia.
      + exact MSH.
      + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FSTK| lia| lia].
      + exact FIMG.
      + exact RMC.
      + exact RMS.
      + intros _ m1 y12 y13 MU WM MI1 ST1.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        destruct (FRAME m1 MU WM MI1 ST1) as [MO1 PR1].
        assert (MC1 : MemInvAc librep hp AI F RNG d s m1 c) by (apply MemInvAc_iff; exists LA, LBL, errv; exact MO1).
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
        { eapply (NOTE F RNG d s m1 c OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_msg_none
                   _ [] OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_notemsgWA.A_NM_NONE
                   sp [] x1 x5 x6 x7 x8 x9 y12 y13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc).
          - exact AOK.
          - exact FP.
          - exact MC1.
          - exact SF0.
          - exact SF3.
          - unfold ARM_STACK_A, NOTE_STACK_A. lia.
          - replace (8 * zlength (@nil word)) with 0 by reflexivity. lia.
          - exact SP16.
          - cbn [u64s]. unfold bytes_at. cbn [length]. split; [lia| split; [lia| intros i Hi; lia]].
          - vm_compute. reflexivity.
          - cbn. exact I.
          - try unfold DslZlib.nl; try unfold nl. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp.U_zlinesD.zline_msg_none.
          - vm_compute. reflexivity.
          - vm_compute. split; discriminate.
          - vm_compute. repeat constructor; discriminate.
          - exact OB.
          - exact FRM0. }
        intros r s' RNG' ms' [FPLE POST]. split; [exact FPLE|].
        unfold note_postA in POST |- *.
        destruct POST as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m'' & -> & FRM'
                          & ESND & MO'' & PR & MU2 & WM2 & KEEP).
        exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m''.
        split; [reflexivity|]. split; [exact FRM'|]. split; [exact ESND|]. split; [exact MO''|].
        split. { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans; [exact PR1| exact PR]. }
        split. { eapply munch_trans; [eapply munch_weaken; [| exact MU]| exact MU2].
                 unfold sub_fp, noteWA. intros x Ox. cbn [outside] in Ox |- *. destruct Ox as [O1 _]. split; [lia| exact I]. }
        split. { eapply wmono_trans; [exact WM| exact WM2]. }
        intros a Ha. rewrite (KEEP a Ha). apply MU. rewrite Mem.wa_unsigned by lia. cbn [outside]. split; [lia| exact I].
      + intros X. exfalso. apply X. reflexivity.
      + intros X. exfalso. apply X. reflexivity.
    -  
      destruct (MS NEN) as (MA0 & slack & RDm & NNm & SLm & FBm & IMLm & IMHm & SHZm & AWm).
      set (str := ZApiMisc.zmsg (zs_msg z)) in *.
      assert (L0 : 0 <= zlength str) by (unfold zlength; lia).
      assert (LS : Z.of_nat (length (to_bytes str)) = zlength str)
        by (unfold to_bytes, zlength; rewrite length_map; reflexivity).
      assert (ENf : (zs_msg z =? MSG_NULL) = false) by (apply Z.eqb_neq; exact NEN).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.note_msg, nm_lineSA,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.note_msg_siteOSU.nm_linePSU.
      rewrite ENf. fold str.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
      unfold A_NOTE_MSG_SA.
       
      assert (BAm : bytes_at psegsAUS m ma (to_bytes str ++ Z_to_bv 8 0 :: slack)).
      { eapply bytes_at_of_rdnNM; [exact RDm| lia|].
        rewrite Nat2Z.inj_add, Nat2Z.inj_succ. unfold zlength in *. lia. }
       
      assert (SHI : forall P n, 0 <= P -> 0 < n -> P + n <= AddrAUS.img_hi ->
                    shadow_of P + Z.of_nat (nshz P n) <= 2 ^ 41).
      { intros P n P0 N0 PH. rewrite nshz_val by lia. rewrite shadow_of_div. unfold SHB.
        assert (AddrAUS.img_hi <= 2 ^ 40) by (apply Z.leb_le; vm_compute; reflexivity).
        Z.div_mod_to_equations. lia. }
      assert (IMH40 : AddrAUS.img_hi <= 2 ^ 40) by (apply Z.leb_le; vm_compute; reflexivity).
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_notemsgWA.nmA_run FR fc _ RNG m (ac_lo F) sp (V_A F) pv ma
                (to_bytes str) slack).
      + exact STL.
      + lia.
      + unfold HIGHMEM_LO. lia.
      + lia.
      + exact SP16.
      + exact MEMI.
      + exact (proj1 RTC).
      + exact MC.
      + exact MC8.
      + exact PV0.
      + clear - PVS. lia.
      + clear - PVH. lia.
      + exact MSH.
      + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FSTK| lia| lia].
      + exact FIMG.
      + exact RMC.
      + exact RMS.
      + intros X. exfalso. lia.
      +  
        intros _ m0 MU WM MI0 ST0.
        destruct (FRAME m0 MU WM MI0 ST0) as [MOf _].
        pose proof MOf as (_ & _ & _ & _ & _ & HP0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & STK0 & _ & RTC0 & SZ00 & _).
        fold (LBa F LA LBL) in HP0.
        assert (BA0 : bytes_at psegsAUS m0 ma (to_bytes str ++ Z_to_bv 8 0 :: slack)).
        { eapply bytes_at_transport; [exact BAm| exact MU|]. apply DJS. left.
          rewrite length_app. cbn [length]. rewrite Nat2Z.inj_add, Nat2Z.inj_succ, LS. unfold HIGHMEM_LO in *. lia. }
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_strlenA.strlen_okA.
        split.
        { assert (E : (length (to_bytes str) + S (length slack))%nat = length (to_bytes str ++ Z_to_bv 8 0 :: slack))
            by (rewrite length_app; reflexivity).
          rewrite E. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at_rdn psegsAUS m0 ma _ 0 _ BA0 (le_n _)) as R.
          cbn [skipn] in R. rewrite firstn_all, Z.add_0_r in R. exact R. }
        rewrite LS.
        unfold ARM_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, HIGHMEM_LO in *.
        split; [exact NNm|].
        split; [exact SLm|].
        split; [lia|]. split; [lia|].
        split. { eapply shz_frameNM; [lia| lia| exact SHZm| exact MU|]. apply DJS. left.
                 pose proof (SHI ma (zlength str + 1) ltac:(lia) ltac:(lia) ltac:(lia)). lia. }
        split. { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dkitF.asan_win_wmono; [exact AWm| exact WM]. }
        split; [exact RTC0|]. split; [exact (RTSL _ _ _ _ _ HP0)|].
        split; [exact MI0|]. split; [lia|]. split; [lia|].
        split. { unfold stk_shz0 in *. eapply (ShadowKitA.shz0_sub psegsAUS m0 (ac_sp F - 131072) 131072); [| | | | | exact SZ00]; lia. }
        split. { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.stk_mapped; [exact STK0| | |]; lia. }
        split; [left; lia|].
        split; [exact FIMG|].
        split. { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]. }
        split. { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FIMG| |]; lia. }
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FIMGS| |];
          rewrite ?shadow_of_div, ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; unfold SHB;
          Z.div_mod_to_equations; lia.
      +  
        intros _ m0 m' z5 z6 z7 z15 z16 z17 z28 z29 z30 z31 MU WM MI0 ST0 KEPT STs.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        destruct (FRAME m0 MU WM MI0 ST0) as [MOf PR0].
        destruct (strlen_closeNMS F RNG d s m0 m' c LA LBL errv (sp - 32) AOK MOf KEPT ltac:(Z.div_mod_to_equations; lia)
                    ltac:(unfold ARM_STACK_A; lia) ltac:(lia)) as (MC' & PR' & MU' & WM').
        set (W' := [(sp - 32 - 4096, sp - 32); (shadow_of (sp - 32 - 4096), shadow_of (sp - 32 - 4096) + 512)]) in MU'.
        assert (DJW : forall A0 n0, 0 <= A0 -> 0 <= n0 -> A0 + n0 <= 2 ^ 41 -> disjoint_from W' A0 n0).
        { intros A0 n0 H1 H2 H3. subst W'. cbn [disjoint_from]. rewrite !shadow_of_div. unfold SHB, HIGHMEM_LO in *.
          repeat split; Z.div_mod_to_equations; lia. }
         
        assert (BA' : bytes_at psegsAUS m' ma (to_bytes str ++ Z_to_bv 8 0 :: slack)).
        { eapply bytes_at_transport; [| exact MU'|].
          - eapply bytes_at_transport; [exact BAm| exact MU|]. apply DJS. left.
            rewrite length_app. cbn [length]. rewrite Nat2Z.inj_add, Nat2Z.inj_succ, LS. unfold HIGHMEM_LO in *. lia.
          - apply DJW; [lia| lia|]. rewrite length_app. cbn [length]. rewrite Nat2Z.inj_add, Nat2Z.inj_succ, LS.
            unfold HIGHMEM_LO in *. lia. }
        assert (SHZ' : shz psegsAUS m' ma (zlength str + 1)).
        { pose proof (SHI ma (zlength str + 1) ltac:(lia) ltac:(lia) ltac:(lia)) as SB.
          eapply shz_frameNM; [lia| lia| | exact MU'|].
          2: { apply DJW; [rewrite shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia| lia| exact SB]. }
          eapply shz_frameNM; [lia| lia| exact SHZm| exact MU|]. apply DJS. left. unfold HIGHMEM_LO in *. lia. }
        rewrite LS.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
        { eapply (REPORT F RNG d s m' c (DslBytes.s "  msg"%string) str
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_notemsgWA.A_NM_STR ma 0 sp
                   x1 z5 z6 z7 x8 x9 z15 z16 z17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 z28 z29 z30 z31 FR fc).
          - exact AOK.
          - exact FP.
          - exact MC'.
          - exact SF0.
          - exact SF3.
          - unfold ARM_STACK_A, NOTE_STACK_A. lia.
          - lia.
          - exact SP16.
          - vm_compute. reflexivity.
          - cbn. lia.
          - lia.
          - exact FBm.
          - unfold u8ro, F_fmt_fp_lib.zb. apply (proj1 (proj1 (bytes_at_app _ _ _ _ _) BA')).
          - lia.
          - lia.
          - lia.
          - left. lia.
          -  
            intros LP. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FIMG| |]; lia.
          - intros LP. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FIMGS| |];
              rewrite ?nshz_val by lia; rewrite !shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia.
          -  
            intros LP. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dkitF.shz_sub; [exact SHZ'| lia| lia| lia| lia].
          - exact OB.
          - exact FRM0. }
        intros r s' RNG' ms' [FPLE POST]. split; [exact FPLE|].
        unfold note_postA in POST |- *.
        destruct POST as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m'' & -> & FRM'
                          & ESND & MO'' & PR & MU2 & WM2 & KEEP).
        exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m''.
        split; [reflexivity|]. split; [exact FRM'|]. split; [exact ESND|]. split; [exact MO''|].
        split. { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans; [exact PR0|].
                 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans; [exact PR'| exact PR]. }
        split. { eapply munch_trans; [eapply munch_weaken; [| exact MU]|].
                 { unfold sub_fp, noteWA. intros x Ox. cbn [outside] in Ox |- *. destruct Ox as [O1 _]. split; [lia| exact I]. }
                 eapply munch_trans; [eapply munch_weaken; [| exact MU']| exact MU2].
                 unfold sub_fp, noteWA. subst W'. intros x Ox. cbn [outside] in Ox |- *. destruct Ox as [O1 [O2 _]].
                 rewrite !shadow_of_div in *. unfold SHB in *.
                 assert (LOS : ac_lo F + 4128 <= sp) by (clear - SPL ALS; lia).
                 split; [clear - O1 LOS; lia| split; [clear - O2 LOS; Z.div_mod_to_equations; lia| exact I]]. }
        split. { eapply wmono_trans; [exact WM| eapply wmono_trans; [exact WM'| exact WM2]]. }
        intros a Ha. rewrite (KEEP a Ha).
        assert (OW : outside W' (bv_unsigned (Mem.wa a))).
        { rewrite Mem.wa_unsigned by lia. subst W'. cbn [outside]. rewrite !shadow_of_div. unfold SHB, HIGHMEM_LO in *.
          split; [lia| split; [Z.div_mod_to_equations; lia| exact I]]. }
        rewrite (MU' _ OW). apply MU. rewrite Mem.wa_unsigned by lia. cbn [outside]. split; [lia| exact I].
  Qed.
End NoteMsgSiteSAProof.
