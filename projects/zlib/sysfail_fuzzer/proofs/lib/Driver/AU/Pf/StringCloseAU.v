(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA A_hsiteSA A_strlenA ShadowKitA ASpPresSAU A_rkzsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.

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
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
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
      - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.stdout_file_munchA W m m'); [exact SO| exact MU| exact WM| |];
          apply DIMG; lia.
      - reflexivity.
      - unfold stk_shz0, shz0, u8ro in SZ0, SZ' |- *.
        eapply (bytes_at_zero_patchNM m m' W); [exact SZ0| exact SZ'| exact MU|].
        intros x Hx Hn. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, ARM_STACK_A in Hx, Hn |- *.
        rewrite nshz_val in Hx, Hn by lia. rewrite !shadow_of_div in Hx, Hn.
        subst W. cbn [outside]. rewrite SHS. unfold SHB in *.
        repeat split; try exact I; Z.div_mod_to_equations; lia.
      - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.scratch_okA_munchA W m m' d d LA);
          [exact SCR| reflexivity| exact MU| exact WM| | | | |].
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

End NoteMsgSiteSAProof.
