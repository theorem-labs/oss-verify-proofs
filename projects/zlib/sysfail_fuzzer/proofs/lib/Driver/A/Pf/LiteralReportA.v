(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_lines Printf_fmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit FrameOccA RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD DslZlibD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpPresSA A_minvA ASpKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_reportWA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require ReportWalkA0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_nsiteS A_rkzsiteS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
Local Notation wz z := (Z_to_bv 64 z).
Module PLR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.

 
 
 
Lemma rptS_udigits_aux_length : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma rptS_udecZ_length : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (rptS_udigits_aux_length 23 (v / 10)). lia.
Qed.
Lemma rptS_sdecZ_length : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof.
  intros v. unfold sdecZ. pose proof (rptS_udecZ_length (- v)). pose proof (rptS_udecZ_length v).
  destruct (v <? 0); cbn [length]; lia.
Qed.
Lemma rptS_hex_aux_length : forall k v acc, length (hex_aux k v acc) = (k + length acc)%nat.
Proof. induction k as [|k IH]; intros v acc; cbn [hex_aux]; [reflexivity|]. rewrite IH. cbn [length]. lia. Qed.

Lemma rptS_line_length : forall what rc p, (length what <= 64)%nat ->
  1 <= Prelim.zlength (report_line what rc p) <= 239.
Proof.
  intros what rc p H. unfold report_line, Prelim.zlength. rewrite !length_app. cbn [length s String.length].
  pose proof (rptS_sdecZ_length rc). pose proof (rptS_udecZ_length (Z.of_N (lengthN p))). unfold udecN, hex16.
  rewrite rptS_hex_aux_length. cbn [length]. lia.
Qed.

Lemma rptS_line_bytes : forall what rc p, Forall (fun c => 0 <= c < 256) what ->
  Forall (fun c => 0 <= c < 256) (report_line what rc p).
Proof.
  intros what rc p H. unfold report_line.
  repeat (apply Forall_app; split); first [exact H | apply bytes_ok_s | apply bytes_ok_sdecZ | apply bytes_ok_udecN
    | apply bytes_ok_hex16 | constructor; [lia| constructor]].
Qed.

 
Lemma rptS_strs_range : forall a s0, strs_hasA a s0 = true -> 0 <= a < 2^64.
Proof.
  intros a s0 H. unfold strs_hasA in H. apply existsb_exists in H as ([a' s'] & Hin & He).
  apply andb_prop in He as [E1 _]. apply Z.eqb_eq in E1. cbn [fst snd] in *. subst a'.
  assert (B : forallb (fun q : Z * list Z => (0 <=? fst q) && (fst q <? 2^64)) A_SPINE_STRS = true)
    by (vm_compute; reflexivity).
  pose proof (proj1 (forallb_forall _ _) B _ Hin) as X. cbn [fst] in X.
  apply andb_prop in X as [X1 X2]. apply Z.leb_le in X1. apply Z.ltb_lt in X2. lia.
Qed.

Lemma rptS_strs_bytes : forall a s0, strs_hasA a s0 = true -> Forall (fun c => 0 <= c < 256) s0.
Proof.
  intros a s0 H. unfold strs_hasA in H. apply existsb_exists in H as ([a' s'] & Hin & He).
  apply andb_prop in He as [_ E2]. cbn [snd] in E2.
  destruct (list_eq_dec Z.eq_dec s' s0) as [<-|]; [| discriminate].
  assert (B : forallb (fun q : Z * list Z => forallb (fun c => (0 <=? c) && (c <? 256)) (snd q)) A_SPINE_STRS = true)
    by (vm_compute; reflexivity).
  pose proof (proj1 (forallb_forall _ _) B _ Hin) as X. cbn [snd] in X.
  apply Forall_forall. intros c Hc. pose proof (proj1 (forallb_forall _ _) X c Hc) as Y.
  apply andb_prop in Y as [Y1 Y2]. apply Z.leb_le in Y1. apply Z.ltb_lt in Y2. lia.
Qed.

 
Lemma rptS_unsigned_lit8 : forall b, 0 <= b < 256 -> bv_unsigned (Z_to_bv 8 b) = b.
Proof.
  intros b H. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8)%Z with 256.
  apply Z.mod_small. exact H.
Qed.
Lemma rptS_zb_map : forall p, Forall (fun b => 0 <= b < 256) p -> map bv_unsigned (F_fmt_fp_lib.zb p) = p.
Proof.
  intros p FB. unfold F_fmt_fp_lib.zb. rewrite map_map. rewrite <- (map_id p) at 2. apply map_ext_Forall.
  eapply Forall_impl; [| exact FB]. cbn. intros a Ha. apply rptS_unsigned_lit8. exact Ha.
Qed.

 
Lemma rptS_mod64_mod32 : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof.
  intros x. rewrite (Z.mod_eq x (2^64)) by lia.
  replace (x - 2^64 * (x / 2^64)) with (x + (- (x / 2^64) * 2^32) * 2^32) by lia. apply Z.mod_add. lia.
Qed.
Lemma rptS_rc32 : forall rv, bv_unsigned (wz rv) mod 2^32 = rv mod 2^32.
Proof.
  intros rv. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64)%Z with (2^64).
  apply rptS_mod64_mod32.
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require LiteralReportStmtA LiteralNoteRuntimeStmtA LiteralNoteRuntimeA LiteralDataA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require D6A.GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require CalleeSnp6a.
Section ReportPfSA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list (aptrA * Z * Z) -> list (aptrA * Z * Z) -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAS m (Mem.wa a) <> None -> wview psegsAS m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzSA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegsAS m (Mem.wa (shadow_of a)) <> None -> wview psegsAS m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzSA m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
   
  Hypothesis NOTE : LiteralNoteRuntimeStmtA.statement librep hp AI.

  Theorem report_siteSA_ok : LiteralReportStmtA.report_siteA_stmt librep hp AI.
  Proof.
    unfold LiteralReportStmtA.report_siteA_stmt.
    intros F RNG d s m c what p W P rv sp x1 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
           x30 x31 FR fc AOK FP MO SF0 SF3 SPL SPH SP16 WS WL RV FB PB P0 P64 PE PAP RP RS SZ OB FRM0.
    apply MemInvAc_iff in MO. destruct MO as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN & M_ERRV & M_SYS & M_SBUF & M_GZ & M_ASTR).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & U2 & U1 & VR & VIM & VAB & ATR).
    pose proof FP as (RSTK & RSTKS & RIMG & RIMGS & RFK & RVV & RVS & RFR & RFRS).
    pose proof RT as (SHB0 & UAR0 & UGOT & _ & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof SPL as SPL0.
    unfold ARM_STACK_A in LOS, SPL. unfold NOTE_STACK_A in SPL.
     
    destruct VFK as (cf & INF & VSZ).
    pose proof (FKA _ INF) as VK0.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in VK0.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk_lin _ _ VK0) as (VL1 & VL2 & VL3 & VL4).
    unfold SA_V_OFF, SA_V_SIZE in VSZ.
    assert (VOFF : V_A F = ac_fr F + 32) by reflexivity.
    assert (VLO : V_A F + 648 <= ac_lo F) by (clear - VOFF VSZ VL3 ALO; lia).
     
    assert (LO16 : ac_lo F + 16 <= sp) by (clear - SPL LOS; lia).
    assert (HL1 : ac_lo F + 4096 <= sp - 16) by (clear - SPL LOS; lia).
    assert (SPT : sp <= 2^47) by (clear - SPH SPAB AB47; lia).
    assert (HML : HIGHMEM_LO <= ac_lo F) by (unfold HIGHMEM_LO; clear - ALO AL; lia).
    assert (SP0 : 0 < sp) by (clear - HML LO16; unfold HIGHMEM_LO in HML; lia).
    assert (DJL : forall a n, a + n <= ac_lo F -> disjoint_from [(sp - 16, sp)] a n).
    { intros a n H. cbn [disjoint_from]. split; [clear - H LO16; lia| exact I]. }
    assert (DJI : forall a n, a + n <= V_A F -> disjoint_from [(sp - 16, sp)] a n).
    { intros a n H. apply DJL. clear - H VLO; lia. }
    destruct (stk_split psegsAS m (ac_lo F) sp (ac_sp F) STK ltac:(clear - LO16 SPH; lia)) as [STL STH].
     
    assert (LEN : Z.of_nat (length (F_fmt_fp_lib.zb p)) = Prelim.zlength p)
      by (unfold F_fmt_fp_lib.zb, Prelim.zlength; rewrite length_map; reflexivity).
    assert (LNp : Z.of_N (lengthN p) = Z.of_nat (length (F_fmt_fp_lib.zb p)))
      by (rewrite lengthN_length; unfold F_fmt_fp_lib.zb; rewrite length_map; apply nat_N_Z).
    pose proof (fnv_fold_range p fnv_basis ltac:(unfold fnv_basis; lia)) as RH. fold (fnv64 p) in RH.
    assert (FL : firstn 239 (report_line what rv p) = report_line what rv p).
    { apply firstn_all2. pose proof (rptS_line_length what rv p WL) as LL. unfold Prelim.zlength in LL. lia. }
     
    change (zreport psa_so set_so_psa what rv p d) with (znote psa_so set_so_psa (report_line what rv p) d).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix.
    replace A_DSL_REPORT with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_reportWA.A_RP by reflexivity.
    rewrite <- LEN.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.ReportWalkA0.rpA_run_g0 FR fc P (F_fmt_fp_lib.zb p)) with (lo := ac_lo F).
    - clear - P0; lia.
    - rewrite LEN. exact PE.
    - exact STL.
    - exact LO16.
    - exact HML.
    - exact SPT.
    - exact MEMI.
    - exact SHB0.
    - exact PB.
    - intros HL. rewrite LEN in HL |- *. exact (SZ HL).
    - rewrite LEN. exact PAP.
    - eapply ExecF.rng_sub'; [exact RSTK| clear - STOP SPH LO16; lia].
    - exact RIMG.
    - intros HL. rewrite LEN in HL |- *. exact (RP HL).
    - intros HL. rewrite LEN in HL |- *. exact (RS HL).
    - intros m' y5 y6 y7 y16 y17 y28 MU WM MI' STL'.
      apply ExecF.evtF_done. cbv beta.
       
      assert (STH' : stk psegsAS m' sp (ac_sp F)).
      { eapply (stk_transport_disjoint psegsAS); [exact STH| exact MU| exact WM|].
        cbn [disjoint_from]. split; [lia| exact I]. }
      assert (ST2 : stk psegsAS m' (ac_lo F) (ac_sp F))
        by exact (stk_merge psegsAS m' (ac_lo F) sp (ac_sp F) STL' STH' ltac:(clear - LO16 SPH; lia)).
      assert (HW : win_vs F (sp - 16) [(sp - 16, sp)]).
      { unfold win_vs. apply Forall_cons; [right; cbn [fst snd]; clear - SPH; lia|]. apply Forall_nil. }
      assert (WA : warmA F [(sp - 16, sp)] []).
      { apply warmA_cons_stk; [exact HL1| clear - SPH; lia|]. apply warmA_nil. }
      assert (SI : scr_ivsA LA []) by (intros iv []).
      assert (HA : win_amem [(sp - 16, sp)]).
      { eapply win_vs_amem; [exact HW| exact VR| unfold HIGHMEM_LO; clear - HL1 ALO AL; lia| clear - SPAB AB47; lia]. }
      assert (SO' : stdout_file m' (psa_so s)).
      { eapply ASpPresSA.stdout_file_munchA; [exact SO| exact MU| apply DJI| apply DJI]; clear - VIM; lia. }
      assert (SZS0' : stk_shz0 psegsAS m' (ac_sp F) ARM_STACK_A).
      { unfold stk_shz0 in *. eapply shz0_munch_band; [exact SZS0| exact MU| exact HA| | |];
          unfold ARM_STACK_A; clear - LOS ALO AL SPAB AB47; lia. }
      assert (SCR' : scratch_okA m' d LA).
      { eapply scratch_okA_munchD; [exact SCR| reflexivity| exact MU| apply DJI; clear - VIM; lia ..|].
        intros b Hb. assert (HbL' : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
        pose proof (blkA_range AI (ac_L F) RNG (psa_m s) F LA LBL m b HP HbL') as (_ & _ & BR).
        apply DJL. clear - BR ALO; lia. }
      assert (SYS' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m' (zt_sys (d_t d))).
      { eapply sys_cells_imgSA; [exact M_SYS| exact MU|]. apply DJI. clear - VIM; lia. }
      assert (SB' : sbufs_cellsA m').
      { eapply sbufs_cellsA_img; [exact M_SBUF| exact MU|]. apply DJI. clear - VIM; lia. }
      assert (V' : VAT psegsAS m' (V_A F) c).
      { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size. apply DJL.
        unfold VSIZE. clear - VLO; lia. }
      assert (MC : MemInvAc librep hp AI F RNG d s m' c).
      { exact (minvc_close_armA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F RNG d d s s m m' _ [] c c LA LBL errv
                 MO AOK MU WM WA SI MI' ST2 SO' eq_refl SZS0' SCR' V' REL WF eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
                 eq_refl eq_refl eq_refl eq_refl SYS' SB' M_GZ). }
      assert (PRES : presFA AI F (winVA F) m m')
        by exact (presF_armA AI F RNG s LA LBL m m' _ [] HP AOK MU WM WA SI).
       
      rewrite (rptS_zb_map p FB).
      pose proof MC as opened. destruct opened as (la & lb & er & opened).
      assert (shadow : GlobShzA.glob_shz_tabA m') by
        (apply (fun H : glob_shzSA m' => proj1 H); unfold MemInvAo in opened; tauto).
      pose proof (LiteralDataA.literal_checked RNG m' W what WS MI' shadow RIMGS) as label.
      pose proof label as (_ & chars & label_low & label_high & _).
      replace (Z_to_bv 64 AddrAS.f_dsl_note) with (Z_to_bv 64 A_DSL_NOTE) by reflexivity.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
      { eapply (NOTE F RNG d s m' c OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_report
                  (report_line what rv p)
                  [PLR.PA_s what; PLR.PA_i rv; PLR.PA_lu (Z.of_N (lengthN p)); PLR.PA_lu (fnv64 p)]
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_reportWA.A_RP_FMT sp []).
        - exact AOK.
        - exact FP.
        - exact MC.
        - exact SF0.
        - exact SF3.
        - exact SPL0.
        - unfold Prelim.zlength. cbn [length]. clear - SPH; lia.
        - exact SP16.
        - cbn [u64s]. red. cbn [length]. split; [lia| split; [lia| intros i Hi; lia]].
        - split; [|split;vm_compute;reflexivity]. eapply LiteralDataA.literal_checked;
            [vm_compute;reflexivity|exact MI'|exact shadow|exact RIMGS].
        - cbn [CalleeSnp6a.aargs_ok CalleeSnp6a.aarg_ok app].
          split; [rewrite MState.unsigned_lit by (clear - label_low label_high; unfold CalleeSnp6a.A6A_RO_HI, Prelim.zlength in label_high; lia);exact label|].
          split; [split; [exact RV| apply rptS_rc32]|].
          split; [split; [rewrite LNp; clear - PE P0 LEN; lia
                         | rewrite MState.unsigned_lit by (clear - PE P0 LEN; lia); symmetry; exact LNp]|].
          split; [split; [exact RH| rewrite MState.unsigned_lit by exact RH; reflexivity]| exact I].
        - exact (Printf_lines.line_report what rv (lengthN p) (fnv64 p) ltac:(unfold Prelim.zlength; lia) RV
                   ltac:(rewrite LNp; clear - PE P0 LEN; lia) RH).
        - reflexivity.
        - apply rptS_line_length. exact WL.
        - apply rptS_line_bytes. eapply Forall_impl;[|exact chars]. cbn;lia.
        - exact OB.
        - exact FRM0. }
       
      intros r s' RNG' ms' HQ. cbv beta in HQ |- *. destruct HQ as [FPLE POST].
      split; [exact FPLE|].
      rewrite FL.
      unfold note_postA in POST |- *.
      destruct POST as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m'' & EMS
                        & FRM' & ESND & MC'' & PR & MU2 & WM2 & KEEP).
      exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m''.
      split; [exact EMS|]. split; [exact FRM'|]. split; [exact ESND|]. split; [exact MC''|].
      split; [eapply presFA_trans; [exact PRES| exact PR]|].
      split.
      { eapply munch_trans; [eapply munch_weaken; [| exact MU]| exact MU2].
        unfold sub_fp, noteWA. intros x Ox. cbn [outside] in Ox |- *. destruct Ox as [O1 _].
        split; [clear - O1 LO16; lia| exact I]. }
      split; [eapply wmono_trans; [exact WM| exact WM2]|].
      intros a Ha. rewrite (KEEP a Ha). apply MU. rewrite Mem.wa_unsigned by (clear - Ha SP0; lia).
      cbn [outside]. split; [clear - Ha; lia| exact I].
  Qed.
End ReportPfSA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
Theorem report_call {rc : runConstT} :
  LiteralReportStmtA.report_siteA_stmt LibRepFullA.librepFullA LibRepA.hpA AInstanceFSA.AI_SA.
Proof. apply report_siteSA_ok;first [operation_frame|apply LiteralNoteRuntimeA.note_call_literal;first [operation_runtime|operation_cell]]. Qed.
