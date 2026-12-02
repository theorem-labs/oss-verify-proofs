(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA FrameOccA Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteSA A_strlenA A_zallocA ShadowKitA ShzArithA ASpPresSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmFrameKitSA ArmIcptKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hclearA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).



Definition LR_FD_DROP_lawA (librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) : Prop :=
  forall m d ps LA LBL (i : nat) fd, librep m d ps LA LBL ->
    h_p (nth i (d_h d) h_empty) = Some (ZO_fd fd) ->
    librep m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_h d
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.set_nth i (d_h d) h_empty))
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.set_nth i ps 0) LA LBL.

 
Lemma pws_hclearA : forall (hs : list (Z * Z * Z)) i, (i < length hs)%nat ->
  map (fun x : Z * Z * Z => snd (fst x)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.hclear_list hs i)
  = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.set_nth i (map (fun x : Z * Z * Z => snd (fst x)) hs) 0.
Proof.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.hclear_list.
  induction hs as [|h hs IH]; intros [|i] L; cbn in *; try lia; [reflexivity| f_equal; apply IH; lia].
Qed.

Section ArmIcptVuKitSA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAS m (wa a) <> None -> wview psegsAS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzSA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAS m (wa (shadow_of a)) <> None -> wview psegsAS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSA m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

   
  Hypothesis LR_FD_DROP : LR_FD_DROP_lawA librep.

  

  Lemma minvc_close_arm_lrA : forall F RNG (d d' : DS) s (m m' : mem) W (c c' : vmc) LA LBL errv,
    MemInvAo librep hp AI F RNG d s m c LA LBL errv -> actx_siteA F ->
    munch W m m' -> wmono psegsAS m m' -> warmA F W [] ->
    mem_inv psegsAS m' -> stk psegsAS m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s) ->
    stk_shz0 psegsAS m' (ac_sp F) ARM_STACK_A -> scratch_okA m' d' LA ->
    VAT psegsAS m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c ->
    d_arena d' = d_arena d -> d_t d' = d_t d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    librep m' d' (pws c') LA LBL ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m' (zt_sys (d_t d')) -> sbufs_cellsA m' ->
    (forall i g, (i < 16)%N -> h_p (nthN i (d_h d') h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d') g) ->
    MemInvAc librep hp AI F RNG d' s m' c'.
  Proof using LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF.
    intros F RNG d d' s m m' W c c' LA LBL errv MO AOK MU WM WA MI' ST' SO' SZ' SCR' V' REL' WF' EAR EA ET EP EC ES EN
           LRN SYS' SBUF' GZ'.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VH & (PENm & PENr) & ERRV & _ & _ & _ & ASTR).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & UZ2 & UZ1 & RV & VIM & VAB & ATR).
    pose proof (or_introl (B := ac_sp F <= ac_fr F) VLOC0) as VLOC.
    assert (INBr : In (ac_buf F) (ac_lb F ++ lib_arenaA LA ++ LBL)) by (apply in_or_app; left; exact INB).
    assert (SI : scr_ivsA LA []) by (intros iv []).
    assert (FBK : false = true -> In (ds_fkblkA 0) (ac_fk F) /\ 0 mod 32 = 0 /\ 0 <> ac_fr F) by (intros X; discriminate X).
    change (warmGA false F 0 W []) in WA.
    exists LA, LBL, errv.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split. { rewrite EAR, EA. eapply arena_chain_frame_armA; try eassumption. intros b Hb; exact Hb. }
    split; [exact SCR'|].
    split. { fold (LBa F LA LBL). eapply AHEAP_frame_armA; eassumption. }
    split; [exact LRN|].
    split. { assert (AEF' : aef_cells psegsAS PAEF_BLOCK PAEF_EXT m' d) by (eapply aef_cells_frame_armA; eassumption).
             unfold aef_cells in *. rewrite EC, ES, EN. exact AEF'. }
    split; [exact SO'|].
    split. { rewrite EP. eapply bytes_at_blk_frame_armA; try eassumption; unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    split. { rewrite EC. eapply bytes_at_blk_frame_armA; try eassumption; unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [eapply errno_frame_armA; eassumption|].
    split; [eapply astdout_ptr_cells_frame_armA; eassumption|].
    split; [exact MI'|]. split; [exact ST'|].
    split; [eapply rauxv_ok_frame_armA; eassumption|].
    split; [eapply rt_cells_frame_armA; eassumption|].
    split; [exact SZ'|].
    split. { unfold stk_shw, shw in *. eapply wr_at_transport; [exact SW| exact WM]. }
    split; [eapply shz0_V_frame_armA; eassumption|].
    split; [eapply glob_shz_frame_armA; eassumption|].
    split; [eapply vhull_okA_mono; [exact VH| exact WM| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_refl]|].
    split. { split; [eapply penvA_m_frame_armA; eassumption| exact PENr]. }
    split; [rewrite ET; exact ERRV|].
    split; [exact SYS'|]. split; [exact SBUF'|]. split; [exact GZ'|].
    eapply astr_okSA_frame_armA; eassumption.
  Qed.

  

  Lemma arm_close_icpt_VuSA : forall (F : actxA) (FB : Z) RNG (d d' : DS) s (m m' : mem) (c c' : vmc) LA LBL errv
      (lo mid : list byte) (sv : list word) (dst n : Z) (i : nat) (fd : Z),
    actx_okA F -> ac_sp F = ac_s1 F + SA_DS_FRAME ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB
      (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) ->
    MemInvAo librep hp AI (arm_ctxA F FB) RNG d s m c LA LBL errv ->
    length sv = 13%nat -> dframeA F FB lo mid sv m -> dfkA FB m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out
      ((dst, n) :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.stk_out (ac_s1 F)
                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK) m m' ->
    stk_shz0 psegsAS m' (ac_s1 F) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK ->
    (forall x, m x <> None -> m' x <> None) -> mem_inv psegsAS m' ->
    V_A F <= dst -> dst + n <= V_A F + SA_V_SIZE -> 0 <= n ->
    VAT psegsAS m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> (i < length (mv_h c))%nat ->
    mv_h c' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.hclear_list (mv_h c) i ->
    forget_fd fd (d_h d) = forget_slot (N.of_nat i) (d_h d) ->
    h_p (nth i (d_h d) h_empty) = Some (ZO_fd fd) ->
    d_arena d' = d_arena d -> d_h d' = forget_fd fd (d_h d) -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    (forall i g, (i < 16)%N -> h_p (nthN i (d_h d') h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d') g) ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d' s m' c'
    /\ dframeA F FB lo mid sv m' /\ dfkA FB m'
    /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'.
  Proof using LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF LR_FD_DROP.
    intros F FB RNG d d' s m m' c c' LA LBL errv lo mid sv dst n i fd AOK ESP FBK MO LSV FRM DFK AG SZ' GR MI' DST1 DST2 N0
           V' REL' WF' EAR ILT EHV FGT FDI EA EH ET EB EP EC ES EN GZ'.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VH & PEN & ERRV & SYS & SB & GZ & _).
    cbn [arm_ctxA push_fkA ac_sp ac_lo] in STK, SZ0.
    pose proof (actx_okA_site F AOK) as AOK0.
    pose proof AOK0 as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold SA_DS_FRAME in ESPn.
    unfold ARM_STACK_A in ALS.
    assert (S8 : ac_s1 F mod 8 = 0) by (clear - A32 ESPn; Z.div_mod_to_equations; lia).
    assert (SHS : shadow_of (ac_s1 F - 4096) = (ac_s1 F - 4096) / 8 + SHB)
      by apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.shadow_of_div.
     
    destruct VFK as (cf & INF & VSZ).
    pose proof (FKA _ INF) as VBK.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in VBK.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk_lin _ _ VBK) as (VL1 & VL2 & VL3 & VL4).
    pose proof VBK as VBKu.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in VBKu.
    set (VE := ac_fr F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize cf) in *.
    assert (DLO : ac_fr F <= dst) by (pose proof DST1 as X; unfold V_A, SA_V_OFF in X; lia).
    assert (DHI : dst + n <= VE) by (pose proof DST2 as X; subst VE; unfold V_A in X; lia).
    destruct (ArmFrameKitSA.arm_fb_apartSA librep hp AI F FB RNG d s m c LA LBL errv AOK MO) as (_ & FBV).
    set (W := [(dst, dst + n); (ac_s1 F - 4096, ac_s1 F);
               (shadow_of (ac_s1 F - 4096), shadow_of (ac_s1 F - 4096) + 512)]).
    assert (MU : munch W m m').
    { pose proof (A_zallocA.agree_out_munch _ m m' AG) as Xm. unfold StackA.stk_out, A_zallocA.fr_ivs in Xm.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK in Xm.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.nshz_val in Xm by lia.
      replace (ac_s1 F - 4096 + 4096) with (ac_s1 F) in Xm by lia.
      replace ((ac_s1 F - 1) / 8 - (ac_s1 F - 4096) / 8 + 1) with 512 in Xm by (clear - S8; Z.div_mod_to_equations; lia).
      exact Xm. }
    assert (WM : wmono psegsAS m m') by (apply (ShadowKitA.wmono_grow psegsAS); exact GR).
    assert (WA : warmA (arm_ctxA F FB) W []).
    { subst W. apply warmA_cons_V; [exact DST1| exact DST2|].
      apply warmA_cons_stk; [cbn [arm_ctxA push_fkA ac_lo]; lia| cbn [arm_ctxA push_fkA ac_sp]; lia|].
      apply warmA_cons_stksh; [| | apply warmA_nil]; cbn [arm_ctxA push_fkA ac_lo ac_sp];
        rewrite ?SHS, !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.shadow_of_div;
        unfold SHB in *; clear - S8 ESPn A32 ALS ALO AL; Z.div_mod_to_equations; lia. }
     
    assert (DIMG : forall A0 n0, 0 <= A0 -> A0 + n0 <= AddrAS.img_hi -> 0 <= n0 -> disjoint_from W A0 n0).
    { intros A0 n0 H1 H2 H3. subst W. cbn [disjoint_from]. rewrite SHS. unfold SHB in *.
      clear - H1 H2 H3 DST1 VIM S8 ESPn ALS ALO AL. repeat split; Z.div_mod_to_equations; lia. }
    assert (DBLK : forall A0 n0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk A0 (A0 + n0) -> 0 <= n0 ->
                   (A0 + n0 <= dst \/ dst + n <= A0) -> disjoint_from W A0 n0).
    { intros A0 n0 H1 H2 H3. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in H1.
      subst W. cbn [disjoint_from]. rewrite SHS. unfold SHB in *.
      clear - H1 H2 H3 S8 ESPn ALS ALO AAB AB47 AL AH. repeat split; Z.div_mod_to_equations; lia. }
    assert (DFR : disjoint_from W (ac_s1 F) 224).
    { subst W. cbn [disjoint_from]. rewrite SHS. unfold SHB in *.
      clear - VBKu DLO DHI N0 S8 ESPn ALS ALO AAB AB47 AL AH. repeat split; Z.div_mod_to_equations; lia. }
    pose proof FBK as FBK1.
    replace (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) with 1024 in FBK1
      by (vm_compute; reflexivity).
    assert (DFB : disjoint_from W FB 864).
    { apply DBLK; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk_sub; [exact FBK1| lia| lia]| lia|].
      clear - FBV DST1 DST2. lia. }
    assert (DSH : disjoint_from W (shadow_of FB) 108).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk_lin _ _ FBK1) as (L1 & L2 & L3 & L4).
      subst W. cbn [disjoint_from].
      rewrite SHS, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.shadow_of_div FB). unfold SHB in *.
      clear - L2 L3 L4 VL2 VL3 VL4 VBKu DLO DHI N0 S8 ESPn ALS ALO AAB AB47 AL AH. repeat split; Z.div_mod_to_equations; lia. }
    assert (OUT : forall x, 0 <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI -> outside W x).
    { intros x Hx. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in Hx.
      subst W. cbn [outside]. rewrite SHS. unfold SHB in *.
      clear - Hx DST1 VIM S8 ESPn ALS ALO AL. repeat split; try exact I; Z.div_mod_to_equations; lia. }
     
    assert (ST' : stk psegsAS m' (ac_lo F) (ac_sp F))
      by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_dkitF.stk_wmonoA m m' _ _ STK ltac:(lia) WM).
    assert (SO' : stdout_file m' (psa_so s)).
    { eapply (A_hsiteSA.stdout_file_munchA W m m'); [exact SO| exact MU| exact WM| |]; apply DIMG; lia. }
    assert (SZn : stk_shz0 psegsAS m' (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0 in SZ0, SZ' |- *. unfold ARM_STACK_A in SZ0 |- *.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK in SZ'.
      eapply (ArmIcptKitSA.shz0_join3A W m m' (ac_sp F));
        [lia| reflexivity| clear - A32; Z.div_mod_to_equations; lia| lia| lia| exact SZ0| exact MU| | |].
      - subst W. cbn [disjoint_from].
        rewrite SHS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.nshz_val,
          !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.shadow_of_div by lia.
        unfold SHB in *. clear - VL2 VL3 VL4 VBKu DLO DHI N0 S8 ESPn ALS ALO AAB AB47 AL AH.
        repeat split; Z.div_mod_to_equations; lia.
      - subst W. cbn [disjoint_from].
        rewrite SHS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.nshz_val,
          !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.shadow_of_div by lia.
        unfold SHB in *. clear - VL2 VL3 VL4 VBKu DLO DHI N0 S8 ESPn ALS ALO AAB AB47 AL AH.
        repeat split; Z.div_mod_to_equations; lia.
      - replace (ac_sp F - 224 - 4096) with (ac_s1 F - 4096) by lia. exact SZ'. }
    assert (SCR' : scratch_okA m' d' LA).
    { eapply (A_hsiteSA.scratch_okA_munchA W m m' d d' LA); [exact SCR| exact ET| exact MU| exact WM| | | | |].
      1-4: apply DIMG; lia.
      intros b Hb.
      assert (HbL : In b (ac_lb (arm_ctxA F FB) ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (blkA_range AI _ _ _ (arm_ctxA F FB) LA LBL m b HP HbL) as (BK & BS & BT).
      pose proof (V_apart_blk AI (arm_ctxA F FB) 0 RNG s LA LBL m HP (actx_site_pushA F FB AOK FBK) b HbL) as VB.
      unfold V_A in VB. cbn [arm_ctxA push_fkA ac_fr] in VB. fold (V_A F) in VB.
      apply DBLK; [exact BK| lia|]. clear - VB DST1 DST2. lia. }
     
    destruct (ArmFrameKitSA.arm_site_ofSA F FB AOK FBK) as (AOKs & _).
    destruct (ArmFrameKitSA.statics_keepSA m m' W _ MU WM OUT SYS SB) as (SYS' & SBUF').
    assert (SYSd : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m' (zt_sys (d_t d')))
      by (rewrite ET; exact SYS').
    assert (EHS : d_h d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.set_nth i (d_h d) h_empty).
    { rewrite EH, FGT. unfold forget_slot.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.set_nthN_set_nth, Nat2N.id. reflexivity. }
    assert (SI : scr_ivsA LA []) by (intros iv []).
    assert (FBKf : false = true -> In (ds_fkblkA 0) (ac_fk (arm_ctxA F FB)) /\ 0 mod 32 = 0 /\ 0 <> ac_fr (arm_ctxA F FB))
      by (intros X; discriminate X).
    assert (LRN : librep m' d' (pws c') LA LBL).
    { unfold pws. rewrite EHV, (pws_hclearA (mv_h c) i ILT). fold (pws c).
      apply (LR_VM m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_h d
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.set_nth i (d_h d) h_empty)) d' _ LA LBL);
        [| exact EHS| exact ET| exact EB| exact EA].
      pose proof WA as WAg. change (warmGA false (arm_ctxA F FB) 0 W []) in WAg.
      pose proof HP as HPl. fold (LBa (arm_ctxA F FB) LA LBL) in HPl.
      eapply librep_frame_armA; try eassumption.
      all: first [ exact (LR_FD_DROP m d (pws c) LA LBL i fd LR FDI)
                 | (eapply arena_chain_blocks_ofA; exact CH) ]. }
    split.
    { exact (minvc_close_arm_lrA (arm_ctxA F FB) RNG d d' s m m' W c c' LA LBL errv MO AOKs MU WM WA MI' ST' SO' SZn SCR'
               V' REL' WF' EAR EA ET EP EC ES EN LRN SYSd SBUF' GZ'). }
    split; [exact (ArmFrameKitSA.dframeA_keepSA F FB lo mid sv m m' W LSV FRM MU WM DFR)|].
    split; [exact (ArmFrameKitSA.dfkA_keepSA FB m m' W DFK MU WM DFB DSH)|].
    eapply ArmFrameKitSA.presFA_weakenSA;
      [| exact (presF_armA AI (arm_ctxA F FB) RNG s LA LBL m m' W [] HP AOKs MU WM WA SI)].
    intros a H. unfold winArmSA. right. exact H.
  Qed.
End ArmIcptVuKitSA.
