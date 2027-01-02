(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RMallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres PA_fr_lib PA_sites H_keepP PA_supd PA_supdS PA_wviewP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_zsite.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import dsl_zalloc_spec_r2 zinl_mallocO_r2 zinl_grantO_r2 zalloc_siteAS LibRepGrant_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import KillFrameS HdropModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import kill_stmtS hput_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import keep_capS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import keep_siteOS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require HdNewT.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import hput_siteSK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import LibRepCurDef_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require LibRepCurInf_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import keep_cur_defO_stmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRepsC LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import keep_cur_infO_stmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import keep_cur_defO_stmtS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
Ltac zlenS := cbv beta delta [ZIface.zlength Prelim.zlength] in *.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section KeepCurDefPat.
  Context {rc : runConstT}.

  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, LRS.fp_strm pv a \/ LRS.fp_blks L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a ->
         m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, LRS.fp_strm pv a \/ LRS.fp_blks L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) a ->
         m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> LRP.ihdr_range a \/ in_block (lib_arena LA) a.
  Variable HA : Z -> option Z.
  #[local] Abbreviation LH := (LRP.librepPH srep_def srep_inf trep tfp HA).
  Hypothesis CUR_CELLS : LibRepCur_def_cells_r2_stmt LH LRS.hpP.
  Hypothesis CUR_FRAME : LibRepCur_def_frame_r2_stmt LH LRS.hpP.
  #[local] Abbreviation cur_clear_deadS := (keep_cur_defO_stmtS_proof.cur_clear_deadS srep_def srep_inf trep tfp
                                         srep_def_frame srep_inf_frame trep_frame trep_fp HA).
  #[local] Abbreviation cur_post_aliveS := (keep_cur_defO_stmtS_proof.cur_post_aliveS srep_def srep_inf trep tfp HA
                                         CUR_CELLS CUR_FRAME).
  Hypothesis trep_arena : forall m t LA HA blk, trep m t LA HA -> (3 <= length LA)%nat ->
      trep m t (blk :: LA) HA /\ (forall a, tfp t (blk :: LA) HA a -> tfp t LA HA a).
  Hypothesis tfp_t : forall t t' LA HA a, zt_win t' = zt_win t -> zt_ihdr t' = zt_ihdr t ->
      zt_heads t' = zt_heads t -> zt_ibufs t' = zt_ibufs t -> tfp t' LA HA a -> tfp t LA HA a.
  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).
  Hypothesis ZB : zalloc_siteAS_body LH LRS.hpP.
  Hypothesis SLOTW : HdNewT.SLOTW_T LH.
  Hypothesis HPUTK : hput_siteS_stmtK KD KI KG GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC LH LRS.hpP.

  Hypothesis FILEH : forall (kind : Z) (bs : list Z) (pv : Z), (kind = K_RAW \/ kind = K_ZBUF) -> 0 < pv < 2^64 ->
    pend_lawsS KD KI KG GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC LH LRS.hpP
      (keep_viewS LH bs pv) kind (DslZlibS.obj_of_kind kind bs) pv (Z.of_N (lengthN bs)).
  #[local] Abbreviation LIBP := (LRP.librepP srep_def srep_inf trep tfp).

  Lemma lrframe_LH : LR_FRAME_lawS LH.
  Proof using srep_def_frame srep_inf_frame trep_frame trep_fp.
    hnf. intros. eapply LRP.lrH_frame; eassumption.
  Qed.

  Lemma minvsc_LH_P : forall F d s m c, MemInvSc LH LRS.hpP F d s m c -> MemInvSc LIBP LRS.hpP F d s m c.
  Proof using.
    intros F d s m c (LA0 & LBL0 & H). exists LA0, LBL0.
    repeat lazymatch type of H with _ /\ _ => let X := fresh "C" in destruct H as [X H] end.
    repeat (split; [first [assumption | exists HA; assumption] |]). first [assumption | exists HA; assumption].
  Qed.

  Lemma keepO_postCS_LH_P : forall F sp frame d m LA pv x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r st ms,
      keepO_postCS LH LRS.hpP F sp frame d m LA pv x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r st ms ->
      keepO_postCS LIBP LRS.hpP F sp frame d m LA pv x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r st ms.
  Proof using.
    intros F sp frame d m LA pv x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r st ms
      (ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m' & c' & E & FC & MI & FRM & PR & DI & MF & CW & CL).
    exists ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m', c'.
    split; [exact E|]. split; [exact FC|]. split; [exact (minvsc_LH_P _ _ _ _ _ MI)|]. split; [exact FRM|].
    split; [exact PR|]. split; [exact DI|]. split; [exact MF|]. split; [exact CW|].
    intros m2 MU WM MI2 CUR. destruct (CL m2 MU WM MI2 CUR) as [MC2 PR2]. split; [exact (minvsc_LH_P _ _ _ _ _ MC2)| exact PR2].
  Qed.

  Lemma keep_cur_defO_at :
    forall (F : actxS) (sp : Z) (frame : list cell) (d : DS) (st : PState) (m : mem) (c : vmc) (LA LBL : list block)
           (kind : Z) (bs : list Z) (psrc : Z) (bsrc : block)
           (slot : N) (z : zstrm) (ds : deflate_state) (hn pv : Z)
           (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      sactx_ok F ->

      MemInvScNL LRS.hpP F d st m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) -> LH m d (pws c) LA LBL ->
      rw_cells psegsS m sp frame -> ac_sp F - S_DS_FRAME <= sp + Z.of_nat (cells_size frame) <= ac_sp F -> sp mod 16 = 0 ->
      sp <= ac_sp F - S_DS_FRAME ->
      ac_lo F + KEEP_DEPTH_S <= sp ->
      dinv d -> d_pc d <= d_fe d ->

      (kind = K_RAW \/ kind = K_ZBUF) -> Forall (fun b => 0 <= b < 256) bs -> zlength bs < 2^63 ->
      bytes_at psegsS m psrc (to_bytes bs) -> In bsrc (ac_lb F ++ LA ++ LBL) ->
      blk_addr bsrc + 16 <= psrc -> psrc + zlength bs <= blk_addr bsrc + blk_size bsrc ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->

      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} -> nthN slot (pws c) 0 = pv ->
      GzLocaleP.LOCALE_OK psegsS m (Z_to_bv 64 RATP) ->
      d_alloc_n d + GzCloseM.GZCLOSE_TICKS_S < 2^31 ->
      implM psegsS (ZArmsD.keepD raw_malloc raw_free kind bs d) st
        (keepO_postCS LIBP LRS.hpP F sp frame d m LA pv x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9
                 (wz (ac_sp F + S_V_OFF)) (wz kind) (wz psrc) (wz (zlength bs)) x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz S_KEEP) fc None m (seg_rom psegsS)).
  Proof using CUR_CELLS CUR_FRAME FILEH HPUTK SLOTW ZB srep_def_frame srep_inf_frame tfp_t trep_arena trep_fp trep_frame.
    intros F sp frame d st m c LA LBL kind bs psrc bsrc slot z ds hn pv
           x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK NL LR FRM FSZ SP16 SPV3 SPLO DI PCFE KO FB BL63 PBS INS BS1 BS2 RA2 FRM0 SLT NTH PWSL HLOC HTK.
    eapply implM_mono with (Q := keepO_postCS LH LRS.hpP F sp frame d m LA pv x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27);
      [| intros r0 st0 ms0 P0; exact (keepO_postCS_LH_P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P0)].

    assert (HPS : h_p (nthN slot (d_h d) h_empty) = Some (ZO_def z ds)) by (rewrite NTH; reflexivity).
    assert (MC0 : MemInvSc LH LRS.hpP F d st m c).
    { apply (proj2 (MemInvSc_NL LH LRS.hpP F d st m c)). exists LA, LBL. split; [exact NL| exact LR]. }
    destruct (CUR_CELLS F d st m c slot z ds AOK MC0 SLT HPS) as (PV0 & PV1 & ni0 & ai0 & no0 & ao0 & CW0).
    rewrite PWSL in PV0, PV1, CW0.
    pose proof (wview_of_curwS m pv _ _ _ _ CW0) as W0.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    pose proof LR as LX0. unfold LRP.librepPH in LX0.
    pose proof (LRP.lux_slot_rep LX0 (N.to_nat slot) SLT') as (_ & _ & R0).
    rewrite <- (nthN_nth slot (d_h d) h_empty), HPS, <- (nthN_nth slot (pws c) 0), PWSL in R0.
    destruct R0 as [(B & HBp & EB & RB) _]. change (Z.of_N SIZEOF_z_stream) with 112 in RB.
    assert (HBl : In B (lib_arena LA)) by (apply LRP.pay_arena_sub; exact HBp).
    assert (NT0 : forall a, pv <= a < pv + 112 -> tfp (d_t d) LA HA a -> False).
    { intros a Ra Ht. apply (LRP.lux_strm_tfp LX0 (N.to_nat slot) a SLT'); [| | exact Ht].
      - left. exists z, ds. rewrite <- (nthN_nth slot (d_h d) h_empty). exact HPS.
      - rewrite <- (nthN_nth slot (pws c) 0), PWSL. unfold LRS.fp_strm. change (Z.of_N SIZEOF_z_stream) with 112. lia. }
    pose proof (LRP.lux_trep LX0) as TR0. pose proof (LRP.lux_la3 LX0) as LA30.
    pose proof (LRP.lux_words_apart srep_def srep_inf trep tfp m d (pws c) LA LBL HA LX0) as WAP0.

    set (librep := LH) in *. set (hp := LRS.hpP) in *.
    destruct NL as (V & REL & WF & CH & SCR & HP & CB & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    assert (RZ : ac_lo F + 48 + P_ZALLOC_STACK <= sp) by (unfold KEEP_DEPTH_S in SPLO; lia).
    assert (RH : ac_lo F + HPUT_DEPTH_S <= sp) by (unfold KEEP_DEPTH_S in SPLO; lia).
    assert (PZ0 : 0 <= P_ZALLOC_STACK) by (unfold P_ZALLOC_STACK, RMALLOC_STACK; lia).
    clear SPLO.
    unfold S_TR_FRAME, ARM_STACK_S, S_V_OFF, S_DS_FRAME, S_KEEP in *. unfold wz in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INS) as (S1 & S2 & S3 & S4 & S5).
    pose proof (bytes_at_bound _ _ _ _ PBS) as PBB. rewrite to_bytes_length in PBB.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FRB.
    assert (ZL : 0 <= zlength bs) by (unfold zlength; lia).
    assert (KZ : zu64 kind) by (destruct KO as [-> | ->]; unfold zu64, K_RAW, K_ZBUF; lia).
    destruct (stk_split _ _ _ sp _ ST ltac:(lia)) as [STlo SThi].
    apply implM_prefix'.
    eapply (keep_enterP x1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
              FR fc sp (ac_sp F + 480) kind psrc (zlength bs) (ac_lo F) ltac:(unfold zu64; lia) ltac:(lia) _ m STlo MEMI).
    -
      intros N0 m1 MU1 WM1 MI1 ST1.
      assert (Ebs : bs = []) by (destruct bs; [reflexivity| exfalso; unfold zlength in N0; cbn in N0; lia]). subst bs.
      unfold ZArmsD.keepD. apply implMD_ret. apply evt_done.
      destruct (pieces_belowS librep lrframe_LH F d st m m1 [(sp - 48, sp)] c LA LBL _ sp AOK V CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB AUX
                  MU1 WM1 ltac:(unfold wbelow; repeat constructor; cbn; lia) ltac:(unfold S_V_OFF; lia))
        as (V1 & CH1 & SCR1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & ERR1 & UP1 & UR1 & SYS1 & SB1 & AUX1).
      assert (SH1 : stk psegsS m1 sp (ac_sp F)) by (eapply stk_transport_disjoint; [exact SThi| exact MU1| exact WM1| cbn; lia]).
      pose proof (stk_merge _ _ _ _ _ ST1 SH1 ltac:(lia)) as STF1.
      assert (MC1 : MemInvSc librep hp F d st m1 c).
      { exists LA, LBL.
        split; [exact V1|]. split; [exact REL|]. split; [exact WF|]. split; [exact CH1|]. split; [exact SCR1|]. split; [exact HP1|].
        split; [exact CB|]. split; [exact LR1|]. split; [exact AEF1|]. split; [exact SO1|]. split; [exact PAY1|]. split; [exact CFG1|].
        split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|]. split; [exact ERR1|]. split; [exact UP1|]. split; [exact UR1|].
        split; [exact SYS1|]. split; [exact SB1|]. split; [exact MI1|]. split; [exact STF1|]. split; [exact AUX1|].
        first [ exact GZ
              | split; [ exact (proj1 GZ)
                       | destruct (proj2 GZ) as (saR1 & CKR1 & AOR1); exists saR1; split; [| exact AOR1]; unfold S_SC_ASTR in CKR1 |- *;
                         eapply rw_cells_transport; [exact CKR1| exact MU1| exact WM1| match goal with |- context [Z.of_nat (cells_size ?L)] => replace (Z.of_nat (cells_size L)) with 40001 by (vm_compute; reflexivity) end; cbn; lia] ] ]. }
      assert (PR1 : presS F (winVS F) m m1)
        by exact (kp_presS_stk F st LA LBL m m1 (sp - 48) sp HP AOK MU1 WM1 ltac:(lia) ltac:(unfold S_DS_FRAME; lia)).
      destruct (cur_post_aliveS F d st m m1 c slot z ds pv AOK MC1 SLT HPS PWSL PR1) as [CA1 CB1].
      eexists _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR, fc, m1, c.
      split; [reflexivity|]. split; [exact FRM0|]. split; [exact MC1|].
      split; [eapply rw_cells_transport; [exact FRM| exact MU1| exact WM1| cbn; lia]|].
      split; [exact PR1|].
      cbn [snd]. split; [exact DI|]. split; [apply mf_refl; [unfold GZCLOSE_TICKS_S; lia| exact PCFE]|]. split; [exact CA1| exact CB1].
    -
      intros Nn m1 MU1 WM1 MI1 ST1 KF1.
      set (n' := keep_nP (zlength bs)) in *.
      pose proof (keep_nP_range (zlength bs) ltac:(clear - ZL Nn; lia)) as NR. fold n' in NR.
      destruct bs as [|b0 bs0]; [exfalso; apply Nn; reflexivity|].
      cbv beta iota delta [ZArmsD.keepD]. set (bs := b0 :: bs0) in *. clearbody bs.
      apply evt_done. apply implMD_bind_cps. unfold DslPrimD.dsl_dup. change (DSL_BUF_MAX DslZlib.Lz) with 65536%N. cbv zeta.
      assert (LENF : lengthN (ltakeN DslZlib.KEEP_MAX bs) = Z.to_N n').
      { pose proof (lengthN_keepS bs) as X. rewrite N.add_0_r in X. exact X. }
      rewrite LENF, N.add_0_r. change (65536 <? 0)%N with false. rewrite orb_false_r, orb_diag.
      replace (65536 <? Z.to_N n')%N with false by (symmetry; apply N.ltb_ge; clear - NR; lia).
      apply implMD_bind_cps.
      destruct (pieces_belowS librep lrframe_LH F d st m m1 [(sp - 48, sp)] c LA LBL _ sp AOK V CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB AUX
                  MU1 WM1 ltac:(unfold wbelow; repeat constructor; cbn; lia) ltac:(unfold S_V_OFF; lia))
        as (V1 & CH1 & SCR1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & ERR1 & UP1 & UR1 & SYS1 & SB1 & AUX1).
      assert (SH1 : stk psegsS m1 sp (ac_sp F)) by (eapply stk_transport_disjoint; [exact SThi| exact MU1| exact WM1| cbn; lia]).
      assert (FRM1 : rw_cells psegsS m1 sp frame) by (eapply rw_cells_transport; [exact FRM| exact MU1| exact WM1| cbn; lia]).
      assert (PBS1 : bytes_at psegsS m1 psrc (to_bytes bs)).
      { eapply bytes_at_transport; [exact PBS| exact MU1|]. rewrite to_bytes_length. cbn. clear - S4 CE ALO BS1 BS2 PBB RZ PZ0. zlenS. lia. }
      pose proof (kp_presS_stk F st LA LBL m m1 (sp - 48) sp HP AOK MU1 WM1 ltac:(lia) ltac:(unfold S_DS_FRAME; lia)) as PR01.

      eapply implMD_mono.
      { eapply (ZB F d st m1 c LA LBL (sp + -48) n' FR fc);
          first [ exact AOK| exact V1| exact REL| exact WF| exact CH1| exact SCR1| exact HP1| exact CB| exact LR1| exact AEF1| exact SO1
                | exact PAY1| exact CFG1| exact IB1| exact IB2| exact IB3| exact ERR1| exact UP1| exact UR1| exact SYS1| exact SB1| exact MI1
                | exact AUX1| exact FRM0| exact ST1 | idtac ].
        all: try (clear - RZ PZ0; lia).
        all: try (clear - SP16 SPV3; unfold S_DS_FRAME in *; lia).
        all: try (clear - SP16; Z.div_mod_to_equations; lia).
        all: try (clear - NR; lia).
        all: fail "zalloc side". }
      cbv beta. intros [ok d1] st1 ms1 PO.
      destruct PO as (q0 & q1 & q2 & ra0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & m2 & -> & ZC & CB2 & SYS2 & SB2 & CASE).
      apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite (ret_pc_even P_KEEP_RET1) by (unfold P_KEEP_RET1; cbn; lia).
      pose proof ZC as (MI2 & ST2 & ERR2 & AUX2 & SOE2 & AEF2 & SO2 & PAY2 & CFG2 & UP2 & UR2 & FRK2 & PR12 & ZP2).
      assert (KF2 : keep_frameP x1 x8 x9 x18 x19 x20 sp m2).
      { unfold keep_frameP in *. apply (FRK2 _ _ KF1); [lia| unfold S_V_OFF; cbn; lia]. }
      assert (FRM2 : rw_cells psegsS m2 sp frame) by (apply (FRK2 _ _ FRM1); [lia| unfold S_V_OFF; lia]).
      assert (SH2 : stk psegsS m2 sp (ac_sp F)).
      { pose proof SThi as (SQ0 & SQ1 & _). eapply stk_pres; [exact SH1|]. intros a Ha. apply ZP2; [lia| left; lia| unfold vwin_al, S_V_OFF; lia]. }
      destruct ok.
      2:{
        destruct CASE as (Ed1 & Ea0 & V2 & CH2 & SCR2 & HP2 & LR2). subst d1 ra0.
        apply implM_prefix'.
        eapply (keep_nullP x1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                  FR fc sp (ac_sp F + 480) kind psrc (ac_lo F) ltac:(lia)); [exact ST2| exact KF2| exact MI2|].
        intros m3 -> ST3. apply implMD_ret. apply evt_done.
        pose proof (stk_merge _ _ _ _ _ ST3 SH2 ltac:(lia)) as STF2.
        assert (MC2 : MemInvSc librep hp F d st1 m2 c).
        { exists LA, LBL.
          split; [exact V2|]. split; [exact REL|]. split; [exact WF|]. split; [exact CH2|]. split; [exact SCR2|]. split; [exact HP2|].
          split; [exact CB2|]. split; [exact LR2|]. split; [exact AEF2|]. split; [exact SO2|]. split; [exact PAY2|]. split; [exact CFG2|].
          split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|]. split; [exact ERR2|]. split; [exact UP2|]. split; [exact UR2|].
          split; [exact SYS2|]. split; [exact SB2|]. split; [exact MI2|]. split; [exact STF2|]. split; [exact AUX2|].
          first [ exact GZ
                | split; [ exact (proj1 GZ)
                         | destruct (proj2 GZ) as (saR1 & CKR1 & AOR1); exists saR1; split; [| exact AOR1]; unfold S_SC_ASTR in CKR1 |- *;
                           eapply rpres_rw_cells;
                             [ exact ZP2 | eapply rw_cells_transport; [exact CKR1| exact MU1| exact WM1| match goal with |- context [Z.of_nat (cells_size ?L)] => replace (Z.of_nat (cells_size L)) with 40001 by (vm_compute; reflexivity) end; cbn; lia]
                             | match goal with |- context [Z.of_nat (cells_size ?L)] => replace (Z.of_nat (cells_size L)) with 40001 by (vm_compute; reflexivity) end; unfold rclient_range, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; right; left; cbn; lia
                             | intros aR1 HaR1; match type of HaR1 with context [Z.of_nat (cells_size ?L)] => replace (Z.of_nat (cells_size L)) with 40001 in HaR1 by (vm_compute; reflexivity) end; unfold vwin_al, S_V_OFF in *; cbn in HaR1; lia ] ] ]. }
        assert (PR02 : presS F (winVS F) m m2) by (eapply presS_trans; [exact PR01| exact PR12]).
        destruct (cur_post_aliveS F d st1 m m2 c slot z ds pv AOK MC2 SLT HPS PWSL PR02) as [CA2 CB2'].
        eexists _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR, fc, m2, c.
        split; [reflexivity|]. split; [exact FRM0|]. split; [exact MC2|].
        split; [exact FRM2|].
        split; [exact PR02|].
        cbn [snd]. split; [exact DI|]. split; [apply mf_refl; [unfold GZCLOSE_TICKS_S; lia| exact PCFE]|]. split; [exact CA2| exact CB2']. }

      destruct CASE as (p & A & Ed1 & Ea0 & BR & LOK & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & LR2 & BP2). subst ra0 d1.
      unfold S_V_OFF in *.
      pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
      set (COPY := firstn (Z.to_nat n') bs) in *.
      assert (ECOPY : map byte_of (ltakeN DslZlib.KEEP_MAX bs) ++ repeatN 0 0 = COPY) by (subst COPY n'; apply keep_copy_eqS; exact FB).
      rewrite ECOPY.
      assert (LCOPY : length COPY = Z.to_nat n') by (subst COPY n'; apply keep_copy_lengthS).
      assert (ZLC : zlength COPY = n') by (unfold zlength; rewrite LCOPY; clear - NR; lia).
      assert (FBC : Forall (fun b => 0 <= b < 256) COPY) by (subst COPY; apply bytes_ok_firstn; exact FB).
      assert (PBS2 : bytes_at psegsS m2 psrc (to_bytes bs)).
      { eapply rpres_bytes_at; [exact ZP2| exact PBS1| right; right; exists bsrc; split; [exact INS| rewrite to_bytes_length; zlenS; lia]|].
        unfold vwin_al. rewrite to_bytes_length. intros a Ha. clear - Ha S4 CE ALO BS1 BS2 PBB. zlenS. lia. }
      assert (SRC2 : bytes_at psegsS m2 psrc (to_bytes COPY)).
      { pose proof (firstn_skipn (Z.to_nat n') (to_bytes bs)) as E. rewrite <- E in PBS2.
        apply (proj1 (bytes_at_app _ _ _ _ _)) in PBS2. destruct PBS2 as [X _].
        subst COPY. unfold to_bytes in X |- *. rewrite firstn_map in X. exact X. }
      pose proof (fresh_apartS st1 (ac_lb F) LA LBL (p, A, 16 + n') bsrc m2 HP2 INS) as APART. cbn [blk_addr blk_size fst snd] in APART.

      apply implM_prefix'.
      eapply (keep_copyP x1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                FR fc sp (ac_sp F + 480) kind psrc (ac_lo F) ltac:(unfold zu64; lia) ltac:(lia)
                _ m2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (A + 16) n' (to_bytes COPY) (repeat (Z_to_bv 8 0) (Z.to_nat n')));
        [exact ST2| exact KF2| exact MI2| clear - BA1; lia| clear - BA4 AH; lia| exact NR
        | clear - PBB BS2 S4 AH NR; unfold zlength in *; subst n'; unfold keep_nP, KEEP_MAXZP; lia
        | exact SRC2| rewrite to_bytes_length; exact LCOPY| exact BP2| | left; clear - BA4 CE; lia|].
      { subst n'. clear - APART BS1 BS2 ZL. unfold keep_nP, KEEP_MAXZP in *. zlenS. lia. }
      intros m3 z5 z6 z7 z14 z15 z16 z17 z28 z29 z30 z31 MU23 WM23 MI3 ST3 DST3 SRC3.

      set (c2 := zgrow_c c A (16 + n')) in *.
      assert (EAR2 : mv_arena c2 = A) by (subst c2; unfold zgrow_c; first [vmcbn; reflexivity| reflexivity| cbn; reflexivity]).
      assert (EHV2 : mv_h c2 = mv_h c) by (subst c2; unfold zgrow_c; first [vmcbn; reflexivity| reflexivity| cbn; reflexivity]).
      assert (PWS2 : pws c2 = pws c) by (unfold pws; rewrite EHV2; reflexivity).
      set (dz := zgrant d p (16 + n')) in *.
      assert (V3 : VAT psegsS m3 (ac_sp F + 480) c2).
      { unfold VAT in *. eapply rw_cells_transport; [exact V2| exact MU23| exact WM23| rewrite vcells_size; unfold VSIZE; cbn; clear - BA4 CE ALO; lia]. }
      assert (SH3 : stk psegsS m3 sp (ac_sp F)) by (eapply stk_transport_disjoint; [exact SH2| exact MU23| exact WM23| cbn; lia]).
      pose proof (stk_merge _ _ _ _ _ ST3 SH3 ltac:(lia)) as STF3.
      assert (FRM3 : rw_cells psegsS m3 sp frame) by (eapply rw_cells_transport; [exact FRM2| exact MU23| exact WM23| cbn; lia]).
      assert (NL3 : MemInvScNL hp F dz st1 m3 c2 ((p, A, 16 + n') :: LA) LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t dz)))).
      { eapply (PA_zsite.minvc_close_growP_NL hp F d dz st st1 m1 m2 m3 [(A + 16, A + 16 + n')] c c2 LA LBL p A n' (sp + -48));
          first [ exact AOK| exact IB1| exact IB2| exact IB3| exact ZC| exact CH2| exact SCR2| exact HP2| exact CB2| exact BR| exact SYS2| exact SB2
                | exact MU23| exact WM23| exact MI3| exact STF3| exact V3| exact REL2| exact WF2| exact EAR2| exact EHV2| exact GZ| reflexivity
                | (split; [ exact (proj1 GZ)
                          | destruct (proj2 GZ) as (saR1 & CKR1 & AOR1); exists saR1; split; [| exact AOR1]; unfold S_SC_ASTR in CKR1 |- *;
                            eapply rpres_rw_cells;
                             [ exact ZP2 | eapply rw_cells_transport; [exact CKR1| exact MU1| exact WM1| match goal with |- context [Z.of_nat (cells_size ?L)] => replace (Z.of_nat (cells_size L)) with 40001 by (vm_compute; reflexivity) end; cbn; lia]
                             | match goal with |- context [Z.of_nat (cells_size ?L)] => replace (Z.of_nat (cells_size L)) with 40001 by (vm_compute; reflexivity) end; unfold rclient_range, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; right; left; cbn; lia
                             | intros aR1 HaR1; match type of HaR1 with context [Z.of_nat (cells_size ?L)] => replace (Z.of_nat (cells_size L)) with 40001 in HaR1 by (vm_compute; reflexivity) end; unfold vwin_al, S_V_OFF in *; cbn in HaR1; lia ] ])
                | idtac ].
        all: try lia.
        all: try (unfold PA_zsite.wgrow; constructor; [cbn; right; right; lia| constructor]).
        all: fail "grow side". }

      assert (LR3 : librep m3 d (pws c) LA LBL).
      { apply (lrframe_LH m2 m3 d (pws c) LA LBL LR2); [| eapply arena_chain_blocks_of; exact CH1].
        intros a Ha. apply MU23.
        assert (R : 0 <= a < 2^64 /\ (a < A + 16 \/ A + 16 + n' <= a)).
        { destruct Ha as [Ha|[Ha|Ha]].
          - destruct Ha as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb).
            pose proof (fresh_apartS st1 (ac_lb F) LA LBL (p, A, 16 + n') b m2 HP2 HbL) as D. cbn [blk_addr blk_size fst snd] in D.
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 HbL) as (Q1 & _ & _ & Q4 & _). clear - Hr D Q1 Q4. lia.
          - destruct Ha as (b & Hb & Hr). apply In_lib_arena in Hb.
            assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
            pose proof (fresh_apartS st1 (ac_lb F) LA LBL (p, A, 16 + n') b m2 HP2 HbL) as D. cbn [blk_addr blk_size fst snd] in D.
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 HbL) as (Q1 & _ & _ & Q4 & _). clear - Hr D Q1 Q4. lia.
          - unfold PLIB_W_LO, PLIB_W_HI in Ha. lia. }
        rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I]. }
      assert (VIEW : keep_viewS librep COPY (A + 16) m3 dz (pws c2) ((p, A, 16 + n') :: LA) LBL).
      { split; [| split].
        - exists p, A, (16 + n'), LA, d. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
          split; [reflexivity|]. rewrite PWS2. exact LR3.
        - pose proof (rw_cells_bytes_at _ _ _ _ DST3) as X. cbn [cells_bytes cbytes app] in X. rewrite app_nil_r in X. exact X.
        - exists p, A, (16 + n'), LA. split; [reflexivity|]. split; [reflexivity|]. split; [rewrite ZLC; lia|].

          split; [rewrite ZLC; clear - NR; lia|].
          split.
          + intros a Ha. rewrite ZLC in Ha.
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 ltac:(apply in_or_app; right; left; reflexivity))
              as (Q1 & _ & Q3 & Q4 & Q5).
            cbn [blk_addr blk_size fst snd] in Q1, Q3, Q4, Q5.
            split.
            * unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.PDSL_STATICS. clear - Ha Q5 NR. lia.
            * intros (k & Hk & Rk). apply In_lib_arena in Hk.
              assert (HkL : In k (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hk).
              pose proof (fresh_apartS st1 (ac_lb F) LA LBL (p, A, 16 + n') k m2 HP2 HkL) as D. cbn [blk_addr blk_size fst snd] in D.
              clear - D Ha Rk NR. lia.
          + intros j Hj NO. rewrite PWS2.
            pose proof (SLOTW m3 d (pws c) LA LBL st1 (ac_lb F) (p, A, 16 + n') m2 LR3 HP2 ltac:(cbn; clear - NR; lia)
                          ltac:(cbn; clear - NR; lia) (N.to_nat j) ltac:(clear - Hj; lia)) as SW.
            assert (NO' : h_p (nth (N.to_nat j) (d_h d) h_empty) <> None)
              by (rewrite <- (nthN_nth j (d_h d) h_empty); exact NO).
            rewrite (nthN_nth j (pws c) 0). exact (SW NO'). }
      assert (MC3 : MemInvSc (keep_viewS librep COPY (A + 16)) hp F dz st1 m3 c2).
      { apply (proj2 (MemInvSc_NL (keep_viewS librep COPY (A + 16)) hp F dz st1 m3 c2)).
        exists ((p, A, 16 + n') :: LA), LBL. split; [exact NL3| exact VIEW]. }
      assert (DI1 : dinv dz) by (apply zgrant_dinvK; [exact DI| exact WF2| clear - NR; lia]).
      assert (PR23 : presS F (winVS F) m2 m3).
      { eapply (presS_heap_writeK F st1 LA LBL (p, A, 16 + n') m2 m3 (A + 16) n'); [exact AOK| exact HP2| cbn; lia| cbn; lia| exact MU23| exact WM23]. }

      assert (HBO : hbytes_ok (hput_eS kind (DslZlibS.obj_of_kind kind COPY) (Z.of_N (lengthN COPY)))).
      { intros bs1 Hb. destruct (obj_of_kind_casesS kind COPY KO) as [[_ E]|[_ E]]; rewrite E in Hb; cbn in Hb.
        all: destruct Hb as [Hb|Hb]; inversion Hb.
        all: exact FBC. }

      assert (PR03 : presS F (winVS F) m m3) by (eapply presS_trans; [exact PR01|]; eapply presS_trans; [exact PR12| exact PR23]).
      assert (LOCW : forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ExitKitP.locale_tlsP a -> pclientS F (winVS F) a).
      { intros a Ha. right. right.
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ExitKitP.exit_kit_cells_imgP a (or_intror (or_intror Ha))) as (I1 & I2 & I3 & I4 & I5).
        split; [exact I1|]. intros [X|[X|[X|X]]]; [exact (I2 X)| exact (I3 X)| exact (I4 X)| exact (I5 X)]. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ExitKitP.LOCALE_OK_magreeP (pclientS F (winVS F)) m m3 PR03 LOCW HLOC) as HLOC3.
      pose proof (mf_alloc_n _ _ _ (zgrant_mfK d p (16 + n') PCFE)) as MA0. fold dz in MA0.
      assert (HTK3 : d_alloc_n dz + GzCloseM.GZCLOSE_TICKS_S < 2^31) by (clear - MA0 HTK; lia).
      apply evt_done. apply implMD_bind_cps.
      replace (Z_to_bv 64 n') with (Z_to_bv 64 (Z.of_N (lengthN COPY))) by (rewrite lengthN_length; f_equal; unfold zlength in ZLC; lia).
      change (Z_to_bv 64 P_KEEP_HPUT') with (Z_to_bv 64 S_DSL_HPUT).
      eapply implMD_mono.
      { eapply (HPUTK (keep_viewS librep COPY (A + 16)) F dz st1 m3 c2 kind (DslZlibS.obj_of_kind kind COPY) (A + 16) (Z.of_N (lengthN COPY)) sp frame);
          [ exact (FILEH kind COPY (A + 16) KO ltac:(lia))| exact AOK| exact MC3| exact DI1| exact FRM3| exact FSZ| exact SP16| exact SPV3
          | clear - RH; lia
          | destruct (obj_of_kind_casesS kind COPY KO) as [[-> E]|[-> E]]; rewrite E; reflexivity
          | intros g Hg; destruct (obj_of_kind_casesS kind COPY KO) as [[-> E]|[-> E]]; rewrite E in Hg; discriminate Hg
          | rewrite lengthN_length; lia
          | exact RA2| exact FRM0| exact HBO| exact HLOC3| exact HTK3 ]. }
      cbv beta. intros [k d2] st2 ms2 PO2.
      destruct PO2 as (ra4 & u0 & u1 & u2 & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & u3 & u4 & u5 & u6 & FR4 & fc4 & m4 & dk & c4
                       & -> & FRM04 & MC4 & FRc4 & PR34 & Eslot & KFG & DIK & Ed2 & DI2 & SLTk & PWv & K1 & K2 & K3 & K4).
      apply implMD_ret. apply evt_done. cbn [snd].

      assert (MF : mf GZCLOSE_TICKS_S d d2).
      { assert (PCZ : d_pc dz <= d_fe dz) by exact PCFE.
        pose proof (zgrant_mfK d p (16 + n') PCFE) as M1. fold dz in M1.
        pose proof (u8DS_mfK dz PCZ) as M2.
        assert (PC1 : d_pc (snd (u8DS dz)) <= d_fe (snd (u8DS dz))) by (rewrite (mf_fe _ _ _ M2); exact (proj2 (mf_pc _ _ _ M2))).
        assert (M3' : mf 0 (snd (u8DS dz)) (hclr k (snd (u8DS dz)))) by (unfold hclr; apply sd_h_mfK; apply mf_refl; [lia| exact PC1]).
        pose proof (kill_gz_mfK (hclr k (snd (u8DS dz))) dk KFG PC1) as M3.
        rewrite Ed2. apply sd_h_mfK.
        assert (MT : mf (0 + (0 + (0 + GzCloseM.GZCLOSE_TICKS_S))) d dk).
        { eapply mf_trans; [exact M1| | lia| unfold GzCloseM.GZCLOSE_TICKS_S; lia].
          eapply mf_trans; [exact M2| | lia| unfold GzCloseM.GZCLOSE_TICKS_S; lia].
          eapply mf_trans; [exact M3'| exact M3| lia| unfold GzCloseM.GZCLOSE_TICKS_S; lia]. }
        eapply mf_mono; [exact MT| unfold GzCloseM.GZCLOSE_TICKS_S, ArmSpec.GZCLOSE_TICKS_S; lia]. }
      assert (PR04 : presS F (winVS F) m m4).
      { eapply presS_trans; [exact PR01|]. eapply presS_trans; [exact PR12|]. eapply presS_trans; [exact PR23| exact PR34]. }

      pose proof (PA_zsite.zgrant_fields d p (16 + n')) as (ZA & ZH & ZT & _). fold dz in ZA, ZH, ZT.
      assert (U8 : d_h (snd (u8DS dz)) = d_h d /\ d_t (snd (u8DS dz)) = d_t d).
      { unfold u8DS. destruct (d_fe dz <=? d_pc dz); cbn; split; assumption. }
      destruct U8 as [U8H U8T].
      assert (DHK : d_h dk = set_nthN k (d_h d) h_empty).
      { rewrite (kg_eq _ _ KFG) at 1. rewrite <- U8H. reflexivity. }
      assert (DTK : d_t dk = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) (DslZlibS.zt_sys (d_t dk))) (DslZlibS.zt_errno (d_t dk))).
      { rewrite (kg_eq _ _ KFG) at 1. rewrite <- U8T. reflexivity. }
      assert (DH2 : forall j, (j < 16)%N -> j <> k -> nthN j (d_h d2) h_empty = nthN j (d_h d) h_empty).
      { intros j Hj Hne. rewrite Ed2. cbn [d_h sd_h]. rewrite nthN_set_nthN_otherK by exact Hne.
        rewrite DHK, nthN_set_nthN_otherK by exact Hne. reflexivity. }
      assert (W2 : forall j, (j < 16)%N -> j <> k -> nthN j (pws c4) 0 = nthN j (pws c) 0).
      { intros j Hj Hne. rewrite (K1 j Hj Hne), PWS2. reflexivity. }
      destruct (N.eq_dec slot k) as [EK|NEK].
      2:{
        assert (HPS2 : h_p (nthN slot (d_h d2) h_empty) = Some (ZO_def z ds)) by (rewrite (DH2 slot SLT NEK); exact HPS).
        assert (PW4 : nthN slot (pws c4) 0 = pv) by (rewrite (W2 slot SLT NEK); exact PWSL).
        destruct (cur_post_aliveS F d2 st2 m m4 c4 slot z ds pv AOK MC4 SLT HPS2 PW4 PR04) as [CA4 CB4].
        eexists ra4, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR4, fc4, m4, c4.
        split; [reflexivity|]. split; [exact FRM04|]. split; [exact MC4|]. split; [exact FRc4|].
        split; [exact PR04|]. split; [exact DI2|]. split; [exact MF|]. split; [exact CA4| exact CB4]. }

      rewrite <- EK in K1, K3, PWv, DH2, W2, DHK.
      set (LAv := (p, A, 16 + n') :: LA) in *.
      pose proof NL3 as (V3' & REL3' & WF3' & CH3 & SCR3' & HP3 & _).
      assert (INBv : In B LAv) by (right; apply In_lib_arena; exact HBl).
      assert (HBlv : In B (lib_arena LAv)) by (apply LRP.lib_arena_cons_in; [exact LA30| exact HBl]).
      pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3) as NDH3.
      assert (INB3 : In B (ac_lb F ++ LAv ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact INBv).

      assert (CH4 : arena_chain psegsS m4 (mv_arena c4) (d_arena d2) LAv).
      { apply (K3 LAv CH3). intros b a Hb Ra Rv. rewrite PWS2, PWSL in Rv.
        destruct (Z.eq_dec (blk_addr b) (blk_addr B)) as [EAb|NEb].
        - clear - EAb Ra Rv EB. lia.
        - assert (Hb3 : In b (ac_lb F ++ LAv ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
          pose proof (arena_chain_sz16C m3 _ _ _ CH3 b Hb) as S16.
          apply (LRP.rheap_apart st1 (ac_lb F ++ LAv ++ LBL) m3 b B a HP3 Hb3 INB3); [| clear - Ra S16; lia| clear - Rv EB RB; lia].
          apply (LRP.ids_apart_vals _ b B NDH3 Hb3 INB3). intros <-. apply NEb. reflexivity. }

      assert (DEADv : forall j, (j < 16)%nat -> h_p (nth j (d_h d2) h_empty) <> None -> nth j (pws c4) 0 <> pv).
      { intros j Hj Hl Ew.
        destruct (N.eq_dec (N.of_nat j) slot) as [Ej|NEj].
        - rewrite <- (Nat2N.id j), <- nthN_nth, Ej, PWv in Ew.
          pose proof (fresh_apartS st1 (ac_lb F) LA LBL (p, A, 16 + n') B m2 HP2
                        ltac:(apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact HBl)) as D.
          cbn [blk_addr blk_size fst snd] in D. clear - D Ew EB RB NR. lia.
        - assert (Hj' : (N.of_nat j < 16)%N) by lia.
          pose proof (DH2 (N.of_nat j) Hj' NEj) as Ehj.
          rewrite !nthN_nth in Ehj. rewrite !Nat2N.id in Ehj.
          assert (Ewj : nth j (pws c4) 0 = nth j (pws c) 0).
          { pose proof (W2 (N.of_nat j) Hj' NEj) as X. rewrite <- (Nat2N.id j). rewrite <- !nthN_nth. exact X. }
          rewrite Ehj in Hl. rewrite Ewj in Ew.
          assert (NE' : j <> N.to_nat slot) by (intros ->; apply NEj; lia).
          apply (WAP0 j (N.to_nat slot) Hj SLT' NE' Hl);
            first [ (rewrite <- (nthN_nth slot (d_h d) h_empty), HPS; discriminate)
                  | (intros (_ & fd & Efd); rewrite <- (nthN_nth slot (d_h d) h_empty), HPS in Efd; cbn in Efd; discriminate Efd)
                  | (rewrite Ew, <- (nthN_nth slot (pws c) 0), PWSL; reflexivity) ]. }

      assert (NT4 : forall a, pv <= a < pv + 112 -> tfp (d_t d2) LAv HA a -> False).
      { intros a Ra Ht. apply (NT0 a Ra).
        assert (ET2 : d_t d2 = d_t dk) by (rewrite Ed2; reflexivity).
        rewrite ET2, DTK in Ht.
        assert (Ht0 : tfp (d_t d) LAv HA a).
        { apply (tfp_t (d_t d) (DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) (DslZlibS.zt_sys (d_t dk))) (DslZlibS.zt_errno (d_t dk)))
                   LAv HA a); [destruct (d_t d); reflexivity .. | exact Ht]. }
        exact (proj2 (trep_arena m (d_t d) LA HA (p, A, 16 + n') TR0 LA30) a Ht0). }

      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                    ltac:(apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact HBl)) as (QB1 & QB2 & QB3 & QB4 & QB5).
      pose proof ATOP_hi as AH0.
      assert (RA64 : forall a, pv <= a < pv + 36 -> 0 <= a < 2^64) by (intros a Ra; clear - Ra QB1 QB4 EB RB AH0; lia).
      assert (WV4 : forall a, pv <= a < pv + 12 \/ pv + 24 <= a < pv + 36 -> wview psegsS m4 (wa a) <> None).
      { intros a Ra.
        assert (Rb : blk_addr B <= a < blk_addr B + blk_size B) by (clear - Ra EB RB; lia).
        assert (Ra64 : 0 <= a < 2^64) by (apply RA64; clear - Ra; lia).
        assert (W1a : wview psegsS m1 (wa a) <> None).
        { apply WM1. apply W0. exact Ra. }
        assert (W2a : wview psegsS m2 (wa a) <> None).
        { refine (proj2 (ZP2 a Ra64 _ _) W1a).
          - right. right. exists B. split; [apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact HBl| exact Rb].
          - unfold vwin_al, S_V_OFF. clear - Rb QB4 CE ALO. unfold ARM_STACK_S, S_DS_FRAME in *. lia. }
        apply (K4 LAv a CH3 Ra64); [| apply WM23; exact W2a].
        exists B. split; [apply in_or_app; right; exact INBv| exact Rb]. }
      assert (BRB : 0 <= pv /\ pv + 36 <= 2^64 /\ (pv + 36 <= AddrPS.img_lo \/ AddrPS.img_hi <= pv)).
      { clear - QB1 QB4 QB5 EB RB AH0. lia. }
      assert (RB' : pv + 112 <= blk_addr B + blk_size B) by (clear - EB RB; lia).
      destruct BRB as (BR1 & BR2 & BR3).
      destruct (curw_of_wviewS m4 pv BR1 BR2 BR3 WV4) as (ni4 & ai4 & no4 & ao4 & CW4).
      eexists ra4, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR4, fc4, m4, c4.
      split; [reflexivity|]. split; [exact FRM04|]. split; [exact MC4|]. split; [exact FRc4|].
      split; [exact PR04|]. split; [exact DI2|]. split; [exact MF|].
      split; [exists ni4, ai4, no4, ao4; exact CW4|].
      intros m'' MU WM MI'' CUR.
      split.
      + apply (cur_clear_deadS F d2 st2 m4 m'' c4 LAv B pv AOK MC4 CH4 HBlv EB RB' NT4 DEADv); [apply cur_munch4S; exact MU| exact WM| exact MI''].
      + eapply presS_trans; [exact PR04|].
        pose proof MC4 as (LA4 & LBL4 & _ & _ & _ & CH4' & _ & HP4 & _).
        assert (ELA4 : LA4 = LAv) by (eapply arena_chain_uniqC; [exact CH4'| exact CH4]). subst LA4.
        apply (presS_heap_munchS F (winVS F) st2 LAv LBL4 B [(pv, pv + 8); (pv + 8, pv + 12); (pv + 24, pv + 32); (pv + 32, pv + 36)]
                 m4 m'' AOK HP4 INBv); [| exact MU| exact WM].
        clear - EB RB'. repeat constructor; cbn [fst snd]; lia.
  Qed.
End KeepCurDefPat.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS RF_free_spec RF_mallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP ZdLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiRepP ZiLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtRepP ZtRepLawsP ZtTfpS ZtRepArenaBackP ZdKillP ZiKillP AmKillGzX A_hputLBSH.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require LibRepCurDef_r2_proofH hput_siteSK_proof zalloc_siteAS_proof minvc_reframe_hS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_vfprintf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunNoWf.

#[local] Abbreviation DR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_defrepC.
#[local] Abbreviation IR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_infrepC.
#[local] Abbreviation RH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_rhinvC.
#[local] Abbreviation WH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_whinvC.
#[local] Abbreviation SDEF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdRepP.srep_def.
#[local] Abbreviation SINF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiRepP.srep_inf.
#[local] Abbreviation TREP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepP.trep.
#[local] Abbreviation TFP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepP.tfp.
#[local] Abbreviation LIBP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.librepP SDEF SINF TREP TFP).
#[local] Abbreviation HPP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.hpP.

#[local] Ltac keep_rep := first
  [ exact ZdLawsP.srep_def_frame_ok | exact ZiLawsP.srep_inf_frame_ok
  | exact ZtRepLawsP.trep_frame_ok | exact ZtRepLawsP.trep_fp_ok
  | exact ZdLawsP.srep_def_map_ok | exact ZiLawsP.srep_inf_map_ok
  | exact ZdLawsP.srep_def_cur_frame_ok | exact ZtRepLawsP.trep_arena_ok
  | exact ZtTfpS.tfp_t_ok | exact ZtRepArenaBackP.trep_arena_back_ok ].

Section KeepBinding.
  Context {rc : runConstT}.
  Hypothesis H_GZCLOSE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.gzclose_spec_s_stmt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.psegsS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.f_gzclose OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.PSpPres.rpres OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SchedRepS.sched_fpS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocTree.rauxv_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocRep.RATP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.prelro_cells0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap DR IR RH.

  Theorem keep_cur_defO_bound : @keep_cur_defO_stmtS.keep_cur_defO_stmtS_stmt rc DR IR RH WH LIBP HPP.
  Proof using H_GZCLOSE.
    intros KILL HPUT FILE LRF F sp frame d st m c LA LBL kind bs psrc bsrc slot z ds hn pv
      x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK NL LR.
    destruct LR as [HA LRH].
    refine (keep_cur_defO_at SDEF SINF TREP TFP ZdLawsP.srep_def_frame_ok ZiLawsP.srep_inf_frame_ok
      ZtRepLawsP.trep_frame_ok ZtRepLawsP.trep_fp_ok HA _ _ ZtRepLawsP.trep_arena_ok ZtTfpS.tfp_t_ok _ _ _ _
      F sp frame d st m c LA LBL kind bs psrc bsrc slot z ds hn pv
      x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK NL LRH).
    - eapply LibRepCurDef_r2_proofH.LibRepCur_def_cells_r2_okH with
        (srep_def := SDEF) (srep_inf := SINF) (trep := TREP) (tfp := TFP) (HA := HA).
      exact ZdLawsP.srep_def_cur_ok.
    - eapply LibRepCurDef_r2_proofH.LibRepCur_def_frame_r2_okH with
        (srep_def := SDEF) (srep_inf := SINF) (trep := TREP) (tfp := TFP) (HA := HA); keep_rep.
    - apply (zalloc_siteAS_proof.zalloc_siteAS_proof (LRP.librepPH SDEF SINF TREP TFP HA) HPP).
      + hnf; intros; eapply LRP.lrH_frame; first [eassumption | keep_rep].
      + hnf; intros; eapply LRP.lrH_vm; eassumption.
      + hnf; intros; eapply LRP.lrH_arena; first [eassumption | keep_rep].
      + exact RF_mallocE.rmalloc_spec_e.
      + exact F_vfprintf.towrite_proof.
    - intros m0 d0 ps LA0 LBL0 s LB blk m' LX HP H0 H16. unfold LRP.librepPH in LX.
      exact (proj2 (LRP.lux_fresh SDEF SINF TREP TFP ZtRepLawsP.trep_fp_ok ZtRepLawsP.trep_arena_ok
        m0 d0 ps LA0 LBL0 HA s LB blk m' LX HP H0 H16)).
    - eapply hput_siteSK_proof.hput_siteSK_gen.
      all: first [ exact LRP.lr_hp_none_ok | exact LRP.lr_hp_some_ok
                 | apply minvc_reframe_hS_proof.minvc_reframe_hS_proof
                 | (hnf; intros; eapply LRP.lrH_frame; first [eassumption | keep_rep])
                 | (hnf; intros; eapply LRP.lrH_vm; eassumption) ].
    - eapply (A_hputLBSH.pend_laws_keep_viewSH SDEF SINF TREP TFP HA).
      all: first [ keep_rep
      | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdKillP.kill_def_P_ok SINF TREP TFP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_frame_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_map_ok
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_frame_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_fp_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_free_spec.rfree_spec_proof)
      | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiKillP.kill_inf_P_ok SDEF TREP TFP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLawsP.srep_def_frame_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLawsP.srep_def_map_ok
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_frame_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_fp_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_free_spec.rfree_spec_proof)
      | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.AmKillGzX.am_kill_gzx SDEF SINF TREP TFP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLawsP.srep_def_frame_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_frame_ok
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_frame_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_fp_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLawsP.srep_def_map_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_map_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_t_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtTfpS.tfp_t_ok
      H_GZCLOSE OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunNoWf.gz_comp_run_L_nowf OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunNoWf.gz_comp_run_bufs_nowf OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunNoWf.gz_zero_run_fine_nowf) ].
  Qed.
End KeepBinding.
