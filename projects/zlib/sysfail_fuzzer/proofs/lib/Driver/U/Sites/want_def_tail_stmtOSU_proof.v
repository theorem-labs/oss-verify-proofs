(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep ZHooksD DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres P_aflag PA_fr_lib PA_lib PA_model PA_minv PA_hnO PA_sites.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require P_vnote ZdStmtDU H_wantdefUT.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require want_def_site_stmtOSU_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require LocalePresSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import LibRepGrant_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import KillFrameS HdropModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import kill_stmtSU hput_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import deflateInit2_siteOSU note_siteGSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import want_def_site_stmtOSU want_def_tail_stmtOSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
 
 
Definition wd_lineO (level wb ml st0 rc : Z) : list Z :=
  s"want_def lvl=" ++ sdecZ level ++ s" wb=" ++ sdecZ wb ++ s" ml=" ++ sdecZ ml ++ s" st=" ++ sdecZ st0 ++ s" rc=" ++ sdecZ rc ++ nl.
Lemma wd_lineO_len : forall a b c e f, 1 <= zlength (wd_lineO a b c e f) <= 239.
Proof.
  intros a b c e f. unfold wd_lineO, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length a) as L1. pose proof (sdecZ_length b) as L2. pose proof (sdecZ_length c) as L3.
  pose proof (sdecZ_length e) as L4. pose proof (sdecZ_length f) as L5. cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5.
  generalize dependent (sdecZ a). generalize dependent (sdecZ b). generalize dependent (sdecZ c). generalize dependent (sdecZ e).
  generalize dependent (sdecZ f). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma wd_lineO_bytes : forall a b c e f, Forall (fun ch => 0 <= ch < 256) (wd_lineO a b c e f).
Proof.
  intros a b c e f. unfold wd_lineO, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

 
Lemma zline_want_defO : forall lv wb ml st rc, -2^31 <= lv < 2^31 -> -2^31 <= wb < 2^31 -> -2^31 <= ml < 2^31 -> -2^31 <= st < 2^31 ->
  -2^31 <= rc < 2^31 ->
  renders ZF_want_def_lvl [PA_i lv; PA_i wb; PA_i ml; PA_i st; PA_i rc]
          (s"want_def lvl=" ++ sdecZ lv ++ s" wb=" ++ sdecZ wb ++ s" ml=" ++ sdecZ ml ++ s" st=" ++ sdecZ st ++ s" rc=" ++ sdecZ rc ++ [10]).
Proof. intros. pp_zline. Qed.

Lemma mod64_mod32_WO : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.

Lemma nodup_app3WO {X} (l1 l2 : list X) : List.NoDup l1 -> List.NoDup l2 -> (forall x, In x l1 -> In x l2 -> False) -> List.NoDup (l1 ++ l2).
Proof.
  revert l2. induction l1 as [|a l IH]; intros l2 N1 N2 D; [exact N2|]. inversion N1 as [|? ? Hn N1']; subst. cbn [app]. constructor.
  - intros Hin. apply in_app_or in Hin as [Hin|Hin]; [exact (Hn Hin)| exact (D a (or_introl eq_refl) Hin)].
  - apply IH; [exact N1'| exact N2|]. intros x Hx Hy. exact (D x (or_intror Hx) Hy).
Qed.

 
Lemma u8DS_mfW : forall (d : DS), d_pc d <= d_fe d -> mf 0 d (snd (u8DS d)).
Proof.
  intros d LE. unfold u8DS. destruct (d_fe d <=? d_pc d) eqn:E; cbn [snd].
  - apply mf_refl; lia.
  - apply Z.leb_gt in E. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.
Lemma kill_gz_mfW : forall (X dk : DS), kill_frame_gz X dk -> d_pc X <= d_fe X -> mf GZCLOSE_TICKS_S X dk.
Proof.
  intros X dk [E _ T] LE. rewrite E. unfold ArmSpec.GZCLOSE_TICKS_S, GzCloseM.GZCLOSE_TICKS_S in *.
  constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.
Lemma sd_h_mfW : forall k (d dd : DS) h, mf k d (dd) -> mf k d (sd_h dd h).
Proof. intros k d dd h M. destruct M. destruct dd. constructor; cbn in *; assumption. Qed.

Lemma nthN_set_nthN_sameW : forall {A} (l : list A) i (a d0 : A), (N.to_nat i < length l)%nat -> nthN i (set_nthN i l a) d0 = a.
Proof. intros A l i a d0 Hi. rewrite nthN_nth, set_nthN_set_nth. apply nth_set_nth_same. exact Hi. Qed.

Local Ltac liWO H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_WO].

Section WdTailSU.
  Context {rc : runConstT}.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable GZCLOSE_STACK_SU : Z.    
  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).
   
  Hypothesis DI2 : deflateInit2_siteOSU_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Hypothesis NOTE : note_siteGSU_stmt.
  Hypothesis TW : towrite_stmt.

  Theorem want_def_tail_stmtOSU_proof_body : want_def_tail_stmtOSU_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Proof using DI2 NOTE TW.
    intros LR_FRAME LR_VM KILL HPUT F sp frame d0 d7 st m0 m c ar pb hn level wb ml st0
           x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x5 x6 x7 x28 x29 x30 x31 FR fc
           AOK MG DI7 PC7 TK7 OB7 PR07 MF07 FRM FSZ SP16 SPV3 SPLO STK WDF HN EAR7 ZS LVR WBR MLR STR FRM0 LOCOK TKG.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME, SU_DS_SAVES_OFF in *. unfold wz in *.
    set (pv := mv_arena c + 16) in *.
    unfold want_def_tail_stmtOSU.wd_frameSU in WDF.
    set (wdc := [C8 (Z_to_bv 64 0); C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]) in *.
    assert (WSZ : Z.of_nat (cells_size wdc) = 80) by (unfold wdc; reflexivity).
    assert (WF2 : rw_cells psegsUS m (sp + -80) (wdc ++ frame)).
    { apply (proj2 (rw_cells_app psegsUS _ _ _ _)). split; [exact WDF|]. replace (sp + -80 + Z.of_nat (cells_size wdc)) with sp by lia. exact FRM. }
    assert (FSZ2 : ac_sp F - SU_DS_FRAME <= sp + -80 + Z.of_nat (cells_size (wdc ++ frame)) <= ac_sp F).
    { rewrite cells_size_app, Nat2Z.inj_add, WSZ. unfold SU_DS_FRAME. lia. }
    assert (SPLIT : forall mx, rw_cells psegsUS mx (sp + -80) (wdc ++ frame) ->
              rw_cells psegsUS mx (sp + -80) wdc /\ rw_cells psegsUS mx sp frame).
    { intros mx X. apply (proj1 (rw_cells_app psegsUS _ _ _ _)) in X. destruct X as [X1 X2]. split; [exact X1|].
      replace sp with (sp + -80 + Z.of_nat (cells_size wdc)) by lia. exact X2. }
    assert (SP16' : (sp + -80) mod 16 = 0) by (clear - SP16; Z.div_mod_to_equations; lia).
    assert (HNR : 0 <= hn < 2^64) by (destruct HN as [->|(H1 & H2 & _)]; unfold SU_DS_FRAME, SU_DS_SAVES_OFF in *; lia).
    assert (LVR' : -2^31 <= level < 2^31) by lia.
    assert (WBR' : -2^31 <= wb < 2^31) by lia.
    assert (MLR' : -2^31 <= ml < 2^31) by lia.
    assert (STR' : -2^31 <= st0 < 2^31) by lia.
    assert (LO96 : ac_lo F + 96 <= sp) by (unfold WD_DEPTH_SU, WD_FRAME_SU in SPLO; lia).
     
    unfold wd_create_kSU.
    eapply implMD_bind.
    { eapply (DI2 F d7 st m c pv level wb ml st0 (sp + -80) (wdc ++ frame)).
      all: try first [ exact AOK| exact MG| exact DI7| exact WF2| exact FSZ2| exact FRM0| exact ZS| exact SP16' | reflexivity ].
      all: try first [ exact (vw_sched32 _ (di_wf _ DI7))| exact (vw_cfg _ (di_wf _ DI7))| exact (di_ids _ DI7)
                     | exists pb, ar; exact EAR7 ].
      all: try (unfold want_def_tail_stmtOSU.SU_WD_RET_INIT; rewrite unsigned_lit by lia; reflexivity).
      all: try (unfold ZdStmtDU.ZSTRM_SIZE; reflexivity).
      all: try (unfold want_def_tail_stmtOSU.SU_ZLIB_VERSION, ZdStmtDU.U_ZLIB_VERSION_STR; reflexivity).
      all: try (pose proof (vw_alloc_n _ (di_wf _ DI7)); lia).
      all: unfold DEFLATEINIT2_DEPTH_SU, ZdStmtDU.ZD_STACK_U, WD_DEPTH_SU, WD_FRAME_SU, ZdStmtDU.ZD_TICKS, ZD_TICKS_SU, SU_DS_FRAME in *; lia. }
    cbv beta. intros [os zr] d1 st1 ms1 PO. cbv beta iota in PO.
    destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR1 & fc1 & m1 & nb & -> & FRM01 & RCR
                    & ED1 & AN1 & IDS1 & NDnb & PR71 & FRc1 & OS).
    destruct (SPLIT m1 FRc1) as [WDF1 FRM1].
    unfold ZdStmtDU.ZD_TICKS in AN1. unfold ZD_TICKS_SU in TK7.
     
    assert (E1 : d_h d1 = d_h d7 /\ d_t d1 = d_t d7 /\ d_arena d1 = d_arena d7 /\ d_prog d1 = d_prog d7
                 /\ d_cfg d1 = d_cfg d7 /\ d_pc d1 = d_pc d7 /\ d_fe d1 = d_fe d7 /\ d_out_bytes d1 = d_out_bytes d7)
      by (rewrite ED1; repeat split; reflexivity).
    destruct E1 as (Eh1 & Et1 & Ea1 & Ep1 & Ec1 & Epc1 & Efe1 & Eob1).
    assert (OB1 : d_out_bytes d1 + 239 < 2^63) by (rewrite Eob1; exact OB7).
    assert (HC1 : hn <> 0 -> exists w0, rw_cells psegsUS m1 hn [C8 w0]).
    { intros NZ. destruct HN as [E|(H1 & H2 & H3 & H4 & w & HC)]; [contradiction| exists w].
      eapply (rw_cells_presSU_keepO F (fun _ => False) m m1); [exact HC| exact PR71| unfold SU_DS_FRAME; lia| cbn; lia| intros a Ha X; exact X]. }
    rewrite (ret_pc_even want_def_tail_stmtOSU.SU_WD_RET_INIT) by (unfold want_def_tail_stmtOSU.SU_WD_RET_INIT; cbn; lia).
    assert (FRS : forall b x, In b (map fst nb) -> In x (d_blocks d7) -> fst x <> b).
    { intros b x Hb Hx E. pose proof (IDS1 b Hb) as Rb. destruct (di_ids _ DI7) as [FI _].
      pose proof (proj1 (Forall_forall _ _) FI x Hx) as Rx. cbn beta in Rx. rewrite E in Rx. lia. }
    assert (DI1 : dinv d1).
    { rewrite ED1. destruct DI7 as [W L Ar H0 HB [FI ND]]. constructor; cbn; try assumption.
      - destruct W; constructor; cbn; try assumption; lia.
      - split.
        + apply Forall_app. split; [apply Forall_forall; intros x Hx; pose proof (IDS1 (fst x) (in_map _ _ _ Hx)); lia|].
          eapply Forall_impl; [| exact FI]. cbn. intros x Hx. lia.
        + rewrite map_app. apply nodup_app3WO; [exact NDnb| exact ND|].
          intros b Hb Hb'. apply in_map_iff in Hb' as (x & Ex & Hx). exact (FRS b x Hb Hx Ex). }
    assert (MF71 : mf 5 d7 d1) by (rewrite ED1; constructor; cbn; try reflexivity; try lia; exists []; reflexivity).
    assert (HNV : forall a, hn <= a < hn + 8 -> hn <> 0 -> ~ winVSU F a).
    { intros a Ha NZ X. unfold winVSU, SU_V_OFF in X. destruct HN as [E|(H1 & H2 & _)]; [contradiction|]. unfold SU_DS_FRAME, SU_DS_SAVES_OFF in *. lia. }
    destruct os as [ds|].
    +  
      destruct OS as (RC0 & HZ0 & P & PL & MP1).
      pose proof PL as [PLpv PLfr PLvm PLki PLcl PLkl PLfi].
       
      apply implM_prefix'. eapply (H_wantdefUT.wdP_ai _ (sp + -80) (ac_sp F + SU_V_OFF) level wb ml st0 (Z_to_bv 64 (zr_rc zr)) m1 FR1 fc1). apply evt_done.
      eapply implMD_bind.
      { eapply (NOTE P hp PLfr PLvm TW F (sp + -80) d1 st1 m1 c ZF_want_def_lvl _
                  [PA_i level; PA_i wb; PA_i ml; PA_i st0; PA_i (zr_rc zr)] H_wantdefUT.P_FMT_WD [] (wdc ++ frame));
          [ exact AOK | exact MP1 | exact FRc1 | exact FSZ2 | exact SP16' | unfold SU_DS_FRAME in *; lia
          | unfold WD_DEPTH_SU, WD_FRAME_SU in SPLO; lia
          | cbn [u64s map app]; apply bytes_at_nil; lia
          | vm_compute; reflexivity
          | cbn [Pf_iface.args_static Pf_iface.arg_static app]; split; [liWO LVR'|]; split; [liWO WBR'|]; split; [liWO MLR'|];
            split; [liWO STR'|]; split; [liWO RCR| exact I]
          | unfold nl; apply zline_want_defO; lia
          | vm_compute; reflexivity
          | apply wd_lineO_len
          | apply wd_lineO_bytes
          | unfold zlength; cbn [length Z.of_nat]; unfold SU_V_OFF; lia
          | exact OB1
          | exact FRM01 ]. }
      cbv beta. intros [] d2 st2 ms2 PO2.
      destruct PO2 as (q0 & q1 & q2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & FR2 & fc2 & m2 & -> & FRM02 & Ed2 & MP2 & FRc2 & PR12 & MU2 & WM2).
      cbn [snd] in Ed2. subst d2.
      destruct (SPLIT m2 FRc2) as [WDF2 FRM2].
      assert (HC2 : hn <> 0 -> exists w0, rw_cells psegsUS m2 hn [C8 w0]).
      { intros NZ. destruct (HC1 NZ) as (w & HC). exists w.
        destruct HN as [E|(H1 & H2 & _)]; [contradiction|].
        eapply (rw_cells_presSU_keepO F (winVSU F) m1 m2); [exact HC| exact PR12| unfold SU_DS_FRAME; lia| cbn; lia|].
        intros a Ha. apply (HNV a); [cbn in Ha; lia| exact NZ]. }
      set (l1 := s"want_def lvl=" ++ _ ++ _) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply wd_lineO_len).
      assert (DI2' : dinv (PA_model.vnote_d true l1 d1)) by (apply PA_model.vnote_d_dinv; [lia| exact OB1| exact DI1]).
      assert (MF02 : mf 6 d0 (PA_model.vnote_d true l1 d1)).
      { replace 6 with (0 + (5 + 1)) by reflexivity.
        eapply mf_trans; [exact MF07| eapply mf_trans; [exact MF71| apply PA_model.vnote_d_mf; [lia| rewrite Epc1, Efe1; exact PC7]| lia| lia]| lia| lia]. }
       
      cbv beta iota. rewrite RC0, Z.eqb_refl.
      rewrite (ret_pc_even H_wantdefUT.P_WD_NOTED) by (unfold H_wantdefUT.P_WD_NOTED; cbn; lia).
      unfold Z_OK.
      apply implM_prefix'. eapply (H_wantdefUT.wdP_noted_ok _ (sp + -80) (ac_sp F + SU_V_OFF) wb pv m2 FR2 fc2). apply evt_done.
      eapply implMD_bind.
      { eapply (HPUT P F (PA_model.vnote_d true l1 d1) st2 m2 _ K_DEF (DslZlibS.ZO_def (zr_strm zr) ds) pv (wb + WB_BIAS) (sp + -80) (wdc ++ frame));
          [ exact PL| exact AOK| exact MP2| exact DI2'| exact FRc2| exact FSZ2| exact SP16'| unfold SU_DS_FRAME; lia
          | unfold WD_DEPTH_SU, WD_FRAME_SU in SPLO; lia
          | unfold kind_okS; reflexivity
          | intros g Hg; discriminate Hg
          | unfold WB_BIAS; lia
          | unfold H_wantdefUT.P_WD_PUT; rewrite unsigned_lit by lia; reflexivity
          | exact FRM02
          | intros bs1 [E|E]; discriminate E
          | exact (LocalePresSU.LOCALE_OK_presSU _ _ _ _ PR12 (LocalePresSU.LOCALE_OK_presSU _ _ _ _ PR71
                     (LocalePresSU.LOCALE_OK_presSU _ _ _ _ PR07 LOCOK)))
          | pose proof (mf_alloc_n _ _ _ MF02); lia ]. }
      cbv beta. intros slot d3' st3 ms3 PO3. unfold hput_postSU in PO3.
      destruct PO3 as (ra3 & u0 & u1 & u2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & FR3 & fc3 & m3 & dk & c3 & -> & FRM03 & MC3
                       & FRc3 & PR23 & Eslot & KF3 & DK3 & Ed3 & DI3' & SL16 & PW3).
      apply implMD_ret.
      destruct (SPLIT m3 FRc3) as [WDF3 FRM3].
      set (dA := PA_model.vnote_d true l1 d1) in *.
      assert (PCA : d_pc dA <= d_fe dA) by (pose proof (vw_cur _ (di_wf _ DI2')) as (_ & X & _); exact X).
      pose proof (u8DS_mfW dA PCA) as M2.
      set (d1u := snd (u8DS dA)) in *.
      assert (PCu : d_pc d1u <= d_fe d1u) by (rewrite (mf_fe _ _ _ M2); exact (proj2 (mf_pc _ _ _ M2))).
      assert (M3' : mf 0 d1u (hclr slot d1u)) by (unfold hclr; apply sd_h_mfW; apply mf_refl; [lia| exact PCu]).
      pose proof (kill_gz_mfW (hclr slot d1u) dk KF3 PCu) as M3.
      assert (MF3 : mf (6 + GZCLOSE_TICKS_S) d0 d3').
      { rewrite Ed3. apply sd_h_mfW.
        assert (MT : mf (6 + (0 + (0 + GzCloseM.GZCLOSE_TICKS_S))) d0 dk).
        { eapply mf_trans; [exact MF02| | lia| unfold GzCloseM.GZCLOSE_TICKS_S; lia].
          eapply mf_trans; [exact M2| | lia| unfold GzCloseM.GZCLOSE_TICKS_S; lia].
          eapply mf_trans; [exact M3'| exact M3| lia| unfold GzCloseM.GZCLOSE_TICKS_S; lia]. }
        eapply mf_mono; [exact MT| unfold GzCloseM.GZCLOSE_TICKS_S, ArmSpec.GZCLOSE_TICKS_S; lia]. }
      assert (NTH3 : nthN slot (d_h d3') h_empty = {| h_kind := K_DEF; h_p := Some (DslZlibS.ZO_def (zr_strm zr) ds); h_n := wb + WB_BIAS |}).
      { rewrite Ed3. cbn [d_h sd_h]. apply nthN_set_nthN_sameW. rewrite (vw_h_len _ (di_wf _ DK3)). lia. }
      pose proof MC3 as (LA3 & LBL3 & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & CBK3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33
                         & ERR3 & UP3 & UR3 & SYS3 & SB3 & MEMI3 & ST3 & AUX3 & GZ3).
      destruct (stk_split _ _ _ (sp + -80) _ ST3 ltac:(lia)) as [ST3lo ST3hi].
      assert (PR03' : presSU F (hnWinOSU F hn) m0 m3).
      { eapply presSU_trans; [exact PR07|].
        eapply presSU_trans; [eapply presSU_weakenO; [| exact PR71]; intros a X; cbv beta in X; destruct X|].
        eapply presSU_trans; [eapply presSU_weakenO; [| exact PR12]; intros a X; unfold hnWinOSU; left; exact X|].
        eapply presSU_weakenO; [| exact PR23]; intros a X; unfold hnWinOSU; left; exact X. }
      rewrite (ret_pc_even H_wantdefUT.P_WD_PUT) by (unfold H_wantdefUT.P_WD_PUT; cbn; lia).
      destruct (Z.eq_dec hn 0) as [HN0|HNZ].
      *  
        subst hn.
        apply H_wantdefUT.wdP_put0.
        eapply want_def_site_stmtOSU_walk.wdu_ret with (F := FR3) (fc := fc3) (sp := sp) (vA := ac_sp F + SU_V_OFF) (hn := 0) (lo := ac_lo F).
        all: try solve [try unfold zu64; unfold SU_V_OFF; lia| exact ST3lo| exact MEMI3
                       | unfold want_def_site_stmtOSU_walk.wdu_frame; unfold want_def_tail_stmtOSU.wd_frameSU in WDF3; exact WDF3].
        intros ST4.
        unfold wdA_postOSU. cbv beta iota.
        eexists _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR3, fc3, m3, c3, pv.
        split; [reflexivity|]. split; [exact FRM03|]. split; [exact MC3|]. split; [exact FRM3|]. split; [exact PR03'|].
        split; [exact DI3'|]. split; [exact MF3|]. split; [intros X; contradiction|].
        split; [exact PLpv|]. split; [exact SL16|]. split; [unfold WB_BIAS; lia|]. split; [exact NTH3| exact PW3].
      *  
        destruct (HC2 HNZ) as (w0 & HCw).
        destruct HN as [E|(H1 & H2 & H3 & H4 & _)]; [contradiction|].
        assert (HC3 : rw_cells psegsUS m3 hn [C8 w0]).
        { eapply (rw_cells_presSU_keepO F (winVSU F) m2 m3); [exact HCw| exact PR23| unfold SU_DS_FRAME; lia| cbn; lia|].
          intros a Ha. apply (HNV a); [cbn in Ha; lia| exact HNZ]. }
        apply (H_wantdefUT.wdP_putN _ hn); [lia| exact H4|]. intros y10.
        eapply want_def_site_stmtOSU_walk.wdu_store_ret with (F := FR3) (fc := fc3) (sp := sp) (vA := ac_sp F + SU_V_OFF) (hn := hn)
          (lo := ac_lo F) (v19 := wb + 64).
        all: try solve [try unfold zu64; unfold SU_V_OFF; lia| exact H4
                       | right; pose proof (Zle_0_nat (cells_size frame)); lia
                       | exact ST3lo| exact MEMI3
                       | unfold want_def_site_stmtOSU_walk.wdu_frame; unfold want_def_tail_stmtOSU.wd_frameSU in WDF3; exact WDF3
                       | exact HC3].
        intros m4 MU4 WM4 MI4 ST4 HC4.
        destruct (stk_split _ _ _ hn _ ST3hi ltac:(pose proof (Zle_0_nat (cells_size frame)); lia)) as [SHa SHb].
        destruct (stk_split _ _ _ (hn + 8) _ SHb ltac:(lia)) as [_ SHc].
        destruct (stk_split _ _ _ sp _ SHa ltac:(pose proof (Zle_0_nat (cells_size frame)); lia)) as [_ SHa'].
        assert (SHa4 : stk psegsUS m4 sp hn) by (eapply stk_transport_disjoint; [exact SHa'| exact MU4| exact WM4| cbn; lia]).
        assert (SHc4 : stk psegsUS m4 (hn + 8) (ac_sp F)) by (eapply stk_transport_disjoint; [exact SHc| exact MU4| exact WM4| cbn; lia]).
        pose proof (stk_release psegsUS m4 sp hn _ SHa4 HC4 ltac:(pose proof (Zle_0_nat (cells_size frame)); lia)) as X.
        cbn [cells_size csize Nat.add] in X. change (Z.of_nat 8) with 8 in X.
        pose proof (stk_merge _ _ _ _ _ X SHc4 ltac:(lia)) as SH4.
        pose proof (stk_merge _ _ _ _ _ ST4 SH4 ltac:(pose proof (Zle_0_nat (cells_size frame)); lia)) as STF4.
        assert (WB4 : wbelow [(hn, hn + 8)] (ac_lo F) (ac_sp F + SU_V_OFF + 648)) by (unfold wbelow, SU_V_OFF; constructor; [cbn; lia| constructor]).
        assert (V4 : VAT psegsUS m4 (ac_sp F + SU_V_OFF) c3).
        { unfold VAT in *. eapply rw_cells_transport; [exact V3| exact MU4| exact WM4| rewrite vcells_size; unfold VSIZE, SU_V_OFF; cbn; lia]. }
        assert (SO4 : stdout_file m4 (ps_so st3)) by (eapply stdout_file_frame; [exact SO3| exact MU4| exact WM4| exact WB4| lia]).
        assert (SCR4 : scratch_ok m4 d3' LA3).
        { eapply (scratch_ok_frame st3 (ac_lb F ++ LA3 ++ LBL3)); [exact SCR3| reflexivity| exact HP3| | exact MU4| exact WM4| eapply wbelow_scratchW; [exact WB4| exact CE]].
          intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
        assert (SI : scr_ivs LA3 []) by (intros iv []).
        assert (MC4 : MemInvSUc librep hp F d3' st3 m4 c3).
        { exact (minvc_close_arm librep hp LR_FRAME LR_VM F d3' d3' st3 st3 m3 m4 _ [] c3 c3 LA3 LBL3 V3 REL3 WF3 CH3 HP3 CBK3 LR3 AEF3 PAY3 CFG3
                   IB13 IB23 IB33 ERR3 UP3 UR3 SYS3 SB3 AUX3 GZ3 AOK MU4 WM4 (warm_of_wbelow _ _ _ _ WB4) SI MI4 STF4 SO4 eq_refl SCR4 V4 REL3 WF3
                   eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). }
        assert (PR34 : presSU F (hnWinOSU F hn) m3 m4).
        { eapply (presSU_storeO F st3 (LA3 ++ LBL3) m3 m4 _ hn (hn + 8)); [exact HP3| exact AOK| unfold SU_DS_FRAME; lia| exact MU4| exact WM4|].
          intros a Ha. unfold hnWinOSU. right. split; [exact HNZ| exact Ha]. }
        unfold wdA_postOSU. cbv beta iota.
        eexists _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR3, fc3, m4, c3, pv.
        split; [reflexivity|]. split; [exact FRM03|]. split; [exact MC4|].
        split; [eapply rw_cells_transport; [exact FRM3| exact MU4| exact WM4| cbn; lia]|].
        split; [eapply presSU_trans; [exact PR03'| exact PR34]|].
        split; [exact DI3'|]. split; [exact MF3|].
        split; [intros _; exists (Z_to_bv 64 (wb + 64)); split; [exact HC4| reflexivity]|].
        split; [exact PLpv|]. split; [exact SL16|]. split; [unfold WB_BIAS; lia|]. split; [exact NTH3| exact PW3].
    +  
      destruct OS as (RCN & -> & MC1 & _).
      apply implM_prefix'. eapply (H_wantdefUT.wdP_ai _ (sp + -80) (ac_sp F + SU_V_OFF) level wb ml st0 (Z_to_bv 64 (zr_rc zr)) m1 FR1 fc1). apply evt_done.
      eapply implMD_bind.
      { eapply (NOTE librep hp LR_FRAME LR_VM TW F (sp + -80) d1 st1 m1 c ZF_want_def_lvl _
                  [PA_i level; PA_i wb; PA_i ml; PA_i st0; PA_i (zr_rc zr)] H_wantdefUT.P_FMT_WD [] (wdc ++ frame));
          [ exact AOK | exact MC1 | exact FRc1 | exact FSZ2 | exact SP16' | unfold SU_DS_FRAME in *; lia
          | unfold WD_DEPTH_SU, WD_FRAME_SU in SPLO; lia
          | cbn [u64s map app]; apply bytes_at_nil; lia
          | vm_compute; reflexivity
          | cbn [Pf_iface.args_static Pf_iface.arg_static app]; split; [liWO LVR'|]; split; [liWO WBR'|]; split; [liWO MLR'|];
            split; [liWO STR'|]; split; [liWO RCR| exact I]
          | unfold nl; apply zline_want_defO; lia
          | vm_compute; reflexivity
          | apply wd_lineO_len
          | apply wd_lineO_bytes
          | unfold zlength; cbn [length Z.of_nat]; unfold SU_V_OFF; lia
          | exact OB1
          | exact FRM01 ]. }
      cbv beta. intros [] d2 st2 ms2 PO2.
      destruct PO2 as (q0 & q1 & q2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & FR2 & fc2 & m2 & -> & FRM02 & Ed2 & MC2 & FRc2 & PR12 & MU2 & WM2).
      cbn [snd] in Ed2. subst d2.
      destruct (SPLIT m2 FRc2) as [WDF2 FRM2].
      set (l1 := s"want_def lvl=" ++ _ ++ _) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply wd_lineO_len).
      assert (DI2' : dinv (PA_model.vnote_d true l1 d1)) by (apply PA_model.vnote_d_dinv; [lia| exact OB1| exact DI1]).
      assert (MF02 : mf 6 d0 (PA_model.vnote_d true l1 d1)).
      { replace 6 with (0 + (5 + 1)) by reflexivity.
        eapply mf_trans; [exact MF07| eapply mf_trans; [exact MF71| apply PA_model.vnote_d_mf; [lia| rewrite Epc1, Efe1; exact PC7]| lia| lia]| lia| lia]. }
      cbv beta iota. apply implMD_ret.
      pose proof MC2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI2 & ST2 & _ & _).
      destruct (stk_split _ _ _ (sp + -80) _ ST2 ltac:(lia)) as [ST2lo _].
      assert (RCM : bv_unsigned (Z_to_bv 64 (zr_rc zr)) <> 0).
      { rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). unfold Z_OK in RCN. intros E. apply RCN.
        clear - E RCR. unfold bv_wrap in E. change (bv_modulus 64) with (2^64) in E. Z.div_mod_to_equations. lia. }
      rewrite (ret_pc_even H_wantdefUT.P_WD_NOTED) by (unfold H_wantdefUT.P_WD_NOTED; cbn; lia).
      eapply H_wantdefUT.wdP_noted_fail; [exact RCM|].
      eapply want_def_site_stmtOSU_walk.wdu_ret with (F := FR2) (fc := fc2) (sp := sp) (vA := ac_sp F + SU_V_OFF) (hn := hn) (lo := ac_lo F).
      all: try solve [try unfold zu64; unfold SU_V_OFF; lia| exact ST2lo| exact MEMI2
                     | unfold want_def_site_stmtOSU_walk.wdu_frame; unfold want_def_tail_stmtOSU.wd_frameSU in WDF2; exact WDF2].
      intros ST3.
      unfold wdA_postOSU. cbv beta iota.
      eexists _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR2, fc2, m2, _, 0.
      split; [reflexivity|]. split; [exact FRM02|]. split; [exact MC2|]. split; [exact FRM2|].
      split. { eapply presSU_trans; [exact PR07|].
               eapply presSU_trans; [eapply presSU_weakenO; [| exact PR71]; intros a X; cbv beta in X; destruct X|].
               eapply presSU_weakenO; [| exact PR12]; intros a X; unfold hnWinOSU; left; exact X. }
      split; [exact DI2'|]. split; [eapply mf_mono; [exact MF02| unfold GzCloseM.GZCLOSE_TICKS_S, ArmSpec.GZCLOSE_TICKS_S; lia]|].
      split; [intros NZ; destruct (HC1 NZ) as (w & HC); exists w; split; [| exact I]|].
      { destruct HN as [E|(H1 & H2 & _)]; [contradiction|].
        eapply (rw_cells_presSU_keepO F (winVSU F) m1 m2); [exact HC| exact PR12| unfold SU_DS_FRAME; lia| cbn; lia|].
        intros a Ha. apply (HNV a); [cbn in Ha; lia| exact NZ]. }
      reflexivity.
  Qed.
End WdTailSU.

 
Theorem want_def_tail_stmtOSU_proof {rc : runConstT}
    (gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop)
    (gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop)
    (gz_rhinv gz_whinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop)
    (librep : mem -> DS -> list Z -> list block -> list block -> Prop) (hp : option DslZlibS.zobj -> Z -> Prop)
    (GZCLOSE_STACK_SU : Z) :
  deflateInit2_siteOSU_stmt (ZArmsD.zkillD_def raw_malloc raw_free) (ZArmsD.zkillD_inf raw_malloc raw_free) (ZArmsD.zkillD_gz raw_malloc raw_free)
    gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU ->
  note_siteGSU_stmt -> towrite_stmt ->
  want_def_tail_stmtOSU_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
Proof.
  intros DI NT TWr.
  exact (want_def_tail_stmtOSU_proof_body gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU DI NT TWr).
Qed.
