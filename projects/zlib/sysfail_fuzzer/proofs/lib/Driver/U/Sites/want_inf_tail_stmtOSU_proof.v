(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require P_vnote ZiStmtDU H_wantinfPT.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require want_inf_site_stmtO_r2_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import dsl_zalloc_spec_r2.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import LibRepGrant_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import KillFrameS HdropModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import kill_stmtSU hput_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import inflateInit2_siteOSU note_siteGSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import want_inf_site_stmtOSU want_inf_tail_stmtOSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require LocalePresSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Definition wi_lineO (wb rc : Z) : list Z := s"want_inf wb=" ++ sdecZ wb ++ s" rc=" ++ sdecZ rc ++ nl.
Lemma wi_lineO_len : forall a b, 1 <= zlength (wi_lineO a b) <= 239.
Proof.
  intros a b. unfold wi_lineO, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length a) as L1. pose proof (sdecZ_length b) as L2. cbv delta [DslBytes.byte] in L1, L2.
  generalize dependent (sdecZ a). generalize dependent (sdecZ b). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma wi_lineO_bytes : forall a b, Forall (fun ch => 0 <= ch < 256) (wi_lineO a b).
Proof.
  intros a b. unfold wi_lineO, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Lemma zline_want_infO : forall wb rc, -2^31 <= wb < 2^31 -> -2^31 <= rc < 2^31 ->
  renders ZF_want_inf_wb [PA_i wb; PA_i rc] (s"want_inf wb=" ++ sdecZ wb ++ s" rc=" ++ sdecZ rc ++ [10]).
Proof. intros. pp_zline. Qed.

Lemma mod64_mod32_IO : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.

Lemma mf_joinO : forall k (d d' d'' : DS), mf k d d' -> mf k d' d'' -> d_alloc_n d'' = d_alloc_n d' -> d_out_bytes d' = d_out_bytes d -> mf k d d''.
Proof.
  intros k d d' d'' A B EA EB.
  destruct (mf_out _ _ _ A) as [n1 E1]. destruct (mf_out _ _ _ B) as [n2 E2].
  destruct (mf_arena _ _ _ A) as [r1 F1]. destruct (mf_arena _ _ _ B) as [r2 F2].
  destruct A, B. constructor; try congruence; try lia.
  - exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
  - exists (r2 ++ r1). rewrite F2, F1, app_assoc. reflexivity.
Qed.

Lemma nodup_app3IO {X} (l1 l2 : list X) : List.NoDup l1 -> List.NoDup l2 -> (forall x, In x l1 -> In x l2 -> False) -> List.NoDup (l1 ++ l2).
Proof.
  revert l2. induction l1 as [|a l IH]; intros l2 N1 N2 D; [exact N2|]. inversion N1 as [|? ? Hn N1']; subst. cbn [app]. constructor.
  - intros Hin. apply in_app_or in Hin as [Hin|Hin]; [exact (Hn Hin)| exact (D a (or_introl eq_refl) Hin)].
  - apply IH; [exact N1'| exact N2|]. intros x Hx Hy. exact (D x (or_intror Hx) Hy).
Qed.

Lemma u8DS_mfT : forall (d : DS), d_pc d <= d_fe d -> mf 0 d (snd (u8DS d)).
Proof.
  intros d LE. unfold u8DS. destruct (d_fe d <=? d_pc d) eqn:E; cbn [snd].
  - apply mf_refl; lia.
  - apply Z.leb_gt in E. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.
Lemma kill_gz_mfT : forall (X dk : DS), kill_frame_gz X dk -> d_pc X <= d_fe X -> mf GZCLOSE_TICKS_S X dk.
Proof.
  intros X dk [E _ T] LE. rewrite E. unfold ArmSpec.GZCLOSE_TICKS_S, GzCloseM.GZCLOSE_TICKS_S in *.
  constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.
Lemma sd_h_mfT : forall k (d dd : DS) h, mf k d (dd) -> mf k d (sd_h dd h).
Proof. intros k d dd h M. destruct M. destruct dd. constructor; cbn in *; assumption. Qed.

Lemma nthN_set_nthN_sameT : forall {A} (l : list A) i (a d0 : A), (N.to_nat i < length l)%nat -> nthN i (set_nthN i l a) d0 = a.
Proof. intros A l i a d0 Hi. rewrite nthN_nth, set_nthN_set_nth. apply nth_set_nth_same. exact Hi. Qed.

Local Ltac liIO H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_IO].

Section WiTailSU.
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

  Hypothesis II2 : inflateInit2_siteOSU_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Hypothesis NOTE : note_siteGSU_stmt.
  Hypothesis TW : towrite_stmt.

  Theorem want_inf_tail_stmtOSU_proof_body : want_inf_tail_stmtOSU_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Proof using II2 NOTE TW.
    intros LR_FRAME LR_VM LR_KINDS KILL HPUT F sp frame d0 d3 st m0 m c ar pb hn scr wb
           x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x5 x6 x7 x14 x15 x16 x17 x28 x29 x30 x31 FR fc
           AOK MG DI3 PC3 TK3 OB3 PR03 MF03 FRM FSZ SP16 SPV3 SPLO STK WIF HN EAR3 ZS WBR FRM0 HLOC HTK.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME, SU_DS_SAVES_OFF in *. unfold wz in *.
    set (pv := mv_arena c + 16) in *.
    set (wic := want_inf_tail_stmtOSU.wi_frameSU scr (Z_to_bv 64 0) x1 x8 x9 x18 x19 x20) in *.
    assert (WSZ : Z.of_nat (cells_size wic) = 64) by (unfold wic, want_inf_tail_stmtOSU.wi_frameSU; reflexivity).
    assert (WF2 : rw_cells psegsUS m (sp + -64) (wic ++ frame)).
    { apply (proj2 (rw_cells_app psegsUS _ _ _ _)). split; [exact WIF|]. replace (sp + -64 + Z.of_nat (cells_size wic)) with sp by lia. exact FRM. }
    assert (FSZ2 : ac_sp F - SU_DS_FRAME <= sp + -64 + Z.of_nat (cells_size (wic ++ frame)) <= ac_sp F).
    { rewrite cells_size_app, Nat2Z.inj_add, WSZ. unfold SU_DS_FRAME. lia. }
    assert (SPLIT : forall mx, rw_cells psegsUS mx (sp + -64) (wic ++ frame) ->
              rw_cells psegsUS mx (sp + -64) wic /\ rw_cells psegsUS mx sp frame).
    { intros mx X. apply (proj1 (rw_cells_app psegsUS _ _ _ _)) in X. destruct X as [X1 X2]. split; [exact X1|].
      replace sp with (sp + -64 + Z.of_nat (cells_size wic)) by lia. exact X2. }
    assert (SP16' : (sp + -64) mod 16 = 0) by (clear - SP16; Z.div_mod_to_equations; lia).
    assert (HNR : 0 <= hn < 2^64) by (destruct HN as [->|(H1 & H2 & _)]; unfold SU_DS_FRAME, SU_DS_SAVES_OFF in *; lia).
    assert (WBR' : -2^31 <= wb < 2^31) by lia.
     
    unfold WI_DEPTH_SU, WI_FRAME_SU in SPLO.
    assert (MXa : 16384 <= Z.max 16384 (Z.max (HPUT_DEPTH_SU GZCLOSE_STACK_SU) (Z.max SU_VNOTE_DEPTH (16 + ZALLOC_STACK)))).
    { apply Z.max_le_iff. left. lia. }
    assert (MXb : HPUT_DEPTH_SU GZCLOSE_STACK_SU <= Z.max 16384 (Z.max (HPUT_DEPTH_SU GZCLOSE_STACK_SU) (Z.max SU_VNOTE_DEPTH (16 + ZALLOC_STACK)))).
    { apply Z.max_le_iff. right. apply Z.max_le_iff. left. lia. }
    assert (MXc : SU_VNOTE_DEPTH <= Z.max 16384 (Z.max (HPUT_DEPTH_SU GZCLOSE_STACK_SU) (Z.max SU_VNOTE_DEPTH (16 + ZALLOC_STACK)))).
    { apply Z.max_le_iff. right. apply Z.max_le_iff. right. apply Z.max_le_iff. left. lia. }
    assert (RII : ac_lo F + 16384 <= sp + -64) by lia.
    assert (RHP : ac_lo F + HPUT_DEPTH_SU GZCLOSE_STACK_SU <= sp + -64) by lia.
    assert (RVN : ac_lo F + SU_VNOTE_DEPTH <= sp + -64) by lia.
    assert (LO80 : ac_lo F + 80 <= sp) by lia.
    clear MXa MXb MXc.
     
    assert (Hhn : zu64 hn) by (unfold zu64; clear - HNR; lia).
    assert (HvA : zu64 (ac_sp F + SU_V_OFF)) by (unfold zu64, SU_V_OFF; clear - ALO AAB AB47 AL CE; lia).
    assert (SPH : sp + 8 <= 2^64) by (clear - SPV3 AAB AB47; lia).

    unfold wi_create_kSU.
    eapply implMD_bind.
    

    { eapply (II2 F d3 st m c pv wb (sp + -64) (wic ++ frame)).
      1: exact AOK. 1: exact MG. 1: exact DI3. 1: exact WF2. 1: exact FSZ2. 1: exact SP16'.
      1: (unfold SU_DS_FRAME in *; lia).
      1: (unfold INFLATEINIT2_DEPTH_SU, ZiStmtDU.ZI_STACK_U; lia).
      1: exact (vw_sched32 _ (di_wf _ DI3)).
      1: (pose proof (vw_alloc_n _ (di_wf _ DI3)); lia).
      1: (unfold ZiStmtDU.ZI_TICKS, ZI_TICKS_SU in *; lia).
      1: exact (vw_cfg _ (di_wf _ DI3)). 1: exact (di_ids _ DI3). 1: (exists pb, ar; exact EAR3). 1: reflexivity.
      1: exact ZS.
      1: (unfold SU_DS_FRAME in *; lia).
      1: reflexivity. 1: exact FRM0. 1: reflexivity. 1: reflexivity. 1: reflexivity. 1: reflexivity. }
    cbv beta. intros [os zr] d1 st1 ms1 PO. cbv beta iota in PO.
    destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR1 & fc1 & m1 & nb & -> & FRM01 & RCR
                    & ED1 & AN1 & IDS1 & NDnb & PR31 & FRc1 & OS).
    destruct (SPLIT m1 FRc1) as [WIF1 FRM1].
    unfold ZiStmtDU.ZI_TICKS in AN1. unfold ZI_TICKS_SU in TK3.

    assert (E1 : d_h d1 = d_h d3 /\ d_t d1 = d_t d3 /\ d_arena d1 = d_arena d3 /\ d_prog d1 = d_prog d3
                 /\ d_cfg d1 = d_cfg d3 /\ d_pc d1 = d_pc d3 /\ d_fe d1 = d_fe d3 /\ d_out_bytes d1 = d_out_bytes d3)
      by (rewrite ED1; repeat split; reflexivity).
    destruct E1 as (Eh1 & Et1 & Ea1 & Ep1 & Ec1 & Epc1 & Efe1 & Eob1).
    assert (OB1 : d_out_bytes d1 + 239 < 2^63) by (rewrite Eob1; exact OB3).
    assert (HC1 : hn <> 0 -> exists w0, rw_cells psegsUS m1 hn [C8 w0]).
    { intros NZ. destruct HN as [E|(H1 & H2 & H3 & H4 & w & HC)]; [contradiction| exists w].
      eapply (rw_cells_presSU_keepO F (fun _ => False) m m1); [exact HC| exact PR31| unfold SU_DS_FRAME; lia| cbn; lia| intros a Ha X; exact X]. }
    rewrite (ret_pc_even want_inf_tail_stmtOSU.SU_WI_RET_INIT) by (unfold want_inf_tail_stmtOSU.SU_WI_RET_INIT; cbn; lia).
    assert (FRS : forall b x, In b (map fst nb) -> In x (d_blocks d3) -> fst x <> b).
    { intros b x Hb Hx E. pose proof (IDS1 b Hb) as Rb. destruct (di_ids _ DI3) as [FI _].
      pose proof (proj1 (Forall_forall _ _) FI x Hx) as Rx. cbn beta in Rx. rewrite E in Rx. lia. }
    assert (DI1 : dinv d1).
    { rewrite ED1. destruct DI3 as [W L Ar H0 HB [FI ND]]. constructor; cbn; try assumption.
      - clear - W AN1 TK3. destruct W; constructor; cbn; try assumption; lia.
      - split.
        + apply Forall_app. split; [apply Forall_forall; intros x Hx; pose proof (IDS1 (fst x) (in_map _ _ _ Hx)); lia|].
          eapply Forall_impl; [| exact FI]. cbn. intros x Hx. lia.
        + rewrite map_app. apply nodup_app3IO; [exact NDnb| exact ND|].
          intros b Hb Hb'. apply in_map_iff in Hb' as (x & Ex & Hx). exact (FRS b x Hb Hx Ex). }
    assert (MF31 : mf 1 d3 d1).
    

    { rewrite ED1; constructor; cbn.
      1-19: reflexivity.
      1-4: lia.
      1-2: (exists []; reflexivity).
      1: reflexivity. }
    assert (HNV : forall a, hn <= a < hn + 8 -> hn <> 0 -> ~ winVSU F a).
    { intros a Ha NZ X. unfold winVSU, SU_V_OFF in X. destruct HN as [E|(H1 & H2 & _)]; [contradiction|]. unfold SU_DS_FRAME, SU_DS_SAVES_OFF in *. lia. }
    destruct os as [ist|].
    +
      destruct OS as (RC0 & HZ0 & P & PL & MP1).
      pose proof PL as [PLpv PLfr PLvm PLki PLcl PLkl PLfi].

      apply implM_prefix'. eapply (H_wantinfPT.wiP_ai _ (sp + -64) (ac_sp F + SU_V_OFF) wb (Z_to_bv 64 (zr_rc zr)) m1 FR1 fc1). apply evt_done.
      eapply implMD_bind.
      { eapply (NOTE P hp PLfr PLvm TW F (sp + -64) d1 st1 m1 c ZF_want_inf_wb _ [PA_i wb; PA_i (zr_rc zr)] H_wantinfPT.P_FMT_WI [] (wic ++ frame));
          [ exact AOK | exact MP1 | exact FRc1 | exact FSZ2 | exact SP16' | unfold SU_DS_FRAME in *; lia
          | clear - RVN RHP RII; lia
          | cbn [u64s map app]; apply bytes_at_nil; lia
          | vm_compute; reflexivity
          | cbn [Pf_iface.args_static Pf_iface.arg_static app]; split; [liIO WBR'|]; split; [liIO RCR| exact I]
          | unfold nl; apply zline_want_infO; lia
          | vm_compute; reflexivity
          | apply wi_lineO_len
          | apply wi_lineO_bytes
          | unfold zlength; cbn [length Z.of_nat]; unfold SU_V_OFF; lia
          | exact OB1
          | exact FRM01 ]. }
      cbv beta. intros [] d2 st2 ms2 PO2.
      destruct PO2 as (q0 & q1 & q2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & FR2 & fc2 & m2 & -> & FRM02 & Ed2 & MP2 & FRc2 & PR12 & MU2 & WM2).
      cbn [snd] in Ed2. subst d2.
      destruct (SPLIT m2 FRc2) as [WIF2 FRM2].
      assert (HC2 : hn <> 0 -> exists w0, rw_cells psegsUS m2 hn [C8 w0]).
      { intros NZ. destruct (HC1 NZ) as (w & HC). exists w.
        destruct HN as [E|(H1 & H2 & _)]; [contradiction|].
        eapply (rw_cells_presSU_keepO F (winVSU F) m1 m2); [exact HC| exact PR12| unfold SU_DS_FRAME; lia| cbn; lia|].
        intros a Ha. apply (HNV a); [cbn in Ha; lia| exact NZ]. }
      set (l1 := s"want_inf wb=" ++ _ ++ _) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply wi_lineO_len).
      assert (DI2 : dinv (PA_model.vnote_d true l1 d1)) by (apply PA_model.vnote_d_dinv; [lia| exact OB1| exact DI1]).
      assert (MF02 : mf 1 d0 (PA_model.vnote_d true l1 d1)).
      { eapply mf_joinO; [replace 1 with (0 + 1) by reflexivity; eapply mf_trans; [exact MF03| exact MF31| lia| lia]
                         | apply PA_model.vnote_d_mf; [lia| rewrite Epc1, Efe1; exact PC3]
                         | unfold PA_model.vnote_d; destruct (d_terse d1); [| destruct (262144 <? d_out_written d1 + zlength l1)]; reflexivity
                         | rewrite Eob1; pose proof (mf_out_bytes _ _ _ MF03); lia]. }

      cbv beta iota. rewrite RC0, Z.eqb_refl.
      rewrite (ret_pc_even H_wantinfPT.P_WI_NOTED) by (unfold H_wantinfPT.P_WI_NOTED; cbn; lia).
      unfold Z_OK.
      apply implM_prefix'. eapply (H_wantinfPT.wiP_noted_ok _ (sp + -64) (ac_sp F + SU_V_OFF) wb pv m2 FR2 fc2). apply evt_done.
      pose proof (LocalePresSU.LOCALE_OK_presSU F (fun _ => False) m m1 PR31 HLOC) as HLOC1.
      pose proof (LocalePresSU.LOCALE_OK_presSU F (winVSU F) m1 m2 PR12 HLOC1) as HLOC2.
      pose proof (PA_model.vnote_d_same true l1 d1) as (_ & _ & _ & _ & _ & _ & _ & VA & _).
      assert (HTK2 : d_alloc_n (PA_model.vnote_d true l1 d1) + GzCloseM.GZCLOSE_TICKS_S < 2^31).
      { rewrite VA. pose proof (mf_alloc_n _ _ _ MF31) as MA1. clear - MA1 HTK. lia. }
      eapply implMD_bind.
      { eapply (HPUT P F (PA_model.vnote_d true l1 d1) st2 m2 _ K_INF (DslZlibS.ZO_inf (zr_strm zr) ist) pv (wb + WB_BIAS) (sp + -64) (wic ++ frame));
          [ exact PL| exact AOK| exact MP2| exact DI2| exact FRc2| exact FSZ2| exact SP16'| unfold SU_DS_FRAME; lia
          | clear - RVN RHP RII; lia
          | unfold kind_okS; reflexivity
          | intros g Hg; discriminate Hg
          | unfold WB_BIAS; lia
          | unfold H_wantinfPT.P_WI_PUT; rewrite unsigned_lit by lia; reflexivity
          | exact FRM02
          | intros bs1 [E|E]; discriminate E
          | exact HLOC2
          | exact HTK2 ]. }
      cbv beta. intros slot d3' st3 ms3 PO3. unfold hput_postSU in PO3.
      destruct PO3 as (ra3 & u0 & u1 & u2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & FR3 & fc3 & m3 & dk & c3 & -> & FRM03 & MC3
                       & FRc3 & PR23 & Eslot & KF3 & DK3 & Ed3 & DI3' & SL16 & PW3).
      apply implMD_ret.
      destruct (SPLIT m3 FRc3) as [WIF3 FRM3].
      set (dA := PA_model.vnote_d true l1 d1) in *.
      assert (PCA : d_pc dA <= d_fe dA) by (pose proof (vw_cur _ (di_wf _ DI2)) as (_ & X & _); exact X).
      pose proof (u8DS_mfT dA PCA) as M2.
      set (d1u := snd (u8DS dA)) in *.
      assert (PCu : d_pc d1u <= d_fe d1u) by (rewrite (mf_fe _ _ _ M2); exact (proj2 (mf_pc _ _ _ M2))).
      assert (M3' : mf 0 d1u (hclr slot d1u)) by (unfold hclr; apply sd_h_mfT; apply mf_refl; [lia| exact PCu]).
      pose proof (kill_gz_mfT (hclr slot d1u) dk KF3 PCu) as M3.
      assert (MF3 : mf (1 + GZCLOSE_TICKS_S) d0 d3').
      { rewrite Ed3. apply sd_h_mfT.
        assert (MT : mf (1 + (0 + (0 + GzCloseM.GZCLOSE_TICKS_S))) d0 dk).
        { eapply mf_trans; [exact MF02| | lia| unfold GzCloseM.GZCLOSE_TICKS_S; lia].
          eapply mf_trans; [exact M2| | lia| unfold GzCloseM.GZCLOSE_TICKS_S; lia].
          eapply mf_trans; [exact M3'| exact M3| lia| unfold GzCloseM.GZCLOSE_TICKS_S; lia]. }
        eapply mf_mono; [exact MT| unfold GzCloseM.GZCLOSE_TICKS_S, ArmSpec.GZCLOSE_TICKS_S; lia]. }
      assert (NTH3 : nthN slot (d_h d3') h_empty = {| h_kind := K_INF; h_p := Some (DslZlibS.ZO_inf (zr_strm zr) ist); h_n := wb + WB_BIAS |}).
      { rewrite Ed3. cbn [d_h sd_h]. apply nthN_set_nthN_sameT. rewrite (vw_h_len _ (di_wf _ DK3)). lia. }
      pose proof MC3 as (LA3 & LBL3 & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & CBK3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33
                         & ERR3 & UP3 & UR3 & SYS3 & SB3 & MEMI3 & ST3 & AUX3 & GZ3).
      destruct (stk_split _ _ _ (sp + -64) _ ST3 ltac:(lia)) as [ST3lo ST3hi].
      assert (PR03' : presSU F (hnWinOSU_i F hn) m0 m3).
      { eapply presSU_trans; [exact PR03|].
        eapply presSU_trans; [eapply presSU_weakenO; [| exact PR31]; intros a X; cbv beta in X; destruct X|].
        eapply presSU_trans; [eapply presSU_weakenO; [| exact PR12]; intros a X; unfold hnWinOSU_i; left; exact X|].
        eapply presSU_weakenO; [| exact PR23]; intros a X; unfold hnWinOSU_i; left; exact X. }
      rewrite (ret_pc_even H_wantinfPT.P_WI_PUT) by (unfold H_wantinfPT.P_WI_PUT; cbn; lia).
      destruct (Z.eq_dec hn 0) as [HN0|HNZ].
      *
        subst hn.
        apply H_wantinfPT.wiP_put0.
        eapply (want_inf_site_stmtO_r2_walk.wiu_ret FR3 fc3 sp (ac_sp F + SU_V_OFF) 0 (ac_lo F) HvA Hhn LO80 SPH _ m3 pv scr);
          [exact ST3lo| exact MEMI3| unfold want_inf_site_stmtO_r2_walk.wiu_frame; exact WIF3|].
        intros ST4.
        unfold wiA_postOSU. cbv beta iota.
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
        apply (H_wantinfPT.wiP_putN _ hn); [lia| exact H4|]. intros y10.
        eapply (want_inf_site_stmtO_r2_walk.wiu_store_ret FR3 fc3 sp (ac_sp F + SU_V_OFF) hn (ac_lo F) HvA Hhn LO80 SPH _ m3 pv (wb + 64) w0 scr);
          [clear - H1 ALO CE AL; lia| exact H4| clear - WBR; lia| right; pose proof (Zle_0_nat (cells_size frame)); clear - H3 H; lia
          | right; pose proof (Zle_0_nat (cells_size frame)); clear - H3 H; lia
          | exact ST3lo| exact MEMI3| unfold want_inf_site_stmtO_r2_walk.wiu_frame; exact WIF3| exact HC3|].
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
        assert (PR34 : presSU F (hnWinOSU_i F hn) m3 m4).
        { eapply (presSU_storeO F st3 (LA3 ++ LBL3) m3 m4 _ hn (hn + 8)); [exact HP3| exact AOK| unfold SU_DS_FRAME; lia| exact MU4| exact WM4|].
          intros a Ha. unfold hnWinOSU_i. right. split; [exact HNZ| exact Ha]. }
        unfold wiA_postOSU. cbv beta iota.
        eexists _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR3, fc3, m4, c3, pv.
        split; [reflexivity|]. split; [exact FRM03|]. split; [exact MC4|].
        split; [eapply rw_cells_transport; [exact FRM3| exact MU4| exact WM4| cbn; lia]|].
        split; [eapply presSU_trans; [exact PR03'| exact PR34]|].
        split; [exact DI3'|]. split; [exact MF3|].
        split; [intros _; exists (Z_to_bv 64 (wb + 64)); split; [exact HC4| reflexivity]|].
        split; [exact PLpv|]. split; [exact SL16|]. split; [unfold WB_BIAS; lia|]. split; [exact NTH3| exact PW3].
    +
      destruct OS as (RCN & -> & MC1 & _).
      apply implM_prefix'. eapply (H_wantinfPT.wiP_ai _ (sp + -64) (ac_sp F + SU_V_OFF) wb (Z_to_bv 64 (zr_rc zr)) m1 FR1 fc1). apply evt_done.
      eapply implMD_bind.
      { eapply (NOTE librep hp LR_FRAME LR_VM TW F (sp + -64) d1 st1 m1 c ZF_want_inf_wb _ [PA_i wb; PA_i (zr_rc zr)] H_wantinfPT.P_FMT_WI [] (wic ++ frame));
          [ exact AOK | exact MC1 | exact FRc1 | exact FSZ2 | exact SP16' | unfold SU_DS_FRAME in *; lia
          | clear - RVN RHP RII; lia
          | cbn [u64s map app]; apply bytes_at_nil; lia
          | vm_compute; reflexivity
          | cbn [Pf_iface.args_static Pf_iface.arg_static app]; split; [liIO WBR'|]; split; [liIO RCR| exact I]
          | unfold nl; apply zline_want_infO; lia
          | vm_compute; reflexivity
          | apply wi_lineO_len
          | apply wi_lineO_bytes
          | unfold zlength; cbn [length Z.of_nat]; unfold SU_V_OFF; lia
          | exact OB1
          | exact FRM01 ]. }
      cbv beta. intros [] d2 st2 ms2 PO2.
      destruct PO2 as (q0 & q1 & q2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & FR2 & fc2 & m2 & -> & FRM02 & Ed2 & MC2 & FRc2 & PR12 & MU2 & WM2).
      cbn [snd] in Ed2. subst d2.
      destruct (SPLIT m2 FRc2) as [WIF2 FRM2].
      set (l1 := s"want_inf wb=" ++ _ ++ _) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply wi_lineO_len).
      assert (DI2 : dinv (PA_model.vnote_d true l1 d1)) by (apply PA_model.vnote_d_dinv; [lia| exact OB1| exact DI1]).
      assert (MF02 : mf 1 d0 (PA_model.vnote_d true l1 d1)).
      { eapply mf_joinO; [replace 1 with (0 + 1) by reflexivity; eapply mf_trans; [exact MF03| exact MF31| lia| lia]
                         | apply PA_model.vnote_d_mf; [lia| rewrite Epc1, Efe1; exact PC3]
                         | unfold PA_model.vnote_d; destruct (d_terse d1); [| destruct (262144 <? d_out_written d1 + zlength l1)]; reflexivity
                         | rewrite Eob1; pose proof (mf_out_bytes _ _ _ MF03); lia]. }
      cbv beta iota. apply implMD_ret.
      pose proof MC2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI2 & ST2 & _ & _).
      destruct (stk_split _ _ _ (sp + -64) _ ST2 ltac:(lia)) as [ST2lo _].
      assert (RCM : bv_unsigned (Z_to_bv 64 (zr_rc zr)) <> 0).
      { rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). unfold Z_OK in RCN. intros E. apply RCN.
        clear - E RCR. unfold bv_wrap in E. change (bv_modulus 64) with (2^64) in E. Z.div_mod_to_equations. lia. }
      rewrite (ret_pc_even H_wantinfPT.P_WI_NOTED) by (unfold H_wantinfPT.P_WI_NOTED; cbn; lia).
      eapply H_wantinfPT.wiP_noted_fail; [exact RCM|].
      eapply (want_inf_site_stmtO_r2_walk.wiu_ret FR2 fc2 sp (ac_sp F + SU_V_OFF) hn (ac_lo F) HvA Hhn LO80 SPH _ m2 0 scr);
        [exact ST2lo| exact MEMI2| unfold want_inf_site_stmtO_r2_walk.wiu_frame; exact WIF2|].
      intros ST3.
      unfold wiA_postOSU. cbv beta iota.
      eexists _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR2, fc2, m2, _, 0.
      split; [reflexivity|]. split; [exact FRM02|]. split; [exact MC2|]. split; [exact FRM2|].
      split. { eapply presSU_trans; [exact PR03|].
               eapply presSU_trans; [eapply presSU_weakenO; [| exact PR31]; intros a X; cbv beta in X; destruct X|].
               eapply presSU_weakenO; [| exact PR12]; intros a X; unfold hnWinOSU_i; left; exact X. }
      split; [exact DI2|]. split; [eapply mf_mono; [exact MF02| unfold GzCloseM.GZCLOSE_TICKS_S, ArmSpec.GZCLOSE_TICKS_S; lia]|].
      split; [intros NZ; destruct (HC1 NZ) as (w & HC); exists w; split; [| exact I]|].
      { destruct HN as [E|(H1 & H2 & _)]; [contradiction|].
        eapply (rw_cells_presSU_keepO F (winVSU F) m1 m2); [exact HC| exact PR12| unfold SU_DS_FRAME; lia| cbn; lia|].
        intros a Ha. apply (HNV a); [cbn in Ha; lia| exact NZ]. }
      reflexivity.
  Qed.
End WiTailSU.

Theorem want_inf_tail_stmtOSU_proof {rc : runConstT}
    (gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop)
    (gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop)
    (gz_rhinv gz_whinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop)
    (librep : mem -> DS -> list Z -> list block -> list block -> Prop) (hp : option DslZlibS.zobj -> Z -> Prop) (GZCLOSE_STACK_SU : Z) :
  inflateInit2_siteOSU_stmt (ZArmsD.zkillD_def raw_malloc raw_free) (ZArmsD.zkillD_inf raw_malloc raw_free) (ZArmsD.zkillD_gz raw_malloc raw_free)
    gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU ->
  note_siteGSU_stmt -> towrite_stmt ->
  want_inf_tail_stmtOSU_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
Proof.
  intros II NT TWr. exact (want_inf_tail_stmtOSU_proof_body gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU II NT TWr).
Qed.
