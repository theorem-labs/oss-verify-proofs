(*                           (api r2          UBSAN, pin                     , lps         ): THE PROOF of the DU site
                                             (         ,         ), the UBSan want_inf's create tail from inflateInit2_'s entry,
   GENERIC over the free librep / hp (        R3, R7,    ;              's assignment       ,                            ).
   Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.want_inf_tail_stmtO_r2_proof (   ,    ).
   The port of the 11-15 proof w2 D17b/DP/Sp/A_wantinfOT.v (want_inf_tailO, l.152-419; plain tactics), the same steps, in the r2
   generic form of              's DU want_def tail proof (sites/du/want_def_tail_stmtO_r2_proof, its draft of       ):
   - 11-15 ZI_INIT2 (l.145) + A_pendCP.pend_close / plain_close  ->  sites/du/inflateInit2_siteF_r2 (d57d26e0, mine; proof owner
           ), the call from want_inf's 64-byte frame;
   - 11-15 A_noteGO.note_siteG  ->  sites/du/note_siteG_r2 at the pending view P (pend_laws' pl_frame / pl_vm) or at librep;
   - 11-15 A_hputLP.hput_siteL (+ AM_KILL_DEFX / AM_KILL_INFX l.146-149)  ->  sites/du/PendRep_r2.hput_siteL_stmt_r2 (      );
   - 11-15 A_sitesHP.minvc_reframe_h, PA_hnO, PA_minv, PA_model: the built DU Tr2/Sp twins (     ).
   The machine pieces: D17b/DU/Tr2/Sp/H_wantinfPT (mine: want_inf+0xf4 .. +0x15c; 11-15 H_wantinfPT) and          's
   sites/du/want_inf_site_stmtO_r2_walk (60a72813: wiu_ret at want_inf+0x118, wiu_store_ret at want_inf+0x4c; 11-15
   H_wantinfP.wiP_ret / wiP_store_ret). The small image-free lemmas of A_wantinfOT.v l.64-118 are restated under their names (   ).
   r2 UBSan values: V at SPF + 504, the hn cell SPF + 264 (P_WIHN_OFF), the band in three pieces (DU pconsts_transport).
   Section hypotheses: LR_FRAME, LR_VM (DU Tr2/ArmStmtP.arm_machP fields lr_frame, lr_vm; 11-15 A_wantinfOT.v l.128-143,    ),
   TW (l.144), and the R3 sites inflateInit2_siteF_r2 (for ZI_INIT2 l.145), note_siteG_r2, hput_siteL_r2 (for A_hputLP with
   AM_KILL_DEFX / AM_KILL_INFX l.146-149). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require Import A26D.   (* u8D (11-15 A_wantinfOT.v l.94) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ArmKitP ZHooksD DslMonad DslPrimD DslZlibD SpinePure LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_aflag P_mut_lib PA_fr_lib PA_lib PA_minv PA_model PA_sites PA_hnO A_sitesHP H_wantinfPT.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZiStmtDU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import note_siteG_r2 LibRepGrant_r2 PendRep_r2 inflateInit2_siteF_r2 want_inf_site_stmtO_r2_walk.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import want_inf_site_stmtO_r2 want_inf_tail_stmtO_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** the note's line and small facts (11-15 A_wantinfOT.v l.64-118, image-free; RULING    , under their names) *)
(* ===================================================================== *)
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

(** dsl.c "want_inf wb=%d rc=%d\n" *)
Lemma zline_want_infO : forall wb rc, -2^31 <= wb < 2^31 -> -2^31 <= rc < 2^31 ->
  renders ZF_want_inf_wb [PA_i wb; PA_i rc] (s"want_inf wb=" ++ sdecZ wb ++ s" rc=" ++ sdecZ rc ++ [10]).
Proof. intros. pp_zline. Qed.

Lemma mod64_mod32_IO : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.

(** vnote_d's untouched counters (11-15 l.88, over the DU PA_model.vnote_d = note_siteG_r2.vnote_d_r2) *)
Lemma vnote_d_pcfeO : forall fold l (d : DS), d_pc (vnote_d fold l d) = d_pc d /\ d_fe (vnote_d fold l d) = d_fe d
  /\ d_out_bytes (vnote_d fold l d) = d_out_bytes d + zlength l /\ d_alloc_n (vnote_d fold l d) = d_alloc_n d.
Proof.
  intros fold l d. unfold vnote_d. destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; dvcbn; repeat split; reflexivity.
Qed.

(** dsl_hput's D-state step, seen through mf (11-15 l.94) *)
Lemma mf0_hput_shapeIO : forall (dA dk : DS) slot X, kill_frame (hclr slot (snd (u8D dA))) dk -> d_pc dA <= d_fe dA -> mf 0 dA (sd_h dk X).
Proof.
  intros dA dk slot X [E _] PC.
  pose proof (prstep_mf _ _ (u8D_prstep dA) PC) as M.
  replace 0 with (0 + 0) by reflexivity. eapply mf_trans; [exact M| | lia| lia].
  destruct M. rewrite E. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

(** two steps at the same grade whose graded counters move in different steps (the init ticks, the note writes) (11-15 l.103) *)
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

Local Ltac liIO H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_IO].

Section WiTailG.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** the 11-15 srep / trep laws (A_wantinfOT.v l.128-143) as the arm_machP fields the generic proof uses (RULING    ) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librep m d' ps LA LBL.
  (** A_wantinfOT.v l.144 *)
  Hypothesis TW : towrite_stmt.
  (** R3 sites: the init call (11-15 ZI_INIT2 l.145 + A_pendCP), the note (A_noteGO), the filing (A_hputLP + l.146-149) *)
  Hypothesis inflateInit2_siteF_r2 : inflateInit2_siteF_r2_stmt librep hp.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis hput_siteL_r2 : hput_siteL_stmt_r2 librep hp.
  #[local] Abbreviation MINVC := (MemInvPc librep hp).

  Theorem want_inf_tail_stmtO_r2_proof : want_inf_tail_stmtO_r2_stmt librep hp.
  Proof.
    unfold want_inf_tail_stmtO_r2_stmt. intros until fc. intros AOK MG DI3 PC3 TK3 OB3 PR03 MF03 STK WIF HN EAR3 ZS WBR FRM0.
    pose proof MG as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LRG & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF, P_WIHN_OFF, ZI_TICKS_P in *. unfold wz in *.
    set (pv := mv_arena c + 16) in *.
    unfold wi_frameP_r2 in WIF.
    set (wic := [CB 8 scr; C8 (Z_to_bv 64 0); C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]) in *.
    assert (FSZ1 : ac_sp F + -64 + Z.of_nat (cells_size wic) = ac_sp F) by (subst wic; cbn [cells_size csize Nat.add]; lia).
    assert (HNR : 0 <= hn < 2^64) by (destruct HN as [->|(-> & _)]; lia).
    assert (HNV : forall a, hn <= a < hn + 8 -> hn <> 0 -> ~ winVP F a) by (intros a Ha HN0 X; unfold winVP, P_V_OFF in X; destruct HN as [->|(-> & _)]; lia).
    assert (WVH : forall a, winVP F a -> hnWinO F hn a) by (intros a X; left; exact X).
    assert (WFH : forall a, False -> hnWinO F hn a) by (intros a X; destruct X).
    assert (LO80 : ac_lo F + 80 <= ac_sp F) by lia.
    assert (WBR' : -2^31 <= wb < 2^31) by lia.
    (* ==== the init: inflateInit2_ from want_inf's frame (r2: the site inflateInit2_siteF_r2) ==== *)
    unfold wi_create_kP_r2.
    eapply implMD_bind.
    { eapply (inflateInit2_siteF_r2 F d3 st m c pv wb (ac_sp F + -64) wic);
        first [ exact AOK| exact MG| exact DI3| exact WIF| exact FSZ1| exact FRM0| exact ZS| reflexivity
              | exact (vw_sched32 _ (di_wf _ DI3))| exact (vw_cfg _ (di_wf _ DI3))| exact (di_ids _ DI3)
              | exists pb, ar; exact EAR3
              | (clear - A16; Z.div_mod_to_equations; lia)
              | (unfold ZiStmtDU.ZI_STACK_U; lia)
              | (unfold ZiStmtDU.ZI_TICKS; lia)
              | (pose proof (vw_alloc_n _ (di_wf _ DI3)); lia)
              | (unfold P_WI_RET_INIT_r2; rewrite unsigned_lit by lia; reflexivity)
              | lia
              | (unfold ZiStmtDU.ZSTRM_SIZE'; reflexivity)
              | (unfold P_ZVERSION_I_r2, ZiStmtDU.U_ZLIB_VERSION_STR'; reflexivity) ]. }
    cbv beta. intros [os zr] d1 st1 ms1 PO. cbv beta iota in PO.
    destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR1 & fc1 & m1 & nb & -> & FRM01 & RCR
                    & ED1 & AN1 & IDS1 & NDnb & PR31 & FR1c & OS).
    unfold ZiStmtDU.ZI_TICKS in AN1.
    (* the D-state after the init *)
    assert (E1 : d_h d1 = d_h d3 /\ d_t d1 = d_t d3 /\ d_blocks d1 = nb ++ d_blocks d3 /\ d_arena d1 = d_arena d3 /\ d_prog d1 = d_prog d3
                 /\ d_cfg d1 = d_cfg d3 /\ d_pc d1 = d_pc d3 /\ d_fe d1 = d_fe d3 /\ d_out_bytes d1 = d_out_bytes d3) by (rewrite ED1; repeat split; reflexivity).
    destruct E1 as (Eh1 & Et1 & Eb1 & Ea1 & Ep1 & Ec1 & Epc1 & Efe1 & Eob1).
    assert (FRS : forall b x, In b (map fst nb) -> In x (d_blocks d3) -> fst x <> b).
    { intros b x Hb Hx E. pose proof (IDS1 b Hb) as Rb. destruct (di_ids _ DI3) as [FI _].
      pose proof (proj1 (Forall_forall _ _) FI x Hx) as Rx. cbn beta in Rx. rewrite E in Rx. lia. }
    assert (DI1 : dinv d1).
    { rewrite ED1. destruct DI3 as [W L Ar H0 HB [FI ND]]. constructor; cbn; try assumption.
      - destruct W; constructor; cbn; try assumption; lia.
      - split.
        + apply Forall_app. split; [apply Forall_forall; intros x Hx; pose proof (IDS1 (fst x) (in_map _ _ _ Hx)); lia|].
          eapply Forall_impl; [| exact FI]. cbn. intros x Hx. lia.
        + rewrite map_app. apply nodup_app3IO; [exact NDnb| exact ND|].
          intros b Hb Hb'. apply in_map_iff in Hb' as (x & Ex & Hx). exact (FRS b x Hb Hx Ex). }
    assert (MF31 : mf 1 d3 d1) by (rewrite ED1; constructor; cbn; try reflexivity; try lia; exists []; reflexivity).
    (* the hn word at m1: above SPF, the call's window is empty *)
    assert (HN1 : hn = 0 \/ (hn = ac_sp F + 264 /\ exists w0, rw_cells psegs m1 hn [C8 w0])).
    { destruct HN as [E|(E & w & HC)]; [left; exact E| right; split; [exact E| exists w]].
      eapply (rw_cells_presP_keepO F (fun _ => False) m m1); [exact HC| exact PR31| lia| cbn; lia| intros a Ha X; exact X]. }
    assert (OB1 : d_out_bytes d1 + 239 < 2^63) by (rewrite Eob1; exact OB3).
    rewrite (ret_pc_even P_WI_RET_INIT_r2) by (unfold P_WI_RET_INIT_r2; cbn; lia).
    destruct os as [ist|].
    + (* ======== Z_OK: the stream is pending (P), then filed ======== *)
      destruct OS as (RC0 & GZ0 & P & PL & MP1).
      (* ==== the note (at P) ==== *)
      apply implM_prefix'. eapply (wiP_ai _ (ac_sp F + -64) (ac_sp F + 504) wb (Z_to_bv 64 (zr_rc zr)) m1 FR1 fc1). apply evt_done.
      eapply implMD_bind.
      { eapply (note_siteG_r2 P hp ltac:(unfold LR_FRAME_law; exact (pl_frame _ _ _ _ _ _ _ _ PL)) ltac:(unfold LR_VM_law; exact (pl_vm _ _ _ _ _ _ _ _ PL)) TW
                  F (ac_sp F + -64) d1 st1 m1 c ZF_want_inf_wb _ [PA_i wb; PA_i (zr_rc zr)] P_FMT_WI [] wic);
          [ exact AOK | exact MP1 | exact FR1c | exact FSZ1 | clear - A16; Z.div_mod_to_equations; lia | unfold P_VNOTE_DEPTH_r2; lia
          | cbn [u64s map app]; apply bytes_at_nil; lia
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]; split; [liIO WBR'|]; split; [liIO RCR| exact I]
          | unfold nl; apply zline_want_infO; lia
          | vm_compute; reflexivity
          | apply wi_lineO_len
          | apply wi_lineO_bytes
          | unfold zlength; cbn [length Z.of_nat]; lia
          | exact OB1
          | exact FRM01 ]. }
      cbv beta. intros [] d2 st2 ms2 PO2.
      destruct PO2 as (q0 & q1 & q2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & FR2 & fc2 & m2 & -> & FRM02 & Ed2 & MP2 & FRc2 & PR12 & MU2 & WM2).
      cbn [snd] in Ed2. subst d2.
      assert (HN2 : hn = 0 \/ (hn = ac_sp F + 264 /\ exists w0, rw_cells psegs m2 hn [C8 w0])).
      { destruct HN1 as [E|(E & w & HC)]; [left; exact E| right; split; [exact E| exists w]].
        eapply (rw_cells_presP_keepO F (winVP F) m1 m2); [exact HC| exact PR12| lia| cbn; lia| intros a Ha; apply HNV; [cbn in Ha; lia| lia]]. }
      set (l1 := s"want_inf wb=" ++ _ ++ _) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply wi_lineO_len).
      assert (DI2 : dinv (vnote_d_r2 true l1 d1)) by (apply vnote_d_dinv; [lia| exact OB1| exact DI1]).
      pose proof (vnote_d_pcfeO true l1 d1) as (P2 & F2 & O2 & N2).
      assert (MF02 : mf 1 d0 (vnote_d_r2 true l1 d1)).
      { eapply mf_joinO; [replace 1 with (0 + 1) by reflexivity; eapply mf_trans; [exact MF03| exact MF31| lia| lia]
                         | apply vnote_d_mf; [lia| rewrite Epc1, Efe1; exact PC3]
                         | exact N2
                         | rewrite Eob1; pose proof (mf_out_bytes _ _ _ MF03); lia]. }
      (* ==== rc = 0: dsl_hput(V, K_INF, s, wb + 64) ==== *)
      cbv beta iota. rewrite RC0, Z.eqb_refl.
      replace (ret_pc (Z_to_bv 64 P_WI_NOTED)) with (Z_to_bv 64 P_WI_NOTED) by (apply bv_eq; vm_compute; reflexivity).
      unfold Z_OK.
      apply implM_prefix'. eapply (wiP_noted_ok _ (ac_sp F + -64) (ac_sp F + 504) wb pv m2 FR2 fc2). apply evt_done.
      eapply implMD_bind.
      { eapply (hput_siteL_r2 P F (vnote_d_r2 true l1 d1) st2 m2 _ K_INF (ZO_inf (zr_strm zr) ist) pv (wb + WB_BIAS) nb (ac_sp F + -64) wic);
          [ exact PL| exact AOK| exact MP2| exact DI2| exact FRc2| exact FSZ1| clear - A16; Z.div_mod_to_equations; lia| unfold ARM_STACK_P, KILL_STACK_P; lia
          | right; split; [reflexivity| exists (zr_strm zr), ist; reflexivity]| unfold WB_BIAS; lia| unfold P_WI_PUT; rewrite unsigned_lit by lia; reflexivity| exact FRM02 ]. }
      cbv beta. intros slot d3' st3 ms3 PO3. unfold hputL_post_r2 in PO3.
      destruct PO3 as (ra3 & u0 & u1 & u2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & FR3 & fc3 & m3 & dk & c3 & -> & FRM03 & MC3 & FRc3 & PR23
                       & Eslot & KF3 & DK3 & Ed3 & DI3' & SL16 & PW3).
      apply implMD_ret.
      assert (MF3 : mf 1 d0 d3').
      { rewrite Ed3. replace 1 with (1 + 0) by reflexivity. eapply mf_trans; [exact MF02| eapply mf0_hput_shapeIO; [exact KF3|]| lia| lia].
        pose proof (vw_cur _ (di_wf _ DI2)) as (_ & X & _). exact X. }
      assert (NTH3 : nthN slot (d_h d3') h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist); h_n := wb + WB_BIAS |}).
      { rewrite Ed3. cbn [d_h sd_h]. apply nthN_set_nthN_same. rewrite (vw_h_len _ (di_wf _ DK3)). lia. }
      assert (WIF3 : rw_cells psegs m3 (ac_sp F + -64) wic) by exact FRc3.
      assert (HN3 : hn = 0 \/ (hn = ac_sp F + 264 /\ exists w0, rw_cells psegs m3 hn [C8 w0])).
      { destruct HN2 as [E|(E & w & HC)]; [left; exact E| right; split; [exact E| exists w]].
        eapply (rw_cells_presP_keepO F (winVP F) m2 m3); [exact HC| exact PR23| lia| cbn; lia| intros a Ha; apply HNV; [cbn in Ha; lia| lia]]. }
      pose proof MC3 as (LA3 & LBL3 & errv3 & V3 & REL3 & WF3 & BAND3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & UP3 & UR3 & MEMI3 & ST3 & AUX3).
      destruct (stk_split _ _ _ (ac_sp F + -64) _ ST3 ltac:(lia)) as [ST3lo _].
      assert (PR03' : presP F (hnWinO F hn) m0 m3).
      { eapply presP_trans; [exact PR03|]. eapply presP_trans; [eapply presP_weakenO; [exact WFH| exact PR31]|].
        eapply presP_trans; [eapply presP_weakenO; [exact WVH| exact PR12]| eapply presP_weakenO; [exact WVH| exact PR23]]. }
      replace (ret_pc (Z_to_bv 64 P_WI_PUT)) with (Z_to_bv 64 P_WI_PUT) by (apply bv_eq; vm_compute; reflexivity).
      destruct HN3 as [HN0|(HNe & w0 & HC3)].
      * (* hn = NULL: return s *)
        subst hn.
        apply wiP_put0.
        eapply wiu_ret with (F := FR3) (fc := fc3) (sp := ac_sp F) (vA := ac_sp F + 504) (hn := 0) (lo := ac_lo F).
        all: try solve [exact ST3lo| exact MEMI3| unfold wiu_frame; exact WIF3| unfold zu64; clear - CE ALO AAB AB47 AL AH; lia| clear - CE ALO AAB AB47 AL AH; lia].
        intros ST4.
        unfold wiA_postO. cbn [fst snd].
        eexists _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR3, fc3, m3, c3, pv.
        split; [reflexivity|]. split; [exact FRM03|]. split; [exact MC3|]. split; [exact PR03'|].
        split; [exact DI3'|]. split; [exact MF3|]. split; [intros HNZ; congruence|].
        split; [exact (pl_pv _ _ _ _ _ _ _ _ PL)|]. split; [exact SL16|]. split; [unfold WB_BIAS; lia|]. split; [exact NTH3|]. exact PW3.
      * (* hn = &the arm's u64 at SPF + 264: *hn = wb + 64; return s *)
        apply (wiP_putN _ hn); [lia| rewrite HNe; clear - A16; Z.div_mod_to_equations; lia|]. intros y10.
        eapply wiu_store_ret with (F := FR3) (fc := fc3) (sp := ac_sp F) (vA := ac_sp F + 504) (hn := hn) (lo := ac_lo F) (v19 := wb + 64).
        all: try solve [exact ST3lo| exact MEMI3| unfold wiu_frame; exact WIF3| exact HC3
                       | unfold zu64; clear - CE ALO AAB AB47 AL AH HNe WBR; lia
                       | clear - CE ALO AAB AB47 AL AH HNe WBR; lia
                       | rewrite HNe; clear - A16; Z.div_mod_to_equations; lia].
        intros m4 MU4 WM4 MI4 ST4 HC4.
        assert (V4 : VAT psegs m4 (ac_sp F + P_V_OFF) c3).
        { unfold VAT in *. eapply rw_cells_transport; [exact V3| exact MU4| exact WM4| rewrite vcells_size; unfold VSIZE, P_V_OFF; cbn; lia]. }
        assert (BAND4 : PCONSTS_any F m4)
          by (eapply (pconsts_transport F m3 m4 [(hn, hn + 8)]); [exact BAND3| exact MU4| exact WM4| unfold P_BANDC_OFF; cbn; lia| unfold P_BAND_OFF; cbn; lia| unfold P_BANDB_OFF; cbn; lia]).
        assert (WB4 : wbelow [(hn, hn + 8)] (ac_lo F) (ac_sp F + P_LOCALS_OFF)) by (unfold wbelow, P_LOCALS_OFF; constructor; [cbn; lia| constructor]).
        assert (MC4 : MINVC F d3' st3 m4 c3).
        { eapply (minvc_reframe_h librep hp LR_FRAME F d3' d3' st3 m3 m4 _ c3 c3 LA3 LBL3 errv3);
            first [exact V3| exact REL3| exact WF3| exact CH3| exact SCR3| exact HP3| exact LR3| exact AEF3| exact SO3| exact PAY3| exact CFG3| exact IB13| exact IB23| exact IB33
                  | exact ERR3| exact UP3| exact UR3| exact AUX3| exact AOK| exact MU4| exact WM4| exact WB4| exact MI4| exact ST4| exact V4| exact BAND4| reflexivity]. }
        assert (PR34 : presP F (hnWinO F hn) m3 m4).
        { eapply (presP_storeO F st3 (LA3 ++ LBL3) m3 m4 _ hn (hn + 8)); [exact HP3| exact AOK| lia| exact MU4| exact WM4|].
          intros a Ha. right. split; [lia| exact Ha]. }
        unfold wiA_postO. cbn [fst snd].
        eexists _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR3, fc3, m4, c3, pv.
        split; [reflexivity|]. split; [exact FRM03|]. split; [exact MC4|]. split; [eapply presP_trans; [exact PR03'| exact PR34]|].
        split; [exact DI3'|]. split; [exact MF3|].
        split; [intros _; exists (Z_to_bv 64 (wb + WB_BIAS)); split; [exact HC4| reflexivity]|].
        split; [exact (pl_pv _ _ _ _ _ _ _ _ PL)|]. split; [exact SL16|]. split; [unfold WB_BIAS; lia|]. split; [exact NTH3|]. exact PW3.
    + (* ======== the init failed: no grant; the note (at librep); return NULL ======== *)
      destruct OS as (RCN & -> & MC1 & _).
      apply implM_prefix'. eapply (wiP_ai _ (ac_sp F + -64) (ac_sp F + 504) wb (Z_to_bv 64 (zr_rc zr)) m1 FR1 fc1). apply evt_done.
      eapply implMD_bind.
      { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F + -64) d1 st1 m1 c ZF_want_inf_wb _ [PA_i wb; PA_i (zr_rc zr)] P_FMT_WI [] wic);
          [ exact AOK | exact MC1 | exact FR1c | exact FSZ1 | clear - A16; Z.div_mod_to_equations; lia | unfold P_VNOTE_DEPTH_r2; lia
          | cbn [u64s map app]; apply bytes_at_nil; lia
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]; split; [liIO WBR'|]; split; [liIO RCR| exact I]
          | unfold nl; apply zline_want_infO; lia
          | vm_compute; reflexivity
          | apply wi_lineO_len
          | apply wi_lineO_bytes
          | unfold zlength; cbn [length Z.of_nat]; lia
          | exact OB1
          | exact FRM01 ]. }
      cbv beta. intros [] d2 st2 ms2 PO2.
      destruct PO2 as (q0 & q1 & q2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & FR2 & fc2 & m2 & -> & FRM02 & Ed2 & MC2 & FRc2 & PR12 & MU2 & WM2).
      cbn [snd] in Ed2. subst d2.
      assert (HN2 : hn = 0 \/ (hn = ac_sp F + 264 /\ exists w0, rw_cells psegs m2 hn [C8 w0])).
      { destruct HN1 as [E|(E & w & HC)]; [left; exact E| right; split; [exact E| exists w]].
        eapply (rw_cells_presP_keepO F (winVP F) m1 m2); [exact HC| exact PR12| lia| cbn; lia| intros a Ha; apply HNV; [cbn in Ha; lia| lia]]. }
      set (l1 := s"want_inf wb=" ++ _ ++ _) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply wi_lineO_len).
      assert (DI2 : dinv (vnote_d_r2 true l1 d1)) by (apply vnote_d_dinv; [lia| exact OB1| exact DI1]).
      pose proof (vnote_d_pcfeO true l1 d1) as (P2 & F2 & O2 & N2).
      assert (MF02 : mf 1 d0 (vnote_d_r2 true l1 d1)).
      { eapply mf_joinO; [replace 1 with (0 + 1) by reflexivity; eapply mf_trans; [exact MF03| exact MF31| lia| lia]
                         | apply vnote_d_mf; [lia| rewrite Epc1, Efe1; exact PC3]
                         | exact N2
                         | rewrite Eob1; pose proof (mf_out_bytes _ _ _ MF03); lia]. }
      cbv beta iota. apply implMD_ret.
      assert (WIF2 : rw_cells psegs m2 (ac_sp F + -64) wic) by exact FRc2.
      pose proof MC2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI2 & ST2 & _).
      destruct (stk_split _ _ _ (ac_sp F + -64) _ ST2 ltac:(lia)) as [ST2lo _].
      assert (RCM : bv_unsigned (Z_to_bv 64 (zr_rc zr)) <> 0).
      { rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). unfold Z_OK in RCN. intros E. apply RCN. clear - E RCR. unfold bv_wrap in E. change (bv_modulus 64) with (2^64) in E. Z.div_mod_to_equations. lia. }
      replace (ret_pc (Z_to_bv 64 P_WI_NOTED)) with (Z_to_bv 64 P_WI_NOTED) by (apply bv_eq; vm_compute; reflexivity).
      eapply wiP_noted_fail; [exact RCM|].
      eapply wiu_ret with (F := FR2) (fc := fc2) (sp := ac_sp F) (vA := ac_sp F + 504) (hn := 0) (lo := ac_lo F).
      all: try solve [exact ST2lo| exact MEMI2| unfold wiu_frame; exact WIF2| unfold zu64; clear - CE ALO AAB AB47 AL AH; lia| clear - CE ALO AAB AB47 AL AH; lia].
      intros ST3.
      unfold wiA_postO. cbn [fst snd].
      eexists _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR2, fc2, m2, _, 0.
      split; [reflexivity|]. split; [exact FRM02|]. split; [exact MC2|].
      split. { eapply presP_trans; [exact PR03|]. eapply presP_trans; [eapply presP_weakenO; [exact WFH| exact PR31]| eapply presP_weakenO; [exact WVH| exact PR12]]. }
      split; [exact DI2|]. split; [exact MF02|].
      split; [intros HNZ; destruct HN2 as [E|(_ & w & HC)]; [contradiction| exists w; split; [exact HC| exact I]]|].
      reflexivity.
  Qed.
End WiTailG.
