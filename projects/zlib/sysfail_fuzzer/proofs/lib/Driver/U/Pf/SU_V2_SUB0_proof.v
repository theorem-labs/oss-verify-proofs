(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells Mem Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep VmCells DslMonad DslPrimD DslRunD DslRunDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP.Sp Require PSpMD.                     
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame ArmStmtSU SUSpInv SerBadSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 U_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import note_siteGSU note_sitePSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_tr_V SU_Vchk_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_V4_SUB14_walk SU_V4_SUB14_proof SU_V3_SUB23_walk SU_ser_callS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_V2_SUB0_walk.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
 
Lemma ser_recast_lineSU : forall m A h n t rest, rw_cells psegsUS m A (ser_cells h n t rest) ->
  rw_cells psegsUS m A [CB 240 (le8 (Z_to_bv 64 h) ++ le8 (Z_to_bv 64 n) ++ le4 (Z_to_bv 64 t) ++ rest)].
Proof.
  intros m A h n t rest H.
  assert (L : length rest = 220%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  eapply rw_cells_recast; [exact H| | | reflexivity].
  - cbn [cells_wf cell_wf]. rewrite !length_app, !length_le8, length_le4, L. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes ser_cells]. rewrite !app_nil_r, <- ?app_assoc. reflexivity.
Qed.

 
Lemma scr_recastSU : forall m A (scr : list byte), rw_cells psegsUS m A [CB 64 scr] ->
  exists (z0 : Z) (rest : list byte), rw_cells psegsUS m A [C8 (Z_to_bv 64 z0); CB 56 rest].
Proof.
  intros m A scr H.
  assert (L : length scr = 64%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  exists (zjunk (firstn 8 scr)), (skipn 8 scr).
  eapply rw_cells_recast; [exact H| | | reflexivity].
  - cbn [cells_wf cell_wf]. rewrite length_skipn, L. repeat split.
  - change (cells_bytes [C8 (Z_to_bv 64 (zjunk (firstn 8 scr))); CB 56 (skipn 8 scr)])
      with (cells_bytes [C8 (Z_to_bv 64 (zjunk (firstn 8 scr)))] ++ (skipn 8 scr ++ [])).
    rewrite junk8_C8 by (rewrite length_firstn; lia). cbn [cells_bytes cbytes]. rewrite !app_nil_r. apply firstn_skipn.
Qed.
Lemma scr1_recastSU : forall m A (w : word) (rest : list byte), rw_cells psegsUS m A [C8 w; CB 56 rest] ->
  rw_cells psegsUS m A [CB 64 (le8 w ++ rest)].
Proof.
  intros m A w rest H.
  assert (L : length rest = 56%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  eapply rw_cells_recast; [exact H| | | reflexivity].
  - cbn [cells_wf cell_wf]. rewrite !length_app, !length_le8, L. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
Qed.
Lemma rw1_bytes_atSU : forall m A (w : word) (rest : list byte), rw_cells psegsUS m A [C8 w; CB 56 rest] -> bytes_at psegsUS m A (u64s [w]).
Proof.
  intros m A w rest H. pose proof (rw_cells_bytes_at _ _ _ _ H) as B. cbn [cells_bytes cbytes] in B.
  apply (proj1 (proj1 (bytes_at_app psegsUS m A (u64s [w]) (rest ++ [])) ltac:(cbn [u64s]; rewrite <- ?app_assoc; cbn [app]; exact B))).
Qed.

 
Lemma vnote_d_out_bytesSU : forall b l (d : DS), d_out_bytes (PA_model.vnote_d b l d) = d_out_bytes d + zlength l.
Proof. intros b l d. unfold PA_model.vnote_d. destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; dvcbn; reflexivity. Qed.

 
Lemma count_live_relSU : forall (hp : option DslZlibS.zobj -> Z -> Prop) (dh : list (handle DslZlibS.zobj)) (mh : list (Z * Z * Z)),
  hs_rel hp dh mh -> Z.of_N (count_live dh) = live_cntSU 0 mh.
Proof.
  intros hp dh. unfold count_live. induction dh as [|e dh IH]; intros [|[[kd p] n] mh] R; cbn [hs_rel] in R; try contradiction.
  - reflexivity.
  - destruct R as [[Ek [_ [_ En]]] R']. subst kd. cbn [live_cntSU]. unfold live_hitSU. cbn [Z.eqb orb andb].
    destruct (negb (h_kind e =? 0)) eqn:EB.
    + rewrite list_basics.list.filter_cons_True by (rewrite EB; exact I). cbn [DslBytes.lengthN]. rewrite N2Z.inj_succ, (IH mh R').
      rewrite Bool.andb_true_r. lia.
    + rewrite list_basics.list.filter_cons_False by (rewrite EB; exact id). rewrite (IH mh R'). rewrite Bool.andb_true_r. lia.
Qed.

 
Lemma bindD_pure_evalSU : forall {A B} (h : DS -> A * DS) (f : A -> MDP B) d s,
  bindD (pureD h) f d s = f (fst (h d)) (snd (h d)) s.
Proof. intros A B h f d s. unfold bindD, pureD. rewrite Monad.mbind_mret. destruct (h d); reflexivity. Qed.

 
Lemma ser_close_factsSU : forall L (stream : list Z), DSL_SER_MAX L = 4194304%N ->
  let acc := firstn (Z.to_nat 4194304) stream in
  let t := (if zlength stream <=? 4194304 then 0 else 1) in
  sr_n (ser_close L stream) = N.of_nat (length acc)
  /\ sr_h (ser_close L stream) = ser_hSU (DslBytes.fnv64 acc) t
  /\ sr_trunc (ser_close L stream) = negb (zlength stream <=? 4194304).
Proof.
  intros L stream EL. cbv zeta. unfold ser_close. rewrite EL.
  rewrite lsplitN_firstn_skipn. change 4194304%N with (Z.to_N 4194304). rewrite (Z_N_nat 4194304).
  assert (LS : length (@skipn DslBytes.byte (Z.to_nat 4194304) stream) = (length stream - Z.to_nat 4194304)%nat) by apply length_skipn.
  unfold zlength. cbv zeta.
  destruct (@skipn DslBytes.byte (Z.to_nat 4194304) stream) as [|b rest'] eqn:SK; cbn [length] in LS.
  - replace (Z.of_nat (length stream) <=? 4194304) with true by (symmetry; apply Z.leb_le; lia). cbn [negb].
    split; [apply KitFacts.lengthN_length|]. split; [| reflexivity].
    unfold ser_hSU, DslBytes.fnv_step, SU_FNV_PRIME. rewrite DslBytes.m64_mod. unfold DslBytes.fnv_prime, DslBytes.two64. rewrite Z.mul_comm. reflexivity.
  - replace (Z.of_nat (length stream) <=? 4194304) with false by (symmetry; apply Z.leb_gt; lia). cbn [negb].
    split; [apply KitFacts.lengthN_length|]. split; [| reflexivity].
    unfold ser_hSU, DslBytes.fnv_step, SU_FNV_PRIME. rewrite DslBytes.m64_mod. unfold DslBytes.fnv_prime, DslBytes.two64. rewrite Z.mul_comm. reflexivity.
Qed.

Section FrVsnapSU.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.

  #[local] Abbreviation TGT := (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).
  #[local] Abbreviation MINV := (MemInvSU librep hp).

  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_KINDS : LR_KINDS_lawSU gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis LR_SER_NOWIN13 : LR_SER_NOWIN13_lawSU librep.
  Hypothesis TW : towrite_stmt.
   
  Hypothesis note_sitePSU : note_sitePSU_stmt.
  Hypothesis SER_DEF  : ser_stmtSU librep hp K_DEF (ser_def_streamfSU zser_def).
  Hypothesis SER_INF  : ser_stmtSU librep hp K_INF (ser_inf_streamfSU zser_inf).
  Hypothesis SER_RAW  : ser_stmtSU librep hp K_RAW ser_bytes_streamfSU.
  Hypothesis SER_ZBUF : ser_stmtSU librep hp K_ZBUF ser_bytes_streamfSU.
  Hypothesis SER_GZ   : ser_stmtSU librep hp K_GZ (ser_gz_streamfSU zser_gz).
  Hypothesis SER_FD   : ser_stmtSU librep hp K_FD (ser_fd_streamfSU zser_fd).
  Hypothesis SER_BAD  : ser_bad_stmtSU librep hp.

  #[local] Abbreviation NOTE := (note_sitePSU librep hp LR_FRAME LR_VM TW (dtD_limits TGT) eq_refl eq_refl).
  #[local] Abbreviation SERC := (ser_callSU zser_def zser_inf zser_gz zser_fd gz_defrep gz_infrep gz_rhinv gz_whinv librep hp LR_KINDS
                                  SER_DEF SER_INF SER_RAW SER_ZBUF SER_GZ SER_FD SER_BAD).
  #[local] Abbreviation SVAL := (ser_valSU zser_def zser_inf zser_gz zser_fd).

   
  Lemma ser_evalSU : forall kind p n (d : DS) s, (forall z ds, p = Some (ZO_def z ds) -> dslp_win13 ds = false) ->
    dtD_serialize TGT kind p n d s = Monad.mret (SVAL d p n, d) s.
  Proof using .
    intros kind p n d s NW. cbn [dtD_serialize zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_serS.
    destruct p as [[bs|bs|z ds|z st|g|fd]|]; cbn [ser_valSU]; try reflexivity.
    all: rewrite (NW z ds eq_refl); try reflexivity; unfold DslPrimD.tget; rewrite bindD_pure_evalSU; reflexivity.
  Qed.

   
  Local Ltac close_noteSU ra ED3 :=
    cbv beta; intros [[] ?d3] ?st3 ?ms3 PO;
    destruct PO as (?t0 & ?t1 & ?t2 & ?a0 & ?a1 & ?a2 & ?a3 & ?a4 & ?a5 & ?a6 & ?a7 & ?t3 & ?t4 & ?t5 & ?t6 & ?FR3 & ?fc3 & ?m3 & -> & ?FRM3 & ?MI3 & ?SPR3 & ?PR3 & ED3);
    cbn [snd] in *; rewrite (ret_pc_even ra) by (unfold SU_SNAP_NEXT, SU_SNAP_NOSER_RA, SU_SNAP_INIT; cbn; lia).

   
  Lemma dinv_after_noteSU : forall F (d : DS) b l st m, dinv d -> MINV F (PA_model.vnote_d b l d) st m -> dinv (PA_model.vnote_d b l d).
  Proof using .
    intros F d b l st m DI (c & LA & LBL & _ & _ & WF & _).
    pose proof (PA_model.vnote_d_same b l d) as (EA & EH & ET & EB & EP & EC & ES & EN & EPC & EFE & EL).
    destruct DI as [W L A H0 HB HID]. constructor; [exact WF| rewrite EL, EA; exact L| rewrite EA; exact A| rewrite EH; exact H0| rewrite EH; exact HB| rewrite EB, EN; exact HID].
  Qed.

   
   
   
  Definition slot_postSU (F : actxSU) (K : spconstSU) (s : pslotsSU) (sv : svregsSU) (rep : Z) (m0 : mem) (d0 : DS) (i : Z)
      (r : unit * DS) (st' : PState) (ms' : machine_state) : Prop :=
    exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y27 y28 y29 y30 y31 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (slregsSU (ac_sp F) rep y1 (wz (ac_gp F)) (wz RATP) y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 (wz i)
                         (wz (ac_sp F + 624 + 24 * i)) y27 y28 y29 y30 y31) FR' (wz SU_SNAP_NEXT) fc' None m' (seg_rom psegsUS)
      /\ frm0 fc' /\ MINV F (snd r) st' m' /\ sprivSU F s sv m' /\ presSU F (winSpSU F) m0 m' /\ dconstSU K (snd r) /\ dinv (snd r)
      /\ d_out_bytes (snd r) <= d_out_bytes d0 + 239.

  Lemma snap_slotSU : forall F K (d : DS) st m s sv rep (i : Z)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okSU F K -> MINV F d st m -> sprivSU F s sv m -> dconstSU K d -> dinv d -> d_out_bytes d + 239 < 2^63 -> frm0 fc -> 0 <= i < 16 ->
    implM psegsUS (snap_slotD ps_so set_so_ps TGT (Z.to_N i) d) st (slot_postSU F K s sv rep m d i)
      (MS (slregsSU (ac_sp F) rep x1 (wz (ac_gp F)) (wz RATP) x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz i)
                    (wz (ac_sp F + 624 + 24 * i)) x27 x28 x29 x30 x31) FR (wz SU_SNAP_ITER) fc None m (seg_rom psegsUS)).
  Proof using LR_FRAME LR_KINDS LR_SER_NOWIN13 LR_VM SER_BAD SER_DEF SER_FD SER_GZ SER_INF SER_RAW SER_ZBUF TW note_sitePSU.
    intros until fc. intros SP MI SPR DC DI OB FRM IR.
    pose proof MI as MI0. destruct MI as (c & MC).
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CBk & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & G23).
    pose proof (minv_machineSU hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & _).
    pose proof (proj1 SP) as AOK. pose proof AOK as (A16 & ALO & ASTK & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold KLink.wz, SU_V_OFF, SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in *.
    pose proof SPR as ((scr & SCR0) & BAND & (line & LINE) & SAV).
    pose proof LINE as HLINE. apply line_recast_serSnap in HLINE.
     
    unfold snap_slotD, handle_at. apply implMD_pure_bind. cbn [fst snd].
    destruct (slot_factsLSU gz_defrep gz_infrep gz_rhinv gz_whinv librep hp LR_KINDS F d c m (pws c) LA LBL i REL WF LR IR)
      as (kd & p & n & NTH & EKD & HPP & PRG & EN & _ & _ & K0 & KDR).
    rewrite <- EKD. apply implM_prefix'.
    eapply (tr_VS_iterSU _ (ac_sp F) rep i kd p n _ _ _ (skipn 20 line) c m FR fc); [lia| unfold SU_TR_FRAME; lia| exact V| exact WFC| exact MEMI| exact IR| exact NTH| exact HLINE| |].
    -  
      intros K0'. rewrite K0'. cbn [Z.eqb]. apply evt_done. apply implMD_ret. apply evt_done.
      unfold slot_postSU, KLink.wz. do 20 eexists. split; [reflexivity|]. split; [exact FRM|]. split; [exact MI0|]. split; [exact SPR|].
      cbn [fst snd]. split; [apply presSU_refl|]. split; [exact DC|]. split; [exact DI| lia].
    -  
      intros KNZ m5 HS5 MU5 WM5 MI5 V5. replace (kd =? 0) with false by (symmetry; apply Z.eqb_neq; exact KNZ). apply evt_done.
      cbn [dtD_serialize].
      set (e := nthN (Z.to_N i) (d_h d) h_empty) in *.
      eapply (implMD_bind_eval _ _ d (SVAL d (h_p e) (h_n e)) d st);
        [apply ser_evalSU; intros z ds EZ; exact (LR_SER_NOWIN13 m d (pws c) LA LBL (Z.to_N i) z ds LR EZ)|].
      assert (ST5 : stk psegsUS m5 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU5| exact WM5| cbn; lia]).
      assert (MC5 : MemInvSUc librep hp F d st m5 c).
      { exact (minvc_step librep hp LR_FRAME LR_VM F d d st m m5 [(ac_sp F + 192, ac_sp F + 212)] c c AOK MC MU5 WM5
                 ltac:(unfold wbelow, SU_V_OFF; repeat constructor; cbn; lia) MI5 ST5 V5 REL WF
                 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (Z.le_refl _)). }
      assert (SPR5 : sprivSU F s sv m5).
      { split; [exists scr; eapply rw_cells_transport; [exact SCR0| exact MU5| exact WM5| cbn; lia]|].
        split; [unfold SUCONSTS in *; eapply rw_cells_transport; [exact BAND| exact MU5| exact WM5| rewrite const_cellsSU_size; unfold SU_BAND_OFF; cbn; lia]|].
        split; [eexists; unfold SU_S_OFF; apply ser_recast_lineSU; exact HS5|].
        eapply rw_cells_transport; [exact SAV| exact MU5| exact WM5| unfold sv_cellsSU, saves_cells, SU_SAVES_OFF; cbn; lia]. }
      assert (PR5 : presSU F (winSpSU F) m m5).
      { eapply (presSU_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU5| exact WM5| unfold wbelow, SU_TR_FRAME; repeat constructor; cbn; lia]. }
      apply implM_prefix'.
      eapply evt_cut.
      { eapply (SERC F K d st m5 s sv c i kd p n (skipn 20 line)); [exact SP| exact MC5| exact SPR5| exact DI| exact FRM| exact IR| exact NTH| exact KNZ
          | unfold SU_S_OFF; exact HS5| left; reflexivity]. }
      cbv beta. intros ms6 (r & u0 & u1 & u2 & b1' & b2' & b3' & b4' & b5' & b6' & b7' & u3 & u4 & u5 & u6 & FR6 & fc6 & m6 & -> & FRM6 & MI6 & SPR6 & PR6 & CASE).
      fold e in CASE. rewrite <- EN in CASE.
      pose proof MI6 as MI6c. destruct MI6 as (c6 & MC6).
      pose proof MC6 as (LA6 & LBL6 & V6 & REL6 & WF6 & CH6 & SCR6 & HP6 & CB6 & LR6 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI6 & ST6 & _ & _).
      pose proof (minv_machineSU hp F K d st m6 c6 LA6 LBL6 SP DC V6 REL6 WF6 CH6 HP6) as (WFC6 & _).
      destruct (slot_factsLSU gz_defrep gz_infrep gz_rhinv gz_whinv librep hp LR_KINDS F d c6 m6 (pws c6) LA6 LBL6 i REL6 WF6 LR6 IR)
        as (kd6 & p6 & n6 & NTH6 & EKD6 & _ & _ & EN6 & _).
      assert (EK6 : kd6 = kd) by (rewrite EKD6, EKD; reflexivity). rewrite EK6 in NTH6. clear EK6 EKD6.
      rewrite (ret_pc_even SU_SNAP_RET) by (unfold SU_SNAP_RET; cbn; lia).
      pose proof (udecZ_lengthU i) as LN1. pose proof (udecZ_lengthU (Z.of_N (Z.to_N i))) as LN1'. pose proof (sdecZ_lengthU kd) as LN2.
      rewrite <- EN. destruct (SVAL d (h_p e) n) as [stream|] eqn:SV.
      +  
        destruct CASE as (R0 & _ & rest' & HS6). subst r.
        set (acc := firstn (Z.to_nat 4194304) stream) in *.
        pose proof (KitFacts.fnv_fold_range acc DslBytes.fnv_basis ltac:(unfold DslBytes.fnv_basis; lia)) as FR64.
        assert (LF : zlength acc <= 4194304) by (subst acc; unfold zlength; rewrite length_firstn; lia).
        pose proof (zlength_nonneg' acc) as LF0.
        set (t6 := if zlength stream <=? 4194304 then 0 else 1) in *.
        assert (T6R : t6 = 0 \/ t6 = 1) by (subst t6; destruct (zlength stream <=? 4194304); [left| right]; reflexivity).
        eapply (tr_VS_retSU _ (ac_sp F) rep i 0 kd p6 n6 (DslBytes.fnv64 acc) (zlength acc) t6 rest' c6 m6 FR6 fc6);
          [lia| unfold SU_TR_FRAME; lia| exact V6| exact WFC6| exact MEMI6| exact IR| exact NTH6| lia
          | intros _; split; [exact HS6| split; [unfold DslBytes.fnv64 in *; exact FR64| split; [lia| exact T6R]]]
          | intros X; lia |].
        intros _ m7 HS7 MU7 WM7 MI7 V7. apply evt_done.
        destruct (ser_close_factsSU (dtD_limits TGT) stream eq_refl) as (SRN & SRH & SRT). rewrite SRN, SRH, SRT. fold acc.
        fold t6. clearbody acc.
        set (h' := ser_hSU (DslBytes.fnv64 acc) t6) in *.
        set (gN := N.of_nat (length acc)) in *.
        assert (EG : Z.of_N gN = zlength acc) by (subst gN; rewrite nat_N_Z; unfold zlength; reflexivity).
        assert (HR7 : 0 <= h' < 2^64) by (subst h'; unfold ser_hSU; apply Z.mod_pos_bound; lia).
        assert (ST7 : stk psegsUS m7 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST6| exact MU7| exact WM7| cbn; lia]).
        assert (MINV7 : MINV F d st m7).
        { exists c6. exact (minvc_step librep hp LR_FRAME LR_VM F d d st m6 m7 [(ac_sp F + 192, ac_sp F + 200)] c6 c6 AOK MC6 MU7 WM7
                              ltac:(unfold wbelow, SU_V_OFF; repeat constructor; cbn; lia) MI7 ST7 V7 REL6 WF6
                              eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (Z.le_refl _)). }
        assert (SPR7 : sprivSU F s sv m7).
        { destruct SPR6 as ((scr6 & SC6) & BAND6 & _ & SAV6).
          split; [exists scr6; eapply rw_cells_transport; [exact SC6| exact MU7| exact WM7| cbn; lia]|].
          split; [unfold SUCONSTS in *; eapply rw_cells_transport; [exact BAND6| exact MU7| exact WM7| rewrite const_cellsSU_size; unfold SU_BAND_OFF; cbn; lia]|].
          split; [eexists; unfold SU_S_OFF; apply ser_recast_lineSU; exact HS7|].
          eapply rw_cells_transport; [exact SAV6| exact MU7| exact WM7| unfold sv_cellsSU, saves_cells, SU_SAVES_OFF; cbn; lia]. }
        assert (PR7 : presSU F (winSpSU F) m6 m7).
        { eapply (presSU_of_munch F st (LA6 ++ LBL6)); [exact HP6| lia| exact MU7| exact WM7| unfold wbelow, SU_TR_FRAME; repeat constructor; cbn; lia]. }
        pose proof (udecZ_lengthU (Z.of_N gN)) as LN5. pose proof (hex16_lengthU h') as LN6.
        subst t6. destruct (zlength stream <=? 4194304) eqn:ZLE; cbn [negb Z.eqb sfx_strSU] in h' |- *.
        all: lazymatch goal with |- context [hex16 ?hh ++ ?sx ++ [10]] =>
               pose (sfx := sx); change (hex16 hh ++ sx ++ [10]) with (hex16 hh ++ sfx ++ [10]) end.
        1: pose (sfxw := SU_STR_EMPTY). 2: pose (sfxw := SU_STR_TRUNC).
        all: assert (LSFX : zlength sfx <= 16) by (subst sfx; cbv; discriminate).
        all: assert (ASFX : Pf_iface.arg_static (Z_to_bv 64 sfxw) (PA_s sfx)) by (subst sfx sfxw; vm_compute; reflexivity).
        all: assert (BSFX : Forall (fun c0 : Z => 0 <= c0 < 256) sfx) by (subst sfx; repeat first [apply bytes_ok_s| apply bytes_ok_nil]).
        all: clearbody sfx.
        all: eapply PSpMD.implM_post_evt.
        1: eapply (NOTE F K d st m7 s sv FMT_snap_slot _ [PA_i (Z.of_N (Z.to_N i)); PA_i kd; PA_lu (Z.of_N gN); PA_lu h'; PA_s sfx] SU_FMT_SNAP_SLOT []);
            [ exact SP | exact MINV7 | exact SPR7 | exact DC
            | vm_compute; reflexivity
            | cbn [Pf_iface.args_static Pf_iface.arg_static app]; rewrite !unsigned_lit by lia; rewrite !Z2N.id by lia;
              split; [split; [lia| rewrite !Z.mod_small by lia; reflexivity]| split; [split; [lia| rewrite !Z.mod_small by lia; reflexivity]| split; [split; [lia| rewrite EG; reflexivity]| split; [lia| split; [exact ASFX| exact I]]]]]
            | apply line_snap_slot; lia
            | vm_compute; reflexivity
            | unfold zlength, udecN; rewrite !length_app, LN6; rewrite ?Z2N.id by lia; cbn [length DslBytes.s]; unfold zlength in LSFX; lia
            | unfold udecN; rewrite ?Z2N.id by lia; repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_sdecZ| apply bytes_ok_hex16| exact BSFX| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
            | apply bytes_at_nil; lia | unfold zlength, SU_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB | exact FRM6 ].
        2: eapply (NOTE F K d st m7 s sv FMT_snap_slot _ [PA_i (Z.of_N (Z.to_N i)); PA_i kd; PA_lu (Z.of_N gN); PA_lu h'; PA_s sfx] SU_FMT_SNAP_SLOT []);
            [ exact SP | exact MINV7 | exact SPR7 | exact DC
            | vm_compute; reflexivity
            | cbn [Pf_iface.args_static Pf_iface.arg_static app]; rewrite !unsigned_lit by lia; rewrite !Z2N.id by lia;
              split; [split; [lia| rewrite !Z.mod_small by lia; reflexivity]| split; [split; [lia| rewrite !Z.mod_small by lia; reflexivity]| split; [split; [lia| rewrite EG; reflexivity]| split; [lia| split; [exact ASFX| exact I]]]]]
            | apply line_snap_slot; lia
            | vm_compute; reflexivity
            | unfold zlength, udecN; rewrite !length_app, LN6; rewrite ?Z2N.id by lia; cbn [length DslBytes.s]; unfold zlength in LSFX; lia
            | unfold udecN; rewrite ?Z2N.id by lia; repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_sdecZ| apply bytes_ok_hex16| exact BSFX| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
            | apply bytes_at_nil; lia | unfold zlength, SU_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB | exact FRM6 ].
        all: close_noteSU SU_SNAP_NEXT ED3.
        all: apply evt_done.
        all: unfold slot_postSU, KLink.wz; do 20 eexists; split; [reflexivity|]; split; [exact FRM3|]; split; [exact MI3|]; split; [exact SPR3|].
        all: split; [eapply presSU_trans; [exact PR5| eapply presSU_trans; [exact PR6| eapply presSU_trans; [exact PR7| exact PR3]]]|].
        all: cbn [fst snd]; split; [rewrite ED3; apply dconstSU_vnote_d; exact DC|]; split; [rewrite ED3; eapply dinv_after_noteSU; [exact DI| rewrite <- ED3; exact MI3]|].
        all: rewrite ED3, vnote_d_out_bytesSU; unfold zlength; rewrite length_firstn; lia.
      +  
        subst r.
        eapply (tr_VS_retSU _ (ac_sp F) rep i 1 kd p6 n6 0 0 0 [] c6 m6 FR6 fc6);
          [lia| unfold SU_TR_FRAME; lia| exact V6| exact WFC6| exact MEMI6| exact IR| exact NTH6| lia| intros X; lia| | intros X; lia].
        intros _. apply evt_done.
        eapply PSpMD.implM_post_evt.
        { eapply (NOTE F K d st m6 s sv FMT_snap_slot_noser _ [PA_i (Z.of_N (Z.to_N i)); PA_i kd] SU_FMT_SNAP_SLOT_NONE []);
            [ exact SP | exact MI6c | exact SPR6 | exact DC
            | vm_compute; reflexivity
            | cbn [Pf_iface.args_static Pf_iface.arg_static app]; rewrite !unsigned_lit by lia; rewrite !Z2N.id by lia;
              split; [split; [lia| rewrite !Z.mod_small by lia; reflexivity]| split; [split; [lia| rewrite !Z.mod_small by lia; reflexivity]| exact I]]
            | apply line_snap_slot_noser; lia
            | vm_compute; reflexivity
            | unfold zlength, udecN; rewrite !length_app; rewrite ?Z2N.id by lia; cbn [length DslBytes.s]; lia
            | unfold udecN; rewrite ?Z2N.id by lia; repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_sdecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
            | apply bytes_at_nil; lia | unfold zlength, SU_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB | exact FRM6 ]. }
        close_noteSU SU_SNAP_NOSER_RA ED3.
        eapply tr_N_stubSU. apply evt_done.
        unfold slot_postSU, KLink.wz. do 20 eexists. split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|].
        split; [eapply presSU_trans; [exact PR5| eapply presSU_trans; [exact PR6| exact PR3]]|].
        cbn [fst snd]. split; [rewrite ED3; apply dconstSU_vnote_d; exact DC|]. split; [rewrite ED3; eapply dinv_after_noteSU; [exact DI| rewrite <- ED3; exact MI3]|].
        rewrite ED3, vnote_d_out_bytesSU. unfold zlength. rewrite length_firstn. lia.
  Qed.

   
   
   
  Definition loop_postSU (F : actxSU) (s : pslotsSU) (sv : svregsSU) (rep : Z) (m0 : mem) (r : list unit * DS) (st' : PState) (ms' : machine_state) : Prop :=
    exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y25 y27 y28 y29 y30 y31 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (lregsSU F rep y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y25 y27 y28 y29 y30 y31) FR' (wz SU_JOIN) fc' None m' (seg_rom psegsUS)
      /\ frm0 fc' /\ MINV F (snd r) st' m' /\ sprivSU F s sv m' /\ presSU F (winSpSU F) m0 m'.

  Lemma snap_loopSU : forall cnt F K sv rep m0 (i : Z) acc (d : DS) st s
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : mem),
    spctx_okSU F K -> (1 <= cnt)%nat -> Z.of_nat cnt + i = 16 -> 0 <= i ->
    frm0 fc -> MINV F d st m -> sprivSU F s sv m -> presSU F (winSpSU F) m0 m -> dinv d -> dconstSU K d ->
    d_out_bytes d + 239 * Z.of_nat cnt < 2^63 ->
    implM psegsUS (mrep_aux cnt (Z.to_N i) (snap_slotD ps_so set_so_ps TGT) acc d) st (loop_postSU F s sv rep m0)
      (MS (slregsSU (ac_sp F) rep x1 (wz (ac_gp F)) (wz RATP) x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz i)
                    (wz (ac_sp F + 624 + 24 * i)) x27 x28 x29 x30 x31) FR (wz SU_SNAP_ITER) fc None m (seg_rom psegsUS)).
  Proof using LR_FRAME LR_KINDS LR_SER_NOWIN13 LR_VM SER_BAD SER_DEF SER_FD SER_GZ SER_INF SER_RAW SER_ZBUF TW note_sitePSU.
    induction cnt as [|cnt IH]; intros F K sv rep m0 i acc d st s x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 x31 FR fc m
      SP Hcnt Hsum Hi FRM MI SPR PR DI DC OB; [lia|].
    pose proof (proj1 SP) as AOK. pose proof AOK as (A16 & ALO & ASTK & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    pose proof MI as (c & LA & LBL & V & REL & WF & CH & SCR & HP & _).
    pose proof (minv_machineSU hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & _).
    cbn [mrep_aux]. eapply implMD_bind.
    - eapply (snap_slotSU F K d st m s sv rep i); try eassumption; lia.
    - intros [] d1 st1 ms1 (y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y27 & y28 & y29 & y30 & y31 & FR' & fc' & m' & -> & FRM1 & MI1 & SPR1 & PR1 & DC1 & DI1 & OB1).
      cbn [fst snd] in *. unfold KLink.wz in *.
      apply implM_prefix'. eapply (tr_VS_nextSU _ (ac_sp F) rep i); [lia| unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in *; lia| lia|].
      replace (N.succ (Z.to_N i)) with (Z.to_N (i + 1)) by lia.
      destruct cnt as [|cnt'].
      +  
        replace (i + 1 <? 16) with false by (symmetry; apply Z.ltb_ge; lia). cbn [mrep_aux].
        apply evt_done. apply implMD_ret. apply evt_done.
        unfold loop_postSU, lregsSU, KLink.wz. do 22 eexists. split; [reflexivity|]. split; [exact FRM1|]. split; [exact MI1|]. split; [exact SPR1|].
        eapply presSU_trans; [exact PR| exact PR1].
      + replace (i + 1 <? 16) with true by (symmetry; apply Z.ltb_lt; lia).
        apply evt_done.
        eapply (IH F K sv rep m0 (i + 1)); try eassumption; try lia.
        eapply presSU_trans; [exact PR| exact PR1].
  Qed.

   
   
   
  Lemma V_snap_proofSU : V_snap_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using LR_FRAME LR_KINDS LR_SER_NOWIN13 LR_VM SER_BAD SER_DEF SER_FD SER_GZ SER_INF SER_RAW SER_ZBUF TW note_sitePSU.
    unfold V_snap_stmtSU. intros F K d st m s sv rep x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 FR fc
      SP MI SPR SINV DC DI AR FRM.
    pose proof MI as MI0. destruct MI as (c & MC).
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CBk & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & G23).
    pose proof (minv_machineSU hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & _).
    pose proof (proj1 SP) as AOK. pose proof AOK as (A16 & ALO & ASTK & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & HS & Erest).
    pose proof (vw_out_bytes _ WF) as ROB. pose proof (vw_digest _ WF) as RDG. pose proof (vw_steps _ WF) as RS1. pose proof (vw_n_ok _ WF) as RS2.
    pose proof (vw_n_liberr _ WF) as RS3. pose proof (vw_n_skip _ WF) as RS4. pose proof (vw_last_rc _ WF) as RS5.
    pose proof (vw_budget _ WF) as RS6. pose proof (vw_step_max _ WF) as RS7.
    unfold aroom in AR. destruct AR as (AR1 & AR2 & AR3).
    unfold lregsSU, KLink.wz, SU_V_OFF, SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in *.
    pose proof SPR as ((scr & SCR0) & BAND & (line & LINE) & SAV).
    destruct (scr_recastSU m (ac_sp F) scr SCR0) as (z0 & scr' & SCR').
     
    unfold dsl_snapD. apply implMD_getD.
    apply implM_prefix'.
    eapply (tr_VS_headSU _ (ac_sp F) rep c z0 scr' (ac_k F) (ps_af s) m FR fc); [lia| unfold SU_TR_FRAME; lia| exact V| exact WFC| exact MEMI| exact SCR'| exact BAND|].
    intros m2 MU2 WM2 MI2 SCR2 V2. apply evt_done.
    eapply implMD_bind.
    {
      assert (ST2 : stk psegsUS m2 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU2| exact WM2| cbn; lia]).
      assert (MINV2 : MINV F d st m2).
      { exists c. exact (minvc_step librep hp LR_FRAME LR_VM F d d st m m2 [(ac_sp F, ac_sp F + 8)] c c AOK MC MU2 WM2
                          ltac:(unfold wbelow, SU_V_OFF; repeat constructor; cbn; lia) MI2 ST2 V2 REL WF
                          eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (Z.le_refl _)). }
      assert (SPR2 : sprivSU F s sv m2).
      { split; [eexists; apply scr1_recastSU; exact SCR2|].
        split; [unfold SUCONSTS in *; eapply rw_cells_transport; [exact BAND| exact MU2| exact WM2| rewrite const_cellsSU_size; unfold SU_BAND_OFF; cbn; lia]|].
        split; [exists line; eapply rw_cells_transport; [exact LINE| exact MU2| exact WM2| unfold SU_S_OFF; cbn; lia]|].
        eapply rw_cells_transport; [exact SAV| exact MU2| exact WM2| unfold sv_cellsSU, saves_cells, SU_SAVES_OFF; cbn; lia]. }
      pose proof (count_live_relSU hp (d_h d) (mv_h c) HS) as EGL.
      set (gL := count_live (d_h d)) in *.
      pose proof (live_cnt_rangeSU 0 (mv_h c)) as GR. rewrite (wf_h_len c WFC) in GR. unfold NHANDLES in GR. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in GR.
      rewrite <- EGL in *.
      pose proof (rw1_bytes_atSU m2 (ac_sp F) _ _ SCR2) as BB1.
      pose proof (hex16_lengthU (d_digest d)) as LN1. pose proof (udecZ_lengthU (d_steps d)) as LN2. pose proof (udecZ_lengthU (d_n_ok d)) as LN3.
      pose proof (udecZ_lengthU (d_n_liberr d)) as LN4. pose proof (udecZ_lengthU (d_n_skip d)) as LN5. pose proof (sdecZ_lengthU (d_last_rc d)) as LN6. pose proof (udecZ_lengthU (Z.of_N gL)) as LN7.
      assert (OB0 : d_out_bytes d + 239 < 2^63) by lia.
      rewrite E24, E12, E13, E14, E15, E17.
      eapply (NOTE F K d st m2 s sv FMT_snap_digest _ [PA_lu (d_digest d); PA_lu (d_steps d); PA_lu (d_n_ok d); PA_lu (d_n_liberr d); PA_lu (d_n_skip d); PA_i (d_last_rc d); PA_u (Z.of_N gL)]
                SU_FMT_SNAP [Z_to_bv 64 (Z.of_N gL)]).
      - exact SP.
      - exact MINV2.
      - exact SPR2.
      - exact DC.
      - vm_compute; reflexivity.
      - cbn [Pf_iface.args_static Pf_iface.arg_static app]; rewrite !unsigned_lit by lia;
          split; [lia| split; [lia| split; [lia| split; [lia| split; [lia| split; [split; [lia| rewrite !Z.mod_small by lia; reflexivity]| split; [split; [lia| apply Z.mod_small; lia]| exact I]]]]]]].
      - unfold udecN; apply line_snap_digest; lia.
      - vm_compute; reflexivity.
      - unfold zlength, udecN; rewrite !length_app, LN1; cbn [length DslBytes.s]; lia.
      - unfold udecN; repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_sdecZ| apply bytes_ok_hex16| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil].
      - exact BB1.
      - unfold zlength, SU_BAND_OFF; cbn [length Z.of_nat]; lia.
      - exact OB0.
      - exact FRM. }
     
    cbv beta. intros [] d1 st1 ms1 PO.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3 & -> & FRM3 & MI3 & SPR3 & PR3 & ED3).
    cbn [snd] in *. rewrite (ret_pc_even SU_SNAP_INIT) by (unfold SU_SNAP_INIT; cbn; lia).
    assert (DC1 : dconstSU K d1) by (rewrite ED3; apply dconstSU_vnote_d; exact DC).
    assert (DI1 : dinv d1) by (rewrite ED3; eapply dinv_after_noteSU; [exact DI| rewrite <- ED3; exact MI3]).
    assert (OB1 : d_out_bytes d1 + 239 * 16 < 2^63) by (rewrite ED3, vnote_d_out_bytesSU; unfold zlength; rewrite length_firstn; lia).
    eapply implMD_bind.
    { apply implM_prefix'. eapply tr_VS_initSU. apply evt_done.
      unfold mrep. change (N.to_nat (DSL_HANDLES (dtD_limits TGT))) with 16%nat. change 0%N with (Z.to_N 0).
      replace (ac_sp F + 624) with (ac_sp F + 624 + 24 * 0) by lia.
      assert (PR03 : presSU F (winSpSU F) m m3).
      { eapply presSU_trans; [| exact PR3].
        eapply (presSU_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU2| exact WM2| unfold wbelow, SU_TR_FRAME; repeat constructor; cbn; lia]. }
      eapply (snap_loopSU 16 F K sv rep m 0 [] d1 st1 s); try eassumption; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; try lia. }
    cbv beta. intros l d2 st2 ms2 (y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16' & y17 & y20 & y25 & y27 & y28 & y29 & y30 & y31 & FR4 & fc4 & m4 & -> & FRM4 & MI4 & SPR4 & PR4).
    cbn [snd] in *. apply implMD_ret. apply evt_done.
    unfold vpostSU. do 22 eexists. split; [reflexivity|]. split; [exact FRM4|]. split; [exact MI4|]. split; [exact SPR4|].
    exact PR4.
  Qed.

   
  Theorem SU_V2_SUB0_proof : V_snap_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using LR_FRAME LR_KINDS LR_SER_NOWIN13 LR_VM SER_BAD SER_DEF SER_FD SER_GZ SER_INF SER_RAW SER_ZBUF TW note_sitePSU. exact V_snap_proofSU. Qed.
End FrVsnapSU.
