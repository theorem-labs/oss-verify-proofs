(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import String.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface AllocationControlWalk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep VmCells DslMonad DslPrimD DslRunD DslRunDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame ArmStmtS SSpInv SerBadS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_fr_core P_u16_u64 P_vop_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import note_siteGS note_sitePS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Seg Require Import SegBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_tr_V S_Vchk_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_V4_SUB14_walk S_V4_SUB14_proof S_V3_SUB23_walk S_ser_callS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_V6_SUB6_walk S_V2_SUB0_walk.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
 
Lemma ser_recast_lineS : forall m A h n t rest, rw_cells psegsS m A (ser_cells h n t rest) ->
  rw_cells psegsS m A [CB 240 (le8 (Z_to_bv 64 h) ++ le8 (Z_to_bv 64 n) ++ le4 (Z_to_bv 64 t) ++ rest)].
Proof.
  intros m A h n t rest H.
  assert (L : length rest = 220%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  eapply rw_cells_recast; [exact H| | | reflexivity].
  - cbn [cells_wf cell_wf]. rewrite !length_app, !length_le8, length_le4, L. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes ser_cells]. rewrite !app_nil_r, <- ?app_assoc. reflexivity.
Qed.

 
Lemma scr_recastS : forall m A (scr : list byte), rw_cells psegsS m A [CB 72 scr] ->
  exists (z0 : Z) (rest : list byte), rw_cells psegsS m A [C8 (Z_to_bv 64 z0); CB 64 rest].
Proof.
  intros m A scr H.
  assert (L : length scr = 72%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  exists (zjunk (firstn 8 scr)), (skipn 8 scr).
  eapply rw_cells_recast; [exact H| | | reflexivity].
  - cbn [cells_wf cell_wf]. rewrite length_skipn, L. repeat split.
  - change (cells_bytes [C8 (Z_to_bv 64 (zjunk (firstn 8 scr))); CB 64 (skipn 8 scr)])
      with (cells_bytes [C8 (Z_to_bv 64 (zjunk (firstn 8 scr)))] ++ (skipn 8 scr ++ [])).
    rewrite junk8_C8 by (rewrite length_firstn; lia). cbn [cells_bytes cbytes]. rewrite !app_nil_r. apply firstn_skipn.
Qed.
Lemma scr1_recastS : forall m A (w : word) (rest : list byte), rw_cells psegsS m A [C8 w; CB 64 rest] ->
  rw_cells psegsS m A [CB 72 (le8 w ++ rest)].
Proof.
  intros m A w rest H.
  assert (L : length rest = 64%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  eapply rw_cells_recast; [exact H| | | reflexivity].
  - cbn [cells_wf cell_wf]. rewrite !length_app, !length_le8, L. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
Qed.
Lemma rw1_bytes_atS : forall m A (w : word) (rest : list byte), rw_cells psegsS m A [C8 w; CB 64 rest] -> bytes_at psegsS m A (u64s [w]).
Proof.
  intros m A w rest H. pose proof (rw_cells_bytes_at _ _ _ _ H) as B. cbn [cells_bytes cbytes] in B.
  apply (proj1 (proj1 (bytes_at_app psegsS m A (u64s [w]) (rest ++ [])) ltac:(cbn [u64s]; rewrite <- ?app_assoc; cbn [app]; exact B))).
Qed.

 
Lemma vnote_d_out_bytesS : forall b l (d : DS), d_out_bytes (PA_model.vnote_d b l d) = d_out_bytes d + zlength l.
Proof. intros b l d. unfold PA_model.vnote_d. destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; dvcbn; reflexivity. Qed.

 
Lemma count_live_relS : forall (hp : option DslZlibS.zobj -> Z -> Prop) (dh : list (handle DslZlibS.zobj)) (mh : list (Z * Z * Z)),
  hs_rel hp dh mh -> Z.of_N (count_live dh) = live_cnt 0 mh.
Proof.
  intros hp dh. unfold count_live. induction dh as [|e dh IH]; intros [|[[kd p] n] mh] R; cbn [hs_rel] in R; try contradiction.
  - reflexivity.
  - destruct R as [[Ek [_ [_ En]]] R']. subst kd. cbn [live_cnt]. unfold live_hit. cbn [Z.eqb orb andb].
    destruct (negb (h_kind e =? 0)) eqn:EB.
    + rewrite list_basics.list.filter_cons_True by (rewrite EB; exact I). cbn [DslBytes.lengthN]. rewrite N2Z.inj_succ, (IH mh R').
      rewrite Bool.andb_true_r. lia.
    + rewrite list_basics.list.filter_cons_False by (rewrite EB; exact id). rewrite (IH mh R'). rewrite Bool.andb_true_r. lia.
Qed.

 
Lemma bindD_pure_evalS : forall {A B} (h : DS -> A * DS) (f : A -> MDP B) d s,
  bindD (pureD h) f d s = f (fst (h d)) (snd (h d)) s.
Proof. intros A B h f d s. unfold bindD, pureD. rewrite Monad.mbind_mret. destruct (h d); reflexivity. Qed.

 
Lemma ser_close_factsS : forall L (stream : list Z), DSL_SER_MAX L = 4194304%N ->
  let acc := firstn (Z.to_nat 4194304) stream in
  let t := (if zlength stream <=? 4194304 then 0 else 1) in
  sr_n (ser_close L stream) = N.of_nat (length acc)
  /\ sr_h (ser_close L stream) = ser_hS (DslBytes.fnv64 acc) t
  /\ sr_trunc (ser_close L stream) = negb (zlength stream <=? 4194304).
Proof.
  intros L stream EL. cbv zeta. unfold ser_close. rewrite EL.
  rewrite lsplitN_firstn_skipn. change 4194304%N with (Z.to_N 4194304). rewrite (Z_N_nat 4194304).
  assert (LS : length (@skipn DslBytes.byte (Z.to_nat 4194304) stream) = (length stream - Z.to_nat 4194304)%nat) by apply length_skipn.
  unfold zlength. cbv zeta.
  destruct (@skipn DslBytes.byte (Z.to_nat 4194304) stream) as [|b rest'] eqn:SK; cbn [length] in LS.
  - replace (Z.of_nat (length stream) <=? 4194304) with true by (symmetry; apply Z.leb_le; lia). cbn [negb].
    split; [apply KitFacts.lengthN_length|]. split; [| reflexivity].
    unfold ser_hS, DslBytes.fnv_step, S_FNV_PRIME. rewrite DslBytes.m64_mod. unfold DslBytes.fnv_prime, DslBytes.two64. rewrite Z.mul_comm. reflexivity.
  - replace (Z.of_nat (length stream) <=? 4194304) with false by (symmetry; apply Z.leb_gt; lia). cbn [negb].
    split; [apply KitFacts.lengthN_length|]. split; [| reflexivity].
    unfold ser_hS, DslBytes.fnv_step, S_FNV_PRIME. rewrite DslBytes.m64_mod. unfold DslBytes.fnv_prime, DslBytes.two64. rewrite Z.mul_comm. reflexivity.
Qed.

Section FrVsnapS.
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
  #[local] Abbreviation MINV := (MemInvS librep hp).

  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis LR_SER_NOWIN13 : LR_SER_NOWIN13_lawS librep.
  Hypothesis TW : towrite_stmt.
  Hypothesis note_sitePS : note_sitePS_stmt.
  Hypothesis SER_DEF  : ser_stmtS librep hp K_DEF (ser_def_streamfS zser_def).
  Hypothesis SER_INF  : ser_stmtS librep hp K_INF (ser_inf_streamfS zser_inf).
  Hypothesis SER_RAW  : ser_stmtS librep hp K_RAW ser_bytes_streamfS.
  Hypothesis SER_ZBUF : ser_stmtS librep hp K_ZBUF ser_bytes_streamfS.
  Hypothesis SER_GZ   : ser_stmtS librep hp K_GZ (ser_gz_streamfS zser_gz).
  Hypothesis SER_FD   : ser_stmtS librep hp K_FD (ser_fd_streamfS zser_fd).
  Hypothesis SER_BAD  : ser_bad_stmtS librep hp.

  #[local] Abbreviation NOTE := (note_sitePS librep hp LR_FRAME LR_VM TW (dtD_limits TGT) eq_refl eq_refl).
  #[local] Abbreviation SERC := (ser_callS zser_def zser_inf zser_gz zser_fd gz_defrep gz_infrep gz_rhinv gz_whinv librep hp LR_KINDS
                                  SER_DEF SER_INF SER_RAW SER_ZBUF SER_GZ SER_FD SER_BAD).
  #[local] Abbreviation SVAL := (ser_valS zser_def zser_inf zser_gz zser_fd).

   
  Lemma ser_evalS : forall kind p n (d : DS) s, (forall z ds, p = Some (ZO_def z ds) -> dslp_win13 ds = false) ->
    dtD_serialize TGT kind p n d s = Monad.mret (SVAL d p n, d) s.
  Proof using .
    intros kind p n d s NW. cbn [dtD_serialize zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_serS.
    destruct p as [[bs|bs|z ds|z st|g|fd]|]; cbn [ser_valS]; try reflexivity.
    all: rewrite (NW z ds eq_refl); try reflexivity; unfold DslPrimD.tget; rewrite bindD_pure_evalS; reflexivity.
  Qed.

   
  Local Ltac close_noteS ra ED3 :=
    cbv beta; intros [[] ?d3] ?st3 ?ms3 PO;
    destruct PO as (?t0 & ?t1 & ?t2 & ?a0 & ?a1 & ?a2 & ?a3 & ?a4 & ?a5 & ?a6 & ?a7 & ?t3 & ?t4 & ?t5 & ?t6 & ?FR3 & ?fc3 & ?m3 & -> & ?FRM3 & ?MI3 & ?SPR3 & ?PR3 & ED3);
    cbn [snd] in *; rewrite (ret_pc_even ra) by (cbn; lia).

   
  Lemma dinv_after_noteS : forall F (d : DS) b l st m, dinv d -> MINV F (PA_model.vnote_d b l d) st m -> dinv (PA_model.vnote_d b l d).
  Proof using .
    intros F d b l st m DI (c & LA & LBL & _ & _ & WF & _).
    pose proof (PA_model.vnote_d_same b l d) as (EA & EH & ET & EB & EP & EC & ES & EN & EPC & EFE & EL).
    destruct DI as [W L A H0 HB HID]. constructor; [exact WF| rewrite EL, EA; exact L| rewrite EA; exact A| rewrite EH; exact H0| rewrite EH; exact HB| rewrite EB, EN; exact HID].
  Qed.

   
   
   
  Definition slot_postS (F : actxS) (K : spconstS) (s : pslotsS) (sv : svregsS) (m0 : mem) (d0 : DS) (i : Z)
      (r : unit * DS) (st' : PState) (ms' : machine_state) : Prop :=
    exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (slregs (ac_sp F) y1 (wz (ac_gp F)) (wz RATP) y5 y6 y7 (wz (ac_sp F + 672 + 24 * i)) y10 y11 y12 y13 y14 y15 y16 y17 (wz i)
                       (wz S_STR_EMPTY) (wz S_STR_TRUNC) y28 y29 y30 y31) FR' (wz S_SNAP_NEXT) fc' None m' (seg_rom psegsS)
      /\ frm0 fc' /\ MINV F (snd r) st' m' /\ sprivS F s sv m' /\ presS F (winSpS F) m0 m' /\ dconstS K (snd r) /\ dinv (snd r)
      /\ d_out_bytes (snd r) <= d_out_bytes d0 + 239.

  Lemma snap_slotS : forall F K (d : DS) st m s sv (i : Z)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okS F K -> MINV F d st m -> sprivS F s sv m -> dconstS K d -> dinv d -> d_out_bytes d + 239 < 2^63 -> frm0 fc -> 0 <= i < 16 ->
    implM psegsS (snap_slotD ps_so set_so_ps TGT (Z.to_N i) d) st (slot_postS F K s sv m d i)
      (MS (slregs (ac_sp F) x1 (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz (ac_sp F + 672 + 24 * i)) x10 x11 x12 x13 x14 x15 x16 x17 (wz i)
                  (wz S_STR_EMPTY) (wz S_STR_TRUNC) x28 x29 x30 x31) FR (wz S_SNAP_ITER) fc None m (seg_rom psegsS)).
  Proof using LR_FRAME LR_KINDS LR_SER_NOWIN13 LR_VM SER_BAD SER_DEF SER_FD SER_GZ SER_INF SER_RAW SER_ZBUF TW note_sitePS.
    intros until fc. intros SP MI SPR DC DI OB FRM IR.
    pose proof MI as MI0. destruct MI as (c & MC).
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CBk & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof (minv_machineS hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & _).
    pose proof (proj1 SP) as AOK. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold KLink.wz, S_V_OFF, S_TR_FRAME, ARM_STACK_S, S_DS_FRAME in *.
    pose proof SPR as ((scr & SCR0) & BAND & (line & LINE) & SAV).
    pose proof LINE as HLINE. apply line_recast_serS in HLINE.
     
    unfold snap_slotD, handle_at. apply implMD_pure_bind. cbn [fst snd].
    destruct (slot_factsL gz_defrep gz_infrep gz_rhinv gz_whinv librep hp LR_KINDS F d c m (pws c) LA LBL i REL WF LR IR)
      as (kd & p & n & NTH & EKD & HPP & PRG & EN & _ & _ & K0 & KDR).
    rewrite <- EKD. apply implM_prefix.
    eapply (tr_VS_iterS _ (ac_sp F) i kd p n _ _ _ (skipn 20 line) c m FR fc); [lia| unfold S_TR_FRAME; lia| exact V| exact WFC| exact MEMI| exact IR| exact NTH| exact HLINE| |].
    -  
      intros K0'. rewrite K0'. cbn [Z.eqb]. apply evt_done. apply implMD_ret. apply evt_done.
      unfold slot_postS, KLink.wz. do 19 eexists. split; [reflexivity|]. split; [exact FRM|]. split; [exact MI0|]. split; [exact SPR|].
      cbn [fst snd]. split; [apply presS_refl|]. split; [exact DC|]. split; [exact DI| lia].
    -  
      intros KNZ m5 HS5 MU5 WM5 MI5 V5. replace (kd =? 0) with false by (symmetry; apply Z.eqb_neq; exact KNZ). apply evt_done.
      cbn [dtD_serialize].
      set (e := nthN (Z.to_N i) (d_h d) h_empty) in *.
      eapply (implMD_bind_eval _ _ d (SVAL d (h_p e) (h_n e)) d st);
        [apply ser_evalS; intros z ds EZ; exact (LR_SER_NOWIN13 m d (pws c) LA LBL (Z.to_N i) z ds LR EZ)|].
      assert (ST5 : stk psegsS m5 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU5| exact WM5| cbn; lia]).
      assert (MC5 : MemInvSc librep hp F d st m5 c).
      { exact (minvc_step librep hp LR_FRAME LR_VM F d d st m m5 [(ac_sp F + 240, ac_sp F + 260)] c c AOK MC MU5 WM5
                 ltac:(unfold wbelow, S_V_OFF; repeat constructor; cbn; lia) MI5 ST5 V5 REL WF
                 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
                 ltac:(first [reflexivity | apply Z.le_refl])). }
      assert (SPR5 : sprivS F s sv m5).
      { split; [exists scr; eapply rw_cells_transport; [exact SCR0| exact MU5| exact WM5| cbn; lia]|].
        split; [unfold SCONSTS in *; eapply rw_cells_transport; [exact BAND| exact MU5| exact WM5| rewrite const_cellsS_size; unfold S_BAND_OFF; cbn; lia]|].
        split; [eexists; unfold S_S_OFF; apply ser_recast_lineS; exact HS5|].
        eapply rw_cells_transport; [exact SAV| exact MU5| exact WM5| unfold sv_cellsS, saves_cells, S_SAVES_OFF; cbn; lia]. }
      assert (PR5 : presS F (winSpS F) m m5).
      { eapply (presS_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU5| exact WM5| unfold wbelow, S_TR_FRAME; repeat constructor; cbn; lia]. }
      apply implM_prefix.
      eapply evt_cut.
      { eapply (SERC F K d st m5 s sv c i kd p n (skipn 20 line)); [exact SP| exact MC5| exact SPR5| exact DI| exact FRM| exact IR| exact NTH| exact KNZ
          | unfold S_S_OFF; exact HS5| left; reflexivity]. }
      cbv beta. intros ms6 (r & u0 & u1 & u2 & b1' & b2' & b3' & b4' & b5' & b6' & b7' & u3 & u4 & u5 & u6 & FR6 & fc6 & m6 & -> & FRM6 & MI6 & SPR6 & PR6 & CASE).
      fold e in CASE. rewrite <- EN in CASE.
      pose proof MI6 as MI6c. destruct MI6 as (c6 & MC6).
      pose proof MC6 as (LA6 & LBL6 & V6 & REL6 & WF6 & CH6 & SCR6 & HP6 & CB6 & LR6 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI6 & ST6 & _ & _).
      pose proof (minv_machineS hp F K d st m6 c6 LA6 LBL6 SP DC V6 REL6 WF6 CH6 HP6) as (WFC6 & _).
      destruct (slot_factsL gz_defrep gz_infrep gz_rhinv gz_whinv librep hp LR_KINDS F d c6 m6 (pws c6) LA6 LBL6 i REL6 WF6 LR6 IR)
        as (kd6 & p6 & n6 & NTH6 & EKD6 & _ & _ & EN6 & _).
      assert (EK6 : kd6 = kd) by (rewrite EKD6, EKD; reflexivity). rewrite EK6 in NTH6. clear EK6 EKD6.
      rewrite (ret_pc_even S_SNAP_RET) by (unfold S_SNAP_RET; cbn; lia).
      pose proof (udecZ_length i) as LN1. pose proof (udecZ_length (Z.of_N (Z.to_N i))) as LN1'. pose proof (sdecZ_length kd) as LN2.
      rewrite <- EN. destruct (SVAL d (h_p e) n) as [stream|] eqn:SV.
      +  
        destruct CASE as (R0 & _ & rest' & HS6). subst r.
        set (acc := firstn (Z.to_nat 4194304) stream) in *.
        pose proof (KitFacts.fnv_fold_range acc DslBytes.fnv_basis ltac:(unfold DslBytes.fnv_basis; lia)) as FR64.
        assert (LF : zlength acc <= 4194304) by (subst acc; unfold zlength; rewrite length_firstn; lia).
        pose proof (zlength_nonneg' acc) as LF0.
        set (t6 := if zlength stream <=? 4194304 then 0 else 1) in *.
        assert (T6R : t6 = 0 \/ t6 = 1) by (subst t6; destruct (zlength stream <=? 4194304); [left| right]; reflexivity).
        eapply (tr_VS_retS _ (ac_sp F) i 0 kd p6 n6 (DslBytes.fnv64 acc) (zlength acc) t6 rest' c6 m6 FR6 fc6);
          [lia| unfold S_TR_FRAME; lia| exact V6| exact WFC6| exact MEMI6| exact IR| exact NTH6| lia
          | intros _; split; [exact HS6| split; [unfold DslBytes.fnv64 in *; exact FR64| split; [lia| exact T6R]]]
          | intros X; lia |].
        intros _ m7 HS7 MU7 WM7 MI7 V7. apply evt_done.
        destruct (ser_close_factsS (dtD_limits TGT) stream eq_refl) as (SRN & SRH & SRT). rewrite SRN, SRH, SRT. fold acc.
        fold t6. clearbody acc.
        set (h' := ser_hS (DslBytes.fnv64 acc) t6) in *.
        set (gN := N.of_nat (length acc)) in *.
        assert (EG : Z.of_N gN = zlength acc) by (subst gN; rewrite nat_N_Z; unfold zlength; reflexivity).
        assert (HR7 : 0 <= h' < 2^64) by (subst h'; unfold ser_hS; apply Z.mod_pos_bound; lia).
        assert (ST7 : stk psegsS m7 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST6| exact MU7| exact WM7| cbn; lia]).
        assert (MINV7 : MINV F d st m7).
        { exists c6. exact (minvc_step librep hp LR_FRAME LR_VM F d d st m6 m7 [(ac_sp F + 240, ac_sp F + 248)] c6 c6 AOK MC6 MU7 WM7
                              ltac:(unfold wbelow, S_V_OFF; repeat constructor; cbn; lia) MI7 ST7 V7 REL6 WF6
                              eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
                              ltac:(first [reflexivity | apply Z.le_refl])). }
        assert (SPR7 : sprivS F s sv m7).
        { destruct SPR6 as ((scr6 & SC6) & BAND6 & _ & SAV6).
          split; [exists scr6; eapply rw_cells_transport; [exact SC6| exact MU7| exact WM7| cbn; lia]|].
          split; [unfold SCONSTS in *; eapply rw_cells_transport; [exact BAND6| exact MU7| exact WM7| rewrite const_cellsS_size; unfold S_BAND_OFF; cbn; lia]|].
          split; [eexists; unfold S_S_OFF; apply ser_recast_lineS; exact HS7|].
          eapply rw_cells_transport; [exact SAV6| exact MU7| exact WM7| unfold sv_cellsS, saves_cells, S_SAVES_OFF; cbn; lia]. }
        assert (PR7 : presS F (winSpS F) m6 m7).
        { eapply (presS_of_munch F st (LA6 ++ LBL6)); [exact HP6| lia| exact MU7| exact WM7| unfold wbelow, S_TR_FRAME; repeat constructor; cbn; lia]. }
        pose proof (udecZ_length (Z.of_N gN)) as LN5. pose proof (hex16_length h') as LN6.
        subst t6. destruct (zlength stream <=? 4194304) eqn:ZLE; cbn [negb Z.eqb sfx_strS] in h' |- *.
        all: lazymatch goal with |- context [hex16 ?hh ++ ?sx ++ [10]] =>
               pose (sfx := sx); change (hex16 hh ++ sx ++ [10]) with (hex16 hh ++ sfx ++ [10]) end.
        1: pose (sfxw := S_STR_EMPTY). 2: pose (sfxw := S_STR_TRUNC).
        all: assert (LSFX : zlength sfx <= 16) by (subst sfx; cbv; discriminate).
        all: assert (ASFX : Pf_iface.arg_static (Z_to_bv 64 sfxw) (PA_s sfx)) by (subst sfx sfxw; vm_compute; reflexivity).
        all: assert (BSFX : Forall (fun c0 : Z => 0 <= c0 < 256) sfx) by (subst sfx; repeat first [apply bytes_ok_s| apply bytes_ok_nil]).
        all: clearbody sfx.
        all: eapply implM_post_evt.
        1: eapply (NOTE F K d st m7 s sv FMT_snap_slot _ [PA_i (Z.of_N (Z.to_N i)); PA_i kd; PA_lu (Z.of_N gN); PA_lu h'; PA_s sfx] S_FMT_SNAP_SLOT []);
            [ exact SP | exact MINV7 | exact SPR7 | exact DC
            | vm_compute; reflexivity
            | cbn [Pf_iface.args_static Pf_iface.arg_static app]; rewrite !unsigned_lit by lia; rewrite !Z2N.id by lia;
              split; [split; [lia| rewrite !Z.mod_small by lia; reflexivity]| split; [split; [lia| rewrite !Z.mod_small by lia; reflexivity]| split; [split; [lia| rewrite EG; reflexivity]| split; [lia| split; [exact ASFX| exact I]]]]]
            | apply line_snap_slot; lia
            | vm_compute; reflexivity
            | unfold zlength, udecN; rewrite !length_app, LN6; rewrite ?Z2N.id by lia; cbn [length DslBytes.s]; unfold zlength in LSFX; lia
            | unfold udecN; rewrite ?Z2N.id by lia; repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_sdecZ| apply bytes_ok_hex16| exact BSFX| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
            | apply bytes_at_nil; lia | unfold zlength, S_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB | exact FRM6 ].
        2: eapply (NOTE F K d st m7 s sv FMT_snap_slot _ [PA_i (Z.of_N (Z.to_N i)); PA_i kd; PA_lu (Z.of_N gN); PA_lu h'; PA_s sfx] S_FMT_SNAP_SLOT []);
            [ exact SP | exact MINV7 | exact SPR7 | exact DC
            | vm_compute; reflexivity
            | cbn [Pf_iface.args_static Pf_iface.arg_static app]; rewrite !unsigned_lit by lia; rewrite !Z2N.id by lia;
              split; [split; [lia| rewrite !Z.mod_small by lia; reflexivity]| split; [split; [lia| rewrite !Z.mod_small by lia; reflexivity]| split; [split; [lia| rewrite EG; reflexivity]| split; [lia| split; [exact ASFX| exact I]]]]]
            | apply line_snap_slot; lia
            | vm_compute; reflexivity
            | unfold zlength, udecN; rewrite !length_app, LN6; rewrite ?Z2N.id by lia; cbn [length DslBytes.s]; unfold zlength in LSFX; lia
            | unfold udecN; rewrite ?Z2N.id by lia; repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_sdecZ| apply bytes_ok_hex16| exact BSFX| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
            | apply bytes_at_nil; lia | unfold zlength, S_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB | exact FRM6 ].
        all: close_noteS (addr! (AddrPS.f_target_run + 0x568)) ED3.
        all: apply evt_done.
        all: unfold slot_postS, KLink.wz; do 19 eexists; split; [reflexivity|]; split; [exact FRM3|]; split; [exact MI3|]; split; [exact SPR3|].
        all: split; [eapply presS_trans; [exact PR5| eapply presS_trans; [exact PR6| eapply presS_trans; [exact PR7| exact PR3]]]|].
        all: cbn [fst snd]; split; [rewrite ED3; apply dconstS_vnote_d; exact DC|]; split; [rewrite ED3; eapply dinv_after_noteS; [exact DI| rewrite <- ED3; exact MI3]|].
        all: rewrite ED3, vnote_d_out_bytesS; unfold zlength; rewrite length_firstn; lia.
      +  
        subst r.
        eapply (tr_VS_retS _ (ac_sp F) i 1 kd p6 n6 0 0 0 [] c6 m6 FR6 fc6);
          [lia| unfold S_TR_FRAME; lia| exact V6| exact WFC6| exact MEMI6| exact IR| exact NTH6| lia| intros X; lia| | intros X; lia].
        intros _. apply evt_done.
        eapply implM_post_evt.
        { eapply (NOTE F K d st m6 s sv FMT_snap_slot_noser _ [PA_i (Z.of_N (Z.to_N i)); PA_i kd] S_FMT_SNAP_SLOT_NONE []);
            [ exact SP | exact MI6c | exact SPR6 | exact DC
            | vm_compute; reflexivity
            | cbn [Pf_iface.args_static Pf_iface.arg_static app]; rewrite !unsigned_lit by lia; rewrite !Z2N.id by lia;
              split; [split; [lia| rewrite !Z.mod_small by lia; reflexivity]| split; [split; [lia| rewrite !Z.mod_small by lia; reflexivity]| exact I]]
            | apply line_snap_slot_noser; lia
            | vm_compute; reflexivity
            | unfold zlength, udecN; rewrite !length_app; rewrite ?Z2N.id by lia; cbn [length DslBytes.s]; lia
            | unfold udecN; rewrite ?Z2N.id by lia; repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_sdecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
            | apply bytes_at_nil; lia | unfold zlength, S_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB | exact FRM6 ]. }
        close_noteS (addr! (AddrPS.f_target_run + 0x524)) ED3.
        eapply tr_N_stubS. apply evt_done.
        unfold slot_postS, KLink.wz. do 19 eexists. split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|].
        split; [eapply presS_trans; [exact PR5| eapply presS_trans; [exact PR6| exact PR3]]|].
        cbn [fst snd]. split; [rewrite ED3; apply dconstS_vnote_d; exact DC|]. split; [rewrite ED3; eapply dinv_after_noteS; [exact DI| rewrite <- ED3; exact MI3]|].
        rewrite ED3, vnote_d_out_bytesS. unfold zlength. rewrite length_firstn. lia.
  Qed.

   
   
   
  Definition loop_postS (F : actxS) (s : pslotsS) (sv : svregsS) (m0 : mem) (r : list unit * DS) (st' : PState) (ms' : machine_state) : Prop :=
    exists (y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y20 y25 y26 y28 y29 y30 y31 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (lregsS F y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y20 y25 y26 y28 y29 y30 y31) FR' (wz S_JOIN) fc' None m' (seg_rom psegsS)
      /\ frm0 fc' /\ MINV F (snd r) st' m' /\ sprivS F s sv m' /\ presS F (winSpS F) m0 m'.

  Lemma snap_loopS : forall cnt F K sv m0 (i : Z) acc (d : DS) st s
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : mem),
    spctx_okS F K -> (1 <= cnt)%nat -> Z.of_nat cnt + i = 16 -> 0 <= i ->
    frm0 fc -> MINV F d st m -> sprivS F s sv m -> presS F (winSpS F) m0 m -> dinv d -> dconstS K d ->
    d_out_bytes d + 239 * Z.of_nat cnt < 2^63 ->
    implM psegsS (mrep_aux cnt (Z.to_N i) (snap_slotD ps_so set_so_ps TGT) acc d) st (loop_postS F s sv m0)
      (MS (slregs (ac_sp F) x1 (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz (ac_sp F + 672 + 24 * i)) x10 x11 x12 x13 x14 x15 x16 x17 (wz i)
                  (wz S_STR_EMPTY) (wz S_STR_TRUNC) x28 x29 x30 x31) FR (wz S_SNAP_ITER) fc None m (seg_rom psegsS)).
  Proof using LR_FRAME LR_KINDS LR_SER_NOWIN13 LR_VM SER_BAD SER_DEF SER_FD SER_GZ SER_INF SER_RAW SER_ZBUF TW note_sitePS.
    induction cnt as [|cnt IH]; intros F K sv m0 i acc d st s x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 FR fc m
      SP Hcnt Hsum Hi FRM MI SPR PR DI DC OB; [lia|].
    pose proof (proj1 SP) as AOK. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    pose proof MI as (c & LA & LBL & V & REL & WF & CH & SCR & HP & _).
    pose proof (minv_machineS hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & _).
    cbn [mrep_aux]. eapply implMD_bind.
    - eapply (snap_slotS F K d st m s sv i); try eassumption; lia.
    - intros [] d1 st1 ms1 (y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & FR' & fc' & m' & -> & FRM1 & MI1 & SPR1 & PR1 & DC1 & DI1 & OB1).
      cbn [fst snd] in *. unfold KLink.wz in *.
      apply implM_prefix. eapply (tr_VS_nextS _ (ac_sp F) i); [lia| unfold S_TR_FRAME, ARM_STACK_S, S_DS_FRAME in *; lia| lia|].
      replace (N.succ (Z.to_N i)) with (Z.to_N (i + 1)) by lia.
      destruct cnt as [|cnt'].
      +  
        replace (i + 1 <? 16) with false by (symmetry; apply Z.ltb_ge; lia). cbn [mrep_aux].
        apply evt_done. apply implMD_ret. apply evt_done.
        unfold loop_postS, lregsS, KLink.wz. do 23 eexists. split; [reflexivity|]. split; [exact FRM1|]. split; [exact MI1|]. split; [exact SPR1|].
        eapply presS_trans; [exact PR| exact PR1].
      + replace (i + 1 <? 16) with true by (symmetry; apply Z.ltb_lt; lia).
        apply evt_done.
        eapply (IH F K sv m0 (i + 1)); try eassumption; try lia.
        eapply presS_trans; [exact PR| exact PR1].
  Qed.

   
   
   
  Lemma V_snap_proofS : V_snap_stmtS zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using LR_FRAME LR_KINDS LR_SER_NOWIN13 LR_VM SER_BAD SER_DEF SER_FD SER_GZ SER_INF SER_RAW SER_ZBUF TW note_sitePS.
    unfold V_snap_stmtS. intros F K d st m s sv x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 FR fc
      SP MI SPR SINV DC DI AR FRM.
    pose proof MI as MI0. destruct MI as (c & MC).
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CBk & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof (minv_machineS hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & _).
    pose proof (proj1 SP) as AOK. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & HS & Erest).
    pose proof (vw_out_bytes _ WF) as ROB. pose proof (vw_digest _ WF) as RDG. pose proof (vw_steps _ WF) as RS1. pose proof (vw_n_ok _ WF) as RS2.
    pose proof (vw_n_liberr _ WF) as RS3. pose proof (vw_n_skip _ WF) as RS4. pose proof (vw_last_rc _ WF) as RS5.
    pose proof (vw_budget _ WF) as RS6. pose proof (vw_step_max _ WF) as RS7.
    unfold aroom in AR. destruct AR as (AR1 & AR2 & AR3).
    unfold lregsS, KLink.wz, S_V_OFF, S_TR_FRAME, ARM_STACK_S, S_DS_FRAME in *.
    pose proof SPR as ((scr & SCR0) & BAND & (line & LINE) & SAV).
    destruct (scr_recastS m (ac_sp F) scr SCR0) as (z0 & scr' & SCR').
     
    unfold dsl_snapD. apply implM_getD.
    apply implM_prefix.
    eapply (tr_VS_headS _ (ac_sp F) c z0 scr' m FR fc); [lia| unfold S_TR_FRAME; lia| exact V| exact WFC| exact MEMI| exact SCR'|].
    intros m2 MU2 WM2 MI2 SCR2 V2. apply evt_done.
    eapply implMD_bind.
    {
      assert (ST2 : stk psegsS m2 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU2| exact WM2| cbn; lia]).
      assert (MINV2 : MINV F d st m2).
      { exists c. exact (minvc_step librep hp LR_FRAME LR_VM F d d st m m2 [(ac_sp F, ac_sp F + 8)] c c AOK MC MU2 WM2
                          ltac:(unfold wbelow, S_V_OFF; repeat constructor; cbn; lia) MI2 ST2 V2 REL WF
                          eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
                          ltac:(first [reflexivity | apply Z.le_refl])). }
      assert (SPR2 : sprivS F s sv m2).
      { split; [eexists; apply scr1_recastS; exact SCR2|].
        split; [unfold SCONSTS in *; eapply rw_cells_transport; [exact BAND| exact MU2| exact WM2| rewrite const_cellsS_size; unfold S_BAND_OFF; cbn; lia]|].
        split; [exists line; eapply rw_cells_transport; [exact LINE| exact MU2| exact WM2| unfold S_S_OFF; cbn; lia]|].
        eapply rw_cells_transport; [exact SAV| exact MU2| exact WM2| unfold sv_cellsS, saves_cells, S_SAVES_OFF; cbn; lia]. }
      pose proof (count_live_relS hp (d_h d) (mv_h c) HS) as EGL.
      set (gL := count_live (d_h d)) in *.
      pose proof (live_cnt_range 0 (mv_h c)) as GR. rewrite (wf_h_len c WFC) in GR. unfold NHANDLES in GR. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in GR.
      rewrite <- EGL in *.
      pose proof (rw1_bytes_atS m2 (ac_sp F) _ _ SCR2) as BB1.
      pose proof (hex16_length (d_digest d)) as LN1. pose proof (udecZ_length (d_steps d)) as LN2. pose proof (udecZ_length (d_n_ok d)) as LN3.
      pose proof (udecZ_length (d_n_liberr d)) as LN4. pose proof (udecZ_length (d_n_skip d)) as LN5. pose proof (sdecZ_length (d_last_rc d)) as LN6. pose proof (udecZ_length (Z.of_N gL)) as LN7.
      assert (OB0 : d_out_bytes d + 239 < 2^63) by lia.
      rewrite E24, E12, E13, E14, E15, E17.
      eapply (NOTE F K d st m2 s sv FMT_snap_digest _ [PA_lu (d_digest d); PA_lu (d_steps d); PA_lu (d_n_ok d); PA_lu (d_n_liberr d); PA_lu (d_n_skip d); PA_i (d_last_rc d); PA_u (Z.of_N gL)]
                S_FMT_SNAP [Z_to_bv 64 (Z.of_N gL)]).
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
      - unfold zlength, S_BAND_OFF; cbn [length Z.of_nat]; lia.
      - exact OB0.
      - exact FRM. }
     
    cbv beta. intros [] d1 st1 ms1 PO.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3 & -> & FRM3 & MI3 & SPR3 & PR3 & ED3).
    cbn [snd] in *. rewrite (ret_pc_even (addr! (AddrPS.f_target_run + 0x4dc))) by (cbn; lia).
    assert (DC1 : dconstS K d1) by (rewrite ED3; apply dconstS_vnote_d; exact DC).
    assert (DI1 : dinv d1) by (rewrite ED3; eapply dinv_after_noteS; [exact DI| rewrite <- ED3; exact MI3]).
    assert (OB1 : d_out_bytes d1 + 239 * 16 < 2^63) by (rewrite ED3, vnote_d_out_bytesS; unfold zlength; rewrite length_firstn; lia).
    eapply implMD_bind.
    { apply implM_prefix. eapply tr_VS_initS. apply evt_done.
      unfold mrep. change (N.to_nat (DSL_HANDLES (dtD_limits TGT))) with 16%nat. change 0%N with (Z.to_N 0).
      replace (ac_sp F + 672) with (ac_sp F + 672 + 24 * 0) by lia.
      assert (PR03 : presS F (winSpS F) m m3).
      { eapply presS_trans; [| exact PR3].
        eapply (presS_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU2| exact WM2| unfold wbelow, S_TR_FRAME; repeat constructor; cbn; lia]. }
      eapply (snap_loopS 16 F K sv m 0 [] d1 st1 s); try eassumption; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; try lia. }
    cbv beta. intros l d2 st2 ms2 (y1 & y5 & y6 & y7 & y8 & y10 & y11 & y12 & y13 & y14 & y15 & y16' & y17 & y20 & y25 & y26 & y28 & y29 & y30 & y31 & FR4 & fc4 & m4 & -> & FRM4 & MI4 & SPR4 & PR4).
    cbn [snd] in *. apply implMD_ret. apply evt_done.
    unfold vpostS. do 23 eexists. split; [reflexivity|]. split; [exact FRM4|]. split; [exact MI4|]. split; [exact SPR4|].
    exact PR4.
  Qed.

   
  Theorem S_V2_SUB0_proof : V_snap_stmtS zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using LR_FRAME LR_KINDS LR_SER_NOWIN13 LR_VM SER_BAD SER_DEF SER_FD SER_GZ SER_INF SER_RAW SER_ZBUF TW note_sitePS. exact V_snap_proofS. Qed.
End FrVsnapS.
