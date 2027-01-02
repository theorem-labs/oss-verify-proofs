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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface AllocationControlWalk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep VmCells DslMonad DslPrimD DslRunD DslRunDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame ArmStmtSU SUSpInv SerBadSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 U_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import note_siteGSU note_sitePSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_tr_V SU_Vchk_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_V4_SUB14_walk SU_V4_SUB14_proof SU_ser_callS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_V6_SUB6_walk.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
Lemma ZN_eqbOU : forall (a : Z) (g : N), 0 <= a -> (Z.to_N a =? g)%N = (a =? Z.of_N g).
Proof.
  intros a g Ha. destruct (Z.eqb_spec a (Z.of_N g)) as [E|NE].
  - apply N.eqb_eq. lia.
  - apply N.eqb_neq. lia.
Qed.

 
Lemma ser_recast_lineO : forall m A h n t rest, rw_cells psegsUS m A (ser_cells h n t rest) ->
  rw_cells psegsUS m A [CB 240 (le8 (Z_to_bv 64 h) ++ le8 (Z_to_bv 64 n) ++ le4 (Z_to_bv 64 t) ++ rest)].
Proof.
  intros m A h n t rest H.
  assert (L : length rest = 220%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  eapply rw_cells_recast; [exact H| | | reflexivity].
  - cbn [cells_wf cell_wf]. rewrite !length_app, !length_le8, length_le4, L. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes ser_cells]. rewrite !app_nil_r, <- ?app_assoc. reflexivity.
Qed.

 
Lemma bindD_pure_evalO : forall {A B} (h : DS -> A * DS) (f : A -> MDP B) d s,
  bindD (pureD h) f d s = f (fst (h d)) (snd (h d)) s.
Proof. intros A B h f d s. unfold bindD, pureD. rewrite Monad.mbind_mret. destruct (h d); reflexivity. Qed.

 
Lemma ser_close_factsO : forall L (stream : list Z), DSL_SER_MAX L = 4194304%N ->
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

 
Lemma obj_scr_ofSU : forall m A (scr : list byte), rw_cells psegsUS m A [CB 64 scr] ->
  exists (z0 z8 : Z) (scr' : list byte) (z48 z56 : Z), rw_cells psegsUS m A (obj_scrU z0 z8 scr' z48 z56).
Proof.
  intros m A scr H.
  assert (L : length scr = 64%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  assert (E : forall l : list byte, length l = 64%nat ->
                firstn 8 l ++ firstn 8 (skipn 8 l) ++ firstn 32 (skipn 16 l) ++ firstn 8 (skipn 48 l) ++ firstn 8 (skipn 56 l) = l).
  { intros l Ll.
    replace (firstn 8 (skipn 56 l)) with (skipn 56 l) by (symmetry; apply firstn_all2; rewrite length_skipn; lia).
    replace (skipn 56 l) with (skipn 8 (skipn 48 l)) by (rewrite skipn_skipn; reflexivity).
    rewrite (firstn_skipn 8 (skipn 48 l)).
    replace (skipn 48 l) with (skipn 32 (skipn 16 l)) by (rewrite skipn_skipn; reflexivity).
    rewrite (firstn_skipn 32 (skipn 16 l)).
    replace (skipn 16 l) with (skipn 8 (skipn 8 l)) by (rewrite skipn_skipn; reflexivity).
    rewrite (firstn_skipn 8 (skipn 8 l)). apply firstn_skipn. }
  exists (zjunk (firstn 8 scr)), (zjunk (firstn 8 (skipn 8 scr))), (firstn 32 (skipn 16 scr)),
         (zjunk (firstn 8 (skipn 48 scr))), (zjunk (firstn 8 (skipn 56 scr))).
  unfold obj_scrU. eapply rw_cells_recast; [exact H| | | reflexivity].
  - cbn [cells_wf cell_wf]. rewrite length_firstn, length_skipn, L. repeat split.
  - change (cells_bytes [C8 (Z_to_bv 64 ?a); C8 (Z_to_bv 64 ?b); CB 32 ?s; C8 (Z_to_bv 64 ?c); C8 (Z_to_bv 64 ?e)])
      with (cells_bytes [C8 (Z_to_bv 64 a)] ++ cells_bytes [C8 (Z_to_bv 64 b)] ++ s ++ cells_bytes [C8 (Z_to_bv 64 c)]
            ++ cells_bytes [C8 (Z_to_bv 64 e)]).
    rewrite !junk8_C8 by (rewrite ?length_firstn, ?length_skipn; lia).
    cbn [cells_bytes cbytes]. rewrite ?app_nil_r.
    first [apply E; exact L| symmetry; apply E; exact L].
Qed.

Lemma obj_scr_cbSU : forall m A z0 z8 scr z48 z56, rw_cells psegsUS m A (obj_scrU z0 z8 scr z48 z56) ->
  exists scr' : list byte, rw_cells psegsUS m A [CB 64 scr'].
Proof.
  intros m A z0 z8 scr z48 z56 H. unfold obj_scrU in H.
  assert (L : length scr = 32%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  exists (le8 (Z_to_bv 64 z0) ++ le8 (Z_to_bv 64 z8) ++ scr ++ le8 (Z_to_bv 64 z48) ++ le8 (Z_to_bv 64 z56)).
  eapply rw_cells_recast; [exact H| | | reflexivity].
  - cbn [cells_wf cell_wf]. rewrite !length_app, !length_le8, L. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r, <- ?app_assoc. reflexivity.
Qed.

 
Lemma obj_scr_bytes_atSU : forall m A z0 z8 scr z48 z56, rw_cells psegsUS m A (obj_scrU z0 z8 scr z48 z56) ->
  bytes_at psegsUS m A (u64s [Z_to_bv 64 z0; Z_to_bv 64 z8]).
Proof.
  intros m A z0 z8 scr z48 z56 H. pose proof (rw_cells_bytes_at _ _ _ _ H) as B. unfold obj_scrU in B. cbn [cells_bytes cbytes] in B.
  apply (proj1 (proj1 (bytes_at_app psegsUS m A (u64s [Z_to_bv 64 z0; Z_to_bv 64 z8])
                         (scr ++ le8 (Z_to_bv 64 z48) ++ le8 (Z_to_bv 64 z56) ++ []))
                ltac:(cbn [u64s]; rewrite <- ?app_assoc; cbn [app]; exact B))).
Qed.

Section FrVobjSU.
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
  #[local] Abbreviation CHKMID := (chk_midSU librep hp).
  #[local] Abbreviation FIN := (chk_finishSU librep hp LR_FRAME LR_VM).

   
  Lemma ser_evalOU : forall kind p n (d : DS) s, (forall z ds, p = Some (ZO_def z ds) -> dslp_win13 ds = false) ->
    dtD_serialize TGT kind p n d s = Monad.mret (SVAL d p n, d) s.
  Proof using .
    intros kind p n d s NW. cbn [dtD_serialize zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_serS.
    destruct p as [[bs|bs|z ds|z st|g|fd]|]; cbn [ser_valSU]; try reflexivity.
    all: rewrite (NW z ds eq_refl); try reflexivity; unfold DslPrimD.tget; rewrite bindD_pure_evalO; reflexivity.
  Qed.

   
  Local Ltac close_midO ra ED3 :=
    cbv beta; intros [] ?d3 ?st3 ?ms3 PO;
    destruct PO as (?t0 & ?t1 & ?t2 & ?a0 & ?a1 & ?a2 & ?a3 & ?a4 & ?a5 & ?a6 & ?a7 & ?t3 & ?t4 & ?t5 & ?t6 & ?FR3 & ?fc3 & ?m3 & -> & ?FRM3 & ?MI3 & ?SPR3 & ?PR3 & ED3);
    cbn [snd] in *;
    rewrite (ret_pc_even ra) by (unfold SU_R_SHORT, SU_OBJ_KIND_RA, SU_OBJ_UNSUP_RA, SU_OBJ_END, SU_FAIL_TAIL; cbn; lia);
    apply implMD_ret.

  

  Lemma obj_advSU : forall F K (d : DS) st m m' s sv c pc' (line' : list byte) z0 z8 sc z48 z56,
    spctx_okSU F K -> sprivSU F s sv m -> MemInvSUc librep hp F d st m c -> d_pc d <= pc' <= d_fe d ->
    VAT psegsUS m' (ac_sp F + 432) (set_pc c pc') ->
    munch [(ac_sp F + 432 + 16, ac_sp F + 432 + 24); (ac_sp F - 32, ac_sp F); (ac_sp F + 48, ac_sp F + 64); (ac_sp F + 192, ac_sp F + 212)] m m' ->
    wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' (ac_lo F) (ac_sp F) ->
    rw_cells psegsUS m' (ac_sp F) (obj_scrU z0 z8 sc z48 z56) -> rw_cells psegsUS m' (ac_sp F + 192) [CB 240 line'] ->
    MemInvSUc librep hp F (sd_pc d pc') st m' (set_pc c pc') /\ sprivSU F s sv m' /\ presSU F (winSpSU F) m m' /\ vm_wf (sd_pc d pc').
  Proof using LR_FRAME LR_VM.
    intros F K d st m m' s sv c pc' line' z0 z8 sc z48 z56 SP SPR MC PCR V' MU WM MI' ST' SCR' LN'.
    pose proof (proj1 SP) as AOK. pose proof AOK as (A16 & ALO & ASTK & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in *.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCo & HP & _).
    assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) (sd_pc d pc') (set_pc c pc')).
    { pose proof REL as RL. unfold vm_rel, set_pc in RL |- *. dvcbn_in RL. dvcbn.
      repeat match type of RL with _ /\ _ => destruct RL as [? RL] end. repeat split; try assumption; try reflexivity; try congruence. }
    assert (WF2 : vm_wf (sd_pc d pc')) by (destruct WF; constructor; dvcbn; try assumption; lia).
    assert (WB : wbelow [(ac_sp F + 432 + 16, ac_sp F + 432 + 24); (ac_sp F - 32, ac_sp F); (ac_sp F + 48, ac_sp F + 64); (ac_sp F + 192, ac_sp F + 212)]
                        (ac_lo F) (ac_sp F + SU_V_OFF + 648)) by (unfold wbelow, SU_V_OFF; repeat constructor; cbn; lia).
    split; [| split; [| split; [| exact WF2]]].
    - eapply (minvc_step librep hp LR_FRAME LR_VM F d (sd_pc d pc') st m m'
                [(ac_sp F + 432 + 16, ac_sp F + 432 + 24); (ac_sp F - 32, ac_sp F); (ac_sp F + 48, ac_sp F + 64); (ac_sp F + 192, ac_sp F + 212)]
                c (set_pc c pc'));
        try first [exact AOK| exact MC| exact MU| exact WM| exact WB| exact MI'| exact ST'| exact V'| exact REL2| exact WF2]; dvcbn; first [reflexivity | apply Z.le_refl].
    - destruct SPR as (_ & BAND & _ & SAV).
      split; [destruct (obj_scr_cbSU _ _ _ _ _ _ _ SCR') as (scr2 & SC2); exists scr2; exact SC2|].
      split; [unfold SUCONSTS in *; eapply rw_cells_transport; [exact BAND| exact MU| exact WM| rewrite const_cellsSU_size; unfold SU_BAND_OFF; cbn; lia]|].
      split; [exists line'; unfold SU_S_OFF; exact LN'|].
      eapply rw_cells_transport; [exact SAV| exact MU| exact WM| unfold sv_cellsSU, saves_cells, SU_SAVES_OFF; cbn; lia].
    - eapply (presSU_of_munch F st (LA ++ LBL) m m'
                [(ac_sp F + 432 + 16, ac_sp F + 432 + 24); (ac_sp F - 32, ac_sp F); (ac_sp F + 48, ac_sp F + 64); (ac_sp F + 192, ac_sp F + 212)]);
        [exact HP| lia| exact MU| exact WM| unfold wbelow, SU_TR_FRAME; repeat constructor; cbn; lia].
  Qed.

  

  Lemma chk_mid_retOU : forall F s sv rep m0 (ok : bool) (d3 : DS) st3
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word) (FR3 : bvmap 5 word) (fc3 : bv 32) (m3 : mem),
    frm0 fc3 -> MINV F d3 st3 m3 -> sprivSU F s sv m3 -> presSU F (winSpSU F) m0 m3 -> d_n_fail d3 + 2 < 2^63 ->
    CHKMID F s sv rep m0 (ok, d3) st3
      (MS (slregsSU (ac_sp F) rep x1 (wz (ac_gp F)) (wz RATP) x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
          FR3 (Z_to_bv 64 (if ok then SU_JOIN else SU_FAIL_TAIL)) fc3 None m3 (seg_rom psegsUS)).
  Proof using .
    intros F s sv rep m0 ok d3 st3 x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 FR3 fc3 m3 FRM3 MI3 SPR3 PR3 NF3.
    unfold chk_midSU, lregsSU. exists x1, x5, x6, x7, x10, x11, x12, x13, x14, x15, x16, x17, x20, x25, x27, x28, x29, x30, x31, FR3, fc3, m3.
    split; [reflexivity|]. cbn [fst snd].
    split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|]. split; [exact PR3| exact NF3].
  Qed.

   
   
   
  Lemma V_obj_proofSU : V_check_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 6.
  Proof using LR_FRAME LR_KINDS LR_SER_NOWIN13 LR_VM SER_BAD SER_DEF SER_FD SER_GZ SER_INF SER_RAW SER_ZBUF TW note_sitePSU.
    unfold V_check_stmtSU. intros F K d st m s sv rep x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 FR fc
      SP MI SPR SINV DC DI AR FRM PC1 SUB.
    pose proof MI as MI0. destruct MI as (c & MC).
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCo & HP & CBk & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & G23).
    pose proof (minv_machineSU hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (proj1 SP) as AOK. pose proof AOK as (A16 & ALO & ASTK & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_out_bytes _ WF) as ROB.
    unfold aroom in AR. destruct AR as (AR1 & AR2 & AR3).
    pose proof (rd_ok_entrySU hp F d m c S4 S5 S6 S3 B1 B5 B6 B3 B2 ltac:(unfold SU_V_OFF in V; exact V) REL WF WFC MEMI PAY ST) as RD.
    pose proof SPR as ((scr & SCR0) & BAND & (line & LINE) & SAV).
    destruct (obj_scr_ofSU _ _ _ SCR0) as (z0 & z8 & scr1 & z48 & z56 & OSC).
    unfold SU_S_OFF in LINE.
    unfold lregsSU, slregsSU, KLink.wz, SU_V_OFF, SU_TR_FRAME in *.
    eapply (implMD_bind _ _ _ _ _ (fun r st' ms' => CHKMID F s sv rep m r st' ms' /\ dconstSU K (snd r)));
      [| intros ok d3 st3 ms3 [H3 DC3]; exact (FIN F K s sv rep m ok d3 st3 ms3 SP DC3 H3)].
    unfold vop_checkD. apply implMD_pure_bind. cbn [fst snd].
    unfold DSL_VOP_DIGEST, DSL_VOP_COUNT, DSL_VOP_LAST, DSL_VOP_LIVE, DSL_VOP_SLOT, DSL_VOP_OBJ. cbn [Z.eqb Pos.eqb].
    apply implM_prefix'. change (SU_V_ENTRY 6) with SU_V_OBJ.
    set (payload := to_bytes (d_prog d)) in *.
    set (slot := zbyte_at payload (mv_pc c)). set (kind := zbyte_at payload (mv_pc c + 1)).
    set (want_n := u32_at4SU payload (mv_pc c + 2)).
    set (wlo := u32_at4SU payload (mv_pc c + 6)). set (whi := u32_at4SU payload (mv_pc c + 10)).
    set (want_h := wlo + 4294967296 * whi).
    assert (SLOT : znth (d_prog d) (d_pc d) = slot) by (subst slot payload; rewrite E3; symmetry; apply zbyte_at_to_bytes; [exact (vw_prog _ WF)| lia]).
    assert (KIND : znth (d_prog d) (d_pc d + 1) = kind) by (subst kind payload; rewrite E3; symmetry; apply zbyte_at_to_bytes; [exact (vw_prog _ WF)| lia]).
    pose proof (zbyte_at_range payload (mv_pc c)) as SR. fold slot in SR.
    pose proof (zbyte_at_range payload (mv_pc c + 1)) as KR. fold kind in KR.
    pose proof (u32_at4SU_range payload (mv_pc c + 2)) as WNR. fold want_n in WNR.
    pose proof (u32_at4SU_range payload (mv_pc c + 6)) as WLR. fold wlo in WLR.
    pose proof (u32_at4SU_range payload (mv_pc c + 10)) as WHiR. fold whi in WHiR.
    assert (WHR : 0 <= want_h < 2^64) by (subst want_h; lia).
     
    assert (READS : forall {B} (k : Z -> Z -> Z -> Z -> MDP B) st0 Q ms, d_pc d + 14 <= d_fe d ->
              implM psegsUS (k slot kind want_n want_h (sd_pc d (d_pc d + 14))) st0 Q ms ->
              implM psegsUS ((slot <- dsl_u8 ;; kind <- dsl_u8 ;; want_n <- dsl_u32 ;; want_h <- dsl_u64 ;; k slot kind want_n want_h) d) st0 Q ms).
    { intros B k st0 Q ms GE H.
      eapply (implMD_bind_eval _ _ d slot (sd_pc d (d_pc d + 1)) st0).
      { rewrite dsl_u8_evalU. unfold u8DU. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). rewrite SLOT. reflexivity. }
      eapply (implMD_bind_eval _ _ (sd_pc d (d_pc d + 1)) kind (sd_pc d (d_pc d + 2)) st0).
      { rewrite dsl_u8_evalU. unfold u8DU. rewrite d_fe_sd_pcU, d_pc_sd_pcU, d_prog_sd_pcU, sd_pc_sd_pcU.
        replace (d_fe d <=? d_pc d + 1) with false by (symmetry; apply Z.leb_gt; lia). rewrite KIND. replace (d_pc d + 1 + 1) with (d_pc d + 2) by lia. reflexivity. }
      eapply (implMD_bind_eval _ _ (sd_pc d (d_pc d + 2)) want_n (sd_pc d (d_pc d + 6)) st0).
      { rewrite dsl_u32_evalU, (u32DU_in (sd_pc d (d_pc d + 2))) by (rewrite ?d_prog_sd_pcU, ?d_pc_sd_pcU, ?d_fe_sd_pcU; first [exact (vw_prog _ WF)| lia]).
        rewrite d_prog_sd_pcU, d_pc_sd_pcU, sd_pc_sd_pcU.
        replace (d_pc d + 2 + 4) with (d_pc d + 6) by lia. subst want_n payload. rewrite E3. reflexivity. }
      eapply (implMD_bind_eval _ _ (sd_pc d (d_pc d + 6)) want_h (sd_pc d (d_pc d + 14)) st0).
      { rewrite dsl_u64_evalU, (u64DU_in (sd_pc d (d_pc d + 6))) by (rewrite ?d_prog_sd_pcU, ?d_pc_sd_pcU, ?d_fe_sd_pcU; first [exact (vw_prog _ WF)| lia]).
        rewrite d_prog_sd_pcU, d_pc_sd_pcU, sd_pc_sd_pcU.
        replace (d_pc d + 6 + 8) with (d_pc d + 14) by lia. replace (d_pc d + 6 + 4) with (d_pc d + 10) by lia.
        subst want_h wlo whi payload. rewrite E3. reflexivity. }
      exact H. }
    eapply (tr_S6aSU _ (ac_sp F) rep (ac_lo F) c payload line z0 z8 z48 z56 scr1 m FR fc);
      [lia| lia| unfold SU_TR_FRAME; lia| rewrite E1, E2; unfold zlength in *; lia| exact RD| exact LINE| exact OSC| | |];
      fold slot kind want_n wlo whi.
    -  
      intros LT. rewrite E5, E3 in LT.
      replace (14 <=? Z.to_N (d_fe d - d_pc d))%N with false by (symmetry; apply N.leb_gt; lia). cbn [negb].
      apply evt_done.
      assert (OB : d_out_bytes d + 239 < 2^63) by lia.
      eapply implMD_bind.
      { eapply (NOTE F K d st m s sv FMT_expect_obj_short _ [] SU_FMT_OBJ_SHORT []);
          [ exact SP | exact MI0 | exact SPR | exact DC | note_sideSU line_expect_obj_short .. | exact OB | exact FRM ]. }
      close_midO SU_R_SHORT ED3.
      eapply tr_F_stubSU. apply evt_done.
      split; [| rewrite ED3; apply dconstSU_vnote_d; exact DC].
      do 22 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eassumption|]. cbn [fst snd]. rewrite ED3, vnote_d_n_failSU. lia.
    -  
      intros m' fmt ra y13 y14 kd p n GE CASES RD' HL' SCR' MU' WM'. rewrite E5, E3 in GE.
      replace (14 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done. apply READS; [lia|]. cbv beta.
      destruct RD' as (V' & _ & MI' & _ & _ & ST').
      assert (MU2 : munch [(ac_sp F + 432 + 16, ac_sp F + 432 + 24); (ac_sp F - 32, ac_sp F); (ac_sp F + 48, ac_sp F + 64); (ac_sp F + 192, ac_sp F + 212)] m m')
        by (eapply munch_weaken; [| exact MU']; unfold sub_fp; intros x (H1 & H2 & H3 & _ & _); exact (conj H1 (conj H2 (conj H3 I)))).
      destruct (obj_advSU F K d st m m' s sv c (d_pc d + 14) line _ _ _ _ _ SP SPR MC ltac:(lia) ltac:(rewrite <- E3; exact V') MU2 WM' MI' ST' SCR' HL')
        as (MC2 & SPR2 & PR2 & WF2).
      assert (MINV2 : MINV F (sd_pc d (d_pc d + 14)) st m') by (eexists; exact MC2).
      assert (DC2 : dconstSU K (sd_pc d (d_pc d + 14))) by exact DC.
      assert (OB2 : d_out_bytes (sd_pc d (d_pc d + 14)) + 239 < 2^63) by (dvcbn; lia).
      assert (EH : d_h (sd_pc d (d_pc d + 14)) = d_h d) by (dvcbn; reflexivity).
      pose proof (udecZ_lengthU slot) as LN1. pose proof (udecZ_lengthU kind) as LN2.
      change (Z.of_N (DSL_HANDLES (dtD_limits TGT))) with 16.
      destruct CASES as [(SG & -> & ->) | [(SL & NTH & KD0 & -> & ->) | (SL & NTH & KDN & KDK & -> & -> & -> & ->)]].
      +  
        replace (16 <=? slot) with true by (symmetry; apply Z.leb_le; lia).
        eapply implMD_bind.
        { eapply (NOTE F K (sd_pc d (d_pc d + 14)) st m' s sv FMT_expect_obj_range _ [PA_u slot] SU_FMT_OBJ_RANGE []);
            [ exact SP | exact MINV2 | exact SPR2 | exact DC2
            | vm_compute; reflexivity
            | cbn [Pf_iface.args_static Pf_iface.arg_static app]; rewrite !unsigned_lit by lia; split; [split; [lia| apply Z.mod_small; lia]| exact I]
            | apply line_expect_obj_range; lia
            | vm_compute; reflexivity
            | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
            | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
            | apply bytes_at_nil; lia | unfold zlength, SU_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
        close_midO SU_FAIL_TAIL ED3.
        apply evt_done.
        split; [| rewrite ED3; apply dconstSU_vnote_d; exact DC2].
        do 22 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
        split; [eapply presSU_trans; [exact PR2| eassumption]|]. cbn [fst snd]. rewrite ED3, vnote_d_n_failSU. dvcbn. lia.
      +  
        replace (16 <=? slot) with false by (symmetry; apply Z.leb_gt; lia).
        unfold handle_at. apply implMD_pure_bind. cbn [fst snd]. rewrite EH.
        destruct (slot_factsLSU gz_defrep gz_infrep gz_rhinv gz_whinv librep hp LR_KINDS F d c m (pws c) LA LBL slot REL WF LR ltac:(lia))
          as (kd' & p' & n' & NTH' & EKD & _).
        rewrite NTH in NTH'. symmetry in NTH'. injection NTH' as En Ep Ek. subst kd' p' n'. rewrite <- EKD, KD0. cbn [Z.eqb].
        eapply implMD_bind.
        { eapply (NOTE F K (sd_pc d (d_pc d + 14)) st m' s sv FMT_expect_obj_dead _ [PA_u slot] SU_FMT_OBJ_DEAD []);
            [ exact SP | exact MINV2 | exact SPR2 | exact DC2
            | vm_compute; reflexivity
            | cbn [Pf_iface.args_static Pf_iface.arg_static app]; rewrite !unsigned_lit by lia; split; [split; [lia| apply Z.mod_small; lia]| exact I]
            | apply line_expect_obj_dead; lia
            | vm_compute; reflexivity
            | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
            | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
            | apply bytes_at_nil; lia | unfold zlength, SU_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
        close_midO SU_FAIL_TAIL ED3.
        apply evt_done.
        split; [| rewrite ED3; apply dconstSU_vnote_d; exact DC2].
        do 22 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
        split; [eapply presSU_trans; [exact PR2| eassumption]|]. cbn [fst snd]. rewrite ED3, vnote_d_n_failSU. dvcbn. lia.
      +  
        replace (16 <=? slot) with false by (symmetry; apply Z.leb_gt; lia).
        unfold handle_at. apply implMD_pure_bind. cbn [fst snd]. rewrite EH.
        destruct (slot_factsLSU gz_defrep gz_infrep gz_rhinv gz_whinv librep hp LR_KINDS F d c m (pws c) LA LBL slot REL WF LR ltac:(lia))
          as (kd' & p' & n' & NTH' & EKD & _ & _ & _ & _ & _ & _ & KDR).
        rewrite NTH in NTH'. symmetry in NTH'. injection NTH' as En Ep Ek. subst kd' p' n'. rewrite <- EKD.
        replace (kd =? 0) with false by (symmetry; apply Z.eqb_neq; exact KDN).
        unfold kind_matches_u. rewrite (DslBytes.m32_mod kd). change DslBytes.two32 with (2^32). rewrite (Z.mod_small kd (2^32)) by lia.
        replace (kd =? kind) with false by (symmetry; apply Z.eqb_neq; exact KDK). cbn [negb].
        pose proof (sdecZ_lengthU kd) as LN3.
        eapply implMD_bind.
        { eapply (NOTE F K (sd_pc d (d_pc d + 14)) st m' s sv FMT_expect_obj_kind _ [PA_u slot; PA_u kind; PA_i kd] SU_FMT_OBJ_KIND []);
            [ exact SP | exact MINV2 | exact SPR2 | exact DC2
            | vm_compute; reflexivity
            | cbn [Pf_iface.args_static Pf_iface.arg_static app]; rewrite !unsigned_lit by lia;
              split; [split; [lia| apply Z.mod_small; lia]| split; [split; [lia| apply Z.mod_small; lia]| split; [split; [lia| rewrite !Z.mod_small by lia; reflexivity]| exact I]]]
            | apply line_expect_obj_kind; lia
            | vm_compute; reflexivity
            | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
            | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_sdecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
            | apply bytes_at_nil; lia | unfold zlength, SU_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
        close_midO SU_OBJ_KIND_RA ED3.
        eapply (tr_O_stubSU _ SU_OBJ_KIND_RA); [left; reflexivity|]. apply evt_done.
        split; [| rewrite ED3; apply dconstSU_vnote_d; exact DC2].
        do 22 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
        split; [eapply presSU_trans; [exact PR2| eassumption]|]. cbn [fst snd]. rewrite ED3, vnote_d_n_failSU. dvcbn. lia.
    -  
      intros m5 p n GE SL NTH KNZ RD5 HS5 SCR5 MU5 WM5. rewrite E5, E3 in GE.
      replace (14 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done. apply READS; [lia|]. cbv beta.
      destruct RD5 as (V5 & _ & MI5 & _ & _ & ST5).
      rewrite E3 in V5.
      pose proof (ser_recast_lineO _ _ _ _ _ _ HS5) as HL5.
      destruct (obj_advSU F K d st m m5 s sv c (d_pc d + 14) _ _ _ _ _ _ SP SPR MC ltac:(lia) V5 MU5 WM5 MI5 ST5 SCR5 HL5)
        as (MC5 & SPR5 & PR5 & WF4).
      set (d4 := sd_pc d (d_pc d + 14)) in *.
      assert (DC4 : dconstSU K d4) by exact DC.
      assert (OB4 : d_out_bytes d4 + 239 < 2^63) by (subst d4; dvcbn; lia).
      assert (EH : d_h d4 = d_h d) by (subst d4; dvcbn; reflexivity).
      assert (DI4 : dinv d4).
      { subst d4. destruct DI as [Wd Ld Ad H0d HBd HIDd]. constructor; [exact WF4| exact Ld| exact Ad| exact H0d| exact HBd| exact HIDd]. }
      change (Z.of_N (DSL_HANDLES (dtD_limits TGT))) with 16. replace (16 <=? slot) with false by (symmetry; apply Z.leb_gt; lia).
      unfold handle_at. apply implMD_pure_bind. cbn [fst snd]. rewrite EH.
      destruct (slot_factsLSU gz_defrep gz_infrep gz_rhinv gz_whinv librep hp LR_KINDS F d c m (pws c) LA LBL slot REL WF LR ltac:(lia))
        as (kd' & p' & n' & NTH' & EKD & _).
      rewrite NTH in NTH'. symmetry in NTH'. injection NTH' as En Ep Ek. subst kd' p' n'. rewrite <- EKD.
      replace (kind =? 0) with false by (symmetry; apply Z.eqb_neq; exact KNZ).
      unfold kind_matches_u. rewrite (DslBytes.m32_mod kind). change DslBytes.two32 with (2^32). rewrite (Z.mod_small kind (2^32)) by lia.
      rewrite Z.eqb_refl. cbn [negb].
      set (e := nthN (Z.to_N slot) (d_h d) h_empty) in *.
      cbn [dtD_serialize].
      eapply (implMD_bind_eval _ _ d4 (SVAL d4 (h_p e) (h_n e)) d4 st);
        [apply ser_evalOU; intros z ds EZ; exact (LR_SER_NOWIN13 m d (pws c) LA LBL (Z.to_N slot) z ds LR EZ)|].
      apply implM_prefix'.
      eapply evt_cut.
      { eapply (SERC F K d4 st m5 s sv (set_pc c (d_pc d + 14)) slot kind p n (skipn 20 line)); [exact SP| exact MC5| exact SPR5| exact DI4| exact FRM| lia
          | exact NTH| exact KNZ| unfold SU_S_OFF; exact HS5| right; reflexivity]. }
      cbv beta. intros ms6 (r & u0 & u1 & u2 & b1' & b2' & b3' & b4' & b5' & b6' & b7' & u3 & u4 & u5 & u6 & FR6 & fc6 & m6 & -> & FRM6 & MI6 & SPR6 & PR6 & CASE).
      rewrite EH in CASE. fold e in CASE.
      rewrite (ret_pc_even SU_SER_RA_OBJ) by (unfold SU_SER_RA_OBJ; cbn; lia).
      pose proof MI6 as MI6c. destruct MI6 as (c6 & MC6).
      pose proof MC6 as (LA6 & LBL6 & V6 & REL6 & WF6 & CH6 & SCo6 & HP6 & CB6 & LR6 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI6 & ST6 & _).
      pose proof (udecZ_lengthU slot) as LN1. pose proof (udecZ_lengthU kind) as LN2.
      destruct (SVAL d4 (h_p e) (h_n e)) as [stream|] eqn:SV.
      +  
        destruct CASE as (R0 & PRN & rest' & HS6). subst r.
        set (acc := firstn (Z.to_nat 4194304) stream) in *.
        pose proof (KitFacts.fnv_fold_range acc DslBytes.fnv_basis ltac:(unfold DslBytes.fnv_basis; lia)) as FR64.
        assert (LF : zlength acc <= 4194304) by (subst acc; unfold zlength; rewrite length_firstn; lia).
        pose proof (zlength_nonneg' acc) as LF0.
        set (t6 := if zlength stream <=? 4194304 then 0 else 1) in *.
        assert (T6R : t6 = 0 \/ t6 = 1) by (subst t6; destruct (zlength stream <=? 4194304); [left| right]; reflexivity).
         
        assert (SCR6 : rw_cells psegsUS m6 (ac_sp F) (obj_scrU z0 z8 scr1 whi wlo)).
        { eapply (rw_cells_presSU F (winSerSU F)); [exact PRN| exact SCR5|]. intros a Ha. unfold obj_scrU in Ha. cbn [cells_size csize] in Ha.
          left. unfold SU_DS_FRAME in *. split; [lia|]. unfold winSerSU. intros [X|[X|X]]; unfold winVSU, winTRSU, SU_V_OFF, SU_S_OFF in X; lia. }
        eapply (tr_S6bSU _ (ac_sp F) rep 0 (DslBytes.fnv64 acc) (zlength acc) t6 slot kind want_n wlo whi rest' z0 z8 scr1 m6 FR6 fc6);
          [lia| unfold SU_TR_FRAME; lia| exact MEMI6| lia
          | intros _; split; [exact HS6| split; [unfold DslBytes.fnv64 in *; exact FR64| split; [lia| exact T6R]]]
          | intros _; exact SCR6
          | lia| lia| lia| lia| lia
          | intros X; lia |].
        intros m7 _ SCR7 HS7 MU7 WM7 MI7. apply evt_done. cbv beta iota zeta.
        destruct (ser_close_factsO (dtD_limits TGT) stream eq_refl) as (SRN & SRH & SRT). rewrite SRN, SRH, SRT. fold acc. fold t6.
        clearbody acc.
        set (h' := ser_hSU (DslBytes.fnv64 acc) t6) in *.
        set (gN := N.of_nat (length acc)) in *.
        assert (EG : Z.of_N gN = zlength acc) by (subst gN; rewrite nat_N_Z; unfold zlength; reflexivity).
        assert (HR7 : 0 <= h' < 2^64) by (subst h'; unfold ser_hSU; apply Z.mod_pos_bound; lia).
        rewrite (ZN_eqbOU want_n gN) by lia. rewrite EG.
        fold want_h in SCR7 |- *.
        rewrite <- (obj_mismSU_zero (zlength acc) want_n h' want_h) by lia.
        pose proof (obj_mismSU_range (zlength acc) want_n h' want_h ltac:(lia) ltac:(lia) HR7 ltac:(lia)) as MMR.
        set (mism := obj_mismSU (zlength acc) want_n h' want_h) in *.
        set (ok := mism =? 0) in *.
         
        assert (ESW : sfx_strSU (negb (t6 =? 0)) = sfx_strSU (negb (zlength stream <=? 4194304)))
          by (subst t6; destruct (zlength stream <=? 4194304); reflexivity).
        rewrite ESW in SCR7.
        lazymatch goal with |- context [hex16 ?hh ++ ?sx ++ DslBytes.s " " ++ pass_fail ?o ++ ?r] =>
          pose (sfx := sx); change (hex16 hh ++ sx ++ DslBytes.s " " ++ pass_fail o ++ r) with (hex16 hh ++ sfx ++ DslBytes.s " " ++ pass_fail o ++ r) end.
        set (sfxw := sfx_strSU (negb (zlength stream <=? 4194304))) in SCR7.
        assert (LSFX : zlength sfx <= 16) by (subst sfx; destruct (zlength stream <=? 4194304); cbv; discriminate).
        assert (ASFX : Pf_iface.arg_static (Z_to_bv 64 sfxw) (PA_s sfx))
          by (subst sfx sfxw; destruct (zlength stream <=? 4194304); vm_compute; reflexivity).
        assert (BSFX : Forall (fun c0 : Z => 0 <= c0 < 256) sfx)
          by (subst sfx; destruct (zlength stream <=? 4194304); cbn [negb]; repeat first [apply bytes_ok_s| apply bytes_ok_nil]).
        clearbody sfx sfxw.
        unfold SU_V_OFF in V6.
        assert (ST7 : stk psegsUS m7 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST6| exact MU7| exact WM7| cbn; lia]).
        assert (V7 : VAT psegsUS m7 (ac_sp F + 432) c6)
          by (unfold VAT in V6 |- *; eapply rw_cells_transport; [exact V6| exact MU7| exact WM7| rewrite vcells_size; cbn; lia]).
        assert (MC7 : MemInvSUc librep hp F d4 st m7 c6).
        { exact (minvc_step librep hp LR_FRAME LR_VM F d4 d4 st m6 m7 [(ac_sp F, ac_sp F + 16); (ac_sp F + 192, ac_sp F + 200)] c6 c6 AOK MC6 MU7 WM7
                   ltac:(unfold wbelow, SU_V_OFF; repeat constructor; cbn; lia) MI7 ST7 V7 REL6 WF6
                   eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (Z.le_refl _)). }
        assert (SPR7 : sprivSU F s sv m7).
        { destruct SPR6 as (_ & BAND6 & _ & SAV6).
          split; [destruct (obj_scr_cbSU _ _ _ _ _ _ _ SCR7) as (scr7 & SC7); exists scr7; exact SC7|].
          split; [unfold SUCONSTS in *; eapply rw_cells_transport; [exact BAND6| exact MU7| exact WM7| rewrite const_cellsSU_size; unfold SU_BAND_OFF; cbn; lia]|].
          split; [eexists; unfold SU_S_OFF; apply ser_recast_lineO; exact HS7|].
          eapply rw_cells_transport; [exact SAV6| exact MU7| exact WM7| unfold sv_cellsSU, saves_cells, SU_SAVES_OFF; cbn; lia]. }
        assert (PR7 : presSU F (winSpSU F) m6 m7).
        { eapply (presSU_of_munch F st (LA6 ++ LBL6) m6 m7 [(ac_sp F, ac_sp F + 16); (ac_sp F + 192, ac_sp F + 200)]);
            [exact HP6| lia| exact MU7| exact WM7| unfold wbelow, SU_TR_FRAME; repeat constructor; cbn; lia]. }
        pose proof (obj_scr_bytes_atSU _ _ _ _ _ _ _ SCR7) as STW7.
        pose proof (udecZ_lengthU want_n) as LN3. pose proof (hex16_lengthU want_h) as LN4.
        pose proof (udecZ_lengthU (Z.of_N gN)) as LN5. pose proof (hex16_lengthU h') as LN6.
        assert (LPF : length (pass_fail ok) = 4%nat) by (destruct ok; reflexivity).
        eapply implMD_bind.
         
        1: eapply (NOTE F K d4 st m7 s sv FMT_expect_obj _
                      [PA_u slot; PA_u kind; PA_lu want_n; PA_lu want_h; PA_lu (Z.of_N gN); PA_lu h'; PA_s sfx; PA_s (pass_fail ok)] SU_FMT_OBJ
                      [Z_to_bv 64 sfxw; Z_to_bv 64 (pf_strSU ok)]).
        1: exact SP. 1: (eexists; exact MC7). 1: exact SPR7. 1: exact DC4. 1: (vm_compute; reflexivity).
        1: (cbn [Pf_iface.args_static Pf_iface.arg_static app]; rewrite !unsigned_lit by lia;
            split; [split; [lia| apply Z.mod_small; lia]| split; [split; [lia| apply Z.mod_small; lia]|
            split; [lia| split; [lia| split; [lia| split; [lia| split; [exact ASFX| split; [unfold pf_strSU; destruct ok; vm_compute; reflexivity| exact I]]]]]]]]).
        1: (unfold pass_fail; apply line_expect_obj; lia).
        1: (vm_compute; reflexivity).
        1: (unfold zlength, DslBytes.udecN; rewrite !length_app, LN4, LN6, LPF; cbn [length DslBytes.s]; unfold zlength in LSFX; lia).
        1: (unfold pass_fail, DslBytes.udecN; destruct ok; repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_hex16| exact BSFX
                                                                  | apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]).
        1: exact STW7. 1: (unfold zlength, SU_BAND_OFF; cbn [length Z.of_nat]; lia). 1: exact OB4. 1: exact FRM6.
        close_midO SU_OBJ_END ED3.
        eapply (tr_S6eSU _ (ac_sp F) rep mism); [exact MMR|].
        fold ok. clearbody ok. clearbody mism. clearbody h'.
        apply evt_done.
        split; [| rewrite ED3; apply dconstSU_vnote_d; exact DC4].
        apply chk_mid_retOU; [exact FRM3| exact MI3| exact SPR3| |].
        { eapply presSU_trans; [exact PR5| eapply presSU_trans; [exact PR6| eapply presSU_trans; [exact PR7| exact PR3]]]. }
        rewrite ED3, vnote_d_n_failSU. subst d4. dvcbn. lia.
      +  
        subst r.
        eapply (tr_S6bSU _ (ac_sp F) rep 1 0 0 0 slot kind want_n wlo whi [] z0 z8 scr1 m6 FR6 fc6);
          [lia| unfold SU_TR_FRAME; lia| exact MEMI6| lia| intros X; lia| intros X; lia
          | lia| lia| lia| lia| lia| | intros ? X; lia].
        intros _. apply evt_done. cbv beta iota zeta.
        eapply implMD_bind.
        { eapply (NOTE F K d4 st m6 s sv FMT_expect_obj_unsupported _ [PA_u slot; PA_u kind] SU_FMT_OBJ_UNSUP []);
            [ exact SP | exact MI6c | exact SPR6 | exact DC4
            | vm_compute; reflexivity
            | cbn [Pf_iface.args_static Pf_iface.arg_static app]; rewrite !unsigned_lit by lia;
              split; [split; [lia| apply Z.mod_small; lia]| split; [split; [lia| apply Z.mod_small; lia]| exact I]]
            | apply line_expect_obj_unsupported; lia
            | vm_compute; reflexivity
            | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
            | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
            | apply bytes_at_nil; lia | unfold zlength, SU_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB4 | exact FRM6 ]. }
        close_midO SU_OBJ_UNSUP_RA ED3.
        eapply (tr_O_stubSU _ SU_OBJ_UNSUP_RA); [right; left; reflexivity|]. apply evt_done.
        split; [| rewrite ED3; apply dconstSU_vnote_d; exact DC4].
        do 22 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
        split; [eapply presSU_trans; [exact PR5| eapply presSU_trans; [exact PR6| eassumption]]|].
        cbn [fst snd]. rewrite ED3, vnote_d_n_failSU. subst d4. dvcbn. lia.
  Qed.

   
  Theorem SU_V6_SUB6_proof : V_check_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 6.
  Proof using LR_FRAME LR_KINDS LR_SER_NOWIN13 LR_VM SER_BAD SER_DEF SER_FD SER_GZ SER_INF SER_RAW SER_ZBUF TW note_sitePSU. exact V_obj_proofSU. Qed.
End FrVobjSU.
