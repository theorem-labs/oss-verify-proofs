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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells Mem Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep VmCells DslMonad DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame ArmStmtSU SUSpInv SerBadSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import P_fr_lib.         
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).



Definition SU_STR_TRUNC : Z := AddrUS.a_target_run_8.      
Definition SU_STR_EMPTY : Z := AddrUS.a_target_run_9.      
Definition sfx_strSU (trunc : bool) : Z := if trunc then SU_STR_TRUNC else SU_STR_EMPTY.
Definition ser_hSU (h t : Z) : Z := (Z.lxor h t * SU_FNV_PRIME) mod 2^64.

Lemma K_valsSU : K_RAW = 1 /\ K_ZBUF = 2 /\ K_DEF = 3 /\ K_INF = 4 /\ K_GZ = 5 /\ K_FD = 6.
Proof. repeat split; reflexivity. Qed.

 
Lemma pws_nthSU : forall c i kd p n, nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n) -> 0 <= i -> nthN (Z.to_N i) (pws c) 0 = p.
Proof.
  intros c i kd p n E Hi. unfold pws. rewrite nthN_nth. replace (N.to_nat (Z.to_N i)) with (Z.to_nat i) by lia.
  apply nth_error_nth. rewrite nth_error_map, E. reflexivity.
Qed.

 
Definition winSerSU (F : actxSU) (a : Z) : Prop := winVSU F a \/ (ac_sp F + SU_S_OFF <= a < ac_sp F + SU_S_OFF + 20) \/ winTRSU F a.

Lemma presSU_winSerSU_winSpSU : forall F m m', presSU F (winSerSU F) m m' -> presSU F (winSpSU F) m m'.
Proof.
  intros F m m' PR. eapply presSU_mono; [| exact PR]. intros a [Ha|[Ha|Ha]];
    unfold winSpSU, winFSU, winVSU, winTRSU, SU_V_OFF, SU_S_OFF, SU_TR_FRAME in *; [left| left| right]; lia.
Qed.

 
Lemma rw_cells_presSU : forall F (W : Z -> Prop) m m' A cs,
  presSU F W m m' -> rw_cells psegsUS m A cs ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> pclientSU F W a) -> rw_cells psegsUS m' A cs.
Proof.
  intros F W m m' A cs HP [[Hwf (Ha & Hl & Hb)] (Wa & Wn & Hw)] HC.
  pose proof (cells_bytes_length _ Hwf) as LB.
  split; [split; [exact Hwf|]|].
  - split; [lia|]. split; [lia|]. intros i Hi.
    destruct (HP (A + Z.of_nat i) ltac:(lia) (HC (A + Z.of_nat i) ltac:(lia))) as [E _].
    unfold mrd. rewrite E. apply Hb. exact Hi.
  - split; [lia|]. split; [lia|]. intros i Hi.
    destruct (HP (A + i) ltac:(lia) (HC (A + i) ltac:(lia))) as [_ E]. apply E. apply Hw. exact Hi.
Qed.

 
Lemma sprivSU_after_serSU {rc : runConstT} : forall F s sv m m' stream,
  sprivSU F s sv m -> PS_cellsNSU m' F stream ->
  presSU F (fun a => winVSU F a \/ (ac_sp F + SU_S_OFF <= a < ac_sp F + SU_S_OFF + 20) \/ winTRSU F a) m m' ->
  sprivSU F s sv m'.
Proof.
  intros F s sv m m' stream ((scr & SC) & B & (line & LN) & SV) PSN PR.
  assert (CL : forall a, (ac_sp F <= a < ac_sp F + SU_S_OFF \/ ac_sp F + SU_S_OFF + 20 <= a < ac_sp F + SU_V_OFF
                          \/ ac_sp F + SU_SAVES_OFF <= a < ac_sp F + SU_TR_FRAME) ->
                 pclientSU F (fun a => winVSU F a \/ (ac_sp F + SU_S_OFF <= a < ac_sp F + SU_S_OFF + 20) \/ winTRSU F a) a).
  { intros a Ha. left. unfold SU_DS_FRAME, SU_S_OFF, SU_V_OFF, SU_SAVES_OFF, SU_TR_FRAME in *. split; [lia|].
    intros [H|[H|H]]; unfold winVSU, winTRSU, SU_V_OFF in H; lia. }
  split; [| split; [| split]].
  - exists scr. eapply rw_cells_presSU; [exact PR| exact SC|]. intros a Ha. apply CL. cbn [cells_size csize] in Ha. left. unfold SU_S_OFF. lia.
  - unfold SUCONSTS in *. eapply rw_cells_presSU; [exact PR| exact B|]. intros a Ha. rewrite const_cellsSU_size in Ha. apply CL. left.
    unfold SU_BAND_OFF, SU_S_OFF in *. lia.
  - pose proof LN as ((LW & _) & _). cbn [cells_wf cell_wf] in LW. destruct LW as [LL _].
    assert (L2 : rw_cells psegsUS m (ac_sp F + SU_S_OFF) ([CB 20 (firstn 20 line)] ++ [CB 220 (skipn 20 line)])).
    { eapply rw_cells_recast; [exact LN| | |].
      - cbn [app cells_wf cell_wf]. rewrite length_firstn, length_skipn, LL. repeat split.
      - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. apply firstn_skipn.
      - reflexivity. }
    apply Stdio_pure.rw_cells_app in L2. destruct L2 as [_ T]. cbn [cells_size csize] in T. change (Z.of_nat (20 + 0)) with 20 in T.
    assert (T' : rw_cells psegsUS m' (ac_sp F + SU_S_OFF + 20) [CB 220 (skipn 20 line)]).
    { eapply rw_cells_presSU; [exact PR| exact T|]. intros a Ha. apply CL. cbn [cells_size csize] in Ha. right; left.
      unfold SU_S_OFF, SU_V_OFF in *. lia. }
    unfold PS_cellsNSU in PSN. cbv zeta in PSN.
    set (ps := [C8 (wz (fnv64 (firstn (Z.to_nat 4194304) stream))); C8 (wz (zlength (firstn (Z.to_nat 4194304) stream)));
                C4 (wz (if zlength stream <=? 4194304 then 0 else 1))]) in PSN.
    assert (J : rw_cells psegsUS m' (ac_sp F + SU_S_OFF) (ps ++ [CB 220 (skipn 20 line)])).
    { apply Stdio_pure.rw_cells_app. split; [exact PSN|]. subst ps. cbn [cells_size csize]. change (Z.of_nat (8 + (8 + (4 + 0)))) with 20. exact T'. }
    exists (cells_bytes ps ++ skipn 20 line).
    eapply rw_cells_recast; [exact J| | |].
    + cbn [cells_wf cell_wf]. split; [| exact I]. rewrite length_app, length_skipn, LL.
      rewrite (cells_bytes_length ps) by (subst ps; cbn; tauto). subst ps. reflexivity.
    + rewrite cells_bytes_app. cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
    + subst ps. reflexivity.
  - eapply rw_cells_presSU; [exact PR| exact SV|]. intros a Ha. apply CL. right; right.
    unfold sv_cellsSU, saves_cells in Ha. cbn [cells_size csize] in Ha. unfold SU_SAVES_OFF, SU_TR_FRAME in *. lia.
Qed.

 
Lemma sprivSU_keep_badSU {rc : runConstT} : forall F s sv m m',
  sprivSU F s sv m -> presSU F (fun a => winVSU F a \/ winTRSU F a) m m' -> sprivSU F s sv m'.
Proof.
  intros F s sv m m' ((scr & SC) & B & (line & LN) & SV) PR.
  assert (CL : forall a, (ac_sp F <= a < ac_sp F + SU_V_OFF \/ ac_sp F + SU_SAVES_OFF <= a < ac_sp F + SU_TR_FRAME) ->
                 pclientSU F (fun a => winVSU F a \/ winTRSU F a) a).
  { intros a Ha. left. unfold SU_DS_FRAME, SU_V_OFF, SU_SAVES_OFF, SU_TR_FRAME in *. split; [lia|].
    intros [H|H]; unfold winVSU, winTRSU, SU_V_OFF in H; lia. }
  split; [| split; [| split]].
  - exists scr. eapply rw_cells_presSU; [exact PR| exact SC|]. intros a Ha. apply CL. cbn [cells_size csize] in Ha. left. unfold SU_V_OFF. lia.
  - unfold SUCONSTS in *. eapply rw_cells_presSU; [exact PR| exact B|]. intros a Ha. rewrite const_cellsSU_size in Ha. apply CL. left.
    unfold SU_BAND_OFF, SU_V_OFF in *. lia.
  - exists line. eapply rw_cells_presSU; [exact PR| exact LN|]. intros a Ha. apply CL. cbn [cells_size csize] in Ha. left.
    unfold SU_S_OFF, SU_V_OFF in *. lia.
  - eapply rw_cells_presSU; [exact PR| exact SV|]. intros a Ha. apply CL. right.
    unfold sv_cellsSU, saves_cells in Ha. cbn [cells_size csize] in Ha. unfold SU_SAVES_OFF, SU_TR_FRAME in *. lia.
Qed.

Section SerCallSU.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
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
  Hypothesis LR_KINDS : LR_KINDS_lawSU gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis SER_DEF  : ser_stmtSU librep hp K_DEF (ser_def_streamfSU zser_def).
  Hypothesis SER_INF  : ser_stmtSU librep hp K_INF (ser_inf_streamfSU zser_inf).
  Hypothesis SER_RAW  : ser_stmtSU librep hp K_RAW ser_bytes_streamfSU.
  Hypothesis SER_ZBUF : ser_stmtSU librep hp K_ZBUF ser_bytes_streamfSU.
  Hypothesis SER_GZ   : ser_stmtSU librep hp K_GZ (ser_gz_streamfSU zser_gz).
  Hypothesis SER_FD   : ser_stmtSU librep hp K_FD (ser_fd_streamfSU zser_fd).
  Hypothesis SER_BAD  : ser_bad_stmtSU librep hp.

   
  Lemma slot_factsLSU : forall F (d : DS) c m ps LA LBL i,
    vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> librep m d ps LA LBL -> 0 <= i < 16 ->
    exists kd p n, nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n)
      /\ kd = h_kind (nthN (Z.to_N i) (d_h d) h_empty) /\ hp (h_p (nthN (Z.to_N i) (d_h d) h_empty)) p /\ 0 <= p < 2^64
      /\ n = h_n (nthN (Z.to_N i) (d_h d) h_empty)
      /\ (kd = K_DEF <-> exists z ds, h_p (nthN (Z.to_N i) (d_h d) h_empty) = Some (ZO_def z ds))
      /\ (kd = K_INF <-> exists z st, h_p (nthN (Z.to_N i) (d_h d) h_empty) = Some (ZO_inf z st))
      /\ (kd = 0 -> h_p (nthN (Z.to_N i) (d_h d) h_empty) = None)
      /\ 0 <= kd <= 64.
  Proof using LR_KINDS.
    intros F d c m ps LA LBL i REL WF LR IR.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HS & _).
    pose proof (hs_rel_length _ _ _ HS) as HL. pose proof (vw_h_len _ WF) as DL.
    destruct (nth_error (mv_h c) (Z.to_nat i)) as [[[kd p] n]|] eqn:E.
    2:{ apply nth_error_None in E. lia. }
    exists kd, p, n. split; [reflexivity|].
    assert (Hi : (Z.to_nat i < length (mv_h c))%nat) by (apply nth_error_Some; congruence).
    pose proof (hs_rel_nth hp _ _ (Z.to_nat i) h_empty (0, 0, 0) HS ltac:(lia)) as HR.
    rewrite (nth_error_nth _ _ (0, 0, 0) E) in HR. cbn [h_rel] in HR.
    rewrite nthN_nth. replace (N.to_nat (Z.to_N i)) with (Z.to_nat i) by lia.
    destruct HR as (E1 & E2 & E3 & E4).
    assert (IN : In (nth (Z.to_nat i) (d_h d) h_empty) (d_h d)) by (apply nth_In; lia).
    pose proof (proj1 (LR_KINDS m d ps LA LBL LR) _ IN) as (KD & KI & K0 & _).
    pose proof (proj1 (Forall_forall _ _) (vw_h _ WF) _ IN) as [KR _].
    subst kd n. repeat (split; [first [assumption| reflexivity]|]). exact KR.
  Qed.

   
  Definition ser_valSU (d : DS) (p : option DslZlibS.zobj) (n : Z) : option (list Z) :=
    match p with
    | Some (ZO_raw bs) | Some (ZO_zbuf bs) => Some bs
    | Some (ZO_def z ds) => Some (zser_def (d_t d) n z ds)
    | Some (ZO_inf z st) => Some (zser_inf (d_t d) n z st)
    | Some (ZO_gz g) => Some (zser_gz (d_t d) n g)
    | Some (ZO_fd _) => Some (zser_fd (d_t d) n)
    | None => None
    end.

   
  Lemma ser_cells_afterSU : forall F s sv m' stream, sprivSU F s sv m' -> PS_cellsNSU m' F stream ->
    exists rest', rw_cells psegsUS m' (ac_sp F + SU_S_OFF)
      (ser_cells (DslBytes.fnv64 (firstn (Z.to_nat 4194304) stream)) (zlength (firstn (Z.to_nat 4194304) stream))
                 (if zlength stream <=? 4194304 then 0 else 1) rest').
  Proof using .
    intros F s sv m' stream (_ & _ & (line & LN) & _) PSN.
    pose proof LN as ((LW & _) & _). cbn [cells_wf cell_wf] in LW. destruct LW as [LL _].
    assert (L2 : rw_cells psegsUS m' (ac_sp F + SU_S_OFF) ([CB 20 (firstn 20 line)] ++ [CB 220 (skipn 20 line)])).
    { eapply rw_cells_recast; [exact LN| | |].
      - cbn [app cells_wf cell_wf]. rewrite length_firstn, length_skipn, LL. repeat split.
      - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. apply firstn_skipn.
      - reflexivity. }
    apply Stdio_pure.rw_cells_app in L2. destruct L2 as [_ T]. cbn [cells_size csize] in T. change (Z.of_nat (20 + 0)) with 20 in T.
    exists (skipn 20 line). unfold ser_cells, PS_cellsNSU in *. cbv zeta in PSN.
    change ([C8 (Z_to_bv 64 ?a); C8 (Z_to_bv 64 ?b); C4 (Z_to_bv 64 ?t); CB 220%nat ?rs])
      with ([C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 b); C4 (Z_to_bv 64 t)] ++ [CB 220%nat rs]).
    apply Stdio_pure.rw_cells_app. split; [exact PSN|]. cbn [cells_size csize]. change (Z.of_nat (8 + (8 + (4 + 0)))) with 20. exact T.
  Qed.

   
  Lemma ser_ok_genSU : forall kind streamf, ser_stmtSU librep hp kind streamf ->
    forall F K (d : DS) st m s sv c (i : N) o n p stream
      (ra t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okSU F K -> MemInvSUc librep hp F d st m c -> sprivSU F s sv m -> dinv d -> PS_cells0SU m F -> (i < 16)%N ->
    nthN i (d_h d) h_empty = {| h_kind := kind; h_p := Some o; h_n := n |} -> streamf d o n = Some stream -> nthN i (pws c) 0 = p ->
    (ra = wz SU_SER_RA_SNAP \/ ra = wz SU_SER_RA_OBJ) -> frm0 fc ->
    evt psegsUS (fun ms' => exists (rest' : list byte) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
                  ms' = MS (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0' t1' t2' s0 s1 (wz 0) a1' a2' a3' a4' a5' a6' a7'
                                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc ra) fc' None m' (seg_rom psegsUS)
                  /\ frm0 fc' /\ MemInvSU librep hp F d st m' /\ sprivSU F s sv m' /\ presSU F (winSpSU F) m m' /\ presSU F (winSerSU F) m m'
                  /\ rw_cells psegsUS m' (ac_sp F + SU_S_OFF)
                       (ser_cells (DslBytes.fnv64 (firstn (Z.to_nat 4194304) stream)) (zlength (firstn (Z.to_nat 4194304) stream))
                                  (if zlength stream <=? 4194304 then 0 else 1) rest'))
      (MS (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 (wz kind) (wz p) (wz n) (wz (ac_sp F + SU_S_OFF)) a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz SU_DSL_SERIALIZE) fc None m (seg_rom psegsUS)).
  Proof using .
    intros kind streamf H. intros until fc. intros SP MC SPR DI PS0 IR EE ES EPW HRA FRM.
    eapply evt_mono.
    { exact (H F d st c i o n stream ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 (wz kind) (wz p) (wz n)
               (wz (ac_sp F + SU_S_OFF)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m (proj1 SP) MC DI PS0 IR EE ES
               eq_refl eq_refl eq_refl HRA eq_refl ltac:(rewrite EPW; reflexivity) eq_refl eq_refl FRM). }
    intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m' & -> & FRM' & MI' & PSN & PR).
    pose proof (sprivSU_after_serSU F s sv m m' stream SPR PSN PR) as SPR'.
    destruct (ser_cells_afterSU F s sv m' stream SPR' PSN) as (rest' & HS').
    exists rest', t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m'.
    split; [reflexivity|]. split; [exact FRM'|]. split; [exact MI'|]. split; [exact SPR'|].
    split; [apply presSU_winSerSU_winSpSU; exact PR|]. split; [exact PR| exact HS'].
  Qed.

   
  Lemma ser_callSU : forall F K (d : DS) st m s sv c i kd p n rest
      (ra t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okSU F K -> MemInvSUc librep hp F d st m c -> sprivSU F s sv m -> dinv d -> frm0 fc -> 0 <= i < 16 ->
    nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n) -> kd <> 0 ->
    rw_cells psegsUS m (ac_sp F + SU_S_OFF) (ser_cells SU_FNV_BASIS 0 0 rest) ->
    (ra = wz SU_SER_RA_SNAP \/ ra = wz SU_SER_RA_OBJ) ->
    evt psegsUS (fun ms' => exists (r : Z) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
                  ms' = MS (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0' t1' t2' s0 s1 (wz r) a1' a2' a3' a4' a5' a6' a7'
                                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc ra) fc' None m' (seg_rom psegsUS)
                  /\ frm0 fc' /\ MemInvSU librep hp F d st m' /\ sprivSU F s sv m' /\ presSU F (winSpSU F) m m'
                  /\ match ser_valSU d (h_p (nthN (Z.to_N i) (d_h d) h_empty)) (h_n (nthN (Z.to_N i) (d_h d) h_empty)) with
                     | Some stream => r = 0 /\ presSU F (winSerSU F) m m' /\ exists rest', rw_cells psegsUS m' (ac_sp F + SU_S_OFF)
                                        (ser_cells (DslBytes.fnv64 (firstn (Z.to_nat 4194304) stream)) (zlength (firstn (Z.to_nat 4194304) stream))
                                                   (if zlength stream <=? 4194304 then 0 else 1) rest')
                     | None => r = 1
                     end)
      (MS (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 (wz kd) (wz p) (wz n) (wz (ac_sp F + SU_S_OFF)) a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz SU_DSL_SERIALIZE) fc None m (seg_rom psegsUS)).
  Proof using LR_KINDS SER_BAD SER_DEF SER_FD SER_GZ SER_INF SER_RAW SER_ZBUF.
    intros until fc. intros SP MC SPR DI FRM IR NTH KNZ HS0 HRA.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CBk & LR & _).
    destruct (slot_factsLSU F d c m (pws c) LA LBL i REL WF LR IR)
      as (kd' & p' & n' & NTH' & EKD & HPP & PRG & EN & _ & _ & K0 & KDR).
    rewrite NTH in NTH'. injection NTH' as <- <- <-.
    set (e := nthN (Z.to_N i) (d_h d) h_empty) in *.
    assert (IN : In e (d_h d)).
    { subst e. rewrite nthN_nth. apply nth_In. pose proof (vw_h_len _ WF) as DL. lia. }
    pose proof (proj1 (LR_KINDS m d (pws c) LA LBL LR) e IN) as (KD & KI & _ & _ & KR & KZ & KG & KF).
    pose proof (pws_nthSU c i kd p n NTH ltac:(lia)) as EPW.
    assert (PS0 : PS_cells0SU m F).
    { unfold ser_cells in HS0. change ([C8 (Z_to_bv 64 ?a); C8 (Z_to_bv 64 ?b); C4 (Z_to_bv 64 ?t); CB 220%nat ?rs])
        with ([C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 b); C4 (Z_to_bv 64 t)] ++ [CB 220%nat rs]) in HS0.
      apply Stdio_pure.rw_cells_app in HS0. destruct HS0 as [P0 _]. exact P0. }
    assert (IRN : (Z.to_N i < 16)%N) by lia.
    assert (EE : forall kind o, h_kind e = kind -> h_p e = Some o -> nthN (Z.to_N i) (d_h d) h_empty = {| h_kind := kind; h_p := Some o; h_n := n |}).
    { intros kind o Ek Ep. fold e. destruct e as [hk hpp hn]. cbn in *. subst. reflexivity. }
     
    Local Ltac ok_caseSU SERK HK EK EP EE SP MC SPR DI PS0 IRN EPW HRA FRM EN :=
      rewrite EK; eapply evt_mono;
      [ eapply (ser_ok_genSU _ _ SERK); [exact SP| exact MC| exact SPR| exact DI| exact PS0| exact IRN| apply EE; [exact HK| first [exact EP| reflexivity]]| reflexivity
                                       | exact EPW| exact HRA| exact FRM]
      | intros ms' (rest' & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m' & -> & FRM' & MI' & SPR' & PR' & PRN & HS');
        exists 0, t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m';
        split; [reflexivity|]; split; [exact FRM'|]; split; [exact MI'|]; split; [exact SPR'|]; split; [exact PR'|];
        try rewrite EP; cbn [ser_valSU]; try rewrite <- EN; split; [reflexivity| split; [exact PRN| exists rest'; exact HS']] ].
    destruct (h_p e) as [o|] eqn:EP.
    - destruct o as [bs|bs|z ds|z st'|g|fd].
      + assert (HK : h_kind e = K_RAW) by (apply (proj2 KR); eauto). assert (EK : kd = K_RAW) by (rewrite EKD; exact HK).
        ok_caseSU SER_RAW HK EK EP EE SP MC SPR DI PS0 IRN EPW HRA FRM EN.
      + assert (HK : h_kind e = K_ZBUF) by (apply (proj2 KZ); eauto). assert (EK : kd = K_ZBUF) by (rewrite EKD; exact HK).
        ok_caseSU SER_ZBUF HK EK EP EE SP MC SPR DI PS0 IRN EPW HRA FRM EN.
      + assert (HK : h_kind e = K_DEF) by (apply (proj2 KD); eauto). assert (EK : kd = K_DEF) by (rewrite EKD; exact HK).
        ok_caseSU SER_DEF HK EK EP EE SP MC SPR DI PS0 IRN EPW HRA FRM EN.
      + assert (HK : h_kind e = K_INF) by (apply (proj2 KI); eauto). assert (EK : kd = K_INF) by (rewrite EKD; exact HK).
        ok_caseSU SER_INF HK EK EP EE SP MC SPR DI PS0 IRN EPW HRA FRM EN.
      + assert (HK : h_kind e = K_GZ) by (apply (proj2 KG); eauto). assert (EK : kd = K_GZ) by (rewrite EKD; exact HK).
        ok_caseSU SER_GZ HK EK EP EE SP MC SPR DI PS0 IRN EPW HRA FRM EN.
      + assert (HK : h_kind e = K_FD) by (apply (proj2 KF); eauto). assert (EK : kd = K_FD) by (rewrite EKD; exact HK).
        ok_caseSU SER_FD HK EK EP EE SP MC SPR DI PS0 IRN EPW HRA FRM EN.
    -  
      assert (NK : ~ (1 <= kd <= 6)).
      { intros Hk. destruct K_valsSU as (E1 & E2 & E3 & E4 & E5 & E6).
        assert (KC : kd = K_RAW \/ kd = K_ZBUF \/ kd = K_DEF \/ kd = K_INF \/ kd = K_GZ \/ kd = K_FD) by lia.
        rewrite EKD in KC.
        destruct KC as [X|[X|[X|[X|[X|X]]]]];
          [ destruct (proj1 KR X) as (? & Y)| destruct (proj1 KZ X) as (? & Y)| destruct (proj1 KD X) as (? & ? & Y)
          | destruct (proj1 KI X) as (? & ? & Y)| destruct (proj1 KG X) as (? & Y)| destruct (proj1 KF X) as (? & Y)]; congruence. }
      eapply evt_mono.
      { exact (SER_BAD F d st c kd ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 (wz kd) (wz p) (wz n) (wz (ac_sp F + SU_S_OFF))
                 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m (proj1 SP) MC ltac:(lia) NK eq_refl eq_refl eq_refl HRA eq_refl FRM). }
      intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m' & -> & FRM' & MI' & PR').
      exists 1, t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m'.
      split; [reflexivity|]. split; [exact FRM'|]. split; [exact MI'|].
      split; [eapply sprivSU_keep_badSU; [exact SPR| exact PR']|].
      split; [eapply presSU_mono; [| exact PR']; intros a [Ha|Ha]; unfold winSpSU, winFSU, winVSU, winTRSU, SU_V_OFF, SU_TR_FRAME in *; [left| right]; lia|].
      try rewrite EP. cbn [ser_valSU]. reflexivity.
  Qed.
End SerCallSU.
