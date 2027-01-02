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
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells Mem Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep VmCells DslMonad DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame ArmStmtS SSpInv SerBadS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import P_fr_lib.         
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_fr_core.         
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_ser_vmS S_ser_vm_badS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_ser_vm_proof S_ser_vm_bad_proof.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Lemma K_valsS : K_RAW = 1 /\ K_ZBUF = 2 /\ K_DEF = 3 /\ K_INF = 4 /\ K_GZ = 5 /\ K_FD = 6.
Proof. repeat split; reflexivity. Qed.

 
Lemma pws_nthS : forall c i kd p n, nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n) -> 0 <= i -> nthN (Z.to_N i) (pws c) 0 = p.
Proof.
  intros c i kd p n E Hi. unfold pws. rewrite nthN_nth. replace (N.to_nat (Z.to_N i)) with (Z.to_nat i) by lia.
  apply nth_error_nth. rewrite nth_error_map, E. reflexivity.
Qed.

 
Definition winSerS (F : actxS) (a : Z) : Prop := winVS F a \/ (ac_sp F + S_S_OFF <= a < ac_sp F + S_S_OFF + 20) \/ winTRS F a.

Lemma presS_winSerS_winSpS : forall F m m', presS F (winSerS F) m m' -> presS F (winSpS F) m m'.
Proof.
  intros F m m' PR. eapply presS_mono; [| exact PR]. intros a [Ha|[Ha|Ha]];
    unfold winSpS, winFS, winVS, winTRS, S_V_OFF, S_S_OFF, S_TR_FRAME in *; [left| left| right]; lia.
Qed.

Section SerCallS.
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
  Hypothesis LR_KINDS : LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis SER_DEF  : ser_stmtS librep hp K_DEF (ser_def_streamfS zser_def).
  Hypothesis SER_INF  : ser_stmtS librep hp K_INF (ser_inf_streamfS zser_inf).
  Hypothesis SER_RAW  : ser_stmtS librep hp K_RAW ser_bytes_streamfS.
  Hypothesis SER_ZBUF : ser_stmtS librep hp K_ZBUF ser_bytes_streamfS.
  Hypothesis SER_GZ   : ser_stmtS librep hp K_GZ (ser_gz_streamfS zser_gz).
  Hypothesis SER_FD   : ser_stmtS librep hp K_FD (ser_fd_streamfS zser_fd).
  Hypothesis SER_BAD  : ser_bad_stmtS librep hp.

   
  Definition ser_valS (d : DS) (p : option DslZlibS.zobj) (n : Z) : option (list Z) :=
    match p with
    | Some (ZO_raw bs) | Some (ZO_zbuf bs) => Some bs
    | Some (ZO_def z ds) => Some (zser_def (d_t d) n z ds)
    | Some (ZO_inf z st) => Some (zser_inf (d_t d) n z st)
    | Some (ZO_gz g) => Some (zser_gz (d_t d) n g)
    | Some (ZO_fd _) => Some (zser_fd (d_t d) n)
    | None => None
    end.

   
  Lemma ser_cells_after : forall F s sv m' stream, sprivS F s sv m' -> PS_cellsNS m' F stream ->
    exists rest', rw_cells psegsS m' (ac_sp F + S_S_OFF)
      (ser_cells (DslBytes.fnv64 (firstn (Z.to_nat 4194304) stream)) (zlength (firstn (Z.to_nat 4194304) stream))
                 (if zlength stream <=? 4194304 then 0 else 1) rest').
  Proof.
    intros F s sv m' stream (_ & _ & (line & LN) & _) PSN.
    pose proof LN as ((LW & _) & _). cbn [cells_wf cell_wf] in LW. destruct LW as [LL _].
    assert (L2 : rw_cells psegsS m' (ac_sp F + S_S_OFF) ([CB 20 (firstn 20 line)] ++ [CB 220 (skipn 20 line)])).
    { eapply rw_cells_recast; [exact LN| | |].
      - cbn [app cells_wf cell_wf]. rewrite length_firstn, length_skipn, LL. repeat split.
      - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. apply firstn_skipn.
      - reflexivity. }
    apply Stdio_pure.rw_cells_app in L2. destruct L2 as [_ T]. cbn [cells_size csize] in T. change (Z.of_nat (20 + 0)) with 20 in T.
    exists (skipn 20 line). unfold ser_cells, PS_cellsNS in *. cbv zeta in PSN.
    change ([C8 (Z_to_bv 64 ?a); C8 (Z_to_bv 64 ?b); C4 (Z_to_bv 64 ?t); CB 220%nat ?rs])
      with ([C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 b); C4 (Z_to_bv 64 t)] ++ [CB 220%nat rs]).
    apply Stdio_pure.rw_cells_app. split; [exact PSN|]. cbn [cells_size csize]. change (Z.of_nat (8 + (8 + (4 + 0)))) with 20. exact T.
  Qed.

   
  Lemma ser_ok_gen : forall kind streamf, ser_stmtS librep hp kind streamf ->
    forall F K (d : DS) st m s sv c (i : N) o n p stream
      (ra t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okS F K -> MemInvSc librep hp F d st m c -> sprivS F s sv m -> dinv d -> PS_cells0S m F -> (i < 16)%N ->
    nthN i (d_h d) h_empty = {| h_kind := kind; h_p := Some o; h_n := n |} -> streamf d o n = Some stream -> nthN i (pws c) 0 = p ->
    (ra = wz S_SER_RA_SNAP \/ ra = wz S_SER_RA_OBJ) -> frm0 fc ->
    evt psegsS (fun ms' => exists (rest' : list byte) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
                  ms' = MS (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0' t1' t2' s0 s1 (wz 0) a1' a2' a3' a4' a5' a6' a7'
                                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc ra) fc' None m' (seg_rom psegsS)
                  /\ frm0 fc' /\ MemInvS librep hp F d st m' /\ sprivS F s sv m' /\ presS F (winSpS F) m m' /\ presS F (winSerS F) m m'
                  /\ rw_cells psegsS m' (ac_sp F + S_S_OFF)
                       (ser_cells (DslBytes.fnv64 (firstn (Z.to_nat 4194304) stream)) (zlength (firstn (Z.to_nat 4194304) stream))
                                  (if zlength stream <=? 4194304 then 0 else 1) rest'))
      (MS (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 (wz kind) (wz p) (wz n) (wz (ac_sp F + S_S_OFF)) a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz S_DSL_SERIALIZE) fc None m (seg_rom psegsS)).
  Proof.
    intros kind streamf H. intros until fc. intros SP MC SPR DI PS0 IR EE ES EPW HRA FRM.
    eapply evt_mono.
    { exact (H F d st c i o n stream ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 (wz kind) (wz p) (wz n)
               (wz (ac_sp F + S_S_OFF)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m (proj1 SP) MC DI PS0 IR EE ES
               eq_refl eq_refl eq_refl HRA eq_refl ltac:(rewrite EPW; reflexivity) eq_refl eq_refl FRM). }
    intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m' & -> & FRM' & MI' & PSN & PR).
    pose proof (sprivS_after_serS F s sv m m' stream SPR PSN PR) as SPR'.
    destruct (ser_cells_after F s sv m' stream SPR' PSN) as (rest' & HS').
    exists rest', t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m'.
    split; [reflexivity|]. split; [exact FRM'|]. split; [exact MI'|]. split; [exact SPR'|].
    split; [apply presS_winSerS_winSpS; exact PR|]. split; [exact PR| exact HS'].
  Qed.

   
  Lemma ser_callS : forall F K (d : DS) st m s sv c i kd p n rest
      (ra t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okS F K -> MemInvSc librep hp F d st m c -> sprivS F s sv m -> dinv d -> frm0 fc -> 0 <= i < 16 ->
    nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n) -> kd <> 0 ->
    rw_cells psegsS m (ac_sp F + S_S_OFF) (ser_cells S_FNV_BASIS 0 0 rest) ->
    (ra = wz S_SER_RA_SNAP \/ ra = wz S_SER_RA_OBJ) ->
    evt psegsS (fun ms' => exists (r : Z) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
                  ms' = MS (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0' t1' t2' s0 s1 (wz r) a1' a2' a3' a4' a5' a6' a7'
                                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc ra) fc' None m' (seg_rom psegsS)
                  /\ frm0 fc' /\ MemInvS librep hp F d st m' /\ sprivS F s sv m' /\ presS F (winSpS F) m m'
                  /\ match ser_valS d (h_p (nthN (Z.to_N i) (d_h d) h_empty)) (h_n (nthN (Z.to_N i) (d_h d) h_empty)) with
                     | Some stream => r = 0 /\ presS F (winSerS F) m m' /\ exists rest', rw_cells psegsS m' (ac_sp F + S_S_OFF)
                                        (ser_cells (DslBytes.fnv64 (firstn (Z.to_nat 4194304) stream)) (zlength (firstn (Z.to_nat 4194304) stream))
                                                   (if zlength stream <=? 4194304 then 0 else 1) rest')
                     | None => r = 1
                     end)
      (MS (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 (wz kd) (wz p) (wz n) (wz (ac_sp F + S_S_OFF)) a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz S_DSL_SERIALIZE) fc None m (seg_rom psegsS)).
  Proof.
    intros until fc. intros SP MC SPR DI FRM IR NTH KNZ HS0 HRA.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CBk & LR & _).
    destruct (slot_factsL gz_defrep gz_infrep gz_rhinv gz_whinv librep hp LR_KINDS F d c m (pws c) LA LBL i REL WF LR IR)
      as (kd' & p' & n' & NTH' & EKD & HPP & PRG & EN & _ & _ & K0 & KDR).
    rewrite NTH in NTH'. injection NTH' as <- <- <-.
    set (e := nthN (Z.to_N i) (d_h d) h_empty) in *.
    assert (IN : In e (d_h d)).
    { subst e. rewrite nthN_nth. apply nth_In. pose proof (vw_h_len _ WF) as DL. lia. }
    pose proof (proj1 (LR_KINDS m d (pws c) LA LBL LR) e IN) as (KD & KI & _ & _ & KR & KZ & KG & KF).
    pose proof (pws_nthS c i kd p n NTH ltac:(lia)) as EPW.
    assert (PS0 : PS_cells0S m F).
    { unfold ser_cells in HS0. change ([C8 (Z_to_bv 64 ?a); C8 (Z_to_bv 64 ?b); C4 (Z_to_bv 64 ?t); CB 220%nat ?rs])
        with ([C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 b); C4 (Z_to_bv 64 t)] ++ [CB 220%nat rs]) in HS0.
      apply Stdio_pure.rw_cells_app in HS0. destruct HS0 as [P0 _]. exact P0. }
    assert (IRN : (Z.to_N i < 16)%N) by lia.
    assert (EE : forall kind o, h_kind e = kind -> h_p e = Some o -> nthN (Z.to_N i) (d_h d) h_empty = {| h_kind := kind; h_p := Some o; h_n := n |}).
    { intros kind o Ek Ep. fold e. destruct e as [hk hpp hn]. cbn in *. subst. reflexivity. }
     
    Local Ltac ok_case SERK HK EK EP EE SP MC SPR DI PS0 IRN EPW HRA FRM EN :=
      rewrite EK; eapply evt_mono;
      [ eapply (ser_ok_gen _ _ SERK); [exact SP| exact MC| exact SPR| exact DI| exact PS0| exact IRN| apply EE; [exact HK| first [exact EP| reflexivity]]| reflexivity
                                       | exact EPW| exact HRA| exact FRM]
      | intros ms' (rest' & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m' & -> & FRM' & MI' & SPR' & PR' & PRN & HS');
        exists 0, t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m';
        split; [reflexivity|]; split; [exact FRM'|]; split; [exact MI'|]; split; [exact SPR'|]; split; [exact PR'|];
        try rewrite EP; cbn [ser_valS]; try rewrite <- EN; split; [reflexivity| split; [exact PRN| exists rest'; exact HS']] ].
    destruct (h_p e) as [o|] eqn:EP.
    - destruct o as [bs|bs|z ds|z st'|g|fd].
      + assert (HK : h_kind e = K_RAW) by (apply (proj2 KR); eauto). assert (EK : kd = K_RAW) by (rewrite EKD; exact HK).
        ok_case SER_RAW HK EK EP EE SP MC SPR DI PS0 IRN EPW HRA FRM EN.
      + assert (HK : h_kind e = K_ZBUF) by (apply (proj2 KZ); eauto). assert (EK : kd = K_ZBUF) by (rewrite EKD; exact HK).
        ok_case SER_ZBUF HK EK EP EE SP MC SPR DI PS0 IRN EPW HRA FRM EN.
      + assert (HK : h_kind e = K_DEF) by (apply (proj2 KD); eauto). assert (EK : kd = K_DEF) by (rewrite EKD; exact HK).
        ok_case SER_DEF HK EK EP EE SP MC SPR DI PS0 IRN EPW HRA FRM EN.
      + assert (HK : h_kind e = K_INF) by (apply (proj2 KI); eauto). assert (EK : kd = K_INF) by (rewrite EKD; exact HK).
        ok_case SER_INF HK EK EP EE SP MC SPR DI PS0 IRN EPW HRA FRM EN.
      + assert (HK : h_kind e = K_GZ) by (apply (proj2 KG); eauto). assert (EK : kd = K_GZ) by (rewrite EKD; exact HK).
        ok_case SER_GZ HK EK EP EE SP MC SPR DI PS0 IRN EPW HRA FRM EN.
      + assert (HK : h_kind e = K_FD) by (apply (proj2 KF); eauto). assert (EK : kd = K_FD) by (rewrite EKD; exact HK).
        ok_case SER_FD HK EK EP EE SP MC SPR DI PS0 IRN EPW HRA FRM EN.
    -  
      assert (NK : ~ (1 <= kd <= 6)).
      { intros Hk. destruct K_valsS as (E1 & E2 & E3 & E4 & E5 & E6).
        assert (KC : kd = K_RAW \/ kd = K_ZBUF \/ kd = K_DEF \/ kd = K_INF \/ kd = K_GZ \/ kd = K_FD) by lia.
        rewrite EKD in KC.
        destruct KC as [X|[X|[X|[X|[X|X]]]]];
          [ destruct (proj1 KR X) as (? & Y)| destruct (proj1 KZ X) as (? & Y)| destruct (proj1 KD X) as (? & ? & Y)
          | destruct (proj1 KI X) as (? & ? & Y)| destruct (proj1 KG X) as (? & Y)| destruct (proj1 KF X) as (? & Y)]; congruence. }
      eapply evt_mono.
      { eapply (ser_vm_bad_of librep hp SER_BAD F K d st m s sv c kd); [exact SP| exact MC| exact SPR| lia| exact NK| exact HRA| reflexivity| exact FRM]. }
      intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m' & -> & FRM' & MI' & SPR' & PR').
      exists 1, t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m'.
      split; [reflexivity|]. split; [exact FRM'|]. split; [exact MI'|]. split; [exact SPR'|]. split; [exact PR'|].
      try rewrite EP. cbn [ser_valS]. reflexivity.
  Qed.
End SerCallS.
