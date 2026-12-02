(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA Callee6a ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Stdio_kit StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShzArithA.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpPresSA ArmReadLemA A_minvA ASpKitSA ASpKitFSA ASpCloseSA AFpZoneSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import SA_tr_J SA_tr_V.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require Import SA_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_fmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_vop_libA A_nsiteS A_vsiteA A_runsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpKitSSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_Vchk_lib SA_Vkit SA_Vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CompareLiveLoopA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA CompareNotesA.
From Stdlib Require Import Strings.String.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
Local Notation wz z := (Z_to_bv 64 z).
Module PLm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.

Lemma count_model hp kind dh rows : hs_rel hp dh rows ->
  Z.of_N (DslBytes.lengthN (filter (fun e : DslState.handle zobj =>
      negb (h_kind e =? 0) && ((kind =? 0) || kind_matches_u (h_kind e) kind)) dh)) =
  CompareLiveLoopA.count kind rows.
Proof.
  revert rows. induction dh as [|e dh IH]; intros [|[[tag ptr] size] rows] rel; cbn [hs_rel] in rel; try contradiction.
  - reflexivity.
  - destruct rel as [[eq _] tail]. subst tag.
    unfold kind_matches_u in *. cbn [CompareLiveLoopA.count]. unfold CompareLiveLoopA.weight at 1.
    destruct (negb (h_kind e =? 0) && ((kind =? 0) || (DslBytes.m32 (h_kind e) =? kind))) eqn:test.
    + rewrite list_basics.list.filter_cons_True by (rewrite test; exact I).
      cbn [DslBytes.lengthN]. rewrite N2Z.inj_succ, (IH rows tail). lia.
    + rewrite list_basics.list.filter_cons_False by (rewrite test; exact id). rewrite (IH rows tail). lia.
Qed.

Definition report (tgt : DslRunD.DslTargetD ModelA.PStateA AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj)
    (d : DS) (c : vmc) :=
  let note line ok state := DslMonad.bindD (dsl_vnote psa_so set_so_psa (dtD_limits tgt) line)
                                            (fun _ => DslMonad.retD ok) state in
  if (d_fe d - d_pc d <? 2) then note (DslBytes.s "expect live short FAIL"%string ++ [10]) false d else
  let kind := znth (d_prog d) (d_pc d) in let want := znth (d_prog d) (d_pc d+1) in
  let dn := sd_pc d (d_pc d+2) in
  if DSL_KIND_MAX (dtD_limits tgt) <? kind then
    note (DslBytes.s "expect live kind="%string ++ udecZ kind ++ DslBytes.s " range FAIL"%string ++ [10]) false dn
  else let got := CompareLiveLoopA.count kind (mv_h c) in let ok := want =? got in
    note (DslBytes.s "expect live kind="%string ++ udecZ kind ++ DslBytes.s " want="%string ++ udecZ want ++
          DslBytes.s " got="%string ++ udecZ got ++ DslBytes.s " "%string ++ pass_fail ok ++ [10]) ok dn.

Lemma evaluate tgt (d : DS) st c hp :
  hs_rel hp (d_h d) (mv_h c) -> vm_wf d ->
  vop_checkD psa_so set_so_psa tgt 4 d st = report tgt d c st.
Proof.
  intros rows wf. unfold vop_checkD, fr_avail, report. rewrite A_vop_libA.bindD_pure_evalSA.
  cbv beta iota zeta delta [fst snd DslRun.DSL_VOP_DIGEST DslRun.DSL_VOP_COUNT DslRun.DSL_VOP_LAST DslRun.DSL_VOP_LIVE].
  change (4 =? 1) with false. change (4 =? 2) with false. change (4 =? 3) with false. change (4 =? 4) with true. cbv iota.
  destruct (Z.ltb_spec (d_fe d-d_pc d) 2) as [short|enough].
  { replace (2 <=? Z.to_N (d_fe d-d_pc d))%N with false by (symmetry; apply N.leb_gt; lia). reflexivity. }
  replace (2 <=? Z.to_N (d_fe d-d_pc d))%N with true by (symmetry; apply N.leb_le; lia).
  cbv beta iota zeta delta [negb]. unfold dsl_u8.
  rewrite A_vop_libA.bindD_pure_evalSA. cbv beta.
  replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia).
  cbv beta iota zeta delta [fst snd]. rewrite A_vop_libA.bindD_pure_evalSA. cbv beta.
  change (d_fe (sd_pc d (d_pc d+1)) <=? d_pc (sd_pc d (d_pc d+1))) with (d_fe d <=? d_pc d+1).
  replace (d_fe d <=? d_pc d+1) with false by (symmetry; apply Z.leb_gt; lia).
  cbv beta iota zeta delta [fst snd]. unfold DslMonad.bindD at 1. unfold DslMonad.getD.
  rewrite Monad.mbind_mret. cbv beta iota zeta delta [fst snd].
  change (znth (d_prog (sd_pc d (d_pc d+1))) (d_pc (sd_pc d (d_pc d+1)))) with (znth (d_prog d) (d_pc d+1)).
  change (d_h (sd_pc (sd_pc d (d_pc d+1)) (d_pc (sd_pc d (d_pc d+1))+1))) with (d_h d).
  change (d_pc (sd_pc d (d_pc d+1))) with (d_pc d+1). rewrite sd_pc_sd_pcSA.
  replace (d_pc d+1+1) with (d_pc d+2) by lia.
  set (kind := znth (d_prog d) (d_pc d)). set (want := znth (d_prog d) (d_pc d+1)).
  destruct (DSL_KIND_MAX (dtD_limits tgt) <? kind); [reflexivity|].
  pose proof (count_model hp kind (d_h d) (mv_h c) rows) as counts.
  lazymatch type of counts with Z.of_N ?n = _ => set (num := n) in * end.
  assert (wpos : 0 <= want).
  { unfold want. pose proof (vw_cur _ wf). pose proof (vw_prog _ wf) as bytes.
    rewrite <- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_vop_libA.zbyte_at_to_bytesSA by (first [exact bytes|lia]).
    apply zbyte_at_range. }
  lazymatch goal with |- context [(Z.to_N ?v =? ?n)%N] => change v with want; change n with num end.
  replace ((Z.to_N want =? num)%N) with (want =? CompareLiveLoopA.count kind (mv_h c)).
  { unfold DslBytes.udecN. rewrite counts. reflexivity. }
  destruct (Z.eqb_spec want (CompareLiveLoopA.count kind (mv_h c))); symmetry;
    [apply N.eqb_eq|apply N.eqb_neq]; lia.
Qed.

Lemma modeled {rc : runConstT} RNG tgt (d : DS) st c hp Q ms :
  hs_rel hp (d_h d) (mv_h c) -> vm_wf d -> implMDA RNG (report tgt d c) st Q ms ->
  implMDA RNG (vop_checkD psa_so set_so_psa tgt 4 d) st Q ms.
Proof. intros rel wf. unfold implMDA. rewrite (evaluate tgt d st c hp rel wf). exact (fun h => h). Qed.
