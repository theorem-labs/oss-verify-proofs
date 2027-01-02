(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From Stdlib Require List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_V2_SUB0_walk.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.

From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SnapshotModelA SnapshotNoteA SnapshotFrameA CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslPrimD DslRunD KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SnapshotReport.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpPresSA A_minvA.
Module PL := A_nsiteS.PL.
Module FM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.
Module LN := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_lines.
Module W := SA_V2_SUB0_walk.
Module MD := SnapshotModelA.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Definition live (d : DS) := DslRunD.count_live (d_h d).
Definition line (d : DS) := s "snap digest="%string ++ hex16 (d_digest d) ++ s " steps="%string ++ udecZ (d_steps d)
  ++ s " ok="%string ++ udecZ (d_n_ok d) ++ s " err="%string ++ udecZ (d_n_liberr d)
  ++ s " skip="%string ++ udecZ (d_n_skip d) ++ s " last="%string ++ sdecZ (d_last_rc d)
  ++ s " live="%string ++ udecN (live d) ++ [10].
Definition args (d : DS) := [PL.PA_lu (d_digest d);PL.PA_lu (d_steps d);PL.PA_lu (d_n_ok d);
   PL.PA_lu (d_n_liberr d);PL.PA_lu (d_n_skip d);PL.PA_i (d_last_rc d);PL.PA_u (Z.of_N (live d))].
Lemma encoding (d : DS) c pay cfg :
  vm_rel HP pay cfg d c -> vmc_wf c ->
  A_nsiteS.fmt_staticA AddrAS.d___str__32 FM.FMT_snap_digest = true /\
  A_nsiteS.args_staticA [wz (mv_digest c); wz (mv_steps c); wz (mv_n_ok c); wz (mv_n_liberr c);
     wz (mv_n_skip c); wz (mv_last_rc c); wz (W.live_cntSA (mv_h c))] (args d) /\
  LN.renders FM.FMT_snap_digest (args d) (line d) /\ PL.fp_calls (List.length FM.FMT_snap_digest) FM.FMT_snap_digest (args d) = [] /\
  1 <= zlength (line d) <= 239 /\ Forall (fun ch => 0 <= ch < 256) (line d).
Proof.
  intros REL WF. pose proof (MD.count d c pay cfg REL) as CNT. fold (live d) in CNT.
  assert (B : forall rows, 0<=W.live_cntSA rows <= Z.of_nat (List.length rows)).
  { induction rows as [|[[k p] n] rows IH];cbn [W.live_cntSA List.length];[lia|]. destruct (k=?0);lia. }
  specialize (B (mv_h c)). rewrite (wf_h_len c WF) in B. unfold NHANDLES in B.
  pose proof (wf_last_rc c WF) as RLR. pose proof (wf_digest c WF) as RDG. pose proof (wf_steps c WF) as RST.
  pose proof (wf_n_ok c WF) as RNO. pose proof (wf_n_liberr c WF) as RNL. pose proof (wf_n_skip c WF) as RNS.
  unfold zi31, zu64 in RLR, RDG, RST, RNO, RNL, RNS.
  destruct REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EST & EOK & EER & ESK & _ & ELR & _ & _ & _ & _ & _ & _ & EDG & _).
  unfold line,args. rewrite <- EST, <- EOK, <- EER, <- ESK, <- ELR, <- EDG.
  split; [vm_compute; reflexivity|]. split.
  - cbn [A_nsiteS.args_staticA A_nsiteS.arg_staticA]. rewrite CNT. repeat split;try assumption;try lia;
      first [apply unsigned_lit;lia|rewrite unsigned_lit by lia;apply Z.mod_small;lia|rewrite unsigned_lit_wrap;Z.div_mod_to_equations;lia].
  - split; [apply LN.line_snap_digest;lia|]. split; [apply SnapshotReport.fpc_snap_dgV|]. split; [apply SnapshotReport.snap_dg_lenA|].
    repeat first [apply KitFacts.bytes_ok_app|apply KitFacts.bytes_ok_s|apply KitFacts.bytes_ok_hex16|apply KitFacts.bytes_ok_udecZ
      |apply KitFacts.bytes_ok_sdecZ|apply KitFacts.bytes_ok_udecN|apply KitFacts.bytes_ok_cons; [lia|]|apply KitFacts.bytes_ok_nil].
Qed.
