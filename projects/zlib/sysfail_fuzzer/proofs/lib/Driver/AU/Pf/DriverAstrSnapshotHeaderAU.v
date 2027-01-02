(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SnapshotContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrCallsAU DriverAstrSnapshotFactsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SnapshotWalkAU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.

From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SnapshotModelAU DriverAstrSnapshotNoteAU SnapshotFrameAU SerializerFrameAU CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_VNoteSite.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslPrimD DslRunD KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SnapshotReport.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpPresSAU A_minvA.
Module PL := SAU_VNoteSite.PL.
Module FM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.
Module LN := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_lines.
Module W := SnapshotWalkAU.
Module MD := SnapshotModelAU.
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
  SAU_VNoteSite.vnote_fmtSAU AddrAUS.d___str__32 FM.FMT_snap_digest = true /\
  SAU_VNoteSite.vnote_argsSAU [wz (mv_digest c); wz (mv_steps c); wz (mv_n_ok c); wz (mv_n_liberr c);
     wz (mv_n_skip c); wz (mv_last_rc c); wz (W.liveA_count 0 (mv_h c))] (args d) /\
  LN.renders FM.FMT_snap_digest (args d) (line d) /\ PL.fp_calls (List.length FM.FMT_snap_digest) FM.FMT_snap_digest (args d) = [] /\
  1 <= zlength (line d) <= 239 /\ Forall (fun ch => 0 <= ch < 256) (line d).
Proof.
  intros REL WF. pose proof (MD.count d c pay cfg REL) as CNT. fold (live d) in CNT.
  pose proof (W.liveA_count_range 0 (mv_h c)) as B. rewrite (wf_h_len c WF) in B. unfold NHANDLES in B.
  pose proof (wf_last_rc c WF) as RLR. pose proof (wf_digest c WF) as RDG. pose proof (wf_steps c WF) as RST.
  pose proof (wf_n_ok c WF) as RNO. pose proof (wf_n_liberr c WF) as RNL. pose proof (wf_n_skip c WF) as RNS.
  unfold zi31, zu64 in RLR, RDG, RST, RNO, RNL, RNS.
  destruct REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EST & EOK & EER & ESK & _ & ELR & _ & _ & _ & _ & _ & _ & EDG & _).
  unfold line,args. rewrite <- EST, <- EOK, <- EER, <- ESK, <- ELR, <- EDG.
  split; [vm_compute; reflexivity|]. split.
  - cbn [SAU_VNoteSite.vnote_argsSAU SAU_VNoteSite.vnote_argSAU]. rewrite CNT. repeat split;try assumption;try lia;
      first [apply unsigned_lit;lia|rewrite unsigned_lit by lia;apply Z.mod_small;lia|rewrite unsigned_lit_wrap;Z.div_mod_to_equations;lia].
  - split; [apply LN.line_snap_digest;lia|]. split; [apply SnapshotReport.fpc_snap_dgV|]. split; [apply SnapshotReport.snap_dg_lenA|].
    repeat first [apply KitFacts.bytes_ok_app|apply KitFacts.bytes_ok_s|apply KitFacts.bytes_ok_hex16|apply KitFacts.bytes_ok_udecZ
      |apply KitFacts.bytes_ok_sdecZ|apply KitFacts.bytes_ok_udecN|apply KitFacts.bytes_ok_cons; [lia|]|apply KitFacts.bytes_ok_nil].
Qed.
Lemma word m sp (w : word) cs :
  rw_cells psegsAUS m sp (C8 w :: cs) -> bytes_at psegsAUS m sp (u64s [w]).
Proof.
  intro H. pose proof (rw_cells_takeSAU m sp _ 1 H) as C. change (rw_cells psegsAUS m sp [C8 w]) in C.
  exact (proj2 (proj1 C)).
Qed.
Section Header.
Context {rc : runConstT}.
Lemma keep F K SPE R d st m m' c slots sv :
  spctx_okSAU F K SPE -> fpA F R -> MemInvAc DriverAstrRepAU.rep HP AI F R d st m c -> sprivSAU F SPE slots sv m ->
  munch [(ac_sp F-16,ac_sp F)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
  MemInvAc DriverAstrRepAU.rep HP AI F R d st m' c /\ sprivSAU F SPE slots sv m' /\ presFA AI F (winFSAU F SPE) m m'.
Proof.
  intros SP FP MC PR MU WM MI.
  eapply SerializerFrameAU.ser_push_keepSAU with (K:=K); first [eassumption|DriverAstrCallsAU.operation_frame|CoreCallsAU.operation_cell|idtac].
  eapply munch_weaken; [|exact MU]. unfold sub_fp. intros x. cbn [outside fst snd]. lia.
Qed.
End Header.
