(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadFuel GzReadM GzRunFacts GzReadRun GzReadDecompBPf
 GzErrorS StrError ZHooksS DslZlibS GzipReadTicks GzipBulkDecompProgress.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadTurnGzipP GzReadProgFactsP GzReadLoopInvP.
Local Open Scope Z_scope.
Definition progress f fuel n acc (v:Z*list Z*gzst) :=
  fun hk=>let '(code,bytes,h):=v in GzReadLoopInvP.PROG f fuel n acc (gz_have h) bytes (code=? -1) (gz_set_have 0 h) hk.
Local Notation loop f fuel n acc g:=(fun hk=>GzReadM.gz_read_loop StrError.strerror_m (@GzErrorS.gz_error_h)
  (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f) hk fuel f n acc g).
Local Notation decomp f n g:=(fun hk=>GzReadFuel.rd_decomp StrError.strerror_m f hk g GzReadM.GzToUser n).
Theorem bound {ptr} limit f fuel n acc (d dx:DState.dstate ptr DslZlibS.zt DslZlibS.zobj) g code bytes h :
  GzipReadTicks.bounded limit (loop f (S fuel) n acc g) (ZHooksS.gs0 d) -> 0<n<=32768 ->
  gz_have g=0 -> (gz_eof g=0 \/ gz_avail_in g<>0) -> gz_how g=GZIP -> 2*gz_size g<=n ->
  GzipBulkDecompProgress.observed f n d g (code,bytes,h) dx -> 0<=gz_have h<=n -> 0<=DState.d_alloc_n dx<2^31 ->
  DState.d_alloc_n dx<=limit /\ GzipReadTicks.bounded limit (progress f fuel n acc (code,bytes,h)) (ZHooksS.gs0 dx).
Proof.
  intros whole width empty live how large (gh & es & run & system & _ & _ & _ & events & [inv bounds] & wf & _ & _ & synced) have room.
  eapply (GzipReadTicks.step limit (decomp f n g) (progress f fuel n acc) (ZHooksS.gs0 d) (code,bytes,h) gh (ZHooksS.gs0 dx)
    8 8 (gz_blks (gz_set_have 0 h)) (fun v kept=>GzReadRun.rrelW (gz_set_have 0 h) v kept));
    try solve [assumption|now rewrite system|cbn [ZHooksS.gs0 ZHooksS.gs_tick];lia].
  - eapply GzipReadTicks.ext;[|exact whole]. cbv beta.
    rewrite GzReadTurnGzipP.gzd_model by (first [assumption|solve [rewrite how;discriminate]|rewrite Z.min_l by lia;exact large|tauto]).
    rewrite !Z.min_l by lia. reflexivity.
  - apply (GzReadProgFactsP.rp_prog_run GzReadDecompBPf.gz_decomp_user_runPdL_B GzReadDecompBPf.gz_decomp_user_runPdS_B);
      [exact have|exact (proj1 inv)|exact bounds].
  - apply GzReadProgFactsP.rp_prog_lfr.
Qed.
