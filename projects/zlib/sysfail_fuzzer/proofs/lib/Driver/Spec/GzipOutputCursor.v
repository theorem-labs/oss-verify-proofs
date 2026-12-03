(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m.
Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompModelL SysState ZHooksS.

Lemma wr_out_cursor fuel g gh ok g' gh' :
  GzWrite_m.wr_out (ZHooksS.hooksS ZHooksD.G0) fuel g gh = Prog.MRet ((ok,g'),gh') ->
  gz_next_in g' = gz_next_in g /\ gz_avail_in g' = gz_avail_in g /\
  gz_self g' = gz_self g /\ gz_blks g' = gz_blks g.
Proof.
  revert g gh. induction fuel as [|f ih]; intros g gh run.
  - cbn in run. injection run as _ <- _. repeat split.
  - destruct (Z_lt_le_dec (GzCompModelL.wnx g) (GzCompModelL.wno g)) as [pending|done].
    + rewrite (GzCompModelL.wr_out_step _ _ _ pending) in run. cbv zeta in run.
      destruct (SysState.sys_write _ _ _ _ _ _) as [[count errno] sys]. cbv beta iota in run.
      destruct (count <? 0) in run.
      * injection run as _ <- _. repeat split.
      * exact (ih _ _ run).
    + rewrite (GzCompModelL.wr_out_done _ _ _ done) in run. injection run as _ <- _. repeat split.
Qed.
