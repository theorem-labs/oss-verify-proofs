(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompModelL GzCompRunNoWf GzCompRunSPf GzErrorS GzWrite_m GzWriteRun StrError ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
Open Scope Z_scope.

Lemma init_keeps_direct g gh r g' gh' :
  let hk := ZHooksS.hooksS ZHooksD.G0 in
  gz_direct g <> 0 ->
  GzWrite_m.gz_init_m hk (GzErrorS.gz_error_h hk) g gh = Prog.MRet ((r,g'), gh') ->
  r = 0 -> gz_direct g' = gz_direct g.
Proof.
  intros hk direct run ->. unfold GzWrite_m.gz_init_m, ZIface.sbind in run. cbv beta zeta in run.
  apply GzCompModelL.gzc_mbind_ret_inv in run. destruct run as ([allocation s] & _ & run).
  destruct allocation as [[b bytes]|]; cbn [fst snd] in run.
  - rewrite (proj2 (Z.eqb_neq _ _) direct) in run. injection run as <- _. reflexivity.
  - apply GzCompModelL.gzc_mbind_ret_inv in run. destruct run as ([v s'] & _ & run). discriminate.
Qed.

Definition returned r g gh :=
  let hk := ZHooksS.hooksS ZHooksD.G0 in
  exists g' gh', GzWrite_m.gz_init_m hk (GzErrorS.gz_error_h hk) g gh = Prog.MRet ((r,g'), gh').

Lemma initial_cases g gh : GzWriteRun.gz_wokw g -> gz_size g = 0 -> returned (-1) g gh \/ returned 0 g gh.
Proof.
  intros valid size. destruct (GzCompRunNoWf.init_runL6_nowf g valid size gh)
    as ([r g'] & gh' & log & run & _ & _ & _ & _ & _ & _ & _ & _ & _ & cases & _).
  cbn [fst snd] in cases. destruct cases as [[-> _]|[-> _]]; [left|right]; now exists g', gh'.
Qed.



Lemma first_exit_run g ext flush gh :
  let hk := ZHooksS.hooksS ZHooksD.G0 in
  GzWriteRun.gz_wokw g -> gz_size g = 0 -> (gz_direct g <> 0 \/ returned (-1) g gh) ->
  exists r g' gh',
    GzWrite_m.gz_init_m hk (GzErrorS.gz_error_h hk) g gh = Prog.MRet ((r,g'), gh') /\
    GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ext flush gh =
      Prog.MRet ((r,g',ext), gh') /\ gz_avail_in g' = 0 /\ (r = -1 \/ (r = 0 /\ gz_direct g' = 1)).
Proof.
  intros hk wellformed size path.
  destruct (GzCompRunNoWf.init_runL6_nowf g wellformed size gh)
    as ([r g'] & gh' & log & run & _ & _ & _ & _ & _ & _ & _ & _ & _ & cases & _).
  pose proof (GzCompRunSPf.init_avail hk g gh (r,g') gh' run) as avail.
  destruct wellformed as [(md & w8 & w2 & dr & sk & ag & reset & finish & zero & _) _].
  change (gz_avail_in g' = gz_avail_in g) in avail. rewrite (proj2 (proj2 (proj2 (zero size)))) in avail.
  exists r,g',gh'. split; [exact run|]. unfold GzWrite_m.gz_comp_x. rewrite size, Z.eqb_refl.
  unfold ZIface.sbind at 1. cbv beta. rewrite run. cbn [Prog.mbind fst snd].
  cbn [fst snd] in cases. destruct cases as [[-> _]|[-> _]].
  - split; [reflexivity|auto].
  - destruct path as [direct|[v [s denied]]]; [|congruence].
    pose proof (init_keeps_direct g gh 0 g' gh' direct run eq_refl) as same.
    assert (kept : gz_direct g' = 1) by (destruct dr; congruence).
    split; [|auto]. change (0 =? -1) with false.
    rewrite same, (proj2 (Z.eqb_neq _ _) direct). cbn [negb]. unfold ZIface.sbind at 1.
    cbv beta. rewrite avail. cbn [GzWrite_m.wr_direct]. try rewrite avail. reflexivity.
Qed.
