(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzCompModelL ZHooksS.
Local Open Scope Z_scope.

Lemma once g ext flush gh err strerror g' rest ret :
  gz_size g <> 0 -> gz_direct g = 0 -> gz_finish g = 0 -> gz_reset g = 0 -> 0 <= gz_avail_in g ->
  GzCompModelL.dl_need g flush 0 = false -> GzWrite_m.defl_step g ext flush = (g',rest,ret,0) -> ret <> -2 ->
  GzWrite_m.gz_comp_x (ZHooksS.hooksS ZHooksD.G0) err strerror g ext flush gh =
    MRet ((0, if flush =? 4 then gz_set_reset 1 g' else g',rest),gh).
Proof.
  intros size direct finish reset input skip step ok.
  assert (room : (gz_avail_out g =? 0) = false).
  { unfold GzCompModelL.dl_need in skip. now apply Bool.orb_false_iff in skip as [room _]. }
  assert (fuel : (0 < GzWrite_m.dfuel g)%nat) by (unfold GzWrite_m.dfuel; lia).
  assert (run : GzWrite_m.dloop (ZHooksS.hooksS ZHooksD.G0) (GzWrite_m.dfuel g) g ext flush 0 gh =
    MRet ((GzWrite_m.CoOk,g',rest),gh)).
  { destruct (GzWrite_m.dfuel g) as [|n]; [lia|]. rewrite (GzCompModelL.dloop_nowr _ _ _ _ _ _ skip).
    unfold GzCompModelL.dl_defl,GzCompModelL.comp_g2. rewrite room,step.
    unfold GzWrite_m.ZW_STREAM_ERROR. now rewrite (proj2 (Z.eqb_neq _ _) ok). }
  unfold GzWrite_m.gz_comp_x. rewrite (proj2 (Z.eqb_neq _ _) size).
  cbn -[GzWrite_m.wr_direct GzWrite_m.gz_comp_tail ZHooksS.hooksS GzWrite_m.werr].
  rewrite direct,finish. unfold GzWrite_m.gz_comp_tail. rewrite reset.
  cbn -[GzWrite_m.dloop GzWrite_m.dfuel ZHooksS.hooksS GzWrite_m.werr].
  unfold sbind at 1. cbv beta. rewrite run. reflexivity.
Qed.
