(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require MutateAllocationA MutateOutputA SA_A27_tail_stmt SA_A27_s6x_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverRuntimeKitA DriverCloseSiteA RuntimeRawBufferA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require MutateResultModel MutateAllocationModel MutateModel.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Section Joined.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation rep tab := (LibRepFullA.librepFullAH tab).
Lemma output_model bit mode n off mask bs z (d:DS) :
  zlength bs=MutateAllocationModel.requested mode off n ->
  MutateResultModel.finish resv bit mode n off mask (bs,z) d=
    SA_A27_tail_stmt.tail_model27A (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)
      bit (Z.of_N mode) n (off mod n) z (1+Z.of_N mask) (zlength bs) bs d.
Proof. intro size. unfold SA_A27_tail_stmt.tail_model27A. rewrite N2Z.id,size. reflexivity. Qed.

Lemma final_state tab F FB R0 d0 m0 sv r s R ms :
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) R0 R /\
   arm_postSA (rep tab) HP AI F FB 27 d0 m0 sv (wz (ac_gp F)) (wz RATP_A) r s R ms) ->
  MutateAllocationA.final F FB R0 d0 m0 sv r s R ms.
Proof.
  intros [growth result]. split;[exact growth|]. destruct r as [ret dx].
  unfold arm_postSA in *. cbv beta iota in *.
  repeat match type of result with exists _,_ => destruct result as [? result];eexists end.
  destruct result as (out & round & code & (c & la & lb & er & vat & rel & wf & arena & sc & heap & lib & rest) & tail).
  split;[exact out|]. split;[exact round|]. split;[exact code|]. split;[|exact tail].
  exists c,la,lb,er. do 6 (split;[assumption|]). split;[exists tab;exact lib|exact rest].
Qed.

Lemma resume (close:DriverCloseSiteA.close_spec resv) F FB R0 d0 m0 sv R d s m c la lb er p A k lo mid tab bit mode n off mask reported lenS bs
    (x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x22 x23 x25 x27 x28 x29 x30 x31:word) (fr:bvmap 5 word) (fc:bv 32) :
  MutateAllocationA.base resv F FB sv R0 d0 m0 -> fpA F R -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) R0 R ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo (RuntimeRawBufferA.keep_viewA (rep tab) bs (A+16)) HP AI (arm_ctxA F FB) R d s m c ((p,A,k)::la) lb er ->
  dinv d -> ArmKitPA.mfSA 0 d0 d -> dframeA F FB lo mid sv m -> dfkA FB m -> presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m ->
  rw_cells psegsAS m (ac_s1 F+40) [C8 (wz (A+16));C8 (wz (zlength bs))] ->
  rw_cells psegsAS m (ac_s1 F+64) [C8 (wz (Z.b2z bit))] -> rw_cells psegsAS m (ac_s1 F+72) [C8 (wz (MutateModel.kind bit))] ->
  rw_cells psegsAS m (ac_s1 F+112) [C8 (wz n)] ->
  Forall (fun b=>0<=b<256) bs -> 1<=zlength bs<=65536 -> zlength bs=MutateAllocationModel.requested mode off n ->
  (mode<3)%N -> 0<n<2^64 -> 0<=lenS<2^64 -> (mask<255)%N -> ((mode=2)%N -> reported=lenS) -> frm0 fc ->
  implMDA R (MutateResultModel.finish resv bit mode n off mask (bs,reported) d) s (MutateAllocationA.final F FB R0 d0 m0 sv)
    (MS (mkR x1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 (wz (Z.b2z bit)) (wz (ac_sp F)) (wz (ac_s1 F))
      x10 x11 x12 x13 x14 x15 x16 (wz (1+Z.of_N mask)) (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz lenS) x22 x23
      (wz (off mod n)) x25 (wz (Z.of_N mode)) x27 x28 x29 x30 x31)
      fr (wz SA_A27_s6x_stmt.SA27_JOIN) fc None m (seg_rom psegsAS)).
Proof.
  intros ((ok & top & block & count & reserve) & _ & room & _ & _ & kit & _) fp growth pending valid budget frame fake kept
    pair bitcell kindcell sn bytes length size mrange nr lr mr report round.
  rewrite output_model by exact size. eapply ImplAKit.implMDA_mono.
  {
  eapply (MutateOutputA.finish resv close tab F FB d0 m0 sv _ R0 d s m c R la lb er p A k lo mid bs bit (Z.of_N mode) n (off mod n) reported lenS (1+Z.of_N mask));
    first [exact ok|exact top|exact block|exact count|reflexivity|exact fp|exact growth|exact pending|exact valid|exact budget|exact room|exact frame|exact fake|exact kept|
      exact pair|exact bitcell|exact kindcell|exact sn|exact kit|exact reserve|exact bytes|exact length|exact nr|exact lr|exact round|lia]. }
  intros r sx rx ms out. exact (final_state tab F FB R0 d0 m0 sv r sx rx ms out).
Qed.
End Joined.
