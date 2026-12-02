(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsGen. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import BudKeepB. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import BudKeepC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudConcS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import BlkKeepPs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export BlkLift.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

 
Lemma tall_of_KR_blkS : forall (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PState bptr zt zobj Z) (d : DS) s,
  KR m -> dblk d -> tall (fun p : (Z * DS) * PState => dblk (snd (fst p))) (m d s).
Proof. intros m d s H KD. exact (KR_dblk m H d s KD). Qed.

 
Theorem blk_keep_ndS : forall (sc : Z) zsd zsi zsg zsf (k : N), bud_ndS k = true ->
  BlkLift.blk_keep (ZArmsModelS.ZSTEPS sc) ZArmsModelS.ZKD ZArmsModelS.ZKI ZArmsModelS.ZKG zsd zsi zsg zsf (fun _ => True) k.
Proof.
  intros sc zsd zsi zsg zsf k Hk d s B _ _ _ _ KD.
  rewrite (step_le26S sc zsd zsi zsg zsf k d s (bud_ndS_le k Hk)).
  apply tall_of_KR_blkS; [| exact KD].
  destruct k as [|p]; [exact (KR_op0 raw_malloc raw_free ps_so set_so_ps)|].
  repeat (destruct p as [p|p|]; try discriminate Hk);
    lazymatch goal with
    | |- context [Npos 1] => exact (KR_op1 raw_malloc raw_free ps_so set_so_ps)
    | |- context [Npos 2] => exact (KR_op2 raw_malloc raw_free ps_so set_so_ps)
    | |- context [Npos 14] => exact (KR_op14 raw_malloc raw_free ps_so set_so_ps)
    | |- context [Npos 15] => exact (KR_op15 raw_malloc raw_free ps_so set_so_ps)
    | |- context [Npos 16] => exact (KR_op16 raw_malloc raw_free ps_so set_so_ps)
    | |- context [Npos 17] => exact (KR_op17 raw_malloc raw_free ps_so set_so_ps)
    | |- context [Npos 18] => exact (KR_op18 raw_malloc raw_free ps_so set_so_ps)
    | |- context [Npos 19] => exact (KR_op19 raw_malloc raw_free ps_so set_so_ps)
    | |- context [Npos 20] => exact (KR_op20 raw_malloc raw_free ps_so set_so_ps)
    | |- context [Npos 21] => exact (KR_op21 raw_malloc raw_free ps_so set_so_ps)
    | |- context [Npos 22] => exact (KR_op22 raw_malloc raw_free ps_so set_so_ps)
    | |- context [Npos 23] => exact (KR_op23 raw_malloc raw_free ps_so set_so_ps)
    | |- context [Npos 24] => exact (KR_op24 raw_malloc raw_free ps_so set_so_ps)
    | |- context [Npos 25] => exact (KR_op25 raw_malloc raw_free ps_so set_so_ps)
    | |- context [Npos 26] => exact (KR_op26 raw_malloc raw_free ps_so set_so_ps)
    end.
Qed.



Definition blk_dfS (k : N) : bool :=
  match k with
  | 3%N | 5%N | 7%N | 8%N | 9%N | 11%N | 12%N => true
  | _ => false
  end.

Lemma blk_dfS_le : forall k, blk_dfS k = true -> (k <= 26)%N.
Proof. intros k Hk. destruct k as [|p]; [lia|]. repeat (destruct p as [p|p|]; try discriminate Hk); lia. Qed.

Theorem blk_keep_dfS : forall (sc : Z) zsd zsi zsg zsf (k : N), blk_dfS k = true ->
  BlkLift.blk_keep (ZArmsModelS.ZSTEPS sc) ZArmsModelS.ZKD ZArmsModelS.ZKI ZArmsModelS.ZKG zsd zsi zsg zsf (fun _ => True) k.
Proof.
  intros sc zsd zsi zsg zsf k Hk d s B _ _ _ _ KD.
  rewrite (step_le26S sc zsd zsi zsg zsf k d s (blk_dfS_le k Hk)).
  destruct k as [|p]; [discriminate Hk|].
  repeat (destruct p as [p|p|]; try discriminate Hk);
    lazymatch goal with
    | |- context [Npos 3] => exact (kk_op3 raw_malloc raw_free ps_so set_so_ps d s KD)
    | |- context [Npos 5] => exact (kk_op5 raw_malloc raw_free ps_so set_so_ps d s KD)
    | |- context [Npos 7] => exact (kk_op7 raw_malloc raw_free ps_so set_so_ps d s KD)
    | |- context [Npos 8] => exact (kk_op8 raw_malloc raw_free ps_so set_so_ps d s KD)
    | |- context [Npos 9] => exact (kk_op9 raw_malloc raw_free ps_so set_so_ps d s KD)
    | |- context [Npos 11] => exact (kk_op11 raw_malloc raw_free ps_so set_so_ps d s KD)
    | |- context [Npos 12] => exact (kk_op12 raw_malloc raw_free ps_so set_so_ps d s KD)
    end.
Qed.

 
Theorem blk_keep_13S : forall (sc : Z) zsd zsi zsg zsf,
  BlkLift.blk_keep (ZArmsModelS.ZSTEPS sc) ZArmsModelS.ZKD ZArmsModelS.ZKI ZArmsModelS.ZKG zsd zsi zsg zsf
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.BudKeepC.PSd 13%N.
Proof.
  intros sc zsd zsi zsg zsf d s B HB DI PS BD KD.
  assert (Hk : (13 <= 26)%N) by lia. rewrite (step_le26S sc zsd zsi zsg zsf 13 d s Hk).
  apply (kk_op13 raw_malloc raw_free ps_so set_so_ps B HB d s).
  split; [split; [exact BD| split; [exact PS| split; [exact (di_bytes _ DI)| exact (vw_prog _ (di_wf _ DI))]]]| exact KD].
Qed.

Theorem blk_keep_pushS : forall (sc : Z) zsd zsi zsg zsf,
  BlkLift.blk_keep (ZArmsModelS.ZSTEPS sc) ZArmsModelS.ZKD ZArmsModelS.ZKI ZArmsModelS.ZKG zsd zsi zsg zsf
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.BudKeepC.PSd 10%N.
Proof.
  intros sc zsd zsi zsg zsf d s B HB DI PS BD KD.
  assert (Hk : (10 <= 26)%N) by lia. rewrite (step_le26S sc zsd zsi zsg zsf 10 d s Hk).
  apply (kk_op10 raw_malloc raw_free ps_so set_so_ps B HB d s).
  split; [split; [exact BD| split; [exact PS| split; [exact (di_bytes _ DI)| exact (vw_prog _ (di_wf _ DI))]]]| exact KD].
Qed.

Theorem blk_keep_paramsS : forall (sc : Z) zsd zsi zsg zsf,
  BlkLift.blk_keep (ZArmsModelS.ZSTEPS sc) ZArmsModelS.ZKD ZArmsModelS.ZKI ZArmsModelS.ZKG zsd zsi zsg zsf
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.BudKeepC.PSd 4%N.
Proof.
  intros sc zsd zsi zsg zsf d s B HB DI PS BD KD.
  assert (Hk : (4 <= 26)%N) by lia. rewrite (step_le26S sc zsd zsi zsg zsf 4 d s Hk).
  apply (kk_op4 raw_malloc raw_free ps_so set_so_ps B HB d s).
  split; [split; [exact BD| split; [exact PS| split; [exact (di_bytes _ DI)| exact (vw_prog _ (di_wf _ DI))]]]| exact KD].
Qed.

Theorem blk_keep_setdictS : forall (sc : Z) zsd zsi zsg zsf,
  BlkLift.blk_keep (ZArmsModelS.ZSTEPS sc) ZArmsModelS.ZKD ZArmsModelS.ZKI ZArmsModelS.ZKG zsd zsi zsg zsf
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.BudKeepC.PSd 6%N.
Proof.
  intros sc zsd zsi zsg zsf d s B HB DI PS BD KD.
  assert (Hk : (6 <= 26)%N) by lia. rewrite (step_le26S sc zsd zsi zsg zsf 6 d s Hk).
  apply (kk_op6 raw_malloc raw_free ps_so set_so_ps B HB d s).
  split; [split; [exact BD| split; [exact PS| split; [exact (di_bytes _ DI)| exact (vw_prog _ (di_wf _ DI))]]]| exact KD].
Qed.
