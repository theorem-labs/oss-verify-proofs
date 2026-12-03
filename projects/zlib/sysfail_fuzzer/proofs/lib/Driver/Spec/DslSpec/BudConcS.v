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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelS ZArmsGenS ZArmsGenS48.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export BudLift.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

 
Lemma step_le26S : forall (sc : Z) zsd zsi zsg zsf (k : N) (d : DS) (s : PState), (k <= 26)%N ->
  dtD_step (zlib_targetSP (ZArmsModelS.ZSTEPS sc) ZArmsModelS.ZKD ZArmsModelS.ZKI ZArmsModelS.ZKG zsd zsi zsg zsf) k d s
  = z_stepD_all raw_malloc raw_free ps_so set_so_ps k d s.
Proof.
  intros sc zsd zsi zsg zsf k d s Hk.
  cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e].
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_stepS.
  replace (k =? 27)%N with false by (symmetry; apply N.eqb_neq; lia).
  replace (28 <=? k)%N with false by (symmetry; apply N.leb_gt; lia).
  unfold ZArmsModelS.ZSTEPS, ZArmsGenS48.z_stepS_fin, ZArmsGenS.z_stepS_allP.
  replace (k <=? 26)%N with true by (symmetry; apply N.leb_le; exact Hk).
  reflexivity.
Qed.

 
Lemma tall_of_KRS : forall (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PState bptr zt zobj Z) (d : DS) s B,
  KR m -> dbud B d -> tall (fun p : (Z * DS) * PState => dbud (B + BUD_W) (snd (fst p))) (m d s).
Proof.
  intros m d s B H BD. eapply tall_mono; [exact (KR_dbud m B H d s BD)|]. cbn. intros p Hp.
  eapply dbud_mono; [exact Hp| unfold BUD_W; lia].
Qed.

 
Definition bud_ndS (k : N) : bool :=
  match k with
  | 0%N | 1%N | 2%N | 14%N | 15%N | 16%N | 17%N | 18%N | 19%N | 20%N | 21%N | 22%N | 23%N | 24%N | 25%N | 26%N => true
  | _ => false
  end.

Lemma bud_ndS_le : forall k, bud_ndS k = true -> (k <= 26)%N.
Proof. intros k Hk. destruct k as [|p]; [lia|]. repeat (destruct p as [p|p|]; try discriminate Hk); lia. Qed.

Theorem bud_keep_ndS : forall (sc : Z) zsd zsi zsg zsf (k : N), bud_ndS k = true ->
  BudLift.bud_keep (ZArmsModelS.ZSTEPS sc) ZArmsModelS.ZKD ZArmsModelS.ZKI ZArmsModelS.ZKG zsd zsi zsg zsf (fun _ => True) k.
Proof.
  intros sc zsd zsi zsg zsf k Hk d s B _ _ _ BD.
  rewrite (step_le26S sc zsd zsi zsg zsf k d s (bud_ndS_le k Hk)).
  apply tall_of_KRS; [| exact BD].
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

 
Definition bud_dfS (k : N) : bool :=
  match k with
  | 3%N | 5%N | 6%N | 7%N | 8%N | 9%N | 11%N | 12%N => true
  | _ => false
  end.

Lemma bud_dfS_le : forall k, bud_dfS k = true -> (k <= 26)%N.
Proof. intros k Hk. destruct k as [|p]; [lia|]. repeat (destruct p as [p|p|]; try discriminate Hk); lia. Qed.

Theorem bud_keep_dfS : forall (sc : Z) zsd zsi zsg zsf (k : N), bud_dfS k = true ->
  BudLift.bud_keep (ZArmsModelS.ZSTEPS sc) ZArmsModelS.ZKD ZArmsModelS.ZKI ZArmsModelS.ZKG zsd zsi zsg zsf (fun _ => True) k.
Proof.
  intros sc zsd zsi zsg zsf k Hk d s B HB _ _ BD.
  assert (H0 : 0 <= B) by (unfold BUD_F in HB; lia).
  rewrite (step_le26S sc zsd zsi zsg zsf k d s (bud_dfS_le k Hk)).
  destruct k as [|p]; [discriminate Hk|].
  repeat (destruct p as [p|p|]; try discriminate Hk);
    lazymatch goal with
    | |- context [Npos 3] => exact (kb_op3 raw_malloc raw_free ps_so set_so_ps B H0 d s BD)
    | |- context [Npos 5] => exact (kb_op5 raw_malloc raw_free ps_so set_so_ps B H0 d s BD)
    | |- context [Npos 6] => exact (kb_op6 raw_malloc raw_free ps_so set_so_ps B H0 d s BD)
    | |- context [Npos 7] => exact (kb_op7 raw_malloc raw_free ps_so set_so_ps B H0 d s BD)
    | |- context [Npos 8] => exact (kb_op8 raw_malloc raw_free ps_so set_so_ps B H0 d s BD)
    | |- context [Npos 9] => exact (kb_op9 raw_malloc raw_free ps_so set_so_ps B H0 d s BD)
    | |- context [Npos 11] => exact (kb_op11 raw_malloc raw_free ps_so set_so_ps B H0 d s BD)
    | |- context [Npos 12] => exact (kb_op12 raw_malloc raw_free ps_so set_so_ps B H0 d s BD)
    end.
Qed.

 
Theorem bud_keep_13S : forall (sc : Z) zsd zsi zsg zsf,
  BudLift.bud_keep (ZArmsModelS.ZSTEPS sc) ZArmsModelS.ZKD ZArmsModelS.ZKI ZArmsModelS.ZKG zsd zsi zsg zsf
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.BudKeepC.PSd 13%N.
Proof.
  intros sc zsd zsi zsg zsf d s B HB DI PS BD.
  assert (Hk : (13 <= 26)%N) by lia. rewrite (step_le26S sc zsd zsi zsg zsf 13 d s Hk).
  apply (kb_op13 raw_malloc raw_free ps_so set_so_ps B HB d s).
  split; [exact BD| split; [exact PS| split; [exact (di_bytes _ DI)| exact (vw_prog _ (di_wf _ DI))]]].
Qed.

Theorem bud_keep_pushS : forall (sc : Z) zsd zsi zsg zsf,
  BudLift.bud_keep (ZArmsModelS.ZSTEPS sc) ZArmsModelS.ZKD ZArmsModelS.ZKI ZArmsModelS.ZKG zsd zsi zsg zsf
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.BudKeepC.PSd 10%N.
Proof.
  intros sc zsd zsi zsg zsf d s B HB DI PS BD.
  assert (Hk : (10 <= 26)%N) by lia. rewrite (step_le26S sc zsd zsi zsg zsf 10 d s Hk).
  apply (kb_op10 raw_malloc raw_free ps_so set_so_ps B HB d s).
  split; [exact BD| split; [exact PS| split; [exact (di_bytes _ DI)| exact (vw_prog _ (di_wf _ DI))]]].
Qed.

Theorem bud_keep_paramsS : forall (sc : Z) zsd zsi zsg zsf,
  BudLift.bud_keep (ZArmsModelS.ZSTEPS sc) ZArmsModelS.ZKD ZArmsModelS.ZKI ZArmsModelS.ZKG zsd zsi zsg zsf
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.BudKeepC.PSd 4%N.
Proof.
  intros sc zsd zsi zsg zsf d s B HB DI PS BD.
  assert (Hk : (4 <= 26)%N) by lia. rewrite (step_le26S sc zsd zsi zsg zsf 4 d s Hk).
  apply (kb_op4 raw_malloc raw_free ps_so set_so_ps B HB d s).
  split; [exact BD| split; [exact PS| split; [exact (di_bytes _ DI)| exact (vw_prog _ (di_wf _ DI))]]].
Qed.
