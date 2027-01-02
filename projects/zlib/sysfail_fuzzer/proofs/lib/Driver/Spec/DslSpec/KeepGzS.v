(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState StrError GzErrorS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS GzOpenArmS GzCfgArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen ZArmsGenS ZArmsGenS48 ZArmsModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import KeepGzS2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudConcS BlkConcS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

 
Section KeepCap.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Lemma KR_keep_capS : forall kind cap p, KR (ZArmsD.keep_capD dmalloc dfree kind cap p).
  Proof.
    intros kind cap p. unfold ZArmsD.keep_capD, DslPrimD.ret. destruct p as [|b p]; [apply KH_KR, KH_ret|].
    apply KR_bind; [apply KH_KR, KH_dup| intros q]. destruct q as [bs|]; [| apply KH_KR, KH_ret].
    apply KR_bind; [| intros; apply KH_KR, KH_ret].
    apply KR_hput. intros z ds E. injection E as E. unfold obj_of_kind in E.
    destruct (kind =? K_ZBUF); discriminate E.
  Qed.

   
  Lemma forget_first_nthN : forall kind same (hs : list (handle zobj)) (i : N),
    nthN i (forget_first kind same hs) h_empty = h_empty \/ nthN i (forget_first kind same hs) h_empty = nthN i hs h_empty.
  Proof.
    intros kind same hs. induction hs as [|e r IH]; intros i; cbn [forget_first]; [left; reflexivity|].
    match goal with |- context [if ?b then _ else _] => destruct b end.
    - cbn [nthN]. destruct (i =? 0)%N; [left; reflexivity| right; reflexivity].
    - cbn [nthN]. destruct (i =? 0)%N; [right; reflexivity| apply IH].
  Qed.

   
  Lemma KR_modify_forget_fdS : forall fd,
    KR (modifyD (fun d : dstate ptr zt zobj => sd_h d (forget_fd fd (d_h d))) (St:=St)).
  Proof.
    intros fd d0. apply dT_modify. intros d R i z ds Hs. destruct d. cbn in Hs. unfold forget_fd in Hs.
    destruct (forget_first_nthN K_FD (same_fd fd) d_h i) as [E|E]; rewrite E in Hs.
    - exfalso. unfold h_empty in Hs. cbn in Hs. discriminate Hs.
    - exact (R i z ds Hs).
  Qed.

   
  Lemma KR_gz_extrasS : forall k, KR (ZArmsD.gz_extrasD (St:=St) (ptr:=ptr) k).
  Proof. induction k as [|k IH]; cbn [ZArmsD.gz_extrasD]; repeat (first [exact IH | kr_gz_step]). Qed.
End KeepCap.

 
Ltac kr_gzx :=
  repeat (first [ apply KR_keep_capS | apply KR_modify_forget_fdS | apply KR_gz_extrasS
                | lazymatch goal with |- KR ZArmsD.gz_modeD => unfold ZArmsD.gz_modeD end
                | kr_gz_step ]).

 
Lemma KR_gz28 : forall sc : Z, KR (ZArmsModelS.ZSTEPS sc 28%N).
Proof.
  intros sc. change (ZArmsModelS.ZSTEPS sc 28%N) with (@SysArmsS.op_sys_plan PState bptr ps_so set_so_ps).
  unfold SysArmsS.op_sys_plan. kr_gzx.
Qed.

Lemma KR_gz29 : forall sc : Z, KR (ZArmsModelS.ZSTEPS sc 29%N).
Proof.
  intros sc. change (ZArmsModelS.ZSTEPS sc 29%N) with (@SysArmsS.op_file_set PState bptr ps_so set_so_ps).
  unfold SysArmsS.op_file_set. kr_gzx.
Qed.

Lemma KR_gz30 : forall sc : Z, KR (ZArmsModelS.ZSTEPS sc 30%N).
Proof.
  intros sc. change (ZArmsModelS.ZSTEPS sc 30%N) with (@SysArmsS.op_file_get PState bptr raw_malloc raw_free ps_so set_so_ps).
  unfold SysArmsS.op_file_get. kr_gzx.
Qed.

Lemma KR_gz31 : forall sc : Z, KR (ZArmsModelS.ZSTEPS sc 31%N).
Proof.
  intros sc. change (ZArmsModelS.ZSTEPS sc 31%N) with (@SysArmsS.op_file_unlink PState bptr ps_so set_so_ps).
  unfold SysArmsS.op_file_unlink. kr_gzx.
Qed.

Lemma KR_gz32 : forall sc : Z, KR (ZArmsModelS.ZSTEPS sc 32%N).
Proof.
  intros sc. change (ZArmsModelS.ZSTEPS sc 32%N) with (@SysArmsS.op_sys_stat PState bptr ps_so set_so_ps).
  unfold SysArmsS.op_sys_stat. kr_gzx.
Qed.

Lemma KR_gz34 : forall sc : Z, KR (ZArmsModelS.ZSTEPS sc 34%N).
Proof.
  intros sc. change (ZArmsModelS.ZSTEPS sc 34%N) with (@SysArmsS.op_fd_close PState bptr ps_so set_so_ps).
  unfold SysArmsS.op_fd_close. kr_gzx.
Qed.

 
Lemma KR_gz35 : forall sc : Z, KR (ZArmsModelS.ZSTEPS sc 35%N).
Proof.
  intros sc. change (ZArmsModelS.ZSTEPS sc 35%N) with (@GzOpenArmS.op_gz_open PState bptr raw_malloc raw_free ps_so set_so_ps).
  unfold GzOpenArmS.op_gz_open. kr_gzx.
Qed.

Lemma KR_gz36 : forall sc : Z, KR (ZArmsModelS.ZSTEPS sc 36%N).
Proof.
  intros sc. change (ZArmsModelS.ZSTEPS sc 36%N) with (@GzCfgArmsS.op_gz_dopen PState bptr raw_malloc raw_free ps_so set_so_ps).
  unfold GzCfgArmsS.op_gz_dopen. kr_gzx.
Qed.

Lemma KR_gz37 : forall sc : Z, KR (ZArmsModelS.ZSTEPS sc 37%N).
Proof.
  intros sc. change (ZArmsModelS.ZSTEPS sc 37%N) with (@GzCfgArmsS.op_gz_buffer PState bptr ps_so set_so_ps).
  unfold GzCfgArmsS.op_gz_buffer. kr_gzx.
Qed.

Lemma KR_gz38 : forall sc : Z, KR (ZArmsModelS.ZSTEPS sc 38%N).
Proof.
  intros sc.
  change (ZArmsModelS.ZSTEPS sc 38%N)
    with (@GzCfgArmsS.op_gz_setparams PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m (@GzErrorS.gz_error_h)).
  unfold GzCfgArmsS.op_gz_setparams. kr_gzx.
Qed.

 
Lemma KR_step_ge28S : forall (sc : Z) zsd zsi zsg zsf (k : N), (28 <= k)%N -> KR (ZArmsModelS.ZSTEPS sc k) ->
  KR (dtD_step (zlib_targetSP (ZArmsModelS.ZSTEPS sc) ZArmsModelS.ZKD ZArmsModelS.ZKI ZArmsModelS.ZKG zsd zsi zsg zsf) k).
Proof.
  intros sc zsd zsi zsg zsf k Hk HK.
  cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e].
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_stepS.
  replace (k =? 27)%N with false by (symmetry; apply N.eqb_neq; lia).
  replace (28 <=? k)%N with true by (symmetry; apply N.leb_le; exact Hk).
  cbv beta iota.
  repeat (first [exact HK | kr_gz_step]).
Qed.

 
Definition bud_gzS (k : N) : bool :=
  match k with
  | 28%N | 29%N | 30%N | 31%N | 32%N | 34%N | 35%N | 36%N | 37%N | 38%N
  | 45%N | 46%N | 47%N | 52%N | 53%N | 54%N | 56%N | 57%N | 58%N => true
  | _ => false
  end.

Lemma bud_gzS_ge28 : forall k, bud_gzS k = true -> (28 <= k)%N.
Proof. intros k Hk. destruct k as [|p]; [discriminate Hk|]. repeat (destruct p as [p|p|]; try discriminate Hk); lia. Qed.

Lemma KR_gzS : forall (sc : Z) (k : N), bud_gzS k = true -> KR (ZArmsModelS.ZSTEPS sc k).
Proof.
  intros sc k Hk. destruct k as [|p]; [discriminate Hk|].
  repeat (destruct p as [p|p|]; try discriminate Hk);
    lazymatch goal with
    | |- context [Npos 28] => exact (KR_gz28 sc)
    | |- context [Npos 29] => exact (KR_gz29 sc)
    | |- context [Npos 30] => exact (KR_gz30 sc)
    | |- context [Npos 31] => exact (KR_gz31 sc)
    | |- context [Npos 32] => exact (KR_gz32 sc)
    | |- context [Npos 34] => exact (KR_gz34 sc)
    | |- context [Npos 35] => exact (KR_gz35 sc)
    | |- context [Npos 36] => exact (KR_gz36 sc)
    | |- context [Npos 37] => exact (KR_gz37 sc)
    | |- context [Npos 38] => exact (KR_gz38 sc)
    | |- context [Npos 45] => exact (KeepGzS2.KR_gz45 sc)
    | |- context [Npos 46] => exact (KeepGzS2.KR_gz46 sc)
    | |- context [Npos 47] => exact (KeepGzS2.KR_gz47 sc)
    | |- context [Npos 52] => exact (KeepGzS2.KR_gz52 sc)
    | |- context [Npos 53] => exact (KeepGzS2.KR_gz53 sc)
    | |- context [Npos 54] => exact (KeepGzS2.KR_gz54 sc)
    | |- context [Npos 56] => exact (KeepGzS2.KR_gz56 sc)
    | |- context [Npos 57] => exact (KeepGzS2.KR_gz57 sc)
    | |- context [Npos 58] => exact (KeepGzS2.KR_gz58 sc)
    end.
Qed.

 
Theorem bud_keep_gzS : forall (sc : Z) zsd zsi zsg zsf (k : N), bud_gzS k = true ->
  BudLift.bud_keep (ZArmsModelS.ZSTEPS sc) ZArmsModelS.ZKD ZArmsModelS.ZKI ZArmsModelS.ZKG zsd zsi zsg zsf (fun _ => True) k.
Proof.
  intros sc zsd zsi zsg zsf k Hk d s B _ _ _ BD.
  apply tall_of_KRS; [| exact BD].
  exact (KR_step_ge28S sc zsd zsi zsg zsf k (bud_gzS_ge28 k Hk) (KR_gzS sc k Hk)).
Qed.

Theorem blk_keep_gzS : forall (sc : Z) zsd zsi zsg zsf (k : N), bud_gzS k = true ->
  BlkLift.blk_keep (ZArmsModelS.ZSTEPS sc) ZArmsModelS.ZKD ZArmsModelS.ZKI ZArmsModelS.ZKG zsd zsi zsg zsf (fun _ => True) k.
Proof.
  intros sc zsd zsi zsg zsf k Hk d s B _ _ _ _ KD.
  apply tall_of_KR_blkS; [| exact KD].
  exact (KR_step_ge28S sc zsd zsi zsg zsf k (bud_gzS_ge28 k Hk) (KR_gzS sc k Hk)).
Qed.
