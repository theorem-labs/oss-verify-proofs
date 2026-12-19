(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzSeekM ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzErrorS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipRewind Require Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipSeek Require Import Spec.
Open Scope Z_scope.

Definition release g env :=
  match gz_msg_freed g with
  | None => env
  | Some b => gs_with env (gs_tick env) (gs_sys env) (gs_errno env) (ZHooksD.ZF b :: gs_log env)
  end.

Definition reposition g env off wh (success : result) :=
  let '(r, err, sys) := SysState.sys_lseek (gs_sys env) (gs_errno env) (gz_fd g) off wh in
  let next := gs_with env (gs_tick env) sys err (gs_log env) in
  if r =? -1 then ((-1, g), next) else (success, release g next).

Definition rewind g env :=
  if gzrewind_ok g
  then reposition g env (gz_start g) SysState.SEEK_SET (0, gz_reset_m g)
  else ((-1, g), env).

Definition compute q env :=
  let g := handle q in
  match gzseek64_plan g (displacement q) (origin q) with
  | SkRefuse => ((-1, g), env)
  | SkCopy disp pos => reposition g env disp SysState.SEEK_CUR (pos, gz_seek_copy g pos)
  | SkBack pos =>
      let '((r, g'), next) := rewind g env in
      (if r =? -1 then (-1, g') else gz_seek_tail g' pos, next)
  | SkTail pos => (gz_seek_tail g pos, env)
  end.

Local Ltac run_seek g :=
  unfold reposition, release, ZIface.sbind, GzErrorS.gz_msg_free_h;
  cbn [hooksS gh_lseek]; unfold sys_step; cbv beta;
  match goal with
  | |- context [SysState.sys_lseek ?s ?e ?fd ?off ?wh] =>
      destruct (SysState.sys_lseek s e fd off wh) as [[r err] sys];
      cbn [Prog.mbind fst snd]; destruct (r =? -1); destruct (gz_msg_freed g); reflexivity
  end.

Theorem rewind_result g env garb :
  GzipRewind.Spec.model g (hooksS garb) env = Prog.MRet (rewind g env).
Proof.
  unfold GzipRewind.Spec.model, gzrewind_m, rewind.
  destruct (gzrewind_ok g); [run_seek g|reflexivity].
Qed.

Theorem seek_result q env garb :
  model q (hooksS garb) env = Prog.MRet (compute q env).
Proof.
  destruct q as [g off wh].
  unfold model, gzseek_m, gzseek64_m, compute. cbn [handle displacement origin].
  destruct (gzseek64_plan g off wh); try reflexivity.
  - run_seek g.
  - unfold ZIface.sbind.
    pose proof (rewind_result g env garb) as Back.
    unfold GzipRewind.Spec.model in Back. rewrite Back.
    destruct (rewind g env) as [[r g'] next]. cbn [Prog.mbind fst snd].
    destruct (r =? -1); reflexivity.
Qed.

Definition effects g env next :=
  gs_tick next = gs_tick env /\ gs_sched32 next = gs_sched32 env /\ gs_cfg next = gs_cfg env /\
  (gs_log next = gs_log env \/ exists b,
    gz_msg_freed g = Some b /\ gs_log next = ZHooksD.ZF b :: gs_log env).

Lemma idle g env : effects g env env.
Proof. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|now left]. Qed.

Lemma reposition_effects g env off wh success :
  effects g env (snd (reposition g env off wh success)).
Proof.
  unfold reposition, release, effects.
  destruct (SysState.sys_lseek _ _ _ _ _) as [[r err] sys].
  destruct (r =? -1); destruct (gz_msg_freed g);
    repeat split; first [left; reflexivity | right; eexists; split; reflexivity].
Qed.

Lemma rewind_effects g env : effects g env (snd (rewind g env)).
Proof. unfold rewind. destruct (gzrewind_ok g); [apply reposition_effects|apply idle]. Qed.

Theorem seek_effects q env : effects (handle q) env (snd (compute q env)).
Proof.
  unfold compute.
  destruct (gzseek64_plan _ _ _); try apply idle.
  - apply reposition_effects.
  - pose proof (rewind_effects (handle q) env) as E.
    destruct (rewind _ _) as [[r g] next]. exact E.
Qed.

Record provider := link {
  image : entrypoint -> layout;
  verified : forall op, contract (image op)
}.

Definition shared {I : Type} (builds : I -> provider) :=
  Spec.shared (fun k : I * entrypoint => image (builds (fst k)) (snd k))
    (fun k => verified (builds (fst k)) (snd k)).
