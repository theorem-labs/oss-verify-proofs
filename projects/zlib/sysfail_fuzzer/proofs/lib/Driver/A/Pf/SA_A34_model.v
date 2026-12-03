(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Monad Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS DslZlibDS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation MD := (DslMonad.MD ModelA.PStateA AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).

Definition choice34SA (d : DS) :=
  if DState.d_fe d <=? DState.d_pc d then (0,d)
  else (Prelim.znth (DState.d_prog d) (DState.d_pc d), DState.sd_pc d (DState.d_pc d + 1)).
Definition scan34SA b (d : DS) :=
  DslState.hscan DslZlib.Lz 16 0 (Z.to_N b mod 16)%N DslZlibS.K_FD (DState.d_h d).
Definition slot34SA i (d : DS) := DslBytes.nthN i (DState.d_h d) DslState.h_empty.

Lemma fdclose_hget_valueSA : forall d b d1, choice34SA d = (b,d1) -> forall s : ModelA.PStateA,
  DslPrimD.dsl_hget DslZlib.Lz DslZlibS.K_FD d s =
  Monad.mret (match scan34SA b d1 with None => None | Some i => Some (i,slot34SA i d1) end,d1) s.
Proof.
  intros d b d1 E s. unfold choice34SA in E.
  unfold DslPrimD.dsl_hget, DslPrimD.dsl_choice, DslPrimD.dsl_u8,
         DslMonad.bindD, DslMonad.pureD. rewrite E.
  change (DslState.DSL_HANDLES DslZlib.Lz) with 16%N.
  change (N.to_nat 16) with 16%nat. change ((16 =? 0)%N) with false.
  cbv beta iota zeta delta [DslPrimD.ret DslMonad.retD Monad.mret Monad.mbind ITree.ebind ITree.bind fst snd].
  unfold scan34SA, slot34SA.
  destruct (DslState.hscan DslZlib.Lz 16 0 (Z.to_N b mod 16)%N DslZlibS.K_FD (DState.d_h d1)); reflexivity.
Qed.

Definition close_line34SA fd r e : list Z :=
  DslBytes.s "fd_close fd="%string ++ DslBytes.sdecZ fd ++ DslBytes.s " rc="%string ++
  DslBytes.sdecZ r ++ DslBytes.s " err="%string ++ DslBytes.sdecZ e ++ [10].

Section Row.
Variable zstepS : N -> MD Z.
Hypothesis Z34SA : zstepS 34%N =
  @SysArmsS.op_fd_close ModelA.PStateA AsanCtrl.aptr ModelA.psa_so ModelA.set_so_psa.

Lemma fdclose_skipSA : forall d b d1, choice34SA d = (b,d1) ->
  (match scan34SA b d1 with None => True | Some i => DslState.h_p (slot34SA i d1) = None end) ->
  forall s, zstepS 34%N d s = Monad.mret (DslState.DSL_SKIP,d1) s.
Proof.
  intros d b d1 E Miss s. rewrite Z34SA. unfold SysArmsS.op_fd_close.
  unfold DslMonad.bindD at 1. unfold Monad.mbind at 1.
  rewrite (fdclose_hget_valueSA d b d1 E s).
  destruct (scan34SA b d1) as [i|]; [|reflexivity].
  cbv beta iota zeta delta [Monad.mret ITree.ebind ITree.bind fst snd].
  rewrite Miss. reflexivity.
Qed.

Lemma fdclose_hitSA : forall d b d1 i pfd r e sy,
  choice34SA d = (b,d1) -> scan34SA b d1 = Some i ->
  DslState.h_p (slot34SA i d1) = Some (DslZlibS.ZO_fd pfd) ->
  let fd := DslState.h_n (slot34SA i d1) in
  let t := DState.d_t d1 in
  SysState.sysm_close (DslZlibS.zt_sys t) 0 fd = (r,e,sy) ->
  let d2 := DState.sd_t d1 (DslZlibS.zt_set_errno (DslZlibS.zt_set_sys t sy) e) in
  forall s, zstepS 34%N d s =
    DslMonad.bindD
      (DslZlibDS.znote ModelA.psa_so ModelA.set_so_psa
         (close_line34SA fd r (if r =? 0 then 0 else e)))
      (fun _ => DslPrimD.ret (if r =? 0 then DslState.DSL_OK else DslState.DSL_LIBERR))
      (DState.sd_h d2 (DslZlibS.forget_fd pfd (DState.d_h d2))) s.
Proof.
  intros d b d1 i pfd r e sy E SI HP fd t CL d2 s.
  rewrite Z34SA. unfold SysArmsS.op_fd_close.
  unfold DslMonad.bindD at 1. unfold Monad.mbind at 1.
  rewrite (fdclose_hget_valueSA d b d1 E s), SI.
  cbv beta iota zeta delta [Monad.mret ITree.ebind ITree.bind fst snd].
  rewrite HP.
  cbv beta iota zeta delta [DslPrimD.tget DslPrimD.tput DslPrimD.modify DslMonad.pureD
    DslMonad.modifyD DslMonad.bindD Monad.mbind Monad.mret ITree.ebind ITree.bind fst snd].
  unfold fd, t in CL. rewrite CL. reflexivity.
Qed.
End Row.
