(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzReadFuel GzErrorS StrError SysState ZHooksS
  GzReadF2Keep GzRdErrno GzipReadSmallCopyModel GzipReadFileReloadModel GzipReadSmallCopyError GzipReadFileErrorModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
Import ListNotations. Local Open Scope Z_scope.
Local Notation fetch fuel g:=(GzReadFuel.rd_fetch StrError.strerror_m ZHooksD.G0 fuel g).
Module Copy:=GzipReadSmallCopyModel.
Local Notation ghost := ZHooksS.mkGS.
Local Notation hk := (ZHooksS.hooksS ZHooksD.G0).

Lemma file_result fuel g bo oo t sc cfg sy err r bytes next e :
  (GzReadM.GZ_RD_FUEL<=fuel)%nat -> gz_how g=COPY -> gz_out g=Some (bo,oo) ->
  (gz_err g=0 \/ gz_err g= -5 \/ gz_again g<>0) ->
  GzLoadKitP.load_run (S (Z.to_nat (2*gz_size g))) (gz_fd g) (2*gz_size g) [] sy 0=(r,bytes,next,e) ->
  fetch fuel g (ghost t sc cfg sy err [])=Copy.result g bo oo r bytes e (ghost t sc cfg next e []).
Proof.
  intros enough how opened guard trace.
  destruct fuel as [|f].
  { apply Nat2Z.inj_le in enough;unfold GzReadM.GZ_RD_FUEL in enough.
    rewrite Z2Nat.id in enough by (apply Z.leb_le;reflexivity).
    change (4*(1048576+3*65536+32768)+64<=0) in enough;lia. }
  assert (gate:(GzReadM.gz_serious g && (gz_again g=?0))%bool=false).
  { destruct guard as [ok|[buf|again]];[unfold GzReadM.gz_serious,Z_OK;rewrite ok;reflexivity|
      unfold GzReadM.gz_serious,GzReadM.Z_BUF_ERROR;rewrite buf;reflexivity|apply Z.eqb_neq in again;rewrite again;apply Bool.andb_false_r]. }
  apply Copy.fetch_result;assumption.
Qed.

Lemma ordinary fuel g bo oo t sc cfg sy err r bytes next e :
  (GzReadM.GZ_RD_FUEL<=fuel)%nat -> gz_how g=COPY -> 0<gz_size g -> gz_out g=Some (bo,oo) ->
  (gz_err g=0 \/ gz_err g= -5 \/ gz_again g<>0) ->
  GzReadF2Keep.rd_f2 g (ZHooksS.mkGS t sc cfg sy err []) -> SysState.sys_wf sy -> GzRdErrno.erange err ->
  Copy.ordinary r e bytes ->
  GzLoadKitP.load_run (S (Z.to_nat (2*gz_size g))) (gz_fd g) (2*gz_size g) [] sy 0=(r,bytes,next,e) ->
  let h:=Copy.fetched g bo oo r bytes in let final:=ZHooksS.mkGS t sc cfg next e [] in
  fetch fuel g (ZHooksS.mkGS t sc cfg sy err [])=Prog.MRet ((0,h),final) /\
  GzReadF2Keep.rd_f2 h final /\ SysState.sys_wf next /\ GzRdErrno.erange e.
Proof.
  intros enough how pos opened guard file wf signed ord trace h final.
  assert (ran:fetch fuel g (ghost t sc cfg sy err [])=Prog.MRet ((0,h),final)).
  { rewrite (file_result fuel g bo oo t sc cfg sy err r bytes next e enough how opened guard trace),
      (Copy.ordinary_result g bo oo r bytes e ord);reflexivity. }
  split;[exact ran|]. split;[exact (GzReadF2Keep.fetch_f2 ZHooksD.G0 fuel fuel g _ _ _ file ran)|].
  split;[exact (GzipReadFileReloadModel.load_wf g (2*gz_size g) sy r bytes next e ltac:(lia) wf trace)|
    exact (GzRdErrno.gz_fetch_errno ZHooksD.G0 fuel fuel g (ZHooksS.mkGS t sc cfg sy err []) (0,h) final signed ran)].
Qed.

Lemma reported fuel g bo oo t sc cfg sy err r bytes next e :
  (GzReadM.GZ_RD_FUEL<=fuel)%nat -> gz_how g=COPY -> gz_out g=Some (bo,oo) ->
  (gz_err g=0 \/ gz_err g= -5 \/ gz_again g<>0) -> r<0 -> GzipReadFileErrorModel.report e bytes ->
  GzLoadKitP.load_run (S (Z.to_nat (2*gz_size g))) (gz_fd g) (2*gz_size g) [] sy 0=(r,bytes,next,e) ->
  fetch fuel g (ghost t sc cfg sy err []) =
  ZIface.sbind (GzErrorS.gz_error_h hk (Copy.stored bo oo bytes (GzipReadSmallCopyError.flagged g e)) (-1)
    (Some (StrError.strerror_m e))) (fun h=>ZIface.sret (-1,h)) (ghost t sc cfg next e []).
Proof.
  intros enough how opened guard failed reports trace.
  rewrite (file_result fuel g bo oo t sc cfg sy err r bytes next e enough how opened guard trace).
  unfold Copy.result;rewrite (proj2 (Z.ltb_lt r 0) failed).
  assert (no_retry:((e=?SysState.EAGAIN) && negb (length bytes=?0)%nat)%bool=false).
  { destruct reports as [other| ->];[now rewrite (proj2 (Z.eqb_neq _ _) other)|now rewrite Bool.andb_false_r]. }
  rewrite no_retry.
  exact (f_equal (fun m=>m (ghost t sc cfg next e []))
    (GzipReadSmallCopyError.filed_bind hk bo oo bytes (GzipReadSmallCopyError.flagged g e) e (fun h=>ZIface.sret (-1,h)))).
Qed.
