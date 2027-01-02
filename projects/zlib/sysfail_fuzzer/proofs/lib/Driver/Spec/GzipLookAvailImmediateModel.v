(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLookAvailModel GzipAvailModel GzipReadFileErrorModel GzReadM GzReadFacts GzReadRunPf GzReadRun SysState StrError ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
Import ListNotations. Local Open Scope Z_scope.

Definition immediate g sys :=
  if ((gz_err g=?0) || (gz_err g=? -5))%bool then
    if gz_eof g=?0 then
       let n:=gz_size g-gz_avail_in g in let '(rc,bytes,_,er):=GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] sys 0 in
       let avail:=gz_avail_in g+Z.of_nat (length bytes) in
       (rc= -1 /\ GzipReadFileErrorModel.report er bytes) \/
       (GzipAvailModel.accepted rc er bytes /\ (avail=0 \/ (gz_junk g<>0 /\ rc<0 /\ avail<4)))
    else gz_avail_in g=0 \/ (gz_junk g<>0 /\ gz_again g<>0 /\ gz_avail_in g<4)
  else True.

Theorem terminal garb g t sc cfg sys er log code h gs :
  GzReadM.gz_rhinv g -> 0<gz_size g -> immediate g sys ->
  GzipLookAvailModel.refill (ZHooksS.hooksS garb) g (ZHooksS.mkGS t sc cfg sys er log)=Prog.MRet ((code,h),gs) ->
  GzipLookAvailModel.terminal g code h.
Proof.
  intros rh size choice ran. unfold immediate in choice.
  destruct ((gz_err g=?0) || (gz_err g=? -5))%bool eqn:okay.
  - apply Bool.orb_true_iff in okay;repeat rewrite Z.eqb_eq in okay. destruct (Z.eqb_spec (gz_eof g) 0) as [eof|eof].
    + destruct (GzReadM.gz_rhinv_bufs g rh ltac:(lia)) as [[bi [ii input]] _].
      set (n:=gz_size g-gz_avail_in g) in *. destruct (GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] sys 0) as [[[r got] sy] finalerr] eqn:read.
      destruct choice as [[-> failed]|[allowed limit]].
      * left;eapply GzipLookAvailModel.report_code;[exact okay|exact eof|exact input|exact read|exact failed|exact ran].
      * unfold GzipLookAvailModel.refill in ran. rewrite (GzipAvailModel.run_accepted StrError.strerror_m garb g bi ii t sc cfg sys er log r got sy finalerr okay eof input read allowed) in ran.
        injection ran as <- <- _. right;split;[reflexivity|]. destruct limit as [zero|[junk [neg short]]].
        -- left;exact zero.
        -- right;split;[exact junk|]. split;[change ((if r<?0 then 1 else 0)<>0);rewrite (proj2 (Z.ltb_lt _ _) neg);lia|exact short].
    + unfold GzipLookAvailModel.refill in ran. rewrite (GzReadFacts.gz_avail_m_eof StrError.strerror_m _ _ _ _ okay eof) in ran.
      injection ran as <- <- _. right;exact (conj eq_refl choice).
  - apply Bool.orb_false_iff in okay as [no0 no5];apply Z.eqb_neq in no0,no5. unfold GzipLookAvailModel.refill in ran.
    rewrite (GzReadFacts.gz_avail_m_err StrError.strerror_m _ _ _ _ no0 no5) in ran;injection ran as <- _ _;now left.
Qed.

Lemma fields garb g gs code h final :
  GzReadM.gz_rhinv g -> GzReadRun.gz_msgok g -> SysState.sys_wf (ZHooksS.gs_sys gs) ->
  GzipLookAvailModel.refill (ZHooksS.hooksS garb) g gs=Prog.MRet ((code,h),final) ->
  gz_how h=gz_how g /\ gz_junk h=gz_junk g /\ gz_direct h=gz_direct g /\ gz_size h=gz_size g /\ gz_out h=gz_out g /\ gz_have h=gz_have g.
Proof.
  intros rh msg wf ran.
  destruct (GzReadRunPf.gz_avail_runL2 garb g (GzReadRunPf.ilt_of_rhinvE g (conj rh msg)) gs wf)
    as ([r h1] & gs1 & es & got & _ & _ & _ & _ & _ & _ & _ & _ & _ & eqs).
  unfold GzipLookAvailModel.refill in ran. rewrite ran in got;inversion got;subst.
  unfold GzReadRunPf.ravail in eqs;cbn [snd] in eqs;tauto.
Qed.
