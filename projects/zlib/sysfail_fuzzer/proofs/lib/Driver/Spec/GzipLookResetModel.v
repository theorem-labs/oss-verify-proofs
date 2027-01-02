(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Inflate InflateState InflateSync ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzReadRunPf GzReadUiPf GzReadFuel
  GzipLookCopyModel GzipLookAvailModel StrError ZHooksS.
Local Open Scope Z_scope.

Definition value ist z :=
  if Inflate.inflateStateCheck ist then (ist,z,ZIface.Z_STREAM_ERROR)
  else Inflate.inflateReset InflateState.ivar_ref (InflateState.iset_wrap ist (InflateState.is_reqwrap ist)) z.
Definition reset g (result:InflateState.inflate_state*ZIface.zstrm*Z) :=
  let '(s,z,_):=result in gz_set_strm (GzInf z s) g.
Definition commit j g result := gz_set_direct 0 (gz_set_junk j (gz_set_how GZIP (reset g result))).
Definition pending g := if gz_junk g=? -1 then 0 else 1.

Theorem pure {T} (hk:ZIface.zhooks T) ist z state : InflateState.is_wbits ist=InflateState.is_reqbits ist ->
  InflateSync.inflateResetH_m hk ist z state=Prog.MRet (value ist z,state).
Proof.
  intros width;unfold value,InflateSync.inflateResetH_m;destruct (Inflate.inflateStateCheck ist) eqn:check.
  - unfold InflateSync.inflateResetH;rewrite check;reflexivity.
  - rewrite (InflateSync.inflateResetH_noop InflateState.ivar_ref hk ist z check width);reflexivity.
Qed.

Lemma embedded {T} (hk:ZHooksS.gzhooks T) g ist z state :
  gz_strm g=GzInf z ist -> InflateState.is_wbits ist=InflateState.is_reqbits ist ->
  GzReadM.gz_inf_reset hk g state=Prog.MRet (reset g (value ist z),state).
Proof.
  intros stream width. unfold GzReadM.gz_inf_reset;rewrite stream;unfold ZIface.sbind.
  rewrite (pure (ZHooksS.gh_z hk) ist z state width);destruct (value ist z) as [[st' z'] code];reflexivity.
Qed.

Theorem forced garb g z ist gs :
  0<gz_size g -> (gz_direct g= -1 \/ gz_junk g=0) -> (gz_junk g<>0 \/ gz_avail_in g<>0) ->
  gz_strm g=GzInf z ist -> InflateState.is_wbits ist=InflateState.is_reqbits ist ->
  GzReadFuel.rd_look StrError.strerror_m (ZHooksS.hooksS garb) g gs=Prog.MRet ((0,commit (pending g) g (value ist z)),gs).
Proof.
  intros size choose current stream width. unfold GzReadFuel.rd_look,GzReadM.gz_look_m,GzReadM.gz_look_alloc.
  rewrite (proj2 (Z.eqb_neq (gz_size g) 0) ltac:(lia));cbn [negb]. unfold ZIface.sbind at 1;cbn [ZIface.sret Prog.mbind fst snd negb].
  assert (route:((gz_direct g=? -1)||(gz_junk g=?0))%bool=true).
  { destruct choose as [-> | ->];[rewrite Z.eqb_refl;reflexivity|rewrite Z.eqb_refl;apply Bool.orb_true_r]. }
  assert (existing:((gz_junk g=?0)&&(gz_avail_in g=?0))%bool=false).
  { destruct current as [juk|got];[rewrite (proj2 (Z.eqb_neq _ _) juk);reflexivity|
      rewrite (proj2 (Z.eqb_neq _ _) got);apply Bool.andb_false_r]. }
  rewrite route,existing. unfold ZIface.sbind;rewrite (embedded _ _ _ _ _ stream width);reflexivity.
Qed.

Theorem header garb g h z ist gs fs :
  0<gz_size g -> gz_direct g<> -1 -> gz_junk g<>0 -> 3<gz_avail_in h -> GzipLookCopyModel.recognised h=true ->
  GzipLookAvailModel.refill (ZHooksS.hooksS garb) g gs=Prog.MRet ((0,h),fs) ->
  gz_strm h=GzInf z ist -> InflateState.is_wbits ist=InflateState.is_reqbits ist ->
  GzReadFuel.rd_look StrError.strerror_m (ZHooksS.hooksS garb) g gs=Prog.MRet ((0,commit 0 h (value ist z)),fs).
Proof.
  intros size direct junk positive magic read stream width. unfold GzReadFuel.rd_look,GzReadM.gz_look_m,GzReadM.gz_look_alloc.
  rewrite (proj2 (Z.eqb_neq (gz_size g) 0) ltac:(lia));cbn [negb]. unfold ZIface.sbind at 1;cbn [ZIface.sret Prog.mbind fst snd negb].
  rewrite (proj2 (Z.eqb_neq _ _) direct),(proj2 (Z.eqb_neq _ _) junk);cbn [orb].
  unfold ZIface.sbind at 1;unfold GzipLookAvailModel.refill in read;rewrite read;cbn [Prog.mbind fst snd].
  change (0=? -1) with false. rewrite (proj2 (Z.eqb_neq (gz_avail_in h) 0) ltac:(lia)),
    (proj2 (Z.ltb_ge (gz_avail_in h) 4) ltac:(lia)),Bool.andb_false_r;cbn [orb].
  unfold GzipLookCopyModel.recognised in magic;rewrite magic;unfold ZIface.sbind;rewrite (embedded _ _ _ _ _ stream width);reflexivity.
Qed.

Theorem after_refill garb g h z ist gs fs :
  0<gz_size g -> gz_junk g=0 -> gz_avail_in g=0 -> 0<gz_avail_in h ->
  GzipLookAvailModel.refill (ZHooksS.hooksS garb) g gs=Prog.MRet ((0,h),fs) ->
  gz_strm h=GzInf z ist -> InflateState.is_wbits ist=InflateState.is_reqbits ist ->
  GzReadFuel.rd_look StrError.strerror_m (ZHooksS.hooksS garb) g gs=Prog.MRet ((0,commit (pending h) h (value ist z)),fs).
Proof.
  intros size junk empty present read stream width. unfold GzReadFuel.rd_look,GzReadM.gz_look_m,GzReadM.gz_look_alloc.
  rewrite (proj2 (Z.eqb_neq (gz_size g) 0) ltac:(lia));cbn [negb].
  unfold ZIface.sbind at 1;cbn [ZIface.sret Prog.mbind fst snd negb].
  rewrite junk,empty;change (0=?0) with true;rewrite Bool.orb_true_r;cbn [andb].
  unfold ZIface.sbind at 1;unfold GzipLookAvailModel.refill in read;rewrite read;cbn [Prog.mbind fst snd].
  change (0=? -1) with false. rewrite (proj2 (Z.eqb_neq (gz_avail_in h) 0) ltac:(lia)).
  unfold ZIface.sbind;rewrite (embedded _ _ _ _ _ stream width);reflexivity.
Qed.

Theorem invariants (garb:Z->Z->Z) g j z ist (gs:ZHooksS.zgS) :
  GzReadM.gz_rhinv g -> GzReadRun.gz_rdW g -> gz_strm g=GzInf z ist ->
  GzReadM.gz_rhinv (commit j g (value ist z)) /\ GzReadRun.gz_rdW (commit j g (value ist z)).
Proof.
  intros rh rd stream. pose proof rd as (_ & wq & _).
  destruct (GzReadRunPf.reset_facts GzReadUiPf.gz_resetH_ui garb g gs (reset g (value ist z)) gs rh rd
    (ex_intro _ z (ex_intro _ ist stream)) (embedded _ _ _ _ _ stream (proj1 (wq _ _ stream)))) as (rh' & rd' & exists_stream).
  split;[apply GzReadRunPf.rhinv_set_junk,GzReadRunPf.rhinv_set_how_gzip;assumption|exact rd'].
Qed.
