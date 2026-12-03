(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFuel GzReadRun GzReadRunPf StrError ZHooksS GzipLookAvailModel.
Local Open Scope Z_scope.

Definition state g :=
  let out:=match gz_out g with Some (bo,oo)=>gz_set_out (Some (bo,GzReadM.write_at oo 0 (GzReadM.gz_in_bytes g))) g | None=>g end in
  gz_set_how COPY (gz_set_avail_in 0 (gz_set_x (gz_avail_in g) 0 (gz_pos g) out)).
Definition recognised g:=((3<?gz_avail_in g) && GzReadM.gz_magic4 (GzReadM.gz_in_bytes g))%bool.

Theorem look garb g gs h fs :
  gz_size g<>0 -> gz_junk g<>0 -> gz_direct g<> -1 ->
  0<gz_avail_in h -> (3<gz_avail_in h \/ gz_again h=0) -> recognised h=false ->
  GzipLookAvailModel.refill (ZHooksS.hooksS garb) g gs=Prog.MRet ((0,h),fs) ->
  GzReadFuel.rd_look StrError.strerror_m (ZHooksS.hooksS garb) g gs=Prog.MRet ((0,state h),fs).
Proof.
  intros size junk direct present sniff header read. unfold GzReadFuel.rd_look,GzReadM.gz_look_m,GzReadM.gz_look_alloc.
  apply Z.eqb_neq in size,junk,direct. rewrite size;cbn [negb]. unfold ZIface.sbind at 1;cbn [ZIface.sret Prog.mbind fst snd negb].
  rewrite direct,junk;cbn [orb]. unfold ZIface.sbind at 1;unfold GzipLookAvailModel.refill in read;rewrite read;cbn [Prog.mbind fst snd].
  change (0=? -1) with false. rewrite (proj2 (Z.eqb_neq (gz_avail_in h) 0) ltac:(lia)).
  assert (stop:((negb (gz_again h=?0))&&(gz_avail_in h<?4))%bool=false).
  { destruct sniff as [enough|clean];[rewrite (proj2 (Z.ltb_ge (gz_avail_in h) 4) ltac:(lia));apply Bool.andb_false_r|rewrite clean;reflexivity]. }
  unfold recognised in header. rewrite stop,header;reflexivity.
Qed.

Theorem fetch garb fuel g gs h fs :
  (gz_err g=0 \/ gz_err g= -5 \/ gz_again g<>0) -> gz_how g=LOOK -> 0<gz_have h ->
  GzReadFuel.rd_look StrError.strerror_m (ZHooksS.hooksS garb) g gs=Prog.MRet ((0,h),fs) ->
  GzReadFuel.rd_fetch StrError.strerror_m garb (S fuel) g gs=Prog.MRet ((0,h),fs).
Proof.
  intros pass how present read. unfold GzReadFuel.rd_fetch,GzReadM.gz_fetch_m.
  assert (gate:(GzReadM.gz_serious g&&(gz_again g=?0))%bool=false).
  { destruct pass as [ok|[again|retry]];[unfold GzReadM.gz_serious,Z_OK;rewrite ok;reflexivity|
      unfold GzReadM.gz_serious,GzReadM.Z_BUF_ERROR;rewrite again;reflexivity|
      rewrite (proj2 (Z.eqb_neq _ _) retry);apply Bool.andb_false_r]. }
  rewrite gate;cbn [GzReadM.gz_fetch_loop];rewrite how,Z.eqb_refl;unfold ZIface.sbind;rewrite read;cbn [Prog.mbind fst snd].
  destruct (gz_how h=?LOOK);[reflexivity|]. rewrite (proj2 (Z.eqb_neq (gz_have h) 0) ltac:(lia));reflexivity.
Qed.

Lemma invariants h :
  GzReadM.gz_rhinv h -> 0<gz_avail_in h -> GzReadRun.gz_wq h -> GzReadRun.gz_ui h ->
  GzReadRun.gz_msgok h -> GzReadRun.gz_rdWB h ->
  GzReadM.gz_rhinv (state h) /\ GzReadRun.gz_wq (state h) /\ GzReadRun.gz_ui (state h) /\
  GzReadRun.gz_msgok (state h) /\ GzReadRun.gz_rdWB (state h) /\ gz_blks (state h)=gz_blks h.
Proof.
  intros rh pos wq ui msg wb. pose proof rh as (_ & _ & _ & _ & _ & span & _).
  destruct (GzReadM.gz_rhinv_bufs h rh ltac:(lia)) as [_ [[bo [oo out]] _]].
  split;[apply GzReadRunPf.copy_inv;[exact rh|lia|lia]|].
  unfold state,gz_blks;rewrite out;exact (conj wq (conj ui (conj msg (conj wb eq_refl)))).
Qed.

Lemma ranges h :
  gz_ranges h -> GzReadM.gz_rhinv h -> gz_have h=0 -> 0<gz_avail_in h ->
  gz_pos h+gz_skip h+gz_avail_in h<=GZ_OFF_MAX -> gz_ranges (state h).
Proof.
  intros bounds rh old positive limit. pose proof rh as (_ & _ & _ & _ & _ & avail & _).
  destruct (GzReadM.gz_rhinv_bufs h rh ltac:(lia)) as [_ [[bo [oo out]] _]].
  destruct bounds as (rh0 & rp & rm & rf & rs & rw & rd & rj & rhw & ra & rst & re & rpa & rl & rsg & rr & rfn & rsk & rer & rai & rao & byteok & sum).
  pose proof byteok as (path & message & input & output);rewrite out in output.
  pose proof (GzReadRunPf.in_bytes_ok h input) as live.
  unfold state;rewrite out. unfold gz_ranges.
  repeat first [apply conj;[assumption|] |apply conj;[change (gz_s32 COPY);unfold gz_s32,COPY;lia|] |
    apply conj;[change (gz_u32 0);unfold gz_u32;lia|] |apply conj;[change (gz_u32 (gz_avail_in h));exact rai|] ].
  split.
  - unfold gz_bytes_ok;split;[exact path|]. split;[exact message|]. split;[exact input|].
    apply GzReadRunPf.write_at_Forall;assumption.
  - change ((0<=gz_skip h /\ 0<=gz_pos h+gz_avail_in h) /\ gz_pos h+gz_skip h+gz_avail_in h<=GZ_OFF_MAX).
    unfold gz_posbound in sum;lia.
Qed.
