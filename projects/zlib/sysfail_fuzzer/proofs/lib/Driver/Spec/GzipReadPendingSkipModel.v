(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia FunctionalExtensionality.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFuel GzErrorS GzRdSFuel GzReadFuelSPf
  StrError SysState ZHooksS GzipReadFileRetryModel GzipReadAtSkipBufferModel GzipReadSmallCopyModel
  GzipReadSmallCopyError GzipReadFileErrorModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
Import ListNotations. Local Open Scope Z_scope.
Module Buffer := GzipReadAtSkipBufferModel.
Module Small := GzipReadSmallCopyModel.
Module Retry := GzipReadFileRetryModel.
Local Notation hooks := (ZHooksS.gzhooks ZHooksS.zgS).
Local Notation system_hooks := (ZHooksS.hooksS ZHooksD.G0).
Local Notation ghost := ZHooksS.mkGS.
Local Notation read_loop ff := (GzReadM.gz_read_loop StrError.strerror_m (@GzErrorS.gz_error_h)
  (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m ff)).
Local Notation skip_loop ff := (GzReadM.gz_skip_loop StrError.strerror_m (@GzErrorS.gz_error_h)
  (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m ff)).
Local Notation fetch_loop ff := (GzReadM.gz_fetch_m StrError.strerror_m (@GzErrorS.gz_error_h)
  (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m ff)).

Definition read f ff n g (hk:hooks) := ZIface.sbind (read_loop ff hk f ff (n-0) [] g) (Retry.finish n).
Definition after_skip f ff n (hk:hooks) (out:Z*gzst) :=
  let '(rc,h):=out in if rc=? -1 then ZIface.sret ([],h) else read f ff n h hk.
Definition program sf f ff n g (hk:hooks) :=
  ZIface.sbind (skip_loop ff hk sf ff g) (after_skip f ff n hk).

Lemma entry sf f ff n g hk : 0<n -> 0<gz_skip g ->
  GzReadM.gz_read_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m ff) hk f sf ff n g=program sf f ff n g hk.
Proof.
  intros width pending. unfold GzReadM.gz_read_m,program,after_skip,read.
  rewrite (proj2 (Z.eqb_neq n 0) ltac:(lia)),(proj2 (Z.eqb_neq (gz_skip g) 0) ltac:(lia)),Z.sub_0_r.
  reflexivity.
Qed.

Lemma exhausted f ff n g hk : program O f ff n g hk=ZIface.sret ([],g).
Proof. reflexivity. Qed.

Lemma partial sf f ff n g hk : 0<gz_have g<gz_skip g ->
  program (S sf) f ff n g hk=program sf f ff n (GzReadM.gz_skip_have_m g) hk.
Proof.
  intros short. unfold program at 1. cbn [GzReadM.gz_skip_loop].
  rewrite (proj2 (Z.eqb_neq (gz_have g) 0) ltac:(lia)).
  assert (pending:gz_skip (GzReadM.gz_skip_have_m g)<>0).
  { change (gz_skip g-Z.min (gz_have g) (gz_skip g)<>0);lia. }
  rewrite (proj2 (Z.eqb_neq _ _) pending);reflexivity.
Qed.

Lemma done sf f ff n g hk : 0<gz_skip g<=gz_have g ->
  program (S sf) f ff n g hk=read f ff n (Buffer.skipped g) hk.
Proof.
  intros covered. unfold program;cbn [GzReadM.gz_skip_loop].
  rewrite (proj2 (Z.eqb_neq (gz_have g) 0) ltac:(lia)),Buffer.skip_have by lia. reflexivity.
Qed.

Definition eof_handle g := gz_set_past 1 (gz_set_skip 0 g).

Lemma at_end sf f ff n g hk : 0<n -> gz_have g=0 -> gz_eof g<>0 -> gz_avail_in g=0 -> (gz_how g<>GZIP \/ gz_err g<>0) ->
  program (S sf) f ff n g hk=ZIface.sret ([],eof_handle g).
Proof.
  intros width empty ended avail valid.
  assert (ordinary:((gz_how g=?GZIP) && (gz_err g=?0))%bool=false) by (apply Bool.andb_false_iff;destruct valid as [hw|er];[left|right];now apply Z.eqb_neq).
  assert (flag:(gz_eof g=?0)=false) by (apply Z.eqb_neq;exact ended).
  unfold program. cbn [GzReadM.gz_skip_loop]. rewrite empty,Z.eqb_refl,flag,avail. cbn [negb andb]. change ZIface.Z_OK with 0. rewrite ordinary.
  change (read f ff n (eof_handle g) hk=ZIface.sret ([],eof_handle g)).
  assert (stop:read_loop ff hk f ff (n-0) [] (eof_handle g)=ZIface.sret ([],eof_handle g)).
  { destruct f;[reflexivity|]. cbn [GzReadM.gz_read_loop]. change (gz_have (eof_handle g)) with (gz_have g).
    change (gz_eof (eof_handle g)) with (gz_eof g). change (gz_avail_in (eof_handle g)) with (gz_avail_in g).
    change (gz_how (eof_handle g)) with (gz_how g). rewrite empty,Z.eqb_refl,flag,avail. change (gz_err (eof_handle g)) with (gz_err g). change ZIface.Z_OK with 0;cbn [negb andb];rewrite ordinary;reflexivity. }
  unfold read;rewrite stop. unfold ZIface.sbind,ZIface.sret,Retry.finish,Retry.returned.
  cbn [Prog.mbind length Z.of_nat fst snd]. change (gz_eof (eof_handle g)) with (gz_eof g).
  rewrite Z.sub_0_r,(proj2 (Z.eqb_neq n 0) ltac:(lia)),flag;reflexivity.
Qed.

Lemma eof sf f ff n g hk : 0<n -> gz_have g=0 -> gz_eof g<>0 -> gz_avail_in g=0 -> gz_how g=COPY ->
  program (S sf) f ff n g hk=ZIface.sret ([],eof_handle g).
Proof. intros width empty ended avail how. apply at_end;try assumption;left;rewrite how;discriminate. Qed.

Definition after_fetch sf f ff n (hk:hooks) (out:Z*gzst) :=
  let '(rc,h):=out in if ((rc=? -1) && (gz_have h=?0))%bool then ZIface.sret ([],h)
  else if gz_skip h=?0 then read f ff n h hk else program sf f ff n h hk.

Lemma fetch sf f ff n g hk : gz_have g=0 -> gz_eof g=0 ->
  program (S sf) f ff n g hk=ZIface.sbind (fetch_loop ff hk ff g) (after_fetch sf f ff n hk).
Proof.
  intros empty readable. unfold program at 1;cbn [GzReadM.gz_skip_loop]. rewrite empty,readable,!Z.eqb_refl.
  cbn [negb andb]. rewrite ZIface.sbind_assoc. f_equal.
  apply functional_extensionality. intros [rc h].
  unfold after_fetch. cbn beta. destruct ((rc=? -1) && (gz_have h=?0))%bool;[reflexivity|].
  destruct (gz_skip h=?0);reflexivity.
Qed.

Local Notation load g sy := (GzLoadKitP.load_run (S (Z.to_nat (2*gz_size g))) (gz_fd g) (2*gz_size g) [] sy 0).
Lemma load_turn sf f ff n g bo oo t sc cfg sy e log r bytes next err :
  gz_have g=0 -> gz_eof g=0 -> gz_how g=COPY -> gz_out g=Some (bo,oo) ->
  (GzReadM.gz_serious g && (gz_again g=?0))%bool=false -> load g sy=(r,bytes,next,err) ->
  program (S sf) f (S ff) n g system_hooks (ghost t sc cfg sy e log)=
  ZIface.sbind (Small.result g bo oo r bytes err) (after_fetch sf f (S ff) n system_hooks) (ghost t sc cfg next err log).
Proof.
  intros empty readable how storage allowed trace. rewrite fetch by assumption. unfold ZIface.sbind.
  now rewrite (Small.fetch_result ff g bo oo t sc cfg sy e log r bytes next err how storage allowed trace).
Qed.

Lemma fetched_skip g bo oo r bytes : gz_skip (Small.fetched g bo oo r bytes)=gz_skip g.
Proof. unfold Small.fetched;destruct (r<?0),(r=?0);reflexivity. Qed.

Lemma ordinary_refill sf f ff n g bo oo t sc cfg sy e log r bytes next err :
  0<gz_skip g -> gz_have g=0 -> gz_eof g=0 -> gz_how g=COPY -> gz_out g=Some (bo,oo) ->
  (GzReadM.gz_serious g && (gz_again g=?0))%bool=false -> Small.ordinary r err bytes -> load g sy=(r,bytes,next,err) ->
  program (S sf) f (S ff) n g system_hooks (ghost t sc cfg sy e log)=
  program sf f (S ff) n (Small.fetched g bo oo r bytes) system_hooks (ghost t sc cfg next err log).
Proof.
  intros pending empty readable how storage allowed ordinary trace.
  rewrite (load_turn sf f ff n g bo oo t sc cfg sy e log r bytes next err empty readable how storage allowed trace).
  rewrite Small.ordinary_result by exact ordinary.
  change (after_fetch sf f (S ff) n system_hooks (0,Small.fetched g bo oo r bytes) (ghost t sc cfg next err log)=
    program sf f (S ff) n (Small.fetched g bo oo r bytes) system_hooks (ghost t sc cfg next err log)).
  unfold after_fetch. change (0=? -1) with false;cbn [andb].
  rewrite fetched_skip,(proj2 (Z.eqb_neq (gz_skip g) 0) ltac:(lia));reflexivity.
Qed.

Lemma reported_refill sf f ff n g bo oo t sc cfg sy e log r bytes next err :
  gz_have g=0 -> gz_eof g=0 -> gz_how g=COPY -> gz_out g=Some (bo,oo) ->
  (GzReadM.gz_serious g && (gz_again g=?0))%bool=false -> r<0 -> GzipReadFileErrorModel.report err bytes ->
  load g sy=(r,bytes,next,err) ->
  program (S sf) f (S ff) n g system_hooks (ghost t sc cfg sy e log)=
  ZIface.sbind (GzErrorS.gz_error_h system_hooks (Small.stored bo oo bytes (GzipReadSmallCopyError.flagged g err))
    (-1) (Some (StrError.strerror_m err))) (fun h=>after_fetch sf f (S ff) n system_hooks (-1,h)) (ghost t sc cfg next err log).
Proof.
  intros empty readable how storage allowed failed reports trace.
  rewrite (load_turn sf f ff n g bo oo t sc cfg sy e log r bytes next err empty readable how storage allowed trace).
  unfold Small.result. rewrite (proj2 (Z.ltb_lt r 0) failed).
  assert (reported:((err=?SysState.EAGAIN) && negb (length bytes=?0)%nat)%bool=false).
  { destruct reports as [other| ->];[now rewrite (proj2 (Z.eqb_neq _ _) other)|now rewrite Bool.andb_false_r]. }
  rewrite reported,ZIface.sbind_assoc. apply (f_equal (fun m=>m (ghost t sc cfg next err log))).
  apply (GzipReadSmallCopyError.filed_bind system_hooks bo oo bytes (GzipReadSmallCopyError.flagged g err) err
    (fun h=>after_fetch sf f (S ff) n system_hooks (-1,h))).
Qed.

Lemma failed_empty sf f ff n hk h : gz_have h=0 ->
  after_fetch sf f ff n hk (-1,h)=ZIface.sret ([],h).
Proof. intros empty;unfold after_fetch;rewrite empty,!Z.eqb_refl;reflexivity. Qed.

Lemma failed_buffered sf f ff n hk h : 0<gz_have h -> 0<gz_skip h ->
  after_fetch sf f ff n hk (-1,h)=program sf f ff n h hk.
Proof.
  intros have pending;unfold after_fetch.
  rewrite Z.eqb_refl,(proj2 (Z.eqb_neq (gz_have h) 0) ltac:(lia)),(proj2 (Z.eqb_neq (gz_skip h) 0) ltac:(lia));reflexivity.
Qed.

Lemma stopped_fetch sf f ff n g hk : gz_have g=0 -> gz_eof g=0 ->
  (ff=O \/ (GzReadM.gz_serious g && (gz_again g=?0))%bool=true) ->
  program (S sf) f ff n g hk=ZIface.sret ([],g).
Proof.
  intros empty readable stop. rewrite fetch by assumption.
  assert (failed:fetch_loop ff hk ff g=ZIface.sret (-1,g)).
  { unfold GzReadM.gz_fetch_m. destruct stop as [->|guard];
      [destruct (GzReadM.gz_serious g && (gz_again g=?0))%bool|rewrite guard];reflexivity. }
  rewrite failed. apply failed_empty;exact empty.
Qed.

 
Definition turn_bound g :=
  if gz_have g=?0 then if gz_eof g=?0 then 2*gz_skip g+1 else 1 else 2*gz_skip g.

Lemma entry_fuel g sf : 0<gz_skip g -> (GzRdSFuel.GZ_RD_SFUEL g<=sf)%nat -> turn_bound g<=Z.of_nat sf.
Proof.
  intros pending enough. apply Nat2Z.inj_le in enough. unfold GzRdSFuel.GZ_RD_SFUEL in enough.
  rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Z2Nat.id in enough by lia. rewrite GzReadFuelSPf.GZ_RD_FUEL_Z in enough.
  unfold turn_bound;destruct (gz_have g=?0),(gz_eof g=?0);lia.
Qed.

Lemma positive_bound g : 0<gz_skip g -> 0<turn_bound g.
Proof. intros pending;unfold turn_bound;destruct (gz_have g=?0),(gz_eof g=?0);lia. Qed.

Lemma partial_bound g : 0<gz_have g<gz_skip g ->
  0<gz_skip (GzReadM.gz_skip_have_m g) /\ 1+turn_bound (GzReadM.gz_skip_have_m g)<=turn_bound g.
Proof.
  intros short. unfold turn_bound. change (gz_have (GzReadM.gz_skip_have_m g)) with (gz_have g-Z.min (gz_have g) (gz_skip g)).
  change (gz_skip (GzReadM.gz_skip_have_m g)) with (gz_skip g-Z.min (gz_have g) (gz_skip g)).
  change (gz_eof (GzReadM.gz_skip_have_m g)) with (gz_eof g).
  rewrite Z.min_l,Z.sub_diag,Z.eqb_refl,(proj2 (Z.eqb_neq (gz_have g) 0) ltac:(lia)) by lia.
  destruct (gz_eof g=?0);lia.
Qed.

Lemma refill_bound g bo oo sy r bytes next err :
  0<gz_skip g -> gz_have g=0 -> gz_eof g=0 -> 0<gz_size g -> SysState.sys_wf sy ->
  Small.ordinary r err bytes -> load g sy=(r,bytes,next,err) ->
  0<gz_skip (Small.fetched g bo oo r bytes) /\ 1+turn_bound (Small.fetched g bo oo r bytes)<=turn_bound g.
Proof.
  intros pending empty readable size wf ordinary trace.
  set (h:=Small.fetched g bo oo r bytes).
  assert (seek:gz_skip h=gz_skip g) by apply fetched_skip.
  split;[lia|]. unfold turn_bound;rewrite seek,empty,readable,Z.eqb_refl.
  change (gz_have h) with (Z.of_nat (length bytes)). destruct bytes as [|b rest];[|change (1+2*gz_skip g<=2*gz_skip g+1);lia].
  assert (zero:r=0).
  { destruct ordinary as [ordinary|(_ & nonempty)];[|contradiction].
    pose proof (Small.fill_length g sy r [] next err size wf trace) as measured.
    destruct (Z.ltb_spec 0 r);cbn [length Z.of_nat] in measured;lia. }
  subst r. change (1+1<=2*gz_skip g+1);lia.
Qed.

 
Inductive prefix (ff:nat) : nat -> gzst -> ZHooksS.zgS -> gzst -> ZHooksS.zgS -> Prop :=
| here g gs : prefix ff O g gs g gs
| consume turns g gs h final : 0<gz_have g<gz_skip g ->
    prefix ff turns (GzReadM.gz_skip_have_m g) gs h final -> prefix ff (S turns) g gs h final
| refill turns g bo oo t sc cfg sy e log r bytes next err h final :
    0<gz_skip g -> gz_have g=0 -> gz_eof g=0 -> gz_how g=COPY -> gz_out g=Some (bo,oo) ->
    (GzReadM.gz_serious g && (gz_again g=?0))%bool=false -> 0<gz_size g -> SysState.sys_wf sy ->
    Small.ordinary r err bytes -> load g sy=(r,bytes,next,err) ->
    prefix ff turns (Small.fetched g bo oo r bytes) (ghost t sc cfg next err log) h final ->
    prefix ff (S turns) g (ghost t sc cfg sy e log) h final.

Theorem replay ff turns g gs h final : prefix ff turns g gs h final -> forall sf f n,
  program (turns+sf)%nat f (S ff) n g system_hooks gs=program sf f (S ff) n h system_hooks final.
Proof.
  intros path;induction path;intros sf f n;cbn [Nat.add];[reflexivity| |].
  - rewrite partial by assumption. apply IHpath.
  - rewrite (ordinary_refill (turns+sf)%nat f ff n g bo oo t sc cfg sy e log r bytes next err) by assumption. apply IHpath.
Qed.

Lemma prefix_bound ff turns g gs h final : prefix ff turns g gs h final -> 0<gz_skip g ->
  0<gz_skip h /\ Z.of_nat turns+turn_bound h<=turn_bound g.
Proof.
  intros path;induction path;intros pending.
  - cbn [Z.of_nat];lia.
  - destruct (partial_bound g ltac:(assumption)) as (remains & decreases). specialize (IHpath remains).
    rewrite Nat2Z.inj_succ;lia.
  - destruct (refill_bound g bo oo sy r bytes next err ltac:(assumption) ltac:(assumption) ltac:(assumption)
       ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)) as (remains & decreases).
    specialize (IHpath remains). rewrite Nat2Z.inj_succ;lia.
Qed.

Theorem replay_with_fuel ff turns g gs h final sf f n : prefix ff turns g gs h final -> 0<gz_skip g ->
  (GzRdSFuel.GZ_RD_SFUEL g<=sf)%nat ->
  turn_bound h<=Z.of_nat (sf-turns) /\ (turns<sf)%nat /\
  program sf f (S ff) n g system_hooks gs=program (sf-turns)%nat f (S ff) n h system_hooks final.
Proof.
  intros path pending enough. destruct (prefix_bound ff turns g gs h final path pending) as (still & used).
  pose proof (entry_fuel g sf pending enough) as bound. pose proof (positive_bound h still) as positive.
  assert (remaining:(turns<sf)%nat) by lia. split;[rewrite Nat2Z.inj_sub by lia;lia|]. split;[exact remaining|].
  replace sf with (turns+(sf-turns))%nat at 1 by lia. apply replay;exact path.
Qed.
