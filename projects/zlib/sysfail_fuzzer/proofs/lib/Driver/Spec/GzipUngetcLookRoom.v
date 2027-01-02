(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFuel GzReadRun GzReadRunPf
  GzErrorS GzGrowS_proof GzReadSzPf StrError SysState ZHooksS GzipUngetcLookStatus GzipUngetcLookPush GzipUngetcTail.
Local Open Scope Z_scope.
Local Notation hooks := (ZHooksS.hooksS ZHooksD.G0).
Local Notation lookup g := (GzReadFuel.rd_look StrError.strerror_m hooks g).
Local Notation refill g := (GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hooks g).

Local Lemma refill_extent g gh rc h ghx :
  GzReadRunPf.ilt g -> SysState.sys_wf (ZHooksS.gs_sys gh) -> gz_have g=0 ->
  refill g gh=Prog.MRet ((rc,h),ghx) -> gz_have h=0 /\ 0<=gz_avail_in h<=gz_size h.
Proof.
  intros light sys empty execution.
  destruct (GzGrowS_proof.runL_res _ _ _ _ _ gh (rc,h) ghx (GzReadRunPf.gz_avail_runL2 ZHooksD.G0 g light) sys execution)
    as (_ & _ & _ & next & _ & _ & _ & _ & _ & same & _).
  cbn [snd] in next,same. exact (conj (eq_trans same empty) (proj1 (proj2 (proj2 next)))).
Qed.

Local Lemma reset_output g gh h ghx : GzReadM.gz_inf_reset hooks g gh=Prog.MRet (h,ghx) ->
  gz_have h=gz_have g /\ gz_size h=gz_size g.
Proof.
  unfold GzReadM.gz_inf_reset. destruct (gz_strm g);
    intros run;try (injection run as <- _;split;reflexivity).
  apply GzGrowS_proof.sbind_inv in run as ([[new_st new_z] status] & state & reset & done).
  injection done as <- _;split;reflexivity.
Qed.

Lemma produced g gh rc h ghx :
  GzReadRunPf.ilt g -> SysState.sys_wf (ZHooksS.gs_sys gh) -> gz_have g=0 ->
  lookup g gh=Prog.MRet ((rc,h),ghx) -> gz_have h<=gz_size h.
Proof.
  intros light sys empty execution. unfold GzReadFuel.rd_look,GzReadM.gz_look_m in execution.
  apply GzGrowS_proof.sbind_inv in execution as ([ok first] & state & allocated & rest). cbv beta iota zeta in rest.
  destruct (GzGrowS_proof.runL_res _ _ _ _ _ gh (ok,first) state (GzReadRunPf.gz_look_alloc_runL ZHooksD.G0 g light) sys allocated)
    as (wf & _ & _ & next & _ & _ & same & _). cbn [snd] in next,same.
  assert (first_empty:gz_have first=0) by congruence.
  pose proof (proj1 (proj2 (proj2 next))) as input.
  destruct ok;cbn [negb] in rest;[|injection rest as <- <- _;lia].
  destruct ((gz_direct first=? -1) || (gz_junk first=?0)).
  - destruct ((gz_junk first=?0) && (gz_avail_in first=?0)).
    + apply GzGrowS_proof.sbind_inv in rest as ([read_rc middle] & middle_state & got & rest). cbv beta iota zeta in rest.
      destruct (refill_extent first state read_rc middle middle_state next wf first_empty got) as [still extent].
      destruct (read_rc=? -1);[injection rest as <- <- _;lia|].
      destruct (gz_avail_in middle=?0);[injection rest as <- <- _;lia|].
      apply GzGrowS_proof.sbind_inv in rest as (ready & state' & reset & done). injection done as <- <- _.
      destruct (reset_output _ _ _ _ reset);cbn;lia.
    + apply GzGrowS_proof.sbind_inv in rest as (ready & state' & reset & done). injection done as <- <- _.
      destruct (reset_output _ _ _ _ reset);cbn;lia.
  - apply GzGrowS_proof.sbind_inv in rest as ([read_rc middle] & middle_state & got & rest). cbv beta iota zeta in rest.
    destruct (refill_extent first state read_rc middle middle_state next wf first_empty got) as [still extent].
    destruct (read_rc=? -1);[injection rest as <- <- _;lia|].
    destruct ((gz_avail_in middle=?0) || (negb (gz_again middle=?0) && (gz_avail_in middle<?4)));
      [injection rest as <- <- _;lia|].
    destruct ((3<?gz_avail_in middle) && GzReadM.gz_magic4 (GzReadM.gz_in_bytes middle)).
    + apply GzGrowS_proof.sbind_inv in rest as (ready & state' & reset & done). injection done as <- <- _.
      destruct (reset_output _ _ _ _ reset);cbn;lia.
    + injection rest as <- <- _. destruct (gz_out middle) as [[b bytes]|];cbn;lia.
Qed.

Theorem quiet ch g gh rc h ghx :
  GzReadRun.gz_rhinvE g -> GzReadSzPf.SZ0 g -> SysState.sys_wf (ZHooksS.gs_sys gh) -> gz_have g=0 ->
  lookup g gh=Prog.MRet ((rc,h),ghx) -> GzReadM.gz_rhinv h -> gz_again h=0 -> gz_skip h=0 ->
  GzipUngetcLookStatus.stopped ch h \/ GzipUngetcLookPush.ordinary ch h.
Proof.
  intros read stationary wf empty model final clear skip.
  pose proof (produced g gh rc h ghx (GzReadRunPf.ilt_of_rhinvE g read) wf empty model) as filled.
  pose proof (GzReadM.gz_rhinv_want g (proj1 read)) as bounds.
  destruct (GzReadSzPf.look_sz ZHooksD.G0 g stationary ltac:(lia) gh (rc,h) ghx model) as [_ serious].
  cbn [snd] in serious. destruct (Z.eq_dec (gz_size h) 0) as [none|allocated].
  - left;split;[exact clear|left]. specialize (serious none). unfold GzReadM.gz_serious in serious.
    apply negb_true_iff,Bool.orb_false_iff in serious as [e b];apply Z.eqb_neq in e,b;auto.
  - destruct (Z_lt_dec ch 0) as [negative|valid];[left;exact (conj clear (or_intror (conj skip negative)))|right].
    destruct (GzGrowS_proof.rhinv_parts h final) as (available & _).
    unfold GzipUngetcLookPush.ordinary,GzipUngetcTail.space. repeat split;try assumption;try exact (proj1 final);lia.
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzEAKeepLoad GzRdSFuel GzUngetcRunS.
Lemma active ch g gh rc h ghx :
  GzReadRun.gz_rhinvE g -> GzReadSzPf.SZ0 g -> GzEAKeepLoad.gz_ea g -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  gz_how g=LOOK -> gz_have g=0 -> lookup g gh=Prog.MRet ((rc,h),ghx) -> GzReadM.gz_rhinv h -> ~GzipUngetcLookStatus.stopped ch h ->
  GzipUngetcTail.space h /\ GzEAKeepLoad.gz_ea h /\ GzReadSzPf.SZ0 h /\ gz_pos h=gz_pos g /\ gz_skip h=gz_skip g /\ GzRdSFuel.GZ_RD_SFUEL h=GzRdSFuel.GZ_RD_SFUEL g.
Proof.
  intros read stationary eof sys looking empty model final continuing.
  pose proof (produced g gh rc h ghx (GzReadRunPf.ilt_of_rhinvE g read) sys empty model) as filled.
  pose proof (GzReadM.gz_rhinv_want g (proj1 read)) as want.
  destruct (GzReadSzPf.look_sz ZHooksD.G0 g stationary ltac:(lia) gh (rc,h) ghx model) as [[cold _] serious];cbn [snd] in cold,serious.
  assert (nonzero:gz_size h<>0).
  { intros zero;apply continuing;split;[exact (proj2 (cold zero))|left]. specialize (serious zero). unfold GzReadM.gz_serious in serious.
    apply negb_true_iff,Bool.orb_false_iff in serious as [e b];apply Z.eqb_neq in e,b;auto. }
  destruct (GzGrowS_proof.rhinv_parts h final) as (available & _).
  split;[unfold GzipUngetcTail.space;repeat split;try exact (proj1 final);lia|].
  split;[exact (GzEAKeepLoad.gz_look_ea StrError.strerror_m hooks g gh (rc,h) ghx ltac:(rewrite looking;discriminate) eof model)|].
  split;[exact cold|]. destruct (GzGrowS_proof.look_FR _ hooks g gh (rc,h) ghx model) as [pos skip];cbn [snd] in pos,skip.
  split;[exact pos|]. split;[exact skip|unfold GzRdSFuel.GZ_RD_SFUEL;now rewrite skip].
Qed.

Lemma seek_rest sf fuel ch h (hk:ZHooksS.gzhooks ZHooksS.zgS) state :
  0<gz_size h -> gz_again h=0 ->
  GzUngetcRunS.ug_rest sf fuel ch h hk state=GzUngetcRunS.ug_after_ac sf fuel ch h hk state.
Proof.
  intros size clear. unfold GzUngetcRunS.ug_rest;rewrite (proj2 (Z.eqb_neq (gz_size h) 0) ltac:(lia)),Bool.andb_false_r.
  unfold GzUngetcRunS.ug_ac;rewrite clear,Z.eqb_refl;reflexivity.
Qed.

Lemma retry_rest sf fuel ch h (hk:ZHooksS.gzhooks ZHooksS.zgS) state :
  gz_again h<>0 -> GzUngetcRunS.ug_rest sf fuel ch h hk state=
    ZIface.sbind (GzErrorS.gz_error_h hk h 0 None) (fun v=>GzUngetcRunS.ug_after_ac sf fuel ch v hk) state.
Proof.
  intros pending. unfold GzUngetcRunS.ug_rest,GzUngetcRunS.ug_ac;rewrite (proj2 (Z.eqb_neq _ _) pending),Bool.andb_false_r;reflexivity.
Qed.
