(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFuel GzErrorS StrError SysState ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadFileModel GzipReadFileEofModel
  GzipReadFileReloadModel GzReadFacts GzipBufferedRead GzipReadBufferedPrefix.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP GzFetchPfP GzFetchModelP GzReadTurnFetchP.
Import ListNotations. Local Open Scope Z_scope.
#[local] Abbreviation hk := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation fetch f := (GzReadM.gz_fetch_m StrError.strerror_m (@GzErrorS.gz_error_h)
  (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f) hk f).
#[local] Abbreviation loop f fuel := (GzReadM.gz_read_loop StrError.strerror_m (@GzErrorS.gz_error_h)
  (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f) hk fuel f).
#[local] Abbreviation ghost := ZHooksS.mkGS.

Definition stored bo oo bytes h :=
  gz_set_have (Z.of_nat (length bytes)) (gz_set_out (Some (bo,GzReadM.write_at oo 0 bytes)) h).



Definition fetched g bo oo r bytes :=
  let start:=gz_set_again 0 (GzReadM.gz_set_xfer (gz_have g) 0 (gz_pos g) (gz_skip g) g) in
  stored bo oo bytes (if r<?0 then gz_set_again 1 start else if r=?0 then gz_set_eof 1 start else start).

Definition ordinary r err (bytes:list Z) := 0<=r \/ (err=SysState.EAGAIN /\ bytes<>[]).

Definition result g bo oo r bytes err : ZIface.SM ZHooksS.zgS (Z*gzst) :=
  let start:=gz_set_again 0 (GzReadM.gz_set_xfer (gz_have g) 0 (gz_pos g) (gz_skip g) g) in
  if r <? 0 then
    let retry:=err=?SysState.EAGAIN in
    let h:=if retry then gz_set_again 1 start else start in
    if (retry && negb (length bytes=?0)%nat)%bool then ZIface.sret (0,stored bo oo bytes h)
    else ZIface.sbind (GzErrorS.gz_error_h hk h ZIface.Z_ERRNO (Some (StrError.strerror_m err)))
      (fun diagnosed=>ZIface.sret (-1,stored bo oo bytes diagnosed))
  else ZIface.sret (0,stored bo oo bytes (if r=?0 then gz_set_eof 1 start else start)).

Lemma fetch_result f g bo oo t sc cfg sy e log r bytes next err :
  gz_how g=COPY -> gz_out g=Some (bo,oo) -> (GzReadM.gz_serious g && (gz_again g=?0))%bool=false ->
  GzLoadKitP.load_run (S (Z.to_nat (2*gz_size g))) (gz_fd g) (2*gz_size g) [] sy 0=(r,bytes,next,err) ->
  fetch (S f) g (ghost t sc cfg sy e log) = result g bo oo r bytes err (ghost t sc cfg next err log).
Proof.
  intros mode allocated allowed trace. unfold GzReadM.gz_fetch_m. rewrite allowed.
  change (GzFetchModelP.floop (S f) (S f) g hk (ghost t sc cfg sy e log)=result g bo oo r bytes err (ghost t sc cfg next err log)).
  rewrite (GzFetchPfP.floop_copy (S f) f g hk bo oo ltac:(rewrite mode;reflexivity)
    ltac:(rewrite mode;reflexivity) allocated).
  unfold ZIface.sbind at 1. rewrite (GzLoadKitP.glk_head StrError.strerror_m (@GzErrorS.gz_error_h) ZHooksD.G0
    (GzReadM.gz_set_xfer (gz_have g) 0 (gz_pos g) (gz_skip g) g) (2*gz_size g) t sc cfg sy e log r bytes next err trace).
  unfold result. destruct (r <? 0).
  - rewrite GzLoadKitP.glk_errno. destruct (err=?SysState.EAGAIN), (length bytes=?0)%nat;
      cbn [andb negb];try reflexivity;unfold ZIface.sbind;rewrite ZIface.mbind_assoc';reflexivity.
  - destruct (r=?0);reflexivity.
Qed.

 
Lemma turn f fuel n acc g bo oo t sc cfg sy e log r bytes next err :
  0<n<2*gz_size g -> gz_have g=0 -> (gz_eof g=0 \/ gz_avail_in g<>0) ->
  gz_how g=COPY -> gz_out g=Some (bo,oo) -> (GzReadM.gz_serious g && (gz_again g=?0))%bool=false ->
  GzLoadKitP.load_run (S (Z.to_nat (2*gz_size g))) (gz_fd g) (2*gz_size g) [] sy 0=(r,bytes,next,err) ->
  loop (S f) (S fuel) n acc g (ghost t sc cfg sy e log) =
  ZIface.sbind (result g bo oo r bytes err) (fun out=>GzReadTurnFetchP.rtf_K (S f) fuel n acc out hk)
    (ghost t sc cfg next err log).
Proof.
  intros small empty readable mode allocated allowed trace.
  rewrite (GzReadTurnFetchP.rtf_loop_fetch (S f) fuel n acc g (ghost t sc cfg sy e log) empty ltac:(tauto)
    ltac:(right;lia)).
  unfold ZIface.sbind. rewrite (fetch_result f g bo oo t sc cfg sy e log r bytes next err mode allocated allowed trace).
  reflexivity.
Qed.

Lemma continue f fuel n acc rc h : 0<n ->
  GzReadTurnFetchP.rtf_K f fuel n acc (rc,h) hk =
    if ((rc=? -1) && (gz_have h=?0))%bool then ZIface.sret (acc,h) else loop f fuel n acc h.
Proof.
  intros pos. unfold GzReadTurnFetchP.rtf_K. rewrite (proj2 (Z.eqb_neq n 0) ltac:(lia)). reflexivity.
Qed.

Lemma fill_length g sy r bytes next err :
  0<gz_size g -> SysState.sys_wf sy ->
  GzLoadKitP.load_run (S (Z.to_nat (2*gz_size g))) (gz_fd g) (2*gz_size g) [] sy 0=(r,bytes,next,err) ->
  if 0 <? r then Z.of_nat (length bytes)=2*gz_size g else Z.of_nat (length bytes)<2*gz_size g.
Proof.
  intros size wf trace. destruct (Z.ltb_spec 0 r) as [full|short].
  - exact (GzipReadFileModel.full_length (S (Z.to_nat (2*gz_size g))) (gz_fd g) (2*gz_size g) [] sy 0 r bytes next err
      ltac:(cbn;lia) wf full trace).
  - exact (GzipReadFileEofModel.short_result (S (Z.to_nat (2*gz_size g))) (gz_fd g) (2*gz_size g) [] sy 0 r bytes next err
      ltac:(cbn;lia) wf short trace).
Qed.

Lemma stopped f fuel n acc g gs :
  0<n<2*gz_size g -> gz_have g=0 -> (gz_eof g=0 \/ gz_avail_in g<>0) ->
  (f=O \/ (GzReadM.gz_serious g && (gz_again g=?0))%bool=true) ->
  loop f (S fuel) n acc g gs=Prog.MRet ((acc,g),gs).
Proof.
  intros small empty readable stopped.
  rewrite (GzReadTurnFetchP.rtf_loop_fetch f fuel n acc g gs empty ltac:(tauto) ltac:(right;lia)).
  assert (done:fetch f g=ZIface.sret (-1,g)).
  { unfold GzReadM.gz_fetch_m. destruct stopped as [->|guard];[destruct (GzReadM.gz_serious g && (gz_again g=?0))%bool|rewrite guard];reflexivity. }
  rewrite done. change (GzReadTurnFetchP.rtf_K f fuel n acc (-1,g) hk gs=Prog.MRet ((acc,g),gs)).
  rewrite continue by lia. rewrite empty,Z.eqb_refl. reflexivity.
Qed.

#[local] Abbreviation count bs := (Z.of_nat (length bs)).
Module Buffer := GzipBufferedRead.

Lemma ordinary_result g bo oo r bytes err : ordinary r err bytes ->
  result g bo oo r bytes err=ZIface.sret (0,fetched g bo oo r bytes).
Proof.
  intros ok. unfold result,fetched. destruct (Z.ltb_spec r 0) as [negative|done];[|reflexivity].
  destruct ok as [bad|[-> nonempty]];[lia|]. rewrite Z.eqb_refl. destruct bytes;[contradiction|reflexivity].
Qed.

Lemma stored_bytes bo oo bytes g k :
  gz_next g=0 -> 0<=k<=count bytes -> (length bytes<=length oo)%nat ->
  Buffer.bytes (stored bo oo bytes g) k=firstn (Z.to_nat k) bytes.
Proof.
  intros cursor bounds capacity. unfold Buffer.bytes.
  change (firstn (Z.to_nat k) (skipn (Z.to_nat (gz_next g)) (GzReadM.write_at oo 0 bytes))=firstn (Z.to_nat k) bytes).
  rewrite cursor,(GzReadFacts.write_at_eq oo 0%nat bytes capacity).
  change (firstn (Z.to_nat k) (bytes++skipn (length bytes) oo)=firstn (Z.to_nat k) bytes).
  rewrite firstn_app. replace (Z.to_nat k-length bytes)%nat with 0%nat by lia. now rewrite app_nil_r.
Qed.

Lemma fetched_bytes g bo oo r bytes k :
  0<=k<=count bytes -> (length bytes<=length oo)%nat ->
  Buffer.bytes (fetched g bo oo r bytes) k=firstn (Z.to_nat k) bytes.
Proof.
  intros bounds capacity. unfold fetched. apply stored_bytes;[destruct (r<?0),(r=?0);reflexivity|exact bounds|exact capacity].
Qed.

Definition stops n g r (bytes:list Z) :=
  ((n<=?count bytes) || (r=?0) || negb (gz_err g=?ZIface.Z_OK))%bool.

Lemma ordinary_turn f fuel n acc g bo oo t sc cfg sy e log r bytes next err :
  0<n<2*gz_size g -> gz_have g=0 -> gz_eof g=0 -> gz_how g=COPY -> gz_out g=Some (bo,oo) ->
  (GzReadM.gz_serious g && (gz_again g=?0))%bool=false -> ordinary r err bytes ->
  GzLoadKitP.load_run (S (Z.to_nat (2*gz_size g))) (gz_fd g) (2*gz_size g) [] sy 0=(r,bytes,next,err) ->
  loop (S f) (S fuel) n acc g (ghost t sc cfg sy e log)=
  loop (S f) fuel n acc (fetched g bo oo r bytes) (ghost t sc cfg next err log).
Proof.
  intros small empty eof mode allocated allowed ok trace.
  rewrite (turn f fuel n acc g bo oo t sc cfg sy e log r bytes next err small empty (or_introl eof) mode allocated allowed trace).
  rewrite ordinary_result by exact ok. cbn [ZIface.sbind ZIface.sret Prog.mbind fst snd].
  rewrite continue by lia. reflexivity.
Qed.

Local Lemma consume_fetched f fuel n acc g h gs r (bytes:list Z) :
  let k:=Z.min n (count bytes) in let out:=acc++firstn (Z.to_nat k) bytes in
  let moved:=if k=?0 then h else Buffer.consumed h k in
  0<n<=4294967295 -> gz_have h=count bytes -> gz_err h=gz_err g ->
  (forall j,0<=j<=count bytes -> Buffer.bytes h j=firstn (Z.to_nat j) bytes) ->
  (count bytes=0 -> r=0) -> (r=0 -> gz_eof h=1 /\ gz_avail_in h=0 /\ gz_how h=COPY) ->
  loop (S f) (S fuel) n acc h gs =
    (if stops n g r bytes then ZIface.sret (out,moved) else loop (S f) fuel (n-k) out moved) gs.
Proof.
  intros k out moved width have same_error copied zero eof. unfold stops. rewrite <-same_error.
  destruct (Z.leb_spec n (count bytes)) as [full|short].
  - unfold out,moved,k. rewrite Z.min_l by lia. rewrite (proj2 (Z.eqb_neq n 0) ltac:(lia)).
    rewrite Buffer.full_turn by (rewrite ?have;lia). now rewrite copied by lia.
  - unfold out,moved,k. rewrite Z.min_r by lia. destruct (Z.eqb_spec (count bytes) 0) as [none|nonempty].
    + specialize (zero none). destruct (eof zero) as (at_eof & avail & how).
      rewrite zero,Z.eqb_refl,none. cbn [orb Z.to_nat firstn]. rewrite app_nil_r.
      apply GzipReadFileReloadModel.eof_loop;[lia|exact at_eof|exact avail|exact how].
    + rewrite GzipReadBufferedPrefix.consume by (rewrite ?have;lia). rewrite have. cbv zeta.
      rewrite copied by lia. destruct (gz_err h=?ZIface.Z_OK).
      * destruct (Z.eqb_spec r 0) as [last|ongoing];[|reflexivity].
        destruct (eof last) as (at_eof & avail & how). apply GzipReadFileReloadModel.eof_loop;
          [change (gz_have h-count bytes=0);lia|exact at_eof|exact avail|exact how].
      * destruct (r=?0);reflexivity.
Qed.

 
Local Lemma fetched_fields g bo oo r bytes :
  let h:=fetched g bo oo r bytes in
  gz_err h=gz_err g /\ (r=0 -> gz_eof h=1 /\ gz_avail_in h=gz_avail_in g /\ gz_how h=gz_how g).
Proof.
  intro h. split.
  - unfold h,fetched;destruct (r<?0),(r=?0);reflexivity.
  - intros ->. repeat split;reflexivity.
Qed.

Local Lemma ordinary_length g sy r bytes next err (oo:list Z) :
  0<gz_size g -> 2*gz_size g<=count oo -> SysState.sys_wf sy -> ordinary r err bytes ->
  GzLoadKitP.load_run (S (Z.to_nat (2*gz_size g))) (gz_fd g) (2*gz_size g) [] sy 0=(r,bytes,next,err) ->
  (length bytes<=length oo)%nat /\ (count bytes=0 -> r=0).
Proof.
  intros size capacity wf ok trace. pose proof (fill_length g sy r bytes next err size wf trace) as fill.
  split;[destruct (0<?r);lia|]. intro none. destruct ok as [success|[retry populated]].
  - destruct (Z.ltb_spec 0 r);lia.
  - destruct bytes;[contradiction|cbn [length] in none;lia].
Qed.



Theorem copy f fuel n acc g bo oo t sc cfg sy e log r bytes next err :
  let k:=Z.min n (count bytes) in let h:=fetched g bo oo r bytes in
  let out:=acc++firstn (Z.to_nat k) bytes in let moved:=if k=?0 then h else Buffer.consumed h k in
  0<n<2*gz_size g -> n<=4294967295 -> gz_have g=0 -> gz_eof g=0 -> gz_avail_in g=0 ->
  gz_how g=COPY -> gz_out g=Some (bo,oo) -> 2*gz_size g<=count oo ->
  (GzReadM.gz_serious g && (gz_again g=?0))%bool=false -> SysState.sys_wf sy -> ordinary r err bytes ->
  GzLoadKitP.load_run (S (Z.to_nat (2*gz_size g))) (gz_fd g) (2*gz_size g) [] sy 0=(r,bytes,next,err) ->
  loop (S f) (S (S fuel)) n acc g (ghost t sc cfg sy e log) =
    (if stops n g r bytes then ZIface.sret (out,moved) else loop (S f) fuel (n-k) out moved)
      (ghost t sc cfg next err log).
Proof.
  intros k h out moved small width empty eof avail mode allocated capacity allowed wf ok trace.
  destruct (ordinary_length g sy r bytes next err oo ltac:(clear -small;lia) capacity wf ok trace) as [fits zero].
  destruct (fetched_fields g bo oo r bytes) as [same_error at_end]. rewrite avail,mode in at_end.
  exact (eq_trans (ordinary_turn f (S fuel) n acc g bo oo t sc cfg sy e log r bytes next err small empty eof mode allocated allowed ok trace)
    (consume_fetched f fuel n acc g h (ghost t sc cfg next err log) r bytes (conj (proj1 small) width) eq_refl same_error
     (fun j bound=>fetched_bytes g bo oo r bytes j bound fits) zero at_end)).
Qed.

Lemma shorter g n sy r bytes next err : 0<n<2*gz_size g -> SysState.sys_wf sy -> ordinary r err bytes ->
  GzLoadKitP.load_run (S (Z.to_nat (2*gz_size g))) (gz_fd g) (2*gz_size g) [] sy 0=(r,bytes,next,err) ->
  stops n g r bytes=false -> r<0 /\ err=SysState.EAGAIN /\ 0<n-Z.min n (count bytes)<n.
Proof.
  intros small wf ok trace more. unfold stops in more.
  rewrite !Bool.orb_false_iff,Z.leb_gt,Z.eqb_neq in more.
  pose proof (fill_length g sy r bytes next err ltac:(lia) wf trace) as fill.
  destruct (Z.ltb_spec 0 r);[lia|]. destruct ok as [nonnegative|[retry nonempty]];[lia|].
  rewrite Z.min_r by lia. destruct bytes;[contradiction|]. cbn [length] in more |-*. intuition lia.
Qed.
