(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia FunctionalExtensionality.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM ZHooksS SysState
  GzipReadFileModel GzipReadFileRetryModel GzipReadFileReloadModel GzipReadFileErrorModel.
Import ListNotations. Local Open Scope Z_scope.
Module File := GzipReadFileModel.
Module Retry := GzipReadFileRetryModel.
Module Reload := GzipReadFileReloadModel.
Module Error := GzipReadFileErrorModel.
#[local] Abbreviation count bs := (Z.of_nat (length bs)).
#[local] Abbreviation ghost := ZHooksS.mkGS.

Inductive outcome :=
| Finished (bytes:list Z) (g:gzst) (sy:SysState.sysS) (err:Z)
| Reported (bytes:list Z) (transferred:Z) (flagged:gzst) (sy:SysState.sysS) (err:Z)
| Buffered (fuel:nat) (remaining:Z) (bytes:list Z) (g:gzst) (sy:SysState.sysS) (err:Z).



Fixpoint scan fuel n acc g sy e : option outcome :=
  match fuel with
  | O => None
  | S f =>
      if n <? 2*gz_size g then Some (Buffered fuel n acc g sy e) else
      let '(r,bytes,next,err) := Reload.load g n sy in
      if r <? 0 then
        if ((err =? SysState.EAGAIN) && negb (length bytes =? 0)%nat)%bool then
          scan f (n-count bytes) (acc++bytes) (Retry.resumed g bytes) next err
        else Some (Reported (acc++bytes) (count bytes) (Error.flagged (gz_set_again 0 g) err) next err)
      else if (negb (r =? 0) || (gz_avail_in g =? 0))%bool then
        Some (Finished (acc++bytes) (Reload.advanced g r bytes) next err)
      else None
  end.



Theorem scan_exists fuel n acc g sy e :
  0<n<=Z.of_nat fuel -> gz_avail_in g=0 -> SysState.sys_wf sy ->
  {out | scan fuel n acc g sy e=Some out}.
Proof.
  revert n acc g sy e. induction fuel as [|f IH];intros n acc g sy e enough avail wf;[lia|].
  cbn [scan]. destruct (n <? 2*gz_size g);[eexists;reflexivity|].
  destruct (Reload.load g n sy) as [[[r bytes] next] err] eqn:trace.
  destruct (r <? 0) eqn:failed.
  - apply Z.ltb_lt in failed. destruct ((err =? SysState.EAGAIN) && negb (length bytes =? 0)%nat)%bool eqn:retry;[|eexists;reflexivity].
    apply Bool.andb_true_iff in retry as [code has]. apply Z.eqb_eq in code;subst err.
    assert (nonempty:bytes<>[]) by (intro empty;rewrite empty in has;discriminate).
    pose proof (Retry.residual n g sy r bytes next ltac:(lia) wf failed nonempty trace) as smaller.
    apply IH;[lia|exact avail|exact (Reload.load_wf g n sy r bytes next SysState.EAGAIN ltac:(lia) wf trace)].
  - rewrite avail,Z.eqb_refl,Bool.orb_true_r. eexists;reflexivity.
Defined.

Section Read.
  Variable message : Z -> list Z.
  Variable fail : forall {G}, ZHooksS.gzhooks G -> gzst -> Z -> option (list Z) -> ZIface.SM G gzst.
  Variable look : forall {G}, ZHooksS.gzhooks G -> gzst -> ZIface.SM G (Z*gzst).
  Variable decomp : forall {G}, ZHooksS.gzhooks G -> gzst -> GzReadM.gz_target -> Z -> ZIface.SM G (Z*list Z*gzst).
  Variable garb : Z -> Z -> Z.
  Variable ff : nat.
  Variable buffer : nat -> Z -> list Z -> gzst -> ZIface.SM ZHooksS.zgS (list Z*gzst).
  #[local] Abbreviation hooks := (ZHooksS.hooksS garb).
  #[local] Abbreviation loop f := (GzReadM.gz_read_loop message (@fail) (@look) (@decomp) hooks f ff).

  Definition result extra t sc cfg log out :=
    match out with
    | Finished bytes g sy err => Prog.MRet ((bytes,g),ghost t sc cfg sy err log)
    | Reported bytes k flagged sy err =>
        ZIface.sbind (fail hooks flagged ZIface.Z_ERRNO (Some (message err)))
          (fun h=>ZIface.sret (bytes,File.advance h k)) (ghost t sc cfg sy err log)
    | Buffered f n acc g sy err => buffer (f+extra)%nat n acc g (ghost t sc cfg sy err log)
    end.

  Definition continuation extra t sc cfg log out :=
    match out with
    | Buffered f n acc g sy err =>
        0<n<2*gz_size g -> SysState.sys_wf sy ->
        loop (f+extra)%nat n acc g (ghost t sc cfg sy err log) = buffer (f+extra)%nat n acc g (ghost t sc cfg sy err log)
    | _ => True
    end.

  Lemma report_turn f n acc g t sc cfg sy e log r bytes next err :
    0<n<=32768 -> File.direct g n -> r<0 -> Error.report err bytes -> Reload.load g n sy=(r,bytes,next,err) ->
    loop (S f) n acc g (ghost t sc cfg sy e log) =
      ZIface.sbind (fail hooks (Error.flagged (gz_set_again 0 g) err) ZIface.Z_ERRNO (Some (message err)))
        (fun h=>ZIface.sret (acc++bytes,File.advance h (count bytes))) (ghost t sc cfg next err log).
  Proof.
    intros width direct failed reports trace.
    rewrite (Reload.copy_turn message (@fail) (@look) (@decomp) garb f ff n acc g width direct).
    unfold ZIface.sbind at 1.
    rewrite (Error.reported_load message (@fail) garb g n t sc cfg sy e log r bytes next err failed reports trace).
    unfold ZIface.sbind. rewrite ZIface.mbind_assoc'.
    f_equal. extensionality answer. destruct answer as [h gs].
    cbn [ZIface.sret Prog.mbind fst snd]. rewrite Bool.orb_true_r. reflexivity.
  Qed.

  Theorem scan_loop fuel extra n acc g t sc cfg sy e log out :
    0<n<=32768 -> (2*gz_size g<=n -> File.direct g n) -> SysState.sys_wf sy ->
    scan fuel n acc g sy e=Some out -> continuation extra t sc cfg log out ->
    loop (fuel+extra)%nat n acc g (ghost t sc cfg sy e log)=result extra t sc cfg log out.
  Proof.
    revert n acc g sy e. induction fuel as [|f IH];intros n acc g sy e width direct wf scanned tail;
      cbn [scan] in scanned;[discriminate|].
    destruct (Z.ltb_spec n (2*gz_size g)) as [small|large].
    { injection scanned as <-. apply tail;[lia|exact wf]. }
    specialize (direct large).
    destruct (Reload.load g n sy) as [[[r bytes] next] err] eqn:trace.
    destruct (Z.ltb_spec r 0) as [failed|success].
    - destruct ((err =? SysState.EAGAIN) && negb (length bytes =? 0)%nat)%bool eqn:retry.
      + apply Bool.andb_true_iff in retry as [code has]. apply Z.eqb_eq in code;subst err.
        assert (nonempty:bytes<>[]) by (intro empty;rewrite empty in has;discriminate).
        rewrite (Retry.turn message (@fail) (@look) (@decomp) garb (f+extra)%nat ff n acc g t sc cfg sy e log r bytes next
          width direct wf failed nonempty trace).
        pose proof (Retry.residual n g sy r bytes next ltac:(lia) wf failed nonempty trace) as smaller.
        apply IH;[lia|unfold File.direct in *;cbn;tauto|
          exact (Reload.load_wf g n sy r bytes next SysState.EAGAIN ltac:(lia) wf trace)|exact scanned|exact tail].
      + injection scanned as <-. apply (report_turn (f+extra)%nat n acc g t sc cfg sy e log r bytes next err width direct failed);[|exact trace].
        unfold Error.report. destruct (Z.eq_dec err SysState.EAGAIN) as [->|other];[right|now left].
        destruct bytes;[reflexivity|]. rewrite Z.eqb_refl in retry;discriminate.
    - destruct (negb (r =? 0) || (gz_avail_in g =? 0))%bool eqn:ready;[|discriminate].
      injection scanned as <-. apply (Reload.last_turn message (@fail) (@look) (@decomp) garb (f+extra)%nat ff n acc g t sc cfg sy e log r bytes next err);
        [exact width|exact direct| |exact success| |exact trace].
      + intro zero;subst r. change ((gz_avail_in g =? 0)=true) in ready. now apply Z.eqb_eq.
      + exact (Reload.last_size g n sy r bytes next err ltac:(lia) wf success trace).
  Qed.

   
  Theorem read fuel sf n g t sc cfg sy e log out :
    let budget:=Z.to_nat n in let extra:=(fuel-budget)%nat in
    0<n<=32768 -> (budget<=fuel)%nat -> File.direct g n -> SysState.sys_wf sy ->
    scan budget n [] g sy e=Some out -> continuation extra t sc cfg log out ->
    GzReadM.gz_read_m message (@fail) (@look) (@decomp) hooks fuel sf ff n g (ghost t sc cfg sy e log) =
      Prog.mbind (result extra t sc cfg log out) (fun pair=>Retry.finish n (fst pair) (snd pair)).
  Proof.
    intros budget extra width enough direct wf scanned tail.
    pose proof (scan_loop budget extra n [] g t sc cfg sy e log out width (fun _=>direct) wf scanned tail) as turns.
    replace (budget+extra)%nat with fuel in turns by (unfold extra;lia).
    unfold GzReadM.gz_read_m. rewrite (proj2 (Z.eqb_neq n 0) ltac:(lia)),(proj1 direct),Z.eqb_refl.
    cbn [ZIface.sret ZIface.sbind Prog.mbind fst snd]. change (0 =? -1) with false.
    unfold ZIface.sbind. rewrite turns.
    reflexivity.
  Qed.
End Read.
