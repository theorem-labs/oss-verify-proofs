(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadLfrS GzReadRunPf GzReadRun GzErrorRun GzErrorS
  ZHooksS GzRunFacts StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipRead Require Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipReader Require Spec.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation hz := (ZHooksS.gzhooks ZHooksS.zgS).

Definition public n g := GzipReader.Spec.model (GzipRead.Spec.read g n).
Definition read_n n g := GzipRead.Spec.model (GzipRead.Spec.read g n).
Definition value count err :=
  if count =? 0 then if ((err =? 0) || (err =? -5))%bool then 0 else -1 else count.
Definition result (a : list Z * gzst) :=
  let '(bytes, g) := a in (value (Z.of_nat (length bytes)) (gz_err g), bytes, g).
Definition ordinary (bytes : list Z) g :=
  bytes = [] -> GzReadM.gz_serious g = false -> gz_again g = 0.

Definition report (bytes : list Z) g :=
  match bytes with
  | [] => negb (GzReadM.gz_serious g) && negb (gz_again g=?0)
  | _ => false
  end.
Definition finish (r : list Z * gzst) (hk : hz) :=
  let '(bytes,g):=r in if (length bytes=?0)%nat then
    if GzReadM.gz_serious g then ZIface.sret (-1,bytes,g)
    else if negb (gz_again g=?0) then ZIface.sbind (ZHooksS.gh_errno hk) (fun e=>
      ZIface.sbind (GzErrorS.gz_error_h hk g (-1) (Some (StrError.strerror_m e))) (fun h=>ZIface.sret (-1,bytes,h)))
    else ZIface.sret (0,bytes,g)
  else ZIface.sret (Z.of_nat (length bytes),bytes,g).
Lemma routed bytes g : finish (bytes,g)=
  if report bytes g then fun hk=>ZIface.sbind (ZHooksS.gh_errno hk) (fun e=>
    ZIface.sbind (GzErrorS.gz_error_h hk g (-1) (Some (StrError.strerror_m e))) (fun h=>ZIface.sret (-1,bytes,h)))
  else fun _=>ZIface.sret (result (bytes,g)).
Proof.
  destruct bytes as [|b bytes];[|reflexivity].
  unfold finish,report,result,value,GzReadM.gz_serious.
  change ZIface.Z_OK with 0. change ZIface.Z_BUF_ERROR with (-5). cbn [length Nat.eqb Z.of_nat].
  destruct ((gz_err g=?0) || (gz_err g=?(-5)))%bool,(gz_again g=?0);reflexivity.
Qed.

Definition tail n f sf g (hk:hz) := ZIface.sbind (read_n n g f sf hk) (fun r=>finish r hk).

Lemma quiet bytes g : report bytes g=false -> ordinary bytes g.
Proof.
  intros quiet -> regular. cbn [report] in quiet. rewrite regular in quiet;cbn [negb andb] in quiet.
  apply Bool.negb_false_iff in quiet. now apply Z.eqb_eq.
Qed.

Lemma public_equal n g f sf hk start :
  gz_mode g=GZ_READ -> gz_again g<>0 -> 0<=n<=32768 ->
  public n g f sf hk start = ZIface.sbind (GzErrorS.gz_error_h hk g 0 None) (fun h=>tail n f sf h hk) start.
Proof.
  intros mode retry width. unfold public, GzipReader.Spec.model, GzReadM.gzread_m. cbn [GzipRead.Spec.handle GzipRead.Spec.count]. rewrite mode,Z.eqb_refl,(proj2 (Z.eqb_neq _ _) retry),Bool.andb_false_r.
  cbn [andb negb]. rewrite (proj2 (Z.leb_gt 2147483648 n) ltac:(lia)).
  reflexivity.
Qed.

Lemma idle_equal n g f sf hk start :
  gz_mode g=GZ_READ -> gz_again g=0 -> (GzReadM.gz_serious g && (gz_have g=?0))%bool=false -> 0<=n<=32768 ->
  public n g f sf hk start=tail n f sf g hk start.
Proof.
  intros mode idle ready width. unfold public, GzipReader.Spec.model, GzReadM.gzread_m. cbn [GzipRead.Spec.handle GzipRead.Spec.count].
  rewrite mode,idle,!Z.eqb_refl,Bool.andb_true_r,ready.
  cbn [negb ZIface.sbind ZIface.sret Prog.mbind fst snd].
  rewrite (proj2 (Z.leb_gt 2147483648 n) ltac:(lia)). reflexivity.
Qed.

Lemma finish_run bytes g own :
  Permutation (gz_blks g) own -> GzReadRun.gz_rhinvE g ->
  GzRunFacts.gz_runL 1 1 ZHooksD.G0 (finish (bytes,g)) own (fun _ _=>True).
Proof.
  intros perm [rh msgok]. rewrite routed. destruct (report bytes g).
  - eapply (GzRunFacts.gz_runL_bind 0 0 1 1 ZHooksD.G0 (fun hk=>ZHooksS.gh_errno hk)
      (fun e hk=>ZIface.sbind (GzErrorS.gz_error_h hk g (-1) (Some (StrError.strerror_m e)))
        (fun h=>ZIface.sret (-1,bytes,h))) own (fun _ kept=>kept=own));[lia|apply GzRunFacts.gz_runL_errno;auto|].
    intros e kept ->. eapply (GzRunFacts.gz_runL_bind 1 1 0 0 ZHooksD.G0 (fun hk=>GzErrorS.gz_error_h hk g (-1) (Some (StrError.strerror_m e)))
       (fun h _=>ZIface.sret (-1,bytes,h)));[lia| |intros;apply GzRunFacts.gz_runL_ret;auto;lia].
    apply GzErrorRun.gz_error_runL;[exact msgok|exact perm|].
    intros txt same b;injection same as <-;apply GzReadRunPf.req_ok_msg;[apply GzReadM.gz_rhinv_path;exact rh|apply GzReadRunPf.strerror_short].
  - apply GzRunFacts.gz_runL_ret;auto;lia.
Qed.

Lemma finish_lfr r : GzRunFacts.gz_lfr ZHooksD.G0 (finish r).
Proof.
  destruct r as [bytes g];rewrite routed. destruct (report bytes g).
  - apply GzRunFacts.gz_lfr_bind;[apply GzRunFacts.gz_lfr_errno|]. intros e;apply GzRunFacts.gz_lfr_bind;[apply GzReadLfrS.gz_error_h_lfr|intros;apply GzRunFacts.gz_lfr_ret].
  - apply GzRunFacts.gz_lfr_ret.
Qed.

Lemma regular n g f sf hk start bytes g' final :
  gz_mode g = GZ_READ -> gz_again g = 0 ->
  (GzReadM.gz_serious g && (gz_have g =? 0))%bool = false -> 0 <= n <= 32768 ->
  read_n n g f sf hk start = Prog.MRet ((bytes, g'), final) ->
  ordinary bytes g' ->
  public n g f sf hk start = Prog.MRet (result (bytes, g'), final).
Proof.
  intros Mode Idle Ready Width Run Good.
  rewrite (idle_equal n g f sf hk start Mode Idle Ready Width).
  unfold tail, ZIface.sbind. rewrite Run. cbn [Prog.mbind fst snd].
  rewrite routed.
  assert (Quiet : report bytes g' = false).
  { destruct bytes; [|reflexivity]. cbn [report].
    destruct (GzReadM.gz_serious g') eqn:E; [reflexivity|].
    rewrite (Good eq_refl E), Z.eqb_refl. reflexivity. }
  rewrite Quiet. reflexivity.
Qed.
