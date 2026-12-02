(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzGetsM GzReadM GzErrorS GzReadFuel StrError ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzGetsRunSF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_inv.
Import ListNotations. Local Open Scope Z_scope.

Definition line (bytes:list Z) := ~In 10 bytes \/ exists prefix, bytes=prefix++[10] /\ ~In 10 prefix.

Local Lemma scan bytes start :
  match GzGetsM.eol_index bytes start with
  | None=>~In 10 bytes
  | Some i=>exists prefix, firstn (Z.to_nat (i+1-start)) bytes=prefix++[10] /\ ~In 10 prefix
  end.
Proof.
  revert start. induction bytes as [|b tail IH];intro start;cbn [GzGetsM.eol_index].
  - easy.
  - destruct (Z.eqb_spec b 10) as [->|other].
    + replace (start+1-start) with 1 by lia. exists [];split;[reflexivity|easy].
    + specialize (IH (start+1)). destruct (GzGetsM.eol_index tail (start+1)) as [i|] eqn:found.
      * destruct IH as (prefix & first & absent). exists (b::prefix). split;[|cbn;tauto].
        pose proof (GzGetsRunSF.gg_eol_range_sf _ _ _ found) as range.
        replace (Z.to_nat (i+1-start)) with (S (Z.to_nat (i+1-(start+1)))) by lia.
        cbn [firstn app];now rewrite first.
      * cbn;tauto.
Qed.

Local Lemma prepend xs ys : ~In 10 xs -> line ys -> line (xs++ys).
Proof.
  intros before [absent|(tail & -> & after)].
  - left;rewrite in_app_iff;tauto.
  - right;exists (xs++tail). rewrite app_assoc,in_app_iff;tauto.
Qed.

Section Read.
Variable garb:Z->Z->Z.
Variable f:nat.
Local Notation hk := (ZHooksS.hooksS garb).
Local Notation skip := (GzReadM.gz_skip_loop StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f) hk).
Local Notation loop := (GzGetsM.gzgets_loop StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f) hk).
Local Notation gets := (GzGetsM.gzgets_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f) hk).
Local Notation bind_inv := GzGetsRunSF.sbind_inv_sf.

Lemma seek_result sf ff g s rc h final : skip sf ff g s=Prog.MRet ((rc,h),final) ->
  rc= -1 \/ rc=0 /\ gz_skip h=0.
Proof.
  revert g s. induction sf as [|sf IH];intros g s run;cbn [GzReadM.gz_skip_loop] in run.
  - injection run as <- _ _;now left.
  - assert (next:forall h0 s0,
      (if gz_skip h0=?0 then ZIface.sret (0,h0) else skip sf ff h0) s0=Prog.MRet ((rc,h),final) ->
      rc= -1 \/ rc=0 /\ gz_skip h=0).
    { intros h0 s0. destruct (Z.eqb_spec (gz_skip h0) 0) as [ended|more];[|apply IH].
      intros [= <- <- _];auto. }
    destruct (negb (gz_have g=?0));[eapply next;exact run|].
    destruct (negb (gz_eof g=?0) && (gz_avail_in g=?0))%bool.
    + apply bind_inv in run as (h0 & s0 & _ & [= <- <- _]);now right.
    + apply bind_inv in run as ([code h0] & s0 & _ & step).
      destruct ((code=? -1) && (gz_have h0=?0))%bool;[injection step as <- _ _;now left|eapply next;exact step].
Qed.

Local Lemma loop_result fuel ff left acc g s bytes h final :
  ~In 10 acc -> loop fuel ff left acc g s=Prog.MRet ((bytes,h),final) ->
  line bytes /\ gz_skip h=gz_skip g.
Proof.
  revert left acc g s. induction fuel as [|fuel IH];intros left acc g s clean run;cbn [GzGetsM.gzgets_loop] in run.
  - injection run as <- <- _;split;[now left|reflexivity].
  - apply bind_inv in run as ([code mid] & s1 & fetch & turn).
    assert (kept:gz_skip mid=gz_skip g).
    { destruct (gz_have g=?0);[exact (gzgets_siteP_inv.FetchKeep.gz_fetch_m_skip garb f ff g s (code,mid) s1 fetch)|].
      injection fetch as _ <- _;reflexivity. }
    destruct ((gz_have g=?0) && (code=? -1) && (gz_have mid=?0))%bool;[injection turn as <- <- _;split;[now left|exact kept]|].
    destruct (gz_have mid=?0);[injection turn as <- <- _;split;[now left|exact kept]|].
    set (k:=Z.min (gz_have mid) left) in *. set (chunk:=firstn (Z.to_nat k) (GzGetsM.gz_x_avail mid)) in *.
    pose proof (scan chunk 0) as scanned. destruct (GzGetsM.eol_index chunk 0) as [i|] eqn:index.
    + rewrite Z.sub_0_r in scanned. cbn beta iota zeta in turn. rewrite Bool.orb_true_r in turn.
      injection turn as <- <- _. split;[apply prepend;[exact clean|now right]|exact kept].
    + cbn beta iota zeta in turn. rewrite Bool.orb_false_r in turn.
      assert (absent:~In 10 (acc++firstn (Z.to_nat k) chunk)).
      { rewrite in_app_iff;intros [hit|hit];[contradiction|apply scanned].
        rewrite <-(firstn_skipn (Z.to_nat k) chunk);apply in_or_app;now left. }
      destruct (left-k=?0);[injection turn as <- <- _;split;[now left|exact kept]|].
      destruct (IH _ _ _ _ absent turn) as [copied finished];exact (conj copied (eq_trans finished kept)).
Qed.

Theorem success sf ff n g s raw h final : gets sf ff n g s=Prog.MRet ((Some raw,h),final) ->
  gz_skip h=0 /\ exists bytes, raw=bytes++[0] /\ line bytes /\ (bytes=[] -> n=1).
Proof.
  unfold GzGetsM.gzgets_m. destruct (Z.ltb_spec n 1) as [invalid|width];[discriminate|].
  destruct (negb (gz_mode g=?GZ_READ));[discriminate|]. destruct (_ && _ && _ && _)%bool;[discriminate|].
  intros run;apply bind_inv in run as (g0 & s0 & _ & after_clear).
  apply bind_inv in after_clear as ([rc mid] & s1 & sought & after_seek).
  destruct (Z.eqb_spec rc (-1)) as [->|good];[discriminate|].
  assert (ready:gz_skip mid=0).
  { destruct (Z.eqb_spec (gz_skip g0) 0) as [idle|pending];cbn [negb] in sought.
    - injection sought as _ <- _;assumption.
    - destruct (seek_result sf ff g0 s0 rc mid s1 sought) as [failure|[_ cleared]];tauto. }
  apply bind_inv in after_seek as ([bytes last] & s2 & copied & returned).
  destruct (Nat.eqb (length bytes) 0 && (1<?n))%bool eqn:empty;[discriminate|]. injection returned as <- <- _.
  assert (kept:line bytes /\ gz_skip last=0).
  { destruct (n-1=?0);[injection copied as <- <- _;split;[left;easy|exact ready]|].
    destruct (loop_result (Z.to_nat (n-1)) ff (n-1) [] mid s1 bytes last s2 ltac:(easy) copied) as [slice ended];exact (conj slice (eq_trans ended ready)). }
  split;[tauto|exists bytes;split;[reflexivity|]]. split;[tauto|]. intro nil;subst bytes.
  cbn [length Nat.eqb] in empty. apply Z.ltb_ge in empty;lia.
Qed.
End Read.
