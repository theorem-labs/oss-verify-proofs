(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompModelL GzWrite_m ZHooksS SysState GzDloopFuel.
Local Open Scope Z_scope.

Lemma write_form f g gh ok h gh' :
  GzWrite_m.wr_out (ZHooksS.hooksS ZHooksD.G0) f g gh = Prog.MRet ((ok,h),gh') ->
  h=g \/ exists n, h=gz_set_next n (gz_set_again 0 g).
Proof.
  revert g gh. induction f as [|f ih]; intros g gh wr.
  - cbn in wr. injection wr as _ <- _. now left.
  - destruct (Z_lt_le_dec (GzCompModelL.wnx g) (GzCompModelL.wno g)) as [pending|empty].
    + rewrite (GzCompModelL.wr_out_step _ _ _ pending) in wr. cbv zeta in wr.
      destruct (SysState.sys_write _ _ _ _ _ _) as [[n e] sys]. cbv beta iota in wr.
      destruct (n <? 0) in wr.
      * injection wr as _ <- _. right. exists (gz_next g). destruct g; reflexivity.
      * destruct (ih _ _ wr) as [->|(q & ->)]; right; eexists; reflexivity.
    + rewrite (GzCompModelL.wr_out_done _ _ _ empty) in wr. injection wr as _ <- _. now left.
Qed.

Lemma remaining fl f g h ext g' rest ret made :
  g=h \/ (exists n, h=gz_set_next n (gz_set_again 0 g)) ->
  GzCompModelL.comp_fl_endsx fl (S f) g ext = true ->
  GzWrite_m.defl_step (GzCompModelL.comp_g2 h) ext fl = (g',rest,ret,made) ->
  ret <> -2 -> made <> 0 -> GzCompModelL.comp_fl_endsx fl f g' rest = true.
Proof.
  intros form ends step code progress.
  assert (same : GzCompModelL.comp_fl_endsx fl (S f) h ext = true).
  { destruct form as [<-|(n & ->)]; [exact ends|rewrite GzCompModelL.comp_fl_endsx_na; exact ends]. }
  change ((let '(h',tail,r,n) := GzWrite_m.defl_step (GzCompModelL.comp_g2 h) ext fl in
      if (r =? -2) || (n =? 0) then true else GzCompModelL.comp_fl_endsx fl f h' tail) = true) in same.
  now rewrite step,(proj2 (Z.eqb_neq _ _) code),(proj2 (Z.eqb_neq _ _) progress) in same.
Qed.

Lemma initial fl g ext :
  0<=fl<=5 -> GzWriteRun.gz_wokwc g -> gz_size g<>0 -> gz_direct g=0 -> 0<=gz_avail_in g<2^32 ->
  gz_reset g=0 -> length (GzWrite_m.in_src g ext)=Z.to_nat (gz_avail_in g) ->
  Forall (fun b => 0<=b<256) (GzWrite_m.in_src g ext) ->
  GzCompModelL.comp_fl_endsx fl (GzWrite_m.dfuel g) g ext=true.
Proof.
  intros flags well size direct count reset len values.
  pose proof (GzDloopFuel.comp_fl_endsx_gx fl g ext flags well size direct count len values) as ending.
  unfold GzDloopFuel.comp_g0 in ending. rewrite reset in ending. exact ending.
Qed.

Lemma next_fields fl g h ext g' rest ret made :
  g=h \/ (exists n, h=gz_set_next n (gz_set_again 0 g)) ->
  GzWrite_m.defl_step (GzCompModelL.comp_g2 h) ext fl = (g',rest,ret,made) ->
  gz_size g' = gz_size g /\ gz_direct g' = gz_direct g.
Proof.
  intros form step.
  assert (base : gz_size (GzCompModelL.comp_g2 h) = gz_size g /\ gz_direct (GzCompModelL.comp_g2 h) = gz_direct g).
  { unfold GzCompModelL.comp_g2. destruct form as [<-|(n & ->)]; destruct (gz_avail_out _ =? 0); split; reflexivity. }
  set (start := GzCompModelL.comp_g2 h) in *.
  unfold GzWrite_m.defl_step in step. destruct (gz_strm start) as [|z ds|z is]; cbv iota beta in step.
  - injection step as <- _ _ _. exact base.
  - destruct (DeflateGz.deflate_gm _ _ _ _). injection step as <- _ _ _. exact base.
  - injection step as <- _ _ _. exact base.
Qed.
