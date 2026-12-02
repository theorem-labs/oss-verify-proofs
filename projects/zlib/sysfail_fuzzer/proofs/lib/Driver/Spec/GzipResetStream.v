(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzWriteRun GzWokC GzDinvFacts GzCompRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDeflBridgeP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14.
Import ListNotations.
Local Open Scope Z_scope.

Lemma empty_update g z' ds' b os q : gz_out g = Some (b,os) -> gz_next_out g = GpBuf q ->
  GzDeflBridgeP.gz_dupd g z' ds' [] 0 = gz_set_strm (GzDef z' ds') g.
Proof.
  intros output next.
  assert (advance : fst (GzWrite_m.in_adv g [] 0) = g).
  { unfold GzWrite_m.in_adv. cbn [fst]. rewrite Z.sub_0_r.
    assert (ptr : GzWrite_m.ptr_add (gz_next_in g) 0 = gz_next_in g).
    { destruct (gz_next_in g); cbn [GzWrite_m.ptr_add]; now rewrite Z.add_0_r. }
    rewrite ptr; destruct g; reflexivity. }
  unfold GzDeflBridgeP.gz_dupd. rewrite advance,next,output.
  cbn [GzWrite_m.buf_bytes GzWrite_m.buf_set GzWrite_m.ptr_off].
  change (GzWrite_m.zlen []) with 0. rewrite Z.add_0_r,Z.sub_0_r.
  unfold GzWrite_m.splice,GzWrite_m.zfirst,GzWrite_m.zskip. change (GzWrite_m.zlen []) with 0.
  rewrite Z.add_0_r. cbn [List.app]. rewrite firstn_skipn.
  rewrite <-output,<-next. destruct g; reflexivity.
Qed.

Lemma well g z ds ds' zr :
  gz_size g <> 0 -> gz_direct g = 0 -> gz_strm g = GzDef z ds ->
  Api14.deflateReset14_m ds (mkZCall [] 0 z) = (ds',zr) -> GzWriteRun.gz_wokwc g ->
  GzWriteRun.gz_wokwc (gz_set_strm (GzDef (zr_strm zr) ds') g).
Proof.
  intros size dir stream model [(mode & w1 & w2 & dr & skip & again & reset & finish & _ & ready) (err & healthy & path)].
  destruct (healthy z ds stream) as [check inv].
  destruct (ready size) as (sz & inbuf & input & _ & compressed).
  destruct (compressed dir) as (b & os & z0 & ds0 & q & out & len & bytes & live & head & window & lits & header & next & range).
  rewrite stream in live. injection live as <- <-.
  pose proof (GzDinvFacts.reset14m_keep z ds inv head check) as props. rewrite model in props.
  destruct props as (inv' & head' & check' & header' & ids).
  destruct (GzCompRunPf.reset14m_wcfg _ _ _ _ model) as [window' lits'].
  split.
  - unfold GzWokC.gz_wokc. refine (conj mode (conj w1 (conj w2 (conj dr (conj skip (conj again (conj reset (conj finish _)))))))).
    split; [intros empty; contradiction|]. intros alive. refine (conj sz (conj inbuf (conj input _))).
    split; [intros direct; change (gz_direct g = 1) in direct; lia|]. intros _. exists b,os,(zr_strm zr),ds',q.
    refine (conj out (conj len (conj bytes (conj eq_refl (conj head' (conj _ (conj _ (conj header' (conj next range))))))))).
    + now rewrite window'.
    + now rewrite lits'.
  - unfold GzWriteRun.gz_wokx. refine (conj err (conj _ path)). intros u v current.
    change (GzDef (zr_strm zr) ds'=GzDef u v) in current. injection current as <- <-. exact (conj check' inv').
Qed.
