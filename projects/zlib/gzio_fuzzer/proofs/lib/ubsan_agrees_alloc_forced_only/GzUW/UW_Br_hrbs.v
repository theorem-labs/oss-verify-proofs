(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe DeflateOverlay RefDeflSlow6 RefDeflSafeS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflateRel RefDeflSafeG RefDeflSafeT RefDeflSafeFB RefDeflSafeLF RefDeflSafeF RefDeflSafeL0 RefDeflSafeL2 RefDeflSafeL3 RefDeflSafeL5.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI1 RefDeflSafeI2 RefDeflSafeI3 RefDeflSafeI4 RefDeflSafeI6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzDA Require Import DA_Model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUW Require Import UW_DA_Stmt UW_Hf_safe.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Lemma bs_rng_HTI : forall c0 s0 s, RefDeflSafeL3.HTI c0 s0 s -> bs_rng s.
Proof.
  intros c0 s0 s HI.
  pose proof (HTI_facts c0 s0 s HI) as (_ & _ & _ & Sw & _ & Sl & _ & Hn & _ & _ & Hstr & Hlook & Hsl & Hext).
  unfold bs_rng. clear - Sw Sl Hn Hstr Hlook Hsl Hext. lia.
Qed.

Lemma hbs_of_HTI : forall c0 s0 flush, C0OK' c0 -> forall fuel s, RefDeflSafeL3.HTI c0 s0 s -> hbs_ok fuel s flush.
Proof.
  intros c0 s0 flush HC0 fuel. induction fuel as [|f IH]; intros s HI; [exact I|].
  cbn [hbs_ok].
  pose proof (hfill_stage c0 s0 flush HC0 s HI) as FS. cbv zeta in FS. destruct FS as (HF1 & _).
  rewrite (hf_fill_hu s flush) in HF1.
  destruct (huff_step c0 s0 flush HC0 FB_CALL_ok s HI) as [_ HC].
  rewrite (hf_body_huff s flush) in HC.
  split; [exact (bs_rng_HTI c0 s0 s HI)|]. split; [exact (bs_rng_HTI c0 s0 _ HF1)|].
  destruct (snd (deflate_huff_body s flush)); [exact (IH _ (proj1 HC))| exact I| exact I].
Qed.

(** [UW_DA_Stmt.deflate_huff_stmtg]'s [hbs_ok] premise from the block-function precondition *)
Theorem hbs_ok_intro : forall c0 s flush, BFPRE c0 s flush -> dmode s = 1 -> hbs_ok (lz_fuel s) s flush.
Proof.
  intros c0 s flush (HC0 & HDC & Hp & Hst & Hfl) Hm.
  assert (HF : RefDeflSafeL3.HTI c0 s s).
  { split; [exact HDC|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact Hm|]. split; [exact Hst | apply OUTLE_refl]. }
  exact (hbs_of_HTI c0 s flush HC0 (lz_fuel s) s HF).
Qed.
