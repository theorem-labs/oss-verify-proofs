(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * GzUW.UW_Br_hrbs — huff's U path condition from its trip invariant (U-B2 row 16 path cone, learnings-courier,
              )

    [hbs_ok_intro] gives UW_DA_Stmt's [hbs_ok] (block_start in range at each trip's start and after its fill) from the
    block-function precondition [RefDeflSafeI4.BFPRE] at dmode 1, as                 's [UW_Rl_safe.rbs_ok_intro]
    gives [rbs_ok] at dmode 2 and U/Zg_defl_pathi2's [fbs_of_FTI] gives the fast loop's [fbs_ok]:
    - Z's trip invariant [RefDeflSafeL3.HTI] bounds strstart by 2 * w_size and strstart - block_start by 258 * nsym
      ([HTI_facts]), so block_start lies far inside [-2^62, 2^62) ([bs_rng_HTI]);
    - the fill keeps the invariant ([hfill_stage]); a trip that continues keeps it ([huff_step], with the closed
      [FB_CALL_ok]) ([hbs_of_HTI]).
    The U statement's fill and body (DA_Model's [hu_fill], DeflateBlk's [deflate_huff_body]) are DeflateSafe's by
    port-design's [UW_Hf_safe.hf_fill_hu] / [hf_body_huff]; every rewrite is instantiated. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe ubsan_halts.Z.DeflateOverlay ubsan_halts.Z.RefDeflSlow6
  ubsan_halts.Z.RefDeflSafeS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflateRel
  ubsan_halts.Z.RefDeflSafeG ubsan_halts.Z.RefDeflSafeT ubsan_halts.Z.RefDeflSafeFB ubsan_halts.Z.RefDeflSafeLF
  ubsan_halts.Z.RefDeflSafeF ubsan_halts.Z.RefDeflSafeL0 ubsan_halts.Z.RefDeflSafeL2 ubsan_halts.Z.RefDeflSafeL3
  ubsan_halts.Z.RefDeflSafeL5.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflSafeI1
  ubsan_halts.Z.RefDeflSafeI2 ubsan_halts.Z.RefDeflSafeI3 ubsan_halts.Z.RefDeflSafeI4 ubsan_halts.Z.RefDeflSafeI6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDA.DA_Model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.GzUW.UW_DA_Stmt
  Ubsan.GzUW.UW_Hf_safe.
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
