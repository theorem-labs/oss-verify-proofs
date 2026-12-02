(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                         (Both/D6A, deflate-top bridges): the state's arrays across a change that misses
   [S + 212, S + 5881). The lemma is        's arrays_agree_out6aF (the twin of DeflSlow6u_8.arrays_agree_out6u),
   moved out of DeflCallFwF6a so that DeflCallLmF6a, its only other citer, stands on it without the fill_window bridge
   (which waits on the fill_window walk). No frame, image or code number in it. Whole-path names outside the proof. *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import MemRel DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a.
Local Open Scope Z_scope.

Lemma arrays_agree_out6aF : forall F m m' S s,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_arrays OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m S s ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out F m m' ->
  (forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges F x -> ~ (S + 212 <= x < S + 5881)) ->
  0 <= S -> S + 5968 <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_arrays OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' S s.
Proof.
  intros F m m' S s H Hag HF HS0 HS1.
  destruct H as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9). unfold dsl_arrays.
  repeat split;
    first [ eapply cells_agree_out; [exact Hag | intros x Hx Hin; apply (HF x Hin); lia | cbn; lia | lia | lia | eassumption]
          | intros j Hj; eapply cell_agree_out; [exact Hag | intros x Hx Hin; apply (HF x Hin); cbn in Hx; lia | lia | cbn; lia | apply A6; exact Hj] ].
Qed.
