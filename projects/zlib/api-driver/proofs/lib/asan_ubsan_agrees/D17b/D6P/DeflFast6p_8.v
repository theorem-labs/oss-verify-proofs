(*            (P deflate_fast,           ): deflate_fast plugged into deflate()'s strategy dispatch on the dsl PLAIN image
   (Defl6p_calls.lz_arm6p, frame 336 <= DEFL_K6p - DEFL_FR6p = 336); the P twin of                                 *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateState DeflateBlk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import DeflBlkApi6p Defl6Apip Defl6p_calls DeflFast6p_M.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Lemma lz_arm6p_fast : forall RM SAFE, deflate_fast_run6p RM SAFE -> lz_arm6p RM AddrP.f_deflate_fast deflate_fast SAFE.
Proof. intros RM SAFE H. exists DFAST_FRAME6p. split; [unfold DFAST_FRAME6p, DEFL_K6p, DEFL_FR6p; lia | exact H]. Qed.

End FXG.
