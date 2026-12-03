(** * P.Z_fb14 — a fact the zlib 1.4 FLUSH_BLOCK finish arms read at their 15 / 8 callers (mmap-port,           , fb14)

    The 1.4 arms (W5P / W5R slow_fin and fast_finB at the 1.4 model) decide the pending count over its 64-bit word,
    so their callers pass [0 <= ds_pending (flush_block_only X last) < 2^64]: [fbo_pending] gives it from
    [flush_ok] at the 15 / 8 geometry, as [fbo_avail_out] gives avail_out.  NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk DeflateOverlay FlushBlockModel FillWinModel
  SendModel RefFlushBlk13 RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSlow2 RefDeflSlow3 RefDeflSlow6 ZCorollaries SymEx2Expr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_slow_model.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma fbo_pending : forall X last, flush_ok X last -> ds_lit_bufsize X = 16384 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  0 <= ds_pending (flush_block_only X last) < 2^64.
Proof.
  intros X last F LB RA. destruct (flush_ok_fbo X last F LB) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & RP & _).
  destruct (tfb_keep X last) as (_ & _ & _ & EAO). pose proof (fbo3_strm X last) as ES.
  rewrite fbo_eq.
  assert (EL : fp_len (fbo3 X last) = if cs_avail_out (ds_strm X) <? ds_pending (fbo3 X last) then cs_avail_out (ds_strm X) else ds_pending (fbo3 X last)).
  { unfold fp_len. rewrite ES, EAO, wrap32_id by lia. reflexivity. }
  destruct (fp_len (fbo3 X last) =? 0) eqn:E0; [lia|].
  unfold fp_tail. cbv zeta.
  destruct (_ - _ =? 0); dsred; rewrite ?EL; destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending (fbo3 X last))); lia.
Qed.
