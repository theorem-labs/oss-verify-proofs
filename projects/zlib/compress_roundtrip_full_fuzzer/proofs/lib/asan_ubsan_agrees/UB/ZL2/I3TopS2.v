(* U twin of               (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.I3TopS2 — piece (b4) of IH3 (iii), part 6c: the one call at the reference machine from a Z_OK leave
    (pc-inflate,           ;       ). The Z_OK twin of I3Top.leave_p_finG / zi_step_fin: whichever way the window
    is asked or answered, the call takes [next] bytes, gives the bytes below [put] and answers Z_OK or
    Z_BUF_ERROR (R2/ZS2f.inf_leave_fields, R2/ZS2iH.inf_leave_mem2). Kept in I3Top's shape: the leave's three
    fields first, the window state abstract. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI Require Import IRealS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.GzI.IRealSU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRun.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZS2f.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZS2iH.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma leave_p_ok : forall ans w, ir_ret (w_r w) = Z_OK -> is_mode (w_s w) <> MEM ->
  (ans <> None \/ snd (inf_leave_p ans Z_NO_FLUSH w) = None) ->
  zr_consumed (snd (fst (inf_leave_p ans Z_NO_FLUSH w))) = ir_next (w_r w)
  /\ zr_output (snd (fst (inf_leave_p ans Z_NO_FLUSH w))) = arr_slice (ic_outbuf (w_c w)) 0 (ir_put (w_r w))
  /\ (zr_rc (snd (fst (inf_leave_p ans Z_NO_FLUSH w))) = Z_OK
      \/ zr_rc (snd (fst (inf_leave_p ans Z_NO_FLUSH w))) = Z_BUF_ERROR).
Proof.
  intros ans w Hret Hm Hans.
  destruct (inf_leave_p ans Z_NO_FLUSH w) as [[s1 zr] asked] eqn:El. cbn [fst snd] in Hans |- *.
  assert (Hw : is_window_blk (w_s w) <> None \/ ans <> None \/ asked = None)
    by (destruct Hans as [H | H]; [right; left; exact H | right; right; exact H]).
  pose proof (ZS2iH.inf_leave_mem2 _ _ _ _ _ _ El Hm Hw) as Hs1.
  destruct (ZS2f.inf_leave_fields _ _ _ _ _ _ El Hs1 Hm) as (L1 & L2 & L3 & _).
  split; [exact L1|]. split; [exact L2|].
  destruct L3 as [L3 | (L3 & _)]; [left; rewrite L3; exact Hret | right; exact L3].
Qed.

Lemma zi_step_ok : forall (ptr : Type) (i : istate ptr) F room x wl,
  ii_w i = None -> izc_ok F room = true ->
  (forall ans, inflate_p ivar_ref ans (ii_x i) (izc i F room) Z_NO_FLUSH = inf_leave_p ans Z_NO_FLUSH wl) ->
  ir_ret (w_r wl) = Z_OK -> is_mode (w_s wl) <> MEM -> ir_next (w_r wl) = zlength F ->
  arr_slice (ic_outbuf (w_c wl)) 0 (ir_put (w_r wl)) = x ->
  forall a, exists i1 msg rc, zi_step i F room (Some a) = (i1, zlength F, x, rc, msg)
    /\ (rc = Z_OK \/ rc = Z_BUF_ERROR).
Proof.
  intros ptr i F room x wl Hw Hok Ep Hret Hm Hnext Hx a.
  unfold zi_step. rewrite Hok. cbn [negb]. cbv zeta. rewrite Hw. cbv beta iota.
  rewrite (Ep None).
  destruct a as [pw jw].
  destruct (snd (inf_leave_p None Z_NO_FLUSH wl)) as [nw|] eqn:Ea; cbv beta iota.
  - rewrite (Ep (Some (IB_WINDOW, jorc jw))).
    assert (Hns : Some (IB_WINDOW, jorc jw) <> None) by discriminate.
    pose proof (leave_p_ok (Some (IB_WINDOW, jorc jw)) wl Hret Hm (or_introl Hns)) as (C0 & O0 & R0).
    revert C0 O0 R0. unfold IRealS.ifin.
    destruct (fst (inf_leave_p (Some (IB_WINDOW, jorc jw)) Z_NO_FLUSH wl)) as [s1 zr]. cbn [snd].
    intros C0 O0 R0.
    exists (mkIState s1 (zr_strm zr) (ii_s i) (Some pw)), (imsg (zs_msg (zr_strm zr))), (zr_rc zr).
    rewrite C0, Hnext, O0, Hx. split; [reflexivity | exact R0].
  - pose proof (leave_p_ok None wl Hret Hm (or_intror Ea)) as (C0 & O0 & R0).
    revert C0 O0 R0. unfold IRealS.ifin.
    destruct (fst (inf_leave_p None Z_NO_FLUSH wl)) as [s1 zr]. cbn [snd].
    intros C0 O0 R0.
    exists (mkIState s1 (zr_strm zr) (ii_s i) None), (imsg (zs_msg (zr_strm zr))), (zr_rc zr).
    rewrite C0, Hnext, O0, Hx. split; [reflexivity | exact R0].
Qed.

End RtBudS.
