(** * GzI.IInitM — the twin of inflateInit2's state, on the line's model (       , gzio H1d D2; image-free, so the plain
      and the ASan bridge share it)

    inflateInit2(strm, 31) leaves the model state [rk_upd (rw_upd s1)] (GzI/IResetM), where [s1] is the allocator's
    oracle state with no window, wrap 6 and wbits 15. Memory holds the fields the reset wrote, and malloc's junk in
    the rest: check, length / offset / extra, lenbits .. have, was, and the three arrays.
    - [twin_of s1 ..]: [s1] with those junk fields replaced by memory's values;
    - [seq_rk_core]: IResetM.seq_rk from the parts of SEQ it reads (the core tuple, the array lengths, the window's live
      bytes, the window facts), with no live conditions at [s1];
    - [seq_init]: the model state and the twin's reset are SEQ-equal: at HEAD with flags = -1 every junk field is dead,
      and next = whave = 0. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZIface InflateState Inflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InflateIeq.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IResetM.
Local Open Scope Z_scope.

Definition twin_of (s1 : inflate_state) (vchk vlen voff vext vlb vdb vnc vnl vnd vhv vwas : Z) (lens work codes : arr)
  : inflate_state :=
  iset_was (iset_have (iset_ndist (iset_nlen (iset_ncode (iset_distbits (iset_lenbits (iset_extra (iset_offset
    (iset_length (iset_check (iset_codes (iset_work (iset_lens s1 lens) work) codes) vchk) vlen) voff) vext) vlb) vdb)
    vnc) vnl) vnd) vhv) vwas.

Ltac twp := unfold twin_of; cbn [iset_was iset_have iset_ndist iset_nlen iset_ncode iset_distbits iset_lenbits iset_extra
  iset_offset iset_length iset_check iset_codes iset_work iset_lens
  is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
  is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
  is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk].

(** IResetM.seq_rk from what it reads *)
Lemma seq_rk_core : forall s1 s2,
  InflateIeq.icoreq s2 = InflateIeq.icoreq s1 ->
  arr_len (is_lens s2) = arr_len (is_lens s1) -> arr_len (is_work s2) = arr_len (is_work s1) ->
  arr_len (is_codes s2) = arr_len (is_codes s1) -> arr_len (is_window s2) = arr_len (is_window s1) ->
  (forall i, 0 <= i < is_whave s1 -> arr_get (is_window s2) i = arr_get (is_window s1) i) ->
  0 <= is_wbits s1 <= 23 ->
  0 <= is_whave s1 <= is_wsize s1 /\ 0 <= is_wnext s1 <= is_wsize s1
  /\ (is_wsize s1 <> 0 -> is_whave s1 < is_wsize s1 -> is_wnext s1 = is_whave s1)
  /\ match is_window_blk s1 with
     | Some _ => arr_len (is_window s1) = 2 ^ is_wbits s1 /\ (is_wsize s1 = 0 \/ is_wsize s1 = 2 ^ is_wbits s1)
     | None => is_wsize s1 = 0 /\ arr_len (is_window s1) = 0
     end ->
  InflateIeq.SEQ (rk_upd s1) (rk_upd s2).
Proof.
  intros s1 s2 E A1 A2 A3 A4 WD W1 W3. unfold InflateIeq.SEQ, InflateIeq.SEQX.
  split; [unfold InflateIeq.icoreq in *; rkp; injection E; intros; congruence|].
  split; [intros H; exfalso; revert H; rkp; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; rkp; vm_compute; intros [H|H]; discriminate H|].
  split; [intros H; exfalso; revert H; rkp; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; rkp; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; rkp; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; rkp; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; rkp; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; rkp; vm_compute; discriminate|].
  split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|].
  split; [rkp; unfold LENLENS, HEAD; intros H; lia|].
  split; [rkp; unfold CODELENS, HEAD; intros H; lia|].
  split; [rkp; intros _ i Hi; lia|].
  split; [exact WD|].
  split; [| intros H; exfalso; revert H; rkp; vm_compute; discriminate].
  unfold InflateIeq.WDW. rkp. split; [exact W1|]. split; [reflexivity| exact W3].
Qed.

(** The kernel's conversion explodes when it compares two different nested record updates (it tries the arguments
    first, at every level, and each level has 36 fields), so these lemmas are stated over variables and only
    instantiated at the end: a goal like [is_X (twin_of s1 ..) = is_X s1] fails its argument check at once (s1 is a
    variable) and is cheap. *)
Lemma icoreq_twin : forall s1 a b c d e f g h i j k lens work codes,
  InflateIeq.icoreq (twin_of s1 a b c d e f g h i j k lens work codes) = InflateIeq.icoreq s1.
Proof. intros. reflexivity. Qed.

Lemma icoreq_rw : forall s t, InflateIeq.icoreq t = InflateIeq.icoreq s ->
  InflateIeq.icoreq (rw_upd t) = InflateIeq.icoreq (rw_upd s).
Proof. intros s t E. unfold InflateIeq.icoreq in *. rwp. injection E. intros. congruence. Qed.

Lemma seq_init_gen : forall s1 t1,
  InflateIeq.icoreq t1 = InflateIeq.icoreq s1 ->
  arr_len (is_lens t1) = arr_len (is_lens s1) -> arr_len (is_work t1) = arr_len (is_work s1) ->
  arr_len (is_codes t1) = arr_len (is_codes s1) -> arr_len (is_window t1) = arr_len (is_window s1) ->
  is_window_blk s1 = None -> arr_len (is_window s1) = 0 -> 0 <= is_wbits s1 <= 23 ->
  InflateIeq.SEQ (rk_upd (rw_upd s1)) (rk_upd (rw_upd t1)).
Proof.
  intros s1 t1 E L1 L2 L3 L4 WB WL WR.
  apply seq_rk_core.
  - exact (icoreq_rw s1 t1 E).
  - exact L1.
  - exact L2.
  - exact L3.
  - exact L4.
  - intros i0 Hi. change (is_whave (rw_upd s1)) with 0 in Hi. lia.
  - exact WR.
  - change (is_whave (rw_upd s1)) with 0. change (is_wnext (rw_upd s1)) with 0.
    change (is_wsize (rw_upd s1)) with 0. change (is_window_blk (rw_upd s1)) with (is_window_blk s1).
    change (is_window (rw_upd s1)) with (is_window s1). rewrite WB.
    split; [lia|]. split; [lia|]. split; [intros H; exfalso; apply H; reflexivity|]. split; [reflexivity| exact WL].
Qed.

(** the model state after inflateInit2 and the twin's reset *)
Lemma seq_init : forall s1 a b c d e f g h i j k lens work codes,
  is_window_blk s1 = None -> arr_len (is_window s1) = 0 -> 0 <= is_wbits s1 <= 23 ->
  arr_len lens = arr_len (is_lens s1) -> arr_len work = arr_len (is_work s1) -> arr_len codes = arr_len (is_codes s1) ->
  InflateIeq.SEQ (rk_upd (rw_upd s1)) (rk_upd (rw_upd (twin_of s1 a b c d e f g h i j k lens work codes))).
Proof.
  intros s1 a b c d e f g h i j k lens work codes WB WL WR L1 L2 L3.
  exact (seq_init_gen s1 (twin_of s1 a b c d e f g h i j k lens work codes) (icoreq_twin s1 a b c d e f g h i j k lens work codes)
                      L1 L2 L3 eq_refl WB WL WR).
Qed.
