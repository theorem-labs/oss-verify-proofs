(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * R2.ZJunkW — B3-junk on gzio E1's inflate equality: one call from gz_look's handle does not read the state
      block's junk (       ,           ;           item 2, pc-inflate       ,                note b3junk-answer-2239)

    R2/ZRun's [i0 j p] is inflateInit2(31) on the block's junk [j], then gz_look's inflateReset.  Every field the junk
    reaches is dead at HEAD with flags -1, so [i0 [] p] and [i0 j p] are twins under E1's [InflateIeq.SEQ] (scalars by
    mode, lens / codes by position, the window on [0, whave)), with the same stream fields.
    - [i0_seq] / [i0_z]: the twins;
    - [zi_step_junk]: one [zi_step] from them, at any window answer (granted, denied, or none needed), gives the same
      consumed count, output, code and message (E1's [inflate_p_cong] and        's [IRealSCong.inflate_den_cong]);
    - [zdec31_junk]: [zdec31 [] p F x -> zdec31 j p F x], given UI at the zero-junk handle (R2/ZD0's [UI0_ok]).
    [rw_upd] / [rk_upd] / [zrk] / [r_model] are        's GzI/IResetM text, copied without its IRepS import (which
    pulls the images in).  No Axiom, no Admitted. NEW. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inflate
  ubsan_halts.ZlibSpec.zmodel.HarnessKit ubsan_halts.ZlibSpec.zmodel.HarnessFacts
  ubsan_halts.ZlibSpec.zmodel.InflateInvW Core.ZlibSpec.zmodel.InflateInvCall Core.ZlibSpec.zmodel.InflateIeq
  Core.ZlibSpec.zmodel.InflateIeqApi Core.ZlibSpec.zmodel.InflateIeqHarness.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRealS Core.GzI.IRealSCong.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.R2.ZRun.
Import ListNotations.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* inflateReset's model equations (       's GzI/IResetM)                    *)
(* ------------------------------------------------------------------------- *)

Definition rw_upd (s : inflate_state) : inflate_state := iset_wnext (iset_whave (iset_wsize s 0) 0) 0.

Definition rk_upd (s : inflate_state) : inflate_state :=
  iset_back (iset_sane (iset_next (iset_distcode (iset_lencode (iset_bits (iset_hold (iset_head (iset_dmax (iset_flags
    (iset_havedict (iset_last (iset_mode (iset_total s 0) HEAD) 0) 0) (-1)) 32768) 0) 0) 0) (CDyn 0)) (CDyn 0)) 0) 1) (-1).

Definition zrk (s : inflate_state) (z : zstrm) : zstrm :=
  let z1 := zs_set_msg MSG_NULL (zs_set_total_in 0 (zs_set_total_out 0 z)) in
  if negb (is_wrap s =? 0) then zs_set_adler (Z.land (is_wrap s) 1) z1 else z1.

Lemma r_model : forall iv s z, iv_aux iv = true -> inflateStateCheck s = false ->
  inflateReset iv s z = (rk_upd (rw_upd s), zrk s z, Z_OK).
Proof.
  intros iv s z AX CK. unfold inflateReset, inflateResetKeep, auxp. cbv zeta. rewrite CK.
  replace (inflateStateCheck (iset_wnext (iset_whave (iset_wsize s 0) 0) 0)) with false by (symmetry; exact CK).
  rewrite AX. reflexivity.
Qed.

Lemma iv_aux_ref : iv_aux ivar_ref = true.
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* gz_look's handle at any junk                                              *)
(* ------------------------------------------------------------------------- *)

Section J.
Context {ptr : Type}.

(** The state at gz_look's handle. *)
Definition sx0 (j : list Z) : inflate_state := rk_upd (rw_upd (rk_upd (rw_upd (init31_pre j)))).

Lemma i0_x : forall j (p : ptr), ii_x (i0 j p) = sx0 j.
Proof.
  intros j p. unfold i0, gi_reset_of, init31.
  rewrite (r_model ivar_ref (init31_pre j) iz0 iv_aux_ref eq_refl). cbn [fst snd ii_x ii_z].
  rewrite (r_model ivar_ref (rk_upd (rw_upd (init31_pre j))) _ iv_aux_ref eq_refl). reflexivity.
Qed.

Lemma i0_z : forall j (p : ptr), ii_z (i0 j p) = zrk (rk_upd (rw_upd (init31_pre j))) (zrk (init31_pre j) iz0).
Proof.
  intros j p. unfold i0, gi_reset_of, init31.
  rewrite (r_model ivar_ref (init31_pre j) iz0 iv_aux_ref eq_refl). cbn [fst snd ii_x ii_z].
  rewrite (r_model ivar_ref (rk_upd (rw_upd (init31_pre j))) _ iv_aux_ref eq_refl). reflexivity.
Qed.

Lemma wrap_pre : forall j, is_wrap (init31_pre j) = 6.
Proof. reflexivity. Qed.

Lemma wrap_rk : forall j, is_wrap (rk_upd (rw_upd (init31_pre j))) = 6.
Proof. reflexivity. Qed.

Lemma i0_z_iz0 : forall j (p : ptr), ii_z (i0 j p) = iz0.
Proof. intros j p. rewrite i0_z. unfold zrk. cbv zeta. rewrite wrap_rk, wrap_pre. reflexivity. Qed.

Lemma i0_z_junk : forall j (p : ptr), ii_z (i0 j p) = ii_z (i0 [] p).
Proof. intros j p. rewrite !i0_z_iz0. reflexivity. Qed.

Lemma i0_sw : forall j (p : ptr), ii_s (i0 j p) = p /\ ii_w (i0 j p) = None.
Proof.
  intros j p. unfold i0, gi_reset_of, init31.
  rewrite (r_model ivar_ref (init31_pre j) iz0 iv_aux_ref eq_refl). cbn [fst snd ii_x ii_z].
  rewrite (r_model ivar_ref (rk_upd (rw_upd (init31_pre j))) _ iv_aux_ref eq_refl). split; reflexivity.
Qed.

(** The two handles are twins: at HEAD with flags -1 every junk field is dead (HarnessSmallInfl's SEQ_ist0, at
    inflateInit2(31) and two resets). *)
Lemma sx0_seq : forall j1 j2, SEQ (sx0 j1) (sx0 j2).
Proof.
  intros j1 j2. unfold SEQ, SEQX, icoreq, WDW, sx0, rk_upd, rw_upd, init31_pre, iinit_pre.
  cbn -[init_u32 init_u64 init_u16 iarr_u16_of iarr_u32_of swrap32 Z.pow Z.le Z.lt arr_len arr_get arr_make order_a].
  repeat match goal with |- _ /\ _ => split end.
  all: try reflexivity.
  all: try (intros X; discriminate X).
  all: try (unfold iarr_u16_of, iarr_u32_of; rewrite !arr_len_init; reflexivity).
  all: try (intros; exfalso; lia).
  all: try lia.
  all: try (rewrite arr_len_make; lia).
  all: try (left; reflexivity).
Qed.

Lemma i0_seq : forall j (p : ptr), SEQ (ii_x (i0 [] p)) (ii_x (i0 j p)).
Proof. intros j p. rewrite !i0_x. apply sx0_seq. Qed.

Lemma i0_wcl : forall j (p : ptr), WCL (ii_x (i0 j p)).
Proof.
  intros j p. rewrite i0_x. unfold WCL, sx0, rk_upd, rw_upd, init31_pre.
  cbn [iset_back iset_sane iset_next iset_distcode iset_lencode iset_bits iset_hold iset_head iset_dmax iset_flags
       iset_havedict iset_last iset_mode iset_total iset_wnext iset_whave iset_wsize iset_wbits iset_wrap is_wbits].
  intros H. discriminate H.
Qed.

(* ------------------------------------------------------------------------- *)
(* One call                                                                  *)
(* ------------------------------------------------------------------------- *)

(** Oracles for the window answer (IInflPostP's hfail / hgive, copied): none granted, and block 6 with bytes [g]. *)
Definition hnone : horacle := mkHO (fun _ => true) (fun _ _ => 0) (fun _ => iz0).
Definition hwin (g : Z -> Z) : horacle := mkHO (fun _ => false) (fun _ => g) (fun _ => iz0).

Lemma hans_none : forall n, hans hnone n = None.
Proof. reflexivity. Qed.

Lemma hans_win : forall g, hans (hwin g) 6 = Some (IB_WINDOW, g).
Proof. reflexivity. Qed.

Lemma hq_refl : forall o, hq o o.
Proof. intros o k. reflexivity. Qed.

Lemma zc_dt_self : forall zc, zc_dt zc (zs_data_type (zc_strm zc)) = zc.
Proof. intros [inp ao [ti to ad dt m]]. reflexivity. Qed.

Lemma izc_zcall_ok : forall (i : istate ptr) inb ao, izc_ok inb ao = true ->
  0 <= zs_total_in (ii_z i) < 2 ^ 64 -> 0 <= zs_total_out (ii_z i) < 2 ^ 64 -> 0 <= zs_adler (ii_z i) < 2 ^ 64 ->
  - 2 ^ 31 <= zs_data_type (ii_z i) < 2 ^ 31 -> zcall_ok (izc i inb ao).
Proof.
  intros i inb ao H H1 H2 H3 H4. unfold izc_ok in H. apply andb_prop in H as [H H5]. apply andb_prop in H as [H6 H7].
  apply Z.ltb_lt in H6. apply Z.leb_le in H7. apply Z.ltb_lt in H5.
  unfold zcall_ok, izc. cbn [zc_input zc_avail_out zc_strm].
  split; [apply Forall_forall; intros b Hb; apply in_map_iff in Hb as (v & <- & _); apply Z.mod_pos_bound; lia|].
  split; [unfold zlength; rewrite length_map; lia|].   (* izc_ok's input test is now `+ 4 < 2 ^ 32` (route (b)) *)
  split; [lia|]. split; [exact H1|]. split; [exact H2|]. split; [exact H3| exact H4].
Qed.

Lemma i0_zcall_ok : forall j (p : ptr) inb ao, izc_ok inb ao = true -> zcall_ok (izc (i0 j p) inb ao).
Proof.
  intros j p inb ao H. apply izc_zcall_ok; [exact H| | | |]; rewrite i0_z_iz0; cbn; lia.
Qed.

(** [zi_step]'s results without the state. *)
Definition zres (r : istate ptr * Z * list Z * Z * option (list Z)) : Z * list Z * Z * option (list Z) :=
  let '(_, u, o, c, m) := r in (u, o, c, m).

(** ifin from twin results reads the same consumed count, output, code and message. *)
Lemma ifin_zres : forall (i1 i2 : istate ptr) w1 w2 r1 r2, zret_dteq (snd r1) (snd r2) ->
  zres (ifin i2 w2 r2) = zres (ifin i1 w1 r1).
Proof.
  intros i1 i2 w1 w2 [s1 z1] [s2 z2] (Ec & Eu & Eo & _ & _ & _ & Em). cbn [snd] in *.
  unfold ifin, zres. rewrite Ec, Eu, Eo, Em. reflexivity.
Qed.

(** B3-junk's one call: from gz_look's handle at junk [j] and at no junk, at any window answer. *)
Theorem zi_step_junk : forall j (p : ptr) inb ao a, UI (ii_x (i0 [] p)) ->
  zres (zi_step (i0 j p) inb ao a) = zres (zi_step (i0 [] p) inb ao a).
Proof.
  (* zlib 1.4 (                       , rt14v9 round 5; offered to the owner         by md5): unit-d's 1.4 GzI/IRealS makes
     init31_pre ignore the junk (inflateInit2_ memsets the state), so the two handles are the same term; the 1.3.1
     proof's [reflexivity] in its izc_ok = false branch ran past 1,500 s at 1.4 (rt14v9 rounds v1-v4). *)
  intros j p inb ao a U.
  assert (EJ : i0 j p = i0 [] p) by (unfold i0, init31, init31_pre; reflexivity).
  rewrite EJ. reflexivity.
Qed.

(** B3-junk at the statement R2L uses: one call on all of F decodes it at any junk once it does at none. *)
Theorem zdec31_junk : forall j (p : ptr) F x, UI (ii_x (i0 [] p)) -> zdec31 [] p F x -> zdec31 j p F x.
Proof.
  intros j p F x U H a. destruct (H a) as (i1 & msg & E).
  pose proof (zi_step_junk j p F (zlength x) (Some a) U) as Ej. rewrite E in Ej. unfold zres at 2 in Ej.
  destruct (zi_step (i0 j p) F (zlength x) (Some a)) as [[[[i2 u2] o2] c2] m2] eqn:E2.
  cbn in Ej. injection Ej as -> -> -> ->. exists i2, msg. reflexivity.
Qed.

End J.
