(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Chunk Bits BwStream ZBitsIn Huff InflateFast Inflate DeflateSpec
  StoredRt.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import
  ZReproQ6A ZReproQ6B ZReproQ6D ZReproQ6I ZReproQ6W ZReproL0E W2Stream.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import Gap7LeaveKill LkNb.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import BsSupport.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* The copy-zero leave inversion.                                      *)

Lemma bs_min2_zero : forall a b c,
  0 <= c -> c <> 0 ->
  (if a <? (if b <? c then b else c) then a
   else (if b <? c then b else c)) = 0 ->
  a <= 0 \/ b <= 0.
Proof.
  intros a b c Hc Nc.
  destruct (Z.ltb_spec b c) as [L1|L1]; intros H.
  - destruct (Z.ltb_spec a b) as [L2|L2]; lia.
  - destruct (Z.ltb_spec a c) as [L2|L2]; lia.
Qed.

Lemma bs_copy_leave_inv : forall q q2,
  0 <= u_length (s_cur (q_st q)) ->
  inf_COPY q = InfLeave q2 ->
  u_length (s_cur (q_st q)) <> 0
  /\ (o_left (q_ob q) <= 0 \/ br_have (q_br q) <= 0).
Proof.
  intros q q2 Hlen H.
  unfold inf_COPY in H. cbv zeta in H.
  destruct (Z.eqb_spec (u_length (s_cur (q_st q))) 0) as [E0|N0];
    [discriminate H|].
  split; [exact N0|].
  lazymatch type of H with
  | (if ?b then _ else _) = _ => destruct b eqn:Ez; [|discriminate H]
  end.
  apply Z.eqb_eq in Ez.
  exact (bs_min2_zero _ _ _ Hlen N0 Ez).
Qed.

(* ------------------------------------------------------------------ *)
(* The copy loop, good-only.                                           *)

Definition bs_copy_pack (c : InfCtx) (q : InfSt) : Prop :=
  exists k q',
     inf_iter k c q = Some q'
     /\ br_bytes (q_br q)
        = (map (fun m => br_in (q_br q) (br_next (q_br q) + Z.of_nat m))
               (seq 0 (Z.to_nat (u_length (s_cur (q_st q))))))
          ++ br_bytes (q_br q')
     /\ br_hold (q_br q') = br_hold (q_br q)
     /\ br_bits (q_br q') = br_bits (q_br q)
     /\ br_wf (q_br q')
     /\ ob_slice (q_ob q') 0 (o_put (q_ob q'))
        = ob_slice (q_ob q) 0 (o_put (q_ob q))
          ++ map (fun m => br_in (q_br q) (br_next (q_br q) + Z.of_nat m))
                 (seq 0 (Z.to_nat (u_length (s_cur (q_st q)))))
     /\ o_put (q_ob q') = o_put (q_ob q) + u_length (s_cur (q_st q))
     /\ o_put (q_ob q') + o_left (q_ob q')
        = o_put (q_ob q) + o_left (q_ob q)
     /\ 0 <= o_left (q_ob q')
     /\ h_mode (s_hdr (q_st q')) = M_TYPE
     /\ h_last (s_hdr (q_st q')) = h_last (s_hdr (q_st q))
     /\ q_ret q' = q_ret q
     /\ q_in q' = q_in q /\ q_out q' = q_out q
     /\ h_wrap (s_hdr (q_st q')) = h_wrap (s_hdr (q_st q))
     /\ w_wsize (s_win (q_st q')) = w_wsize (s_win (q_st q))
     /\ w_whave (s_win (q_st q')) = w_whave (s_win (q_st q))
     /\ t_sane (s_tab (q_st q')) = t_sane (s_tab (q_st q))
     /\ h_flags (s_hdr (q_st q')) = h_flags (s_hdr (q_st q))
     /\ h_check (s_hdr (q_st q')) = h_check (s_hdr (q_st q))
     /\ h_total (s_hdr (q_st q')) = h_total (s_hdr (q_st q)).

(* ------------------------------------------------------------------ *)
(* The stored header, good-only: the NEEDBITS(32) starve dies by K1
   against decode_stored's own reads; the complement-check BAD dies by
   decode_stored's own guard.                                          *)

Lemma bs_stored_sound_good : forall c q payload rem1,
  n_flush c <> Z_TREES ->
  br_wf (q_br q) ->
  decode_stored (br_stream (q_br q)) = Some (payload, rem1) ->
  exists b len,
    0 <= len < 65536
    /\ br_wf (br_initbits b)
    /\ br_bits (br_initbits b) = 0
    /\ read_bytes (Z.to_nat len) (br_stream (br_initbits b))
       = Some (payload, rem1)
    /\ inf_STORED c q
       = inf_COPY_ (qmode (qset_br (qset_st q (set_length (q_st q) len))
                            (br_initbits b)) M_COPY_).
Proof.
  intros c q payload rem1 HF Hwf HD.
  assert (Hwfa : br_wf (br_bytebits (q_br q))).
  { unfold br_bytebits. apply br_wf_dropbits; [exact Hwf|].
    destruct Hwf as (Hb & _).
    replace 7 with (Z.ones 3) by reflexivity.
    rewrite Z.land_ones by lia. change (2 ^ 3) with 8.
    pose proof (Z.mod_pos_bound (br_bits (q_br q)) 8 ltac:(lia)).
    destruct (Z.leb_spec 8 (br_bits (q_br q)));
      [ lia | rewrite Z.mod_small by lia; lia ]. }
  unfold decode_stored in HD.
  destruct (read_bits 16%nat (align_byte (br_stream (q_br q))))
    as [[len0 r1d]|] eqn:D1; [|discriminate].
  destruct (read_bits 16%nat r1d) as [[nlen0 r2d]|] eqn:D2; [|discriminate].
  destruct (inf_nb 32 (br_bytebits (q_br q))) as [b|b] eqn:EN.
  2:{ exfalso.
      destruct (k1_nb_starve_short 32 (br_bytebits (q_br q)) b Hwfa
                  ltac:(lia) EN) as (HS & _ & _).
      change (Z.to_nat 32) with 32%nat in HS.
      pose proof (read_bits_length _ _ _ _ D1) as L1.
      pose proof (read_bits_length _ _ _ _ D2) as L2.
      rewrite (zr_bytebits_align (q_br q) Hwf) in HS. lia. }
  destruct (inf_nb_ok 32 (br_bytebits (q_br q)) b Hwfa ltac:(lia) EN)
    as (ES & Hwfb & Hb32).
  assert (Hb0m : (br_bits (br_bytebits (q_br q))) mod 8 = 0).
  { unfold br_bytebits, br_dropbits. cbn [br_bits].
    destruct Hwf as (Hb & _).
    replace 7 with (Z.ones 3) by reflexivity.
    rewrite Z.land_ones by lia. change (2 ^ 3) with 8.
    rewrite Zminus_mod, Z.mod_mod by lia.
    rewrite Z.sub_diag. reflexivity. }
  assert (Hbeq : br_bits b = 32).
  { pose proof (Z.div_mod (br_bits (br_bytebits (q_br q))) 8
                  ltac:(lia)) as HDm.
    rewrite Hb0m, Z.add_0_r in HDm.
    destruct (zr_nb_bits 32 (br_bytebits (q_br q)) b EN)
      as [HE | (Hlt & k & Hk)];
      destruct Hwfa as (HbA & _); destruct Hwfb as (HbB & _); lia. }
  pose proof (br_read_agree 16 b Hwfb ltac:(lia)) as R1.
  change (Z.to_nat 16) with 16%nat in R1.
  assert (Hwfd : br_wf (br_dropbits 16 b))
    by (apply br_wf_dropbits; [exact Hwfb | lia]).
  pose proof (br_read_agree 16 (br_dropbits 16 b) Hwfd
                ltac:(rewrite br_dropbits_bits; lia)) as R2.
  change (Z.to_nat 16) with 16%nat in R2.
  set (len := br_bits_of 16 b) in *.
  assert (Hlen : 0 <= len < 65536).
  { unfold len, br_bits_of.
    replace (Z.shiftl 1 16 - 1) with (Z.ones 16) by reflexivity.
    rewrite Z.land_ones by lia. change (2 ^ 16) with 65536.
    apply Z.mod_pos_bound. lia. }
  assert (Hland : Z.land (br_hold b) 65535 = len).
  { unfold len, br_bits_of. f_equal. }
  assert (HS16 : br_bits_of 16 (br_dropbits 16 b)
                 = Z.shiftr (br_hold b) 16).
  { unfold br_bits_of, br_dropbits. cbn [br_hold].
    replace (Z.shiftl 1 16 - 1) with (Z.ones 16) by reflexivity.
    rewrite Z.land_ones by lia. change (2 ^ 16) with 65536.
    destruct Hwfb as (_ & Hh & _).
    rewrite Z.shiftl_1_l, Hbeq in Hh.
    change (2 ^ 32) with 4294967296 in Hh.
    rewrite Z.mod_small; [reflexivity|].
    rewrite Z.shiftr_div_pow2 by lia.
    split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
  assert (EQA : align_byte (br_stream (q_br q)) = br_stream b).
  { rewrite <- (zr_bytebits_align (q_br q) Hwf). exact (eq_sym ES). }
  rewrite EQA in D1. rewrite R1 in D1.
  injection D1 as E1a E1b. subst len0 r1d.
  rewrite R2 in D2. injection D2 as E2a E2b. subst nlen0 r2d.
  rewrite HS16 in HD.
  destruct (Z.eqb_spec (Z.lxor len (Z.shiftr (br_hold b) 16)) 65535)
    as [G|G]; [|discriminate HD].
  assert (HSval : Z.shiftr (br_hold b) 16 = Z.lxor len 65535).
  { rewrite <- G.
    now rewrite <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l. }
  assert (ECHK : negb (Z.land (br_hold b) 65535
                   =? Z.lxor (Z.shiftr (br_hold b) 16) 65535) = false).
  { rewrite HSval, Hland.
    rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r, Z.eqb_refl.
    reflexivity. }
  assert (HSdrop : br_stream (br_dropbits 16 (br_dropbits 16 b))
                   = br_stream (br_initbits b)).
  { unfold br_stream, br_dropbits, br_initbits; cbn [br_bits br_hold].
    rewrite Hbeq.
    destruct Hwfb as (_ & Hh & _).
    rewrite Z.shiftl_1_l, Hbeq in Hh.
    change (2 ^ 32) with 4294967296 in Hh.
    replace (32 - 16 - 16) with 0 by lia.
    replace (Z.shiftr (Z.shiftr (br_hold b) 16) 16) with 0.
    { reflexivity. }
    rewrite Z.shiftr_shiftr by lia.
    change (16 + 16) with 32.
    rewrite Z.shiftr_div_pow2 by lia.
    symmetry. apply Z.div_small. lia. }
  rewrite HSdrop in HD.
  exists b, len.
  split. { exact Hlen. }
  split.
  { destruct Hwfb as (_ & _ & Hv & Hr).
    unfold br_initbits, br_wf; cbn [br_bits br_hold br_have br_in].
    rewrite Z.shiftl_1_l.
    repeat split; try lia;
      try (match goal with |- context [br_in b ?k] =>
             specialize (Hr k); lia end). }
  split. { reflexivity. }
  split. { exact HD. }
  unfold inf_STORED. cbv zeta.
  rewrite EN. cbv beta iota.
  rewrite ECHK. cbv beta iota.
  rewrite (proj2 (Z.eqb_neq (n_flush c) Z_TREES) HF). cbv beta iota.
  destruct Hwfb as (_ & Hh & _).
  rewrite Z.shiftl_1_l, Hbeq in Hh.
  change (2 ^ 32) with 4294967296 in Hh.
  unfold u32. rewrite Z.mod_small by lia.
  rewrite Hland. reflexivity.
Qed.
