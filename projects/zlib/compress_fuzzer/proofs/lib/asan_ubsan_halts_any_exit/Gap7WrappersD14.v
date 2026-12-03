(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Ltac gap7wrappersd_fs_shed :=
  repeat match goal with
  | H : (_ <= _)%Z |- _ => revert H
  | H : (_ < _)%Z |- _ => revert H
  | H : (_ >= _)%Z |- _ => revert H
  | H : (_ > _)%Z |- _ => revert H
  | H : @eq Z _ _ |- _ => revert H
  | H : not _ |- _ => revert H
  | H : @eq bool _ _ |- _ => revert H
  | H : @eq nat _ _ |- _ => revert H
  | H : (_ <= _)%nat |- _ => revert H
  | H : (_ < _)%nat |- _ => revert H
  | H : (_ >= _)%nat |- _ => revert H
  | H : (_ > _)%nat |- _ => revert H
  | H : @eq N _ _ |- _ => revert H
  | H : (_ <= _)%N |- _ => revert H
  | H : (_ < _)%N |- _ => revert H
  | H : _ /\ _ |- _ => revert H
  | H : _ \/ _ |- _ => revert H
  | H : _ <-> _ |- _ => revert H
  end;
  repeat match goal with H : _ |- _ => clear H end.
Ltac Zify.zify_pre_hook ::= gap7wrappersd_fs_shed.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsIn Inflate DeflateSpec StepReach
  DynTblOkHolds.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import
  DeclIface ZRepro ZReproL0E ZReproL0C ZReproQ6A ZReproQ6I ZReproQ6W
  W2Stream Q6AsmSupport Q6RawTail Q6ZlibEntry Q6GzipEntry GtInfTotal
  GtAdlerChunk GtCrcChunk GtDecPump ZRRawShell ZrRawAsm ZREmitClose
  Gap7Strict.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Decapp DecappStrict
  Q6TailPos ZREmitDecode ZReproG6RawLen GtBodySelect BsAsm.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import Gap7WrappersD.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import Spec.PngModel.Inflate14.

Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   0.  Supply arithmetic: the deflateBound ceiling fits the u32 budget at
       the 64 MiB input cap, at every config.
   ========================================================================== *)




(** Single-bit tests through division: both directions of
    [Z.land v (2^p) = 0  <->  (v / 2^p) mod 2 = 0] at [0 <= v]. *)


(** The 2-byte LE hold, normalised. *)




(** [hold >> 4] decomposed: quotient/remainder form for the CINFO and
    FDICT reads. *)



(** THE POSITIVE ENTRY. *)
Lemma zr_zl_entry_pos14 : forall z b0 b1 rest obuf put cap,
  0 <= b0 < 256 -> 0 <= b1 < 256 ->
  ZlibHeaderOk b0 b1 ->
  Z.land (u8 b1) 32 = 0 ->
  exists z' dm,
    inf_step14 zr_ic (zrq zr_zi0 z ([b0; b1] ++ rest) 0 obuf put cap)
    = InfCont (zrq (zr_zist_t M_TYPE dm) z' ([b0; b1] ++ rest) 2 obuf put cap).
Proof.
  intros z b0 b1 rest obuf put cap Hb0 Hb1 HOK HFD.
  destruct HOK as (HCM & HCINFO & HCHK & _). (* 4th clause (FDICT, F2) discarded: the HFD premise carries it here *)
  unfold u8 in HCM, HCINFO, HCHK.
  rewrite (Z.mod_small b0 256) in HCM, HCINFO, HCHK by lia.
  rewrite (Z.mod_small b1 256) in HCHK by lia.
  assert (Hr : 0 <= zlen rest) by (unfold zlen; lia).
  assert (Hlen : zlen ([b0; b1] ++ rest) = 2 + zlen rest).
  { rewrite zlen_app. unfold zlen. cbn [length]. lia. }
  unfold inf_step14.
  replace (q_mode (zrq zr_zi0 z ([b0; b1] ++ rest) 0 obuf put cap))
    with M_HEAD by reflexivity.
  cbv iota.
  unfold inf_HEAD14. cbv zeta.
  replace (h_wrap (s_hdr (q_st (zrq zr_zi0 z ([b0; b1] ++ rest) 0 obuf put cap))))
    with 5 by reflexivity.
  change (5 =? 0) with false. cbv beta iota.
  match goal with |- context [inf_nb 16 ?br] =>
    replace br with {| br_in := zlist ([b0; b1] ++ rest);
                       br_have := zlen ([b0; b1] ++ rest) - 0;
                       br_next := 0; br_hold := 0; br_bits := 0 |}
      by reflexivity end.
  rewrite inf_nb_pull2 by lia.
  replace (zlist ([b0; b1] ++ rest) 0) with b0 by reflexivity.
  replace (zlist ([b0; b1] ++ rest) (0 + 1)) with b1 by reflexivity.
  cbn [br_hold br_bits br_in br_next br_have].
  rewrite (zr_hold2_val b0 b1).
  replace (Z.land 5 2) with 0 by reflexivity.
  change (0 =? 0) with true. cbn [negb andb].
  replace (Z.land 5 1) with 1 by reflexivity.
  change (1 =? 0) with false. cbn [orb].
  (* FCHECK: passes by clause 3 *)
  match goal with |- context [if negb (?T =? 0) then _ else _] =>
    destruct (Z.eqb_spec T 0) as [EF|EF] end.
  2:{ exfalso. apply EF.
      unfold br_bits_of. cbn [br_hold].
      rewrite (zr_hold2_land255 b0 b1 Hb0 Hb1).
      rewrite (zr_hold2_shr8 b0 b1 Hb0 Hb1).
      rewrite Z.shiftl_mul_pow2 by lia.
      change (2 ^ 8) with 256.
      exact HCHK. }
  cbn [negb].
  (* CM: passes by clause 1 *)
  match goal with |- context [if negb (?C =? Z_DEFLATED) then _ else _] =>
    destruct (Z.eqb_spec C Z_DEFLATED) as [EC|EC] end.
  2:{ exfalso. apply EC.
      unfold br_bits_of. cbn [br_hold].
      rewrite (zr_hold2_land15 b0 b1 Hb0 Hb1).
      unfold Z_DEFLATED.
      rewrite <- HCM.
      change 15 with (Z.ones 4).
      rewrite Z.land_ones by lia.
      change (2 ^ 4) with 16. reflexivity. }
  cbn [negb]. cbv zeta.
  replace (w_wbits (s_win (q_st (zrq zr_zi0 z ([b0; b1] ++ rest) 0 obuf put cap))))
    with 15 by reflexivity.
  change (15 =? 0) with false. cbv beta iota.
  (* the window test: CINFO <= 7 makes len <= 15 *)
  unfold br_dropbits. cbn [br_hold br_bits].
  rewrite (zr_hold2_shr4 b0 b1 Hb0 Hb1).
  unfold br_bits_of. cbn [br_hold].
  rewrite (zr_hold2_cinfo b0 b1 Hb0 Hb1).
  assert (HCsh : b0 / 16 = Z.shiftr b0 4)
    by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  replace (w_wbits (s_win (q_st (zrq zr_zi0 z ([b0; b1] ++ rest) 0 obuf put cap))))
    with 15 by reflexivity.
  match goal with |- context [if ?T1 || ?T2 then _ else _] =>
    replace T1 with false; [replace T2 with false|] end.
  2:{ symmetry. apply Z.ltb_ge. lia. }
  2:{ symmetry. apply Z.ltb_ge. lia. }
  cbn [orb]. cbv beta iota.
  (* FDICT: clear by the premise *)
  match goal with |- context [if Z.land ?H 512 =? 0 then M_TYPE else M_DICTID] =>
    replace (Z.land H 512) with 0 end.
  2:{ symmetry.
      apply (zr_hold2_fdict b0 b1 Hb0 Hb1).
      exact HFD. }
  change (0 =? 0) with true. cbv beta iota.
  (* the pass arm: assemble the explicit post-header state *)
  do 2 eexists.
  f_equal.
  lazy [qmode qcheck qset_br qset_st qset_z set_mode set_flags
        set_dmax set_wbits br_initbits zrq zr_zist_t zr_zi0
        q_st q_z q_br q_ob q_in q_out q_ret
        br_in br_have br_next br_hold br_bits
        s_hdr s_win s_cur s_tab s_bld s_hold s_bits
        h_mode h_last h_wrap h_havedict h_flags h_dmax h_check h_total
        h_head].
  f_equal; first [reflexivity | lia | f_equal; first [reflexivity | lia]].
Qed.


(* ==========================================================================
   2.  The wrappers.
   ========================================================================== *)






(* No Variable HselC here: the head is proved
   elsewhere; the zlib and gzip wrappers pose
   BsAsm.zr_body_select_holds as [HselC] at their use sites. *)

(* No Hdecapp Hypothesis: supplied by the strict twin
   DecappStrict.dec_stream_from_strict_app (+ the same forced mod-8
   premise, discharged per call site by Decapp.bytes_bits_mod8 -- both
   T instances are bytes_bits of a trailer; the strict counterexample
   twin is machine-checked in DecappStrict). *)


(* STRICT SUPPLY (zlib): proved as
   ZREmitDecode.zlib_body_strict (same text); derived in-proof
   below. *)



(* STRICT SUPPLY (gzip): proved as
   ZREmitDecode.gzip_body_strict (same text); derived in-proof
   below. *)



Ltac Zify.zify_pre_hook ::= idtac.
