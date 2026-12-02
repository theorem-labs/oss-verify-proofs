(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.    
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_convs Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_model.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Abbreviation DIR_lldU := {| Printf_model.d_fl := 0; Printf_model.d_w := 0; Printf_model.d_p := -1; Printf_model.d_xp := false;
                            Printf_model.d_t := 100; Printf_model.d_ty := 19 |}.
Lemma conv_pieces_lldU : forall cnt v, 0 <= cnt -> cnt + 24 <= INT_MAX -> -2^63 <= v < 2^63 ->
  conv_pieces cnt DIR_lldU (PA_li v) = Some (pct_d_conv_pieces v, cnt + pct_d_conv_len v).
Proof.
  intros cnt v Hc Hi Hv.
  unfold conv_pieces, pct_d_conv_pieces, pct_d_conv_len, int_pieces.
  destruct (Z.eq_dec v 0) as [->|NZ].
  - cbv -[tail_pieces].
    rewrite tail_pieces_plain by (try change (zlength (@nil Z)) with 0; lia).
    change (zlength (@nil Z)) with 0. cbn. reflexivity.
  - destruct (Z.lt_ge_cases v 0) as [NEG|POS].
    + replace (v <? 0) with true by (symmetry; apply Z.ltb_lt; lia).
      replace (v =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      cbv -[tail_pieces dec_digits Z.modulo Z.ltb Z.opp Z.pow zlength Z.add Z.max Z.eqb].
      change (10 =? 10) with true. change (0 =? 0) with true. cbv iota.
      assert (M1 : v mod 2^64 = v + 2^64) by (Z.div_mod_to_equations; nia).
      rewrite M1.
      replace (9223372036854775807 <? v + 2^64) with true by (symmetry; apply Z.ltb_lt; lia).
      replace ((- (v + 2^64)) mod 2^64) with (- v) by (Z.div_mod_to_equations; nia).
      replace (- v =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv iota.
      pose proof (dec_digits_pos (- v) ltac:(lia)) as DP. pose proof (dec_digits_length (- v)) as DL.
      rewrite Z.add_0_r.
      rewrite tail_pieces_plain by (try change (zlength [45]) with 1; lia).
      replace (Z.max (Z.max (-1) (zlength (dec_digits (- v)))) (zlength (dec_digits (- v)))) with (zlength (dec_digits (- v))) by lia.
      rewrite Z.leb_refl. change (zlength [45]) with 1. cbn [app]. reflexivity.
    + replace (v <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
      replace (v =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      cbv -[tail_pieces dec_digits Z.modulo Z.ltb Z.opp Z.pow zlength Z.add Z.max Z.eqb].
      change (10 =? 10) with true. change (0 =? 0) with true. cbv iota.
      rewrite (Z.mod_small v (2^64)) by lia.
      replace (9223372036854775807 <? v) with false by (symmetry; apply Z.ltb_ge; lia).
      change (0 =? 0) with true. cbv beta iota zeta.
      replace (v =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota zeta.
      pose proof (dec_digits_pos v ltac:(lia)) as DP. pose proof (dec_digits_length v) as DL.
      rewrite ?Z.add_0_r.
      rewrite tail_pieces_plain by (try change (zlength (@nil Z)) with 0; lia).
      replace (Z.max (Z.max (-1) (zlength (dec_digits v))) (zlength (dec_digits v))) with (zlength (dec_digits v)) by lia.
      rewrite Z.leb_refl. change (zlength (@nil Z)) with 0. cbn [app]. rewrite ?Z.add_0_l. reflexivity.
Qed.
Ltac pp_stepU52 := first [ pp_nul | pp_lit
                         | pp_conv conv_pieces_u | pp_conv conv_pieces_lu | pp_conv conv_pieces_d' | pp_conv conv_pieces_ld
                         | pp_conv conv_pieces_lldU | pp_conv conv_pieces_x16 | pp_conv conv_pieces_s' ].
Ltac pp_lineU52 := pp_bounds; eapply renders_intro; [pp_fuel; repeat pp_stepU52; reflexivity | pp_concat].

 
Definition FMT_gz_tellSU : list Z := str "gz_tell rc=%lld" ++ [10; 0].
Definition tell_lineSU (v : Z) : list Z := s"gz_tell rc=" ++ sdecZ v ++ nl.
Lemma line_gz_tellSU : forall v, -2^63 <= v < 2^63 -> renders FMT_gz_tellSU [PA_li v] (tell_lineSU v).
Proof. intros v R. unfold FMT_gz_tellSU, tell_lineSU, nl. pp_lineU52. Qed.
Lemma tell_lineSU_len : forall v, 1 <= zlength (tell_lineSU v) <= 239.
Proof.
  intros v. unfold tell_lineSU, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length v) as L1. cbv delta [DslBytes.byte] in L1.
  generalize dependent (sdecZ v). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma tell_lineSU_bytes : forall v, Forall (fun ch => 0 <= ch < 256) (tell_lineSU v).
Proof.
  intros. unfold tell_lineSU, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

 
Lemma s64_mod64U : forall x, SysState.s64 x mod 2^64 = x mod 2^64.
Proof.
  intros x. unfold SysState.s64, SysState.m64. cbv zeta.
  pose proof (Z.mod_pos_bound x (2^64) ltac:(lia)) as B.
  destruct (Z.ltb_spec (x mod 2^64) (2^63)).
  - apply Z.mod_mod. lia.
  - replace (x mod 2^64 - 2^64) with (x mod 2^64 + (-1) * 2^64) by lia. rewrite Z.mod_add by lia. apply Z.mod_mod. lia.
Qed.
