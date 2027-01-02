(*                          (                      ;                     ; statements agreed with                  and          
         ): STREAM-EQUALITY LEMMAS for the UBSan serializer kinds K_INF / K_DEF (header D17b/DU/Tr2/Sp/SerKindsU.v         ).
   Pure Z / bv, no machine. Tree path D17b/DU/Tr2/Sp/SerStreamU.v.
   - ser_inf_pub_chunks / ser_def_pub_chunks: the model streams ZSerPub.ser_inf_pub / ser_def_pub (130d06d9) right-nested
     with ONE chunk per dsl_ser_* call of r2 UBSan dsl_serialize, in code order (K_INF +0x3c .. +0x2e4, K_DEF +0x15c .. +0x2e4):
     tag, n, total_in lo / hi, total_out lo / hi, adler lo / hi, data_type lo / sign, msg, then (INF) inflateMark lo / hi or
     (DEF) deflatePending's rc lo / sign, pending, bits lo / sign and deflateBound lo / hi, then the window.
   - ser_window_ok / ser_window_fail: the window's two branches (Z_OK = 0).
   - word lemmas for CALL results (H_serkit l.48-95 has the ld / lw ones): word_unsigned, long_hi, int_hi, minus1_word;
     tag_word, tag68, tag73.
   - pending14_err0 and its two if-forms: dsl.c zeroes sp+8 / sp+4 before deflatePending, and deflatePending14_m returns
     (Z_STREAM_ERROR, 0, 0) exactly when it writes neither output.
       copy: ser_i64_long (11-15 D17b/DU/Sp/H_serkinfB.v l.129). Imports (   , built in      ): D17b/DU/Sp/H_serkit
   (ser_u64_split, ser_i64_split), H_serstr (ser_u32_mod), DU/Sp/USpTac. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require Import DslBytes.   (* first: its [byte] (= Z) must not shadow BvBase.byte *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr InitMem SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import H_serstr H_serkit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 InflateApi2.
Import -(notations) ZIface DeflateState InflateState Deflate DeflateApi2 InflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require ZSerPub.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* ===================================================================== *)
(** ** words                                                               *)
(* ===================================================================== *)
(** a 64-bit register holding [v] (a call's a0), as dsl_ser_u32's argument *)
Lemma word_unsigned : forall v, DslState.ser_u32 (bv_unsigned (Z_to_bv 64 v)) = DslState.ser_u32 v.
Proof.
  intros v. apply ser_u32_mod. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2^64). apply Z.mod_mod_divide. exists (2^32). reflexivity.
Qed.

Lemma minus1_word : DslState.ser_u32 (bv_unsigned (Z_to_bv 64 (-1))) = DslState.ser_u32 4294967295.
Proof. rewrite word_unsigned. apply ser_u32_mod. reflexivity. Qed.

Lemma signed_small : forall v, -2^63 <= v < 2^63 -> bv_signed (Z_to_bv 64 v) = v.
Proof.
  intros v Hv. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (Z.div 18446744073709551616 2) with 9223372036854775808.
  change (2^63) with 9223372036854775808 in Hv. Z.div_mod_to_equations. lia.
Qed.

(** a signed long (inflateMark) then srai 32: the high word of its 64-bit pattern *)
Lemma long_hi : forall v, -2^63 <= v < 2^63 ->
  DslState.ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 v)) 32) = DslState.ser_u32 ((v mod 2^64) / 2^32).
Proof.
  intros v Hv. rewrite (signed_small v Hv), Z.shiftr_div_pow2 by lia. apply ser_u32_mod.
  change (2^32) with 4294967296. change (2^64) with 18446744073709551616. Z.div_mod_to_equations. lia.
Qed.

(** a returned int (deflatePending's rc: mv, then srai 31): the sign word *)
Lemma int_hi : forall v, -2^31 <= v < 2^31 ->
  DslState.ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 v)) 31) = DslState.ser_u32 (if v <? 0 then -1 else 0).
Proof.
  intros v Hv. rewrite (signed_small v) by lia. f_equal. rewrite Z.shiftr_div_pow2 by lia. change (2^31) with 2147483648 in *.
  destruct (Z.ltb_spec v 0); Z.div_mod_to_equations; lia.
Qed.

(** the tag byte dsl_ser_bytes appends (one byte stored at sp+4 / sp+15) *)
Lemma tag_word : forall t, 0 <= t < 256 -> map bv_unsigned [Z_to_bv 8 t] = [t].
Proof. intros t Ht. cbn [map]. rewrite unsigned_lit8 by exact Ht. reflexivity. Qed.
Lemma tag68 : DslState.ser_tag 68 = [68].
Proof. reflexivity. Qed.
Lemma tag73 : DslState.ser_tag 73 = [73].
Proof. reflexivity. Qed.

(** 11-15 D17b/DU/Sp/H_serkinfB.v l.129 *)
Lemma ser_i64_long : forall v, DslState.ser_i64 v = DslState.ser_u32 v ++ DslState.ser_u32 ((v mod 2^64) / 2^32).
Proof.
  intros v. unfold DslState.ser_i64. change (le_bytes 8 (m64 v)) with (DslState.ser_u64 (m64 v)). rewrite ser_u64_split.
  unfold m64, ones64. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  f_equal. apply ser_u32_mod. apply Z.mod_mod_divide. exists (2^32). reflexivity.
Qed.

(* ===================================================================== *)
(** ** the window (DslZlib.ser_window; Z_OK = 0)                           *)
(* ===================================================================== *)
Lemma ser_window_ok : forall rc d, rc = 0 -> zlength d <= 32768 ->
  DslZlib.ser_window (rc, d) = DslState.ser_u32 (zlength d) ++ d.
Proof.
  intros rc d -> L. unfold DslZlib.ser_window. replace (zlength d <=? 32768) with true by (symmetry; apply Z.leb_le; exact L).
  reflexivity.
Qed.

Lemma ser_window_fail : forall rc d, rc <> 0 \/ 32768 < zlength d ->
  DslZlib.ser_window (rc, d) = DslState.ser_u32 4294967295.
Proof.
  intros rc d H. unfold DslZlib.ser_window.
  destruct ((rc =? Z_OK) && (zlength d <=? 32768)) eqn:E; [| reflexivity]. exfalso.
  apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.eqb_eq in E1. apply Z.leb_le in E2. unfold Z_OK in E1. lia.
Qed.

(* ===================================================================== *)
(** ** deflatePending's outputs (the driver zeroes both first)             *)
(* ===================================================================== *)
Lemma pending14_err0 : forall ds prc pend bits, deflatePending14_m ds = (prc, pend, bits) -> prc = Z_STREAM_ERROR ->
  pend = 0 /\ bits = 0.
Proof.
  intros ds prc pend bits E HE. unfold deflatePending14_m in E.
  destruct (deflateStateCheck ds); [injection E as <- <- <-; split; reflexivity|].
  destruct (negb (wrap32 (ds_pending ds) =? ds_pending ds)); injection E as <- <- <-;
    unfold Z_STREAM_ERROR, Z_BUF_ERROR, Z_OK in HE; discriminate HE.
Qed.

Lemma pending14_pend_cell : forall ds prc pend bits, deflatePending14_m ds = (prc, pend, bits) ->
  (if prc =? Z_STREAM_ERROR then Z_to_bv 64 0 else Z_to_bv 64 pend) = (Z_to_bv 64 pend : bv 64).
Proof.
  intros ds prc pend bits E. destruct (Z.eqb_spec prc Z_STREAM_ERROR) as [HE|HN]; [| reflexivity].
  destruct (pending14_err0 ds prc pend bits E HE) as [-> _]. reflexivity.
Qed.

Lemma pending14_bits_cell : forall ds prc pend bits, deflatePending14_m ds = (prc, pend, bits) ->
  (if prc =? Z_STREAM_ERROR then Z_to_bv 64 0 else Z_to_bv 64 bits) = (Z_to_bv 64 bits : bv 64).
Proof.
  intros ds prc pend bits E. destruct (Z.eqb_spec prc Z_STREAM_ERROR) as [HE|HN]; [| reflexivity].
  destruct (pending14_err0 ds prc pend bits E HE) as [_ ->]. reflexivity.
Qed.

(* ===================================================================== *)
(** ** the two streams, one chunk per call                                 *)
(* ===================================================================== *)
Lemma ser_inf_pub_chunks : forall n z st, -2^31 <= zs_data_type z < 2^31 ->
  ZSerPub.ser_inf_pub n z st =
    [73] ++ DslState.ser_u32 n
    ++ DslState.ser_u32 (zs_total_in z) ++ DslState.ser_u32 (zs_total_in z / 2^32)
    ++ DslState.ser_u32 (zs_total_out z) ++ DslState.ser_u32 (zs_total_out z / 2^32)
    ++ DslState.ser_u32 (zs_adler z) ++ DslState.ser_u32 (zs_adler z / 2^32)
    ++ DslState.ser_u32 (zs_data_type z) ++ DslState.ser_u32 (if zs_data_type z <? 0 then -1 else 0)
    ++ DslZlib.ser_msg z
    ++ DslState.ser_u32 (inflateMark_m st) ++ DslState.ser_u32 ((inflateMark_m st mod 2^64) / 2^32)
    ++ DslZlib.ser_window (inflateGetDictionary_m st).
Proof.
  intros n z st HDT. unfold ZSerPub.ser_inf_pub, ZSerPub.ser_zhead.
  rewrite !ser_u64_split, (ser_i64_split _ HDT), ser_i64_long, tag73.
  rewrite <- !app_assoc. reflexivity.
Qed.

Lemma ser_def_pub_chunks : forall n z ds h prc pend bits, deflatePending14_m ds = (prc, pend, bits) ->
  -2^31 <= zs_data_type z < 2^31 -> -2^31 <= prc < 2^31 -> -2^31 <= bits < 2^31 ->
  ZSerPub.ser_def_pub n z ds h =
    [68] ++ DslState.ser_u32 n
    ++ DslState.ser_u32 (zs_total_in z) ++ DslState.ser_u32 (zs_total_in z / 2^32)
    ++ DslState.ser_u32 (zs_total_out z) ++ DslState.ser_u32 (zs_total_out z / 2^32)
    ++ DslState.ser_u32 (zs_adler z) ++ DslState.ser_u32 (zs_adler z / 2^32)
    ++ DslState.ser_u32 (zs_data_type z) ++ DslState.ser_u32 (if zs_data_type z <? 0 then -1 else 0)
    ++ DslZlib.ser_msg z
    ++ DslState.ser_u32 prc ++ DslState.ser_u32 (if prc <? 0 then -1 else 0)
    ++ DslState.ser_u32 pend
    ++ DslState.ser_u32 bits ++ DslState.ser_u32 (if bits <? 0 then -1 else 0)
    ++ DslState.ser_u32 (deflateBound_gm h ds 0) ++ DslState.ser_u32 (deflateBound_gm h ds 0 / 2^32)
    ++ DslZlib.ser_window (deflateGetDictionary_m ds).
Proof.
  intros n z ds h prc pend bits E HDT HP HB. unfold ZSerPub.ser_def_pub, ZSerPub.ser_zhead.
  rewrite E. unfold ZSerPub.ser_pending. cbv beta iota.
  rewrite !ser_u64_split, (ser_i64_split _ HDT), (ser_i64_split _ HP), (ser_i64_split _ HB), tag68.
  rewrite <- !app_assoc. reflexivity.
Qed.
