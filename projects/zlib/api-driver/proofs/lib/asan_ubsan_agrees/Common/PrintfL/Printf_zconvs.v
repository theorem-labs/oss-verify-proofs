(* [comment removed for export]







 *)
From Stdlib Require Import String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_convs Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* ================================================================= *)
(** ** DslZlib.hexw = zero pad ++ Printf_model.hex_digits *)
(* ================================================================= *)
Lemma hexdigits_aux_digits : forall fuel v acc, 0 <= v ->
  DslZlib.hexdigits_aux fuel v acc = Printf_model.digits_aux fuel 16 hexdigit v acc.
Proof.
  induction fuel as [|fuel IH]; intros v acc Hv; cbn [DslZlib.hexdigits_aux Printf_model.digits_aux]; [reflexivity|].
  destruct (Z.eqb_spec v 0); [reflexivity|].
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 4) with 16. change 15 with (Z.ones 4). rewrite Z.land_ones by lia. change (2 ^ 4) with 16.
  apply IH. apply Z.div_pos; lia.
Qed.

Lemma repeatN_aux_repeat : forall {A} k (v : A) acc, repeatN_aux k v acc = repeat v k ++ acc.
Proof.
  induction k as [|k IH]; intros v acc; cbn [repeatN_aux repeat]; [reflexivity|].
  rewrite IH. change (v :: acc) with ([v] ++ acc). rewrite app_assoc. f_equal.
  clear IH acc. induction k as [|k IH]; cbn; [reflexivity|]. rewrite IH at 1. reflexivity.
Qed.

Lemma repeatN_zrepeat : forall (v : Z) k, repeatN (N.of_nat k) v = zrepeat v (Z.of_nat k).
Proof. intros v k. unfold repeatN, zrepeat. rewrite Nnat.Nat2N.id, Nat2Z.id, repeatN_aux_repeat, app_nil_r. reflexivity. Qed.

Lemma hexw_hex_digits : forall (w : nat) u, 0 <= u < 2^64 ->
  DslZlib.hexw w u = zrepeat 48 (Z.of_nat (w - length (hex_digits 32 u))) ++ hex_digits 32 u.
Proof.
  intros w u Hu. unfold DslZlib.hexw. cbv zeta.
  assert (E : DslZlib.hexdigits_aux 20 u [] = hex_digits 32 u).
  { rewrite hexdigits_aux_digits by lia. unfold hex_digits. rewrite hex_digits_lower_eq by lia.
    apply (digits_aux_fuel 16 20); [lia | change (16 ^ Z.of_nat 16) with (2^64); lia | lia]. }
  rewrite E, repeatN_zrepeat. reflexivity.
Qed.

Lemma concat_x0w_pieces : forall W u, 1 <= W <= 16 -> 0 <= u < 2^64 ->
  concat (x0w_pieces W u) = DslZlib.hexw (Z.to_nat W) u.
Proof.
  intros W u HW Hu. rewrite hexw_hex_digits by lia. unfold x0w_pieces. destruct (hex_digits_len64 u Hu) as [L16 L1].
  pose proof (zlength_nonneg' (hex_digits 32 u)) as L0. unfold zlength in *.
  destruct (Z.eqb_spec u 0) as [->|NZ].
  - rewrite hex_digits_0 in *. cbn [length]. rewrite Nat.sub_0_r, Z2Nat.id by lia. change (Z.of_nat 0) with 0.
    destruct (Z.leb_spec W (0 + 1)) as [LE|GT].
    + cbn [concat app]. replace W with 1 by lia. reflexivity.
    + cbn [concat app]. rewrite ?app_nil_r.
      change ([48]) with (zrepeat 48 1). rewrite zrepeat_app by lia. f_equal. lia.
  - specialize (L1 ltac:(lia)). rewrite Z.add_0_r.
    destruct (Z.leb_spec W (Z.of_nat (length (hex_digits 32 u)))) as [LE|GT].
    + replace (Z.to_nat W - length (hex_digits 32 u))%nat with 0%nat by lia. cbn. rewrite app_nil_r. reflexivity.
    + cbn [concat app]. rewrite app_nil_r. f_equal. f_equal. lia.
Qed.

Lemma concat_x8_pieces : forall u, 0 <= u < 2^64 -> concat (x0w_pieces 8 u) = DslZlib.hex8 u.
Proof. intros. unfold DslZlib.hex8. rewrite (concat_x0w_pieces 8 u) by lia. reflexivity. Qed.
Lemma concat_x2_pieces : forall u, 0 <= u < 2^64 -> concat (x0w_pieces 2 u) = DslZlib.hex2 u.
Proof. intros. unfold DslZlib.hex2. rewrite (concat_x0w_pieces 2 u) by lia. reflexivity. Qed.

(** the count of %08lx: 8 unless the value needs more digits (dsl.c prints 32-bit values through it) *)
Lemma hex8_count32 : forall u, 0 <= u < 2^32 -> Z.max 8 (zlength (hex_digits 32 u)) = 8.
Proof.
  intros u Hu. pose proof (hex_digits_len_lt 8 u ltac:(change (16 ^ Z.of_nat 8) with (2^32); lia) ltac:(lia)) as L.
  change (Z.of_nat 8) with 8 in L. lia.
Qed.

(* ================================================================= *)
(** ** the stepping kit with the dsl.c conversions *)
(* ================================================================= *)
Ltac pp_zstep := first [ pp_nul | pp_lit
                       | pp_conv conv_pieces_u | pp_conv conv_pieces_lu | pp_conv conv_pieces_d' | pp_conv conv_pieces_ld
                       | pp_conv conv_pieces_x16 | pp_conv conv_pieces_x8 | pp_conv conv_pieces_x2 | pp_conv conv_pieces_s' ].
Ltac pp_zconcat :=
  cbn [concat]; repeat (rewrite concat_app; cbn [concat]);
  rewrite ?concat_udec_pieces_N, ?concat_pct_d_pieces_N by lia;
  rewrite ?concat_udec_pieces, ?concat_pct_d_pieces, ?concat_x16_pieces, ?concat_x8_pieces, ?concat_x2_pieces by lia;
  cbn [Datatypes.app]; rewrite ?app_nil_r; try reflexivity.
Ltac pp_zbounds :=
  pp_bounds;
  repeat match goal with
  | |- context [PA_lu ?u] => lazymatch goal with | _ : zlength (hex_digits 32 u) <= 16 /\ _ |- _ => fail | _ => pose proof (hex_digits_len64 u ltac:(lia)) end
  | |- context [PA_u ?u] => lazymatch goal with | _ : zlength (hex_digits 32 u) <= 16 /\ _ |- _ => fail | _ => pose proof (hex_digits_len64 u ltac:(lia)) end
  end;
  repeat match goal with
  | H : 0 <= ?u < 2^32 |- _ => lazymatch goal with | _ : Z.max 8 (zlength (hex_digits 32 u)) = 8 |- _ => fail | _ => pose proof (hex8_count32 u H) end
  end.
Ltac pp_zline := pp_zbounds; eapply renders_intro; [pp_fuel; repeat pp_zstep; reflexivity | pp_zconcat].

(* ================================================================= *)
(** ** three dsl.c lines (the others: `intros; pp_zline.` with DslZlib's note argument as RHS) *)
(* ================================================================= *)
(** dsl.c:1508  "checksum n=%lu cut=%lu adler=%08lx crc=%08lx agree=%d\n"  (DslZlib: udecZ nz, udecZ cut, hex8 a, hex8 c, sdecZ agree) *)
Lemma zline_checksum : forall n cut a c agree,
  0 <= n < 2^64 -> 0 <= cut < 2^64 -> 0 <= a < 2^32 -> 0 <= c < 2^32 -> -2^31 <= agree < 2^31 ->
  renders ZF_checksum_n [PA_lu n; PA_lu cut; PA_lu a; PA_lu c; PA_i agree]
          (s"checksum n=" ++ udecZ n ++ s" cut=" ++ udecZ cut ++ s" adler=" ++ DslZlib.hex8 a ++ s" crc=" ++ DslZlib.hex8 c
           ++ s" agree=" ++ sdecZ agree ++ [10]).
Proof. intros. pp_zline. Qed.

(** dsl.c:1629  "mutate kind=%s mode=%u src=%lu off=%lu len=%lu mask=%02x\n" *)
Lemma zline_mutate : forall (kind : list Z) mode src off len mask,
  zlength kind <= 16 -> 0 <= mode < 2^32 -> 0 <= src < 2^64 -> 0 <= off < 2^64 -> 0 <= len < 2^64 -> 0 <= mask < 256 ->
  renders ZF_mutate_kind [PA_s kind; PA_u mode; PA_lu src; PA_lu off; PA_lu len; PA_u mask]
          (s"mutate kind=" ++ kind ++ s" mode=" ++ udecZ mode ++ s" src=" ++ udecZ src ++ s" off=" ++ udecZ off
           ++ s" len=" ++ udecZ len ++ s" mask=" ++ DslZlib.hex2 mask ++ [10]).
Proof. intros. pose proof (zlength_nonneg' kind). pp_zline. Qed.

(** dsl.c:1433  "inf_query mark=%ld codes=%lu syncpt=%d val=%d(%d) und=%d(%d)\n" *)
Lemma zline_inf_query : forall mark codes syncpt val vrc und urc,
  -2^63 <= mark < 2^63 -> 0 <= codes < 2^64 -> -2^31 <= syncpt < 2^31 -> -2^31 <= val < 2^31 -> -2^31 <= vrc < 2^31 ->
  -2^31 <= und < 2^31 -> -2^31 <= urc < 2^31 ->
  renders ZF_inf_query_mark [PA_li mark; PA_lu codes; PA_i syncpt; PA_i val; PA_i vrc; PA_i und; PA_i urc]
          (s"inf_query mark=" ++ sdecZ mark ++ s" codes=" ++ udecZ codes ++ s" syncpt=" ++ sdecZ syncpt
           ++ s" val=" ++ sdecZ val ++ s"(" ++ sdecZ vrc ++ s") und=" ++ sdecZ und ++ s"(" ++ sdecZ urc ++ s")" ++ [10]).
Proof. intros. pp_zline. Qed.
