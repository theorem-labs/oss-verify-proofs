(*               (          ): ZL2W/RtKitB.v from ZL2W/RtKitA.v, stage md5                                  *)
(** * ZL2W.RtKitB — the ASan shadow kit for the round-trip harness's ASan images (G-W;           ,           ).
      The ASan graded trees' kit (A.Shadow, A.ZA_kit) is stated for their own image; this restates the pieces a
      walk of the harness needs for any image: zero shadow granules ([zshR]), the read lemma, and the load hook.
      A unit that loads shadow bytes says
        [Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzR psegs ]]. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A Require Export Shadow.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** an aligned 8-byte access the shadow allows has a zero shadow byte (A.I_consts.acc_granule_zero, any image) *)
Lemma acc_granule_zeroG : forall segs (m : mem) a, a mod 8 = 0 -> acc segs m a 8 -> bytes_at segs m (shad a) [z8].
Proof.
  intros segs m a Ha H. destruct (H 7 ltac:(lia)) as (b & Hb & Hok).
  assert (E : shad (a + 7) = shad a).
  { unfold shad. f_equal. pose proof (Z.div_mod a 8 ltac:(lia)).
    replace (a + 7) with (7 + (a / 8) * 8) by lia. rewrite Z.div_add by lia. lia. }
  rewrite E in Hb.
  assert (E7 : (a + 7) mod 8 = 7).
  { replace (a + 7) with (7 + (a / 8) * 8) by (pose proof (Z.div_mod a 8 ltac:(lia)); lia).
    rewrite Z.mod_add by lia. reflexivity. }
  destruct Hok as [H0|[H1 H2]]; [| rewrite E7 in H2; lia].
  replace z8 with b; [exact Hb|]. apply bv_eq. rewrite H0. reflexivity.
Qed.

(** [k] zero shadow granules from the aligned [S] (A.ZA_kit.zsh, any image) *)
Definition zshR (segs : list Segment) (m : mem) (S : Z) (k : nat) : Prop := bytes_at segs m (shad S) (repeat z8 k).

Lemma zshR_of_acc8 : forall segs (m : mem) a, a mod 8 = 0 -> acc segs m a 8 -> zshR segs m a 1.
Proof. intros segs m a Ha H. exact (acc_granule_zeroG segs m a Ha H). Qed.

Lemma shz_rdR : forall segs (m : mem) S k E (a : word), zshR segs m S k -> S mod 8 = 0 -> 0 <= S ->
  S <= E < S + 8 * Z.of_nat k -> a = wz (Z.shiftr E 3 + SHB) -> ov_read_bytes segs m a 1 = Some [Z_to_bv 8 0].
Proof.
  intros segs m S k E a ZS HS S0 HE ->. change (Z_to_bv 8 0) with z8. unfold zshR, shad in ZS.
  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  apply (u8ro_read segs m (S / 8 + SHB) (repeat z8 k) (E / 8 - S / 8) z8);
    [exact ZS| | Z.div_mod_to_equations; lia| unfold wa; f_equal; lia].
  apply nth_error_repeat. Z.div_mod_to_equations; lia.
Qed.

(** a shadow load from a zero granule (A.ZA_kit.solve_load_shz, any image) *)
Ltac shz_scR := first [ reflexivity | lia ].
Ltac solve_load_shzR segs :=
  match goal with
  | |- context [ov_read_bytes segs ?m (Z_to_bv 64 (Z.shiftr ?E 3 + SHB)) 1] =>
      match goal with
      | ZS : zshR segs m ?S ?k |- _ => rewrite (shz_rdR segs m S k E (Z_to_bv 64 (Z.shiftr E 3 + SHB)) ZS) by shz_scR
      end
  end; fold_lit_load; load_post.
