(*               (          ): ZL2W/RtKitB2.v from ZL2W/RtKitA2.v, stage md5                                  *)
(** * ZL2W.RtKitB2 — more of the ASan shadow kit for the round-trip harness (G-W;           ,           ):
      reading one shadow byte out of [acc] as a cell at the address the image computes, (a >> 3) + SHB. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Export RtKitB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).

(** a shadow read from zero granules kept as plain bytes (so the store tactics transport them) *)
Lemma shz_rdL : forall segs (m : mem) S (L : list byte) E (a : word),
  bytes_at segs m (S / 8 + SHB) L -> Forall (fun b => b = z8) L -> S mod 8 = 0 -> 0 <= S ->
  S <= E < S + 8 * Z.of_nat (length L) -> a = Z_to_bv 64 (Z.shiftr E 3 + SHB) ->
  ov_read_bytes segs m a 1 = Some [Z_to_bv 8 0].
Proof.
  intros segs m S L E a H HF HS S0 HE Ha.
  assert (EL : L = repeat z8 (length L)).
  { clear -HF. induction HF as [|x L Hx HF IH]; [reflexivity|]. cbn [length repeat]. rewrite Hx. f_equal. exact IH. }
  rewrite EL in H.
  apply (shz_rdR segs m S (length L) E a); [ | exact HS | exact S0 | exact HE | exact Ha ].
  unfold zshR, shad. exact H.
Qed.

Ltac solve_load_shzL segs :=
  match goal with
  | |- context [ov_read_bytes segs ?m (Z_to_bv 64 (Z.shiftr ?E 3 + SHB)) 1] =>
      match goal with
      | ZS : bytes_at segs m (?S / 8 + 2147450880) ?L |- _ =>
          rewrite (shz_rdL segs m S L E (Z_to_bv 64 (Z.shiftr E 3 + SHB)) ZS)
            by (first [ solve [ repeat constructor ] | reflexivity | solve [ cbn [length]; lia ] | lia ])
      end
  end; fold_lit_load; load_post.

(** a shadow read of one known byte (Lib's base load matcher reads (a >> 3) + SHB as a base plus an offset) *)
Lemma sh_rd1 : forall segs (m : mem) E (b : byte) (a : word),
  ro_cells segs m (Z.shiftr E 3 + SHB) [C1 b] -> a = Z_to_bv 64 (Z.shiftr E 3 + SHB) ->
  ov_read_bytes segs m a 1 = Some [b].
Proof.
  intros segs m E b a H ->. change [b] with (cbytes (C1 b)).
  apply (ro_cells_read_at segs m (Z.shiftr E 3 + SHB) [C1 b] 0 (C1 b) 1); [exact H | reflexivity | reflexivity |].
  unfold wa. f_equal. lia.
Qed.

Ltac solve_load_sh1 segs :=
  match goal with
  | |- context [ov_read_bytes segs ?m (Z_to_bv 64 (Z.shiftr ?E 3 + SHB)) 1] =>
      match goal with
      | H : ro_cells segs m (Z.shiftr E 3 + SHB) [C1 ?b] |- _ =>
          rewrite (sh_rd1 segs m E b (Z_to_bv 64 (Z.shiftr E 3 + SHB)) H) by reflexivity
      end
  end; fold_lit_load; load_post.

(** the shadow byte of the [i]th byte of an [acc] range, as a cell where the image reads it *)
Lemma acc_cell : forall segs (m : mem) a n i, acc segs m a n -> 0 <= i < n -> 0 <= a + i ->
  exists b, ro_cells segs m (Z.shiftr (a + i) 3 + SHB) [C1 b] /\ sh_ok b (a + i).
Proof.
  intros segs m a n i H Hi Ha. destruct (H i Hi) as (b & Hb & Hok). exists b. split; [|exact Hok].
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  split; [cbn; tauto|]. exact Hb.
Qed.
