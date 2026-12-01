(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YP02.v, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YP02.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YP02.v for ffmpeg_AV_CODEC_ID_ANULL_DEC_fuzzer, with its module paths changed, and the union of code tables (tunion) added with its lemmas (tget_tunion, table_ok_tunion, table_ok_union_all); and a `Proof using` line added to its proofs (Rocq's own suggestions), so that .vos builds skip them. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope bv_scope.
Open Scope Z_scope.
Definition ctable := tree Z.
Definition ckey (pc : Z) : positive := Z.to_pos (pc + 1).
Definition clookup (t : ctable) (pc : Z) : option Z :=
if 0 <=? pc then tget (ckey pc) t else None.
Section c.
Variable segs : list Segment.
Fixpoint build_table (pc : Z) (n : nat) (t : ctable) : ctable :=
match n with
| O => t
| S n' => build_table (pc + 4) n'
(match fetch_word segs (Z_to_bv 64 pc) with
| Some w => tset (ckey pc) (bv_unsigned w) t
| None => t
end)
end.
Definition table_ok (t : ctable) : Prop :=
forall pc w, clookup t pc = Some w -> fetch_word segs (Z_to_bv 64 pc) = Some (Z_to_bv 32 w).
Lemma ckey_inj : forall a b, 0 <= a -> 0 <= b -> ckey a = ckey b -> a = b.
Proof using . intros a b Ha Hb H. unfold ckey in H. lia. Qed.
Lemma build_table_ok : forall n pc t,
0 <= pc -> table_ok t -> table_ok (build_table pc n t).
Proof using .
induction n as [|n IH]; intros pc t Hpc Ht; cbn; [exact Ht|].
apply IH; [lia|].
destruct (fetch_word segs (Z_to_bv 64 pc)) as [w|] eqn:He; [|exact Ht].
intros pc' w' Hl. unfold clookup in Hl.
destruct (0 <=? pc') eqn:Hpc'; [|discriminate]. apply Z.leb_le in Hpc'.
destruct (Pos.eq_dec (ckey pc) (ckey pc')) as [Heq|Hne].
- rewrite <- Heq, tget_tset_same in Hl. injection Hl as <-.
apply ckey_inj in Heq; [|lia|lia]. rewrite <- Heq, He. f_equal. symmetry. apply Z_to_bv_bv_unsigned.
- rewrite tget_tset_other in Hl by exact Hne. apply Ht. unfold clookup.
replace (0 <=? pc') with true by (symmetry; apply Z.leb_le; lia). exact Hl.
Qed.
Lemma table_ok_empty : table_ok TEmpty.
Proof using .
intros pc e H. unfold clookup in H. destruct (0 <=? pc); [|discriminate].
destruct (ckey pc); cbn in H; discriminate.
Qed.
Lemma build_table_ok0 : forall n pc, 0 <= pc -> table_ok (build_table pc n TEmpty).
Proof using . intros. apply build_table_ok; [assumption| apply table_ok_empty]. Qed.
End c.
(** The union of two code tables: the left one's entry where it has one, else the right one's.  The code table is
    built from one table per reachable function (Text/), merged with [tunion]; a union of valid tables is valid. *)
Fixpoint tunion {A} (a b : tree A) : tree A :=
match a, b with
| TEmpty, _ => b
| _, TEmpty => a
| TNode l1 v1 r1, TNode l2 v2 r2 =>
TNode (tunion l1 l2) (match v1 with Some x => Some x | None => v2 end) (tunion r1 r2)
end.
Lemma tget_tunion {A} : forall (p : positive) (a b : tree A),
tget p (tunion a b) = match tget p a with Some x => Some x | None => tget p b end.
Proof.
intros p a; revert p; induction a as [|l1 IHl v1 r1 IHr]; intros p b.
- destruct p; reflexivity.
- destruct b as [|l2 v2 r2]; destruct p; cbn.
  + destruct (tget p r1); reflexivity.
  + destruct (tget p l1); reflexivity.
  + destruct v1; reflexivity.
  + apply IHr.
  + apply IHl.
  + destruct v1; reflexivity.
Qed.
Lemma table_ok_tunion : forall segs a b, table_ok segs a -> table_ok segs b -> table_ok segs (tunion a b).
Proof.
intros segs a b Ha Hb pc w H. unfold clookup in H.
destruct (0 <=? pc) eqn:Hpc; [|discriminate].
rewrite tget_tunion in H.
destruct (tget (ckey pc) a) as [x|] eqn:Ea.
- injection H as <-. apply Ha. unfold clookup. rewrite Hpc. exact Ea.
- apply Hb. unfold clookup. rewrite Hpc. exact H.
Qed.
Lemma table_ok_union_all : forall segs (ts : list ctable),
Forall (table_ok segs) ts -> table_ok segs (fold_right tunion TEmpty ts).
Proof.
intros segs ts H. induction H as [|t ts Ht _ IH]; cbn.
- apply table_ok_empty.
- apply table_ok_tunion; assumption.
Qed.
