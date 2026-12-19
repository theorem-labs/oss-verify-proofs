(* pc-inflate U5 (b), 2026-11-04: the UBSan twin (minigzip-ubsan, DU/AddrU, J6U) of InflMsgP.v (md5 25c4ba40), made by
            's token map, then fixed by hand where the build says so. *)
(*         2026-11-02 (HNE-2 plain P5, gzio): inflate's message literals in gzio's plain image. inflate_spec's post asks,
   for a message code with text bs (GzI/IRealP.imsg), that strm->msg points at a C string with bs, in read-only
   memory, at most 46 bytes, with the slack musl's strlen reads past its NUL (gz_error's premises,         13:02Z
   (g)). The walk leaves strm->msg = J6P's FL_MSGA code = zri's msgaU code (GzIL/InflPreU.msga_agree). Here every code
   10..27 is checked on the image by computation (Lib/Image.ro_bytes_b). NEW. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DMU Require DUImg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Mem Cells Step Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzRel GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IInstRU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require IRealP.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation mem := (word -> option byte).

(** the slack after a string: the image's bytes up to the next 8-aligned address *)
Definition slack_of (A : Z) : list byte :=
  match image_bytes DUImg.psegs A (Z.to_nat ((- A) mod 8)) with Some l => l | None => [] end.

Definition msg_ok_b (c : Z) : bool :=
  match IRealP.imsg c with
  | Some bs =>
      let P := msgaU c in let A := P + zlen bs + 1 in
      ro_bytes_b DUImg.psegs P (gz_bytes (bs ++ [0])) && (zlen bs <=? 46) && ro_bytes_b DUImg.psegs A (slack_of A)
      && ((- A) mod 8 <=? Z.of_nat (length (slack_of A))) && (A + Z.of_nat (length (slack_of A)) <=? 2 ^ 64)
      && forallb (fun x => (0 <? x) && (x <? 256)) bs && (0 <=? P) && (P + zlen bs + 1 <=? 2 ^ 64)
  | None => false
  end.

Lemma msg_ok_all : forallb msg_ok_b [10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27] = true.
Proof. vm_compute. reflexivity. Qed.

Lemma msg_ok_b_true : forall c, 10 <= c <= 27 -> msg_ok_b c = true.
Proof.
  intros c Hc. pose proof msg_ok_all as A. rewrite forallb_forall in A. apply A.
  assert (Hc' : c = 10 \/ c = 11 \/ c = 12 \/ c = 13 \/ c = 14 \/ c = 15 \/ c = 16 \/ c = 17 \/ c = 18 \/ c = 19
                \/ c = 20 \/ c = 21 \/ c = 22 \/ c = 23 \/ c = 24 \/ c = 25 \/ c = 26 \/ c = 27) by lia.
  cbn [In]. lia.
Qed.

(** THE message facts, for any memory that keeps the image's read-only bytes (mem_inv) *)
Lemma msg_post : forall (m : mem) c, mem_inv DUImg.psegs m -> 10 <= c <= 27 ->
  exists bs, IRealP.imsg c = Some bs
    /\ cstr DUImg.psegs m (msgaU c) bs /\ ro_bytes DUImg.psegs (msgaU c) (gz_bytes (bs ++ [0])) /\ zlen bs <= 46
    /\ exists sl, ro_bytes DUImg.psegs (msgaU c + zlen bs + 1) sl /\ (- (msgaU c + zlen bs + 1)) mod 8 <= Z.of_nat (length sl)
                  /\ msgaU c + zlen bs + 1 + Z.of_nat (length sl) <= 2 ^ 64.
Proof.
  intros m c MI Hc. pose proof (msg_ok_b_true c Hc) as B. unfold msg_ok_b in B.
  destruct (IRealP.imsg c) as [bs|] eqn:E; [| discriminate B].
  rewrite !Bool.andb_true_iff, !Z.leb_le in B.
  destruct B as (((((((R1 & L46) & R2) & SL) & SH) & BY) & P0) & PH).
  exists bs. split; [reflexivity|].
  assert (LB : Z.of_nat (length (gz_bytes (bs ++ [0]))) = zlen bs + 1).
  { unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
  split.
  { unfold cstr. split.
    - apply ro_bytes_at; [exact MI| exact P0| rewrite LB; lia| exact (ro_bytes_b_sound DUImg.psegs _ _ R1)].
    - rewrite forallb_forall in BY. apply Forall_forall. intros x Hx. specialize (BY x Hx).
      rewrite Bool.andb_true_iff, !Z.ltb_lt in BY. lia. }
  split; [exact (ro_bytes_b_sound DUImg.psegs _ _ R1)|]. split; [exact L46|].
  exists (slack_of (msgaU c + zlen bs + 1)).
  split; [exact (ro_bytes_b_sound DUImg.psegs _ _ R2)|]. split; [exact SL| exact SH].
Qed.
