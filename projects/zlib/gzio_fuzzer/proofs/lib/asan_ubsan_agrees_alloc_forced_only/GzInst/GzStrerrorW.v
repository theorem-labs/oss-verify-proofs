(* SPDX-License-Identifier: MIT *)
                                                  

From Stdlib Require Import ZArith List Lia Bool String Ascii.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs.
Import ListNotations.
Open Scope Z_scope.

Definition GZ_ERRMSGIDX : Z := 0x1399e.
Definition GZ_ERRMSGSTR : Z := 0x131f6.
Definition GZ_NERR : Z := 132.

Definition gm_strerr_off : list Z := [
  0; 109; 133; 159; 269; 523; 533; 677; 642; 797; 817; 293; 241; 91; 834; 559; 255; 175; 339; 581; 596; 612; 660;
  737; 767; 81; 627; 846; 217; 326; 357; 861; 511; 43; 56; 895; 719; 876; 986; 379; 700; 0; 1011; 1038; 0; 0; 0; 0;
  0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 1057; 1077; 1095; 1110; 0; 0; 0; 1135; 0; 0; 0; 1157; 1849; 0; 1172; 187; 0;
  1184; 0; 0; 0; 0; 0; 0; 21; 0; 0; 0; 1213; 1226; 1255; 1273; 1304; 1327; 1350; 1376; 1390; 1420; 496; 1461; 1483;
  1499; 1519; 1547; 399; 1566; 1592; 1612; 1633; 0; 424; 444; 463; 476; 1667; 1697; 1719; 1737; 0; 1760; 0; 1783;
  1800; 1815; 1831; 967; 1868; 1895; 1911; 1932; 947; 925].
Local Open Scope string_scope.
Definition gm_strerr_txt : list string := [
  "No error information"; "Operation not permitted"; "No such file or directory"; "No such process";
  "Interrupted system call"; "I/O error"; "No such device or address"; "Argument list too long";
  "Exec format error"; "Bad file descriptor"; "No child process"; "Resource temporarily unavailable";
  "Out of memory"; "Permission denied"; "Bad address"; "Block device required"; "Resource busy"; "File exists";
  "Cross-device link"; "No such device"; "Not a directory"; "Is a directory"; "Invalid argument";
  "Too many open files in system"; "No file descriptors available"; "Not a tty"; "Text file busy";
  "File too large"; "No space left on device"; "Invalid seek"; "Read-only file system"; "Too many links";
  "Broken pipe"; "Domain error"; "Result not representable"; "Resource deadlock would occur";
  "Filename too long"; "No locks available"; "Function not implemented"; "Directory not empty";
  "Symbolic link loop"; "No error information"; "No message of desired type"; "Identifier removed";
  "No error information"; "No error information"; "No error information"; "No error information";
  "No error information"; "No error information"; "No error information"; "No error information";
  "No error information"; "No error information"; "No error information"; "No error information";
  "No error information"; "No error information"; "No error information"; "No error information";
  "Device not a stream"; "No data available"; "Device timeout"; "Out of streams resources";
  "No error information"; "No error information"; "No error information"; "Link has been severed";
  "No error information"; "No error information"; "No error information"; "Protocol error";
  "Multihop attempted"; "No error information"; "Bad message"; "Value too large for data type";
  "No error information"; "File descriptor in bad state"; "No error information"; "No error information";
  "No error information"; "No error information"; "No error information"; "No error information";
  "Illegal byte sequence"; "No error information"; "No error information"; "No error information";
  "Not a socket"; "Destination address required"; "Message too large"; "Protocol wrong type for socket";
  "Protocol not available"; "Protocol not supported"; "Socket type not supported"; "Not supported";
  "Protocol family not supported"; "Address family not supported by protocol"; "Address in use";
  "Address not available"; "Network is down"; "Network unreachable"; "Connection reset by network";
  "Connection aborted"; "Connection reset by peer"; "No buffer space available"; "Socket is connected";
  "Socket not connected"; "Cannot send after socket shutdown"; "No error information"; "Operation timed out";
  "Connection refused"; "Host is down"; "Host is unreachable"; "Operation already in progress";
  "Operation in progress"; "Stale file handle"; "Data consistency error"; "No error information";
  "Resource not available"; "No error information"; "Remote I/O error"; "Quota exceeded"; "No medium found";
  "Wrong medium type"; "Operation canceled"; "Required key not available"; "Key has expired";
  "Key has been revoked"; "Key was rejected by service"; "Previous owner died"; "State not recoverable"].
Local Close Scope string_scope.

(** A string's bytes. *)
Definition zs_of (s : string) : list Z := map (fun a => Z.of_nat (nat_of_ascii a)) (list_ascii_of_string s).

(** The table index the machine uses: [e] below 132 (unsigned), else 0. *)
Definition err_ix (e : Z) : Z := if (0 <=? e) && (e <? GZ_NERR) then e else 0.

Definition gm_strerr_offW (e : Z) : Z := nth (Z.to_nat (err_ix e)) gm_strerr_off 0.
Definition gm_strerrorW (e : Z) : list Z := zs_of (nth (Z.to_nat (err_ix e)) gm_strerr_txt EmptyString).

Lemma err_ix_range : forall e, 0 <= err_ix e < GZ_NERR.
Proof.
  intros e. unfold err_ix, GZ_NERR.
  destruct (0 <=? e) eqn:E1, (e <? 132) eqn:E2; cbn; lia.
Qed.

Lemma err_ix_small : forall e, 0 <= e < GZ_NERR -> err_ix e = e.
Proof.
  intros e H. unfold err_ix, GZ_NERR in *.
  rewrite (proj2 (Z.leb_le 0 e) ltac:(lia)), (proj2 (Z.ltb_lt e 132) ltac:(lia)). reflexivity.
Qed.

Definition txt_ok (s : string) : bool :=
  (zlen (zs_of s) <=? 46) && forallb (fun c => (0 <? c) && (c <? 256)) (zs_of s).

Lemma txt_all_ok : forallb txt_ok gm_strerr_txt = true.
Proof. vm_compute. reflexivity. Qed.

Lemma txt_nth_ok : forall n, txt_ok (nth n gm_strerr_txt EmptyString) = true.
Proof.
  intros n. destruct (Nat.lt_ge_cases n (List.length gm_strerr_txt)) as [Hn|Hn].
  - pose proof txt_all_ok as H. rewrite forallb_forall in H. apply H. apply nth_In. exact Hn.
  - rewrite nth_overflow by exact Hn. reflexivity.
Qed.

Lemma gm_strerrorW_len : forall e, zlen (gm_strerrorW e) <= 46.
Proof.
  intros e. pose proof (txt_nth_ok (Z.to_nat (err_ix e))) as H. unfold txt_ok in H.
  apply andb_prop in H. destruct H as [H _]. apply Z.leb_le in H. exact H.
Qed.

Lemma gm_strerrorW_bytes : forall e, Forall (fun c => 0 < c < 256) (gm_strerrorW e).
Proof.
  intros e. pose proof (txt_nth_ok (Z.to_nat (err_ix e))) as H. unfold txt_ok in H.
  apply andb_prop in H. destruct H as [_ H]. apply Forall_forall. intros c Hc.
  rewrite forallb_forall in H. specialize (H c Hc). apply andb_prop in H. destruct H as [H1 H2].
  apply Z.ltb_lt in H1. apply Z.ltb_lt in H2. lia.
Qed.
