(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.Z2Stall — IH3, the precise stall (pc-inflate,           , DRAFT r1): the per-mode NEED of the spec arms at
    every format (the analogue of Z/InflateStall.SC, which is zlib-wrapped only). [SCN s h b]: in the state's mode,
    the arm needs more held bits than [b] (or, for the gzip extra / name / comment and the copy, more input), so a
    leave with no input left at such a state is a true stall, and a fresh dispatch from it with no input stalls again.
    r1: the three decoding modes use the arms' own index and need formulas (DECODE1 / DECODE2 with BITSv), so no table
    invariant is needed to move between the leave and the restart. The two sweeps follow in Z2StallA / Z2StallB. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inftrees
  ubsan_halts.ZlibSpec.zmodel.InflateFast ubsan_halts.ZlibSpec.zmodel.InflateArms.
Local Open Scope Z_scope.

(** The two-level decode stall of DECODE1 then DECODE2 over table [p] with root [root]; [lk] says which first-level
    entries link to a second level (LEN: op <> 0 and op & 240 = 0; DIST: op & 240 = 0). *)
Definition dstall (s : inflate_state) (p : codeptr) (root : Z) (lk : Z -> bool) (h b : Z) : Prop :=
  let e1 := code_at s p (BITSv h root) in
  b < code_bits e1
  \/ (lk (code_op e1) = true /\ code_bits e1 <= b
      /\ b < wrap32 (code_bits e1 + code_bits (code_at s p (code_val e1
                       + Z.shiftr (BITSv h (code_bits e1 + code_op e1)) (code_bits e1))))).

Definition lk_len (op : Z) : bool := negb (op =? 0) && (Z.land op 240 =? 0).
Definition lk_dist (op : Z) : bool := Z.land op 240 =? 0.

(** CODELENS: the first-level decode, or the extra bits of a repeat code (16: 2, 17: 3, 18: 7). *)
Definition cstall (s : inflate_state) (h b : Z) : Prop :=
  let e := code_at s (is_lencode s) (BITSv h (is_lenbits s)) in
  b < code_bits e
  \/ (code_bits e <= b /\ 16 <= code_val e
      /\ b < code_bits e + (if code_val e =? 16 then 2 else if code_val e =? 17 then 3 else 7)).

Definition SCN (s : inflate_state) (h b : Z) : Prop :=
  let m := is_mode s in
  if m =? HEAD then is_wrap s <> 0 /\ b < 16
  else if (m =? FLAGS) || (m =? OS) then b < 16
  else if m =? TIME then b < 32
  else if m =? EXLEN then Z.land (is_flags s) 1024 <> 0 /\ b < 16
  else if m =? EXTRA then Z.land (is_flags s) 1024 <> 0 /\ is_length s <> 0
  else if m =? NAME then Z.land (is_flags s) 2048 <> 0
  else if m =? COMMENT then Z.land (is_flags s) 4096 <> 0
  else if m =? HCRC then Z.land (is_flags s) 512 <> 0 /\ b < 16
  else if m =? DICTID then b < 32
  else if (m =? TYPE) || (m =? TYPEDO) then is_last s = 0 /\ b < 3
  else if m =? STORED then b < 32
  else if (m =? COPY_) || (m =? COPY) then is_length s <> 0
  else if m =? TABLE then b < 14
  else if m =? LENLENS then is_have s < is_ncode s /\ b < 3
  else if m =? CODELENS then is_have s < is_nlen s + is_ndist s /\ cstall s h b
  else if (m =? LEN_) || (m =? LEN) then dstall s (is_lencode s) (is_lenbits s) lk_len h b
  else if (m =? LENEXT) || (m =? DISTEXT) then is_extra s <> 0 /\ b < is_extra s
  else if m =? DIST then dstall s (is_distcode s) (is_distbits s) lk_dist h b
  else if m =? CHECK then is_wrap s <> 0 /\ b < 32
  else if m =? LENGTH then is_wrap s <> 0 /\ is_flags s <> 0 /\ b < 32
  else False.

Lemma SCN_not_DONE : forall s h b, SCN s h b -> is_mode s <> DONE.
Proof.
  intros s h b H E. unfold SCN in H. rewrite E in H. cbv in H. exact H.
Qed.
