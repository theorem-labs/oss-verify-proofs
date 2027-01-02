(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzH.GzioHarness.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section DrvTW.
(** One call's result from its payload, starting file system and word, and the file system it leaves. *)
Variable rc_of_w : list Z -> Fs -> list bool -> Z.
Variable fs_of_w : list Z -> Fs -> list bool -> Fs.

(** The file system after [n] calls, call [j] reading the [j]-th word. *)
Fixpoint fs_iterW (d : list Z) (n : nat) (FS : Fs) (ws : list (list bool)) : Fs :=
  match n with O => FS | S n' => fs_iterW d n' (fs_of_w d FS (hd [] ws)) (tl ws) end.

(** The lines of [n] calls from [FS]. *)
Fixpoint gz_linesW (d : list Z) (n : nat) (FS : Fs) (ws : list (list bool)) : list Z :=
  match n with
  | O => []
  | S n' => dec_line (rc_of_w d FS (hd [] ws)) ++ gz_linesW d n' (fs_of_w d FS (hd [] ws)) (tl ws)
  end.

(** stdout's writes: the first call's line at once, the others at the exit flush. *)
Definition gz_call_chunksW (d : list Z) (calls : nat) (FS : Fs) (ws : list (list bool)) : list (Z * list Z) :=
  match calls with
  | O => []
  | S k => [(1, dec_line (rc_of_w d FS (hd [] ws))); (1, gz_linesW d k (fs_of_w d FS (hd [] ws)) (tl ws))]
  end.

(** The file branch: compress's header checks, then the calls. *)
Definition gz_file_traceW (data : list Z) (FS : Fs) (ws : list (list bool)) : ctrace * Fs :=
  let len := zlength data in
  if 67108864 <=? len then (mkCT 2 msg_too_big 2, FS)
  else if len <? 6 then (mkCT 2 msg_short_hdr 2, FS)
  else if len <? 6 + cfg_len data then (mkCT 2 msg_cfg_overrun 2, FS)
  else (mkCTc (gz_call_chunksW (payload_of data) (cfg_calls data) FS ws) 0, fs_iterW (payload_of data) (cfg_calls data) FS ws).

(** The driver's branches; [ok]: the driver's open of argv[1] is answered (Spec/Canon's [ctrace_of]). *)
Definition gz_ctrace_ofW (argv : list (list Z)) (FS : Fs) (ok : bool) (ws : list (list bool)) : ctrace * Fs :=
  if negb (Z.of_nat (length argv) =? 2) then (mkCT 2 (msg_usage (nth 0 argv [])) 2, FS)
  else
    let path := nth 1 argv [] in
    match (if ok then open_class path FS else OCFail) with
    | OCFail => (mkCT 2 (msg_cannot_open path) 2, FS)
    | OCDir => (mkCT 2 (msg_read_error path) 2, FS)
    | OCFile data => gz_file_traceW (map bv_unsigned data) FS ws
    end.

Definition gz_eventsW (r : ctrace * Fs) : list event := ct_events (snd r) (fst r).

(** DRV's trace set at may-fail: the prefixes of every run, over the driver's open and the calls' words. *)
Definition T_gzW (argv : list (list byte)) (FS : Fs) : list event -> Prop :=
  fun tr => exists ok ws, is_prefix tr (gz_eventsW (gz_ctrace_ofW (argv_Z argv) FS ok ws)).

Lemma fs_iterW_pred : forall d n FS ws, (1 <= n)%nat ->
  fs_iterW d n FS ws = fs_iterW d (n - 1) (fs_of_w d FS (hd [] ws)) (tl ws).
Proof. intros d [|n] FS ws H; [lia|]. cbn [fs_iterW]. rewrite Nat.sub_succ, Nat.sub_0_r. reflexivity. Qed.

Lemma gz_file_traceW_code : forall data FS ws,
  ct_code (fst (gz_file_traceW data FS ws)) = 0 \/ ct_code (fst (gz_file_traceW data FS ws)) = 2.
Proof.
  intros data FS ws. unfold gz_file_traceW. repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    cbn; auto.
Qed.

End DrvTW.
