(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/Spec/Canon.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 23 of its 102 lines of code are new or changed and 9 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/Spec/Canon.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith List Lia Bool String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim ZApi ZHarness ZApiL ZHarnessL ZApiC ZHarnessC ZInstC.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition evw (fd : Z) (bs : list Z) : list event :=
  map (fun b => WriteEv (Z_to_bv 64 fd) (Z_to_bv 8 b)) bs.

Record ctrace : Type := mkCTc { ct_chunks : list (Z * list Z); ct_code : Z }.

Definition mkCT (fd : Z) (bytes : list Z) (code : Z) : ctrace := mkCTc [(fd, bytes)] code.

Fixpoint evws (cs : list (Z * list Z)) : list event :=
  match cs with
  | [] => []
  | [c] => evw (fst c) (snd c)
  | c :: cs' => evw (fst c) (snd c) ++ evws cs'
  end.

Definition ct_events (fs : Fs) (ct : ctrace) : list event :=
  evws (ct_chunks ct) ++ [ExitEv (Z_to_bv 64 (ct_code ct)) fs].

Definition msg_usage (argv0 : list Z) : list Z := str "usage: " ++ argv0 ++ str " INPUT" ++ [10].
Definition msg_cannot_open (path : list Z) : list Z := str "cli: cannot open " ++ path ++ [10].
Definition msg_read_error (path : list Z) : list Z := str "cli: read error on " ++ path ++ [10].
Definition msg_too_big : list Z := str "cli: input >= 67108864 bytes, refused" ++ [10].
Definition msg_short_hdr : list Z := str "cli: input shorter than header" ++ [10].
Definition msg_cfg_overrun : list Z := str "cli: config_len overruns input" ++ [10].

Definition zeros_out (calls : nat) : list Z := concat (repeat [48; 10] calls).

Definition cfg_len (data : list Z) : Z := Z.land (znth data 0 + znth data 1 * 256) 0x7fff.

Definition cfg_calls (data : list Z) : nat :=
  let cfg := if 0 <? cfg_len data then znth data 2 else 0 in
  Z.to_nat (Z.land cfg 3 + 1).

Definition payload_of (data : list Z) : list Z := skipn (Z.to_nat (6 + cfg_len data)) data.

Definition harness_exit (payload : list Z) : option (list Z) := harness_exitC the_zapiC payload.

Definition AEF_EXIT : Z := 77.

Definition harness_msg (payload : list Z) : list Z := [].

Definition call_chunks (M : list Z) (calls : nat) : list (Z * list Z) :=
  match calls with
  | O => []
  | S k => [(2, M); (1, [48; 10])] ++ repeat (2, M) k ++ [(1, zeros_out k)]
  end.

Definition file_trace (data : list Z) : ctrace :=
  let len := zlength data in
  if 67108864 <=? len then mkCT 2 msg_too_big 2
  else if len <? 6 then mkCT 2 msg_short_hdr 2
  else if len <? 6 + cfg_len data then mkCT 2 msg_cfg_overrun 2
  else match harness_exit (payload_of data) with
       | Some msg => mkCT 2 msg AEF_EXIT
       | None => mkCTc (call_chunks (harness_msg (payload_of data)) (cfg_calls data)) 0
       end.

Inductive oclass : Type := OCFail | OCDir | OCFile (data : list byte).

Definition open_class (path : list Z) (fs : Fs) : oclass :=
  let p := map (Z_to_bv 8) path in
  if (path_max <=? length p)%nat then OCFail
  else match p with
       | [] => OCFail
       | _ :: _ => if path_eqb p dot_path then OCDir
                   else match fs_lookup fs p with
                        | None => OCFail
                        | Some data => OCFile data
                        end
       end.

Definition ctrace_of (argv : list (list Z)) (fs : Fs) (ok : bool) : ctrace :=
  if negb (Z.of_nat (length argv) =? 2) then mkCT 2 (msg_usage (nth 0 argv [])) 2
  else
    let path := nth 1 argv [] in
    match (if ok then open_class path fs else OCFail) with
    | OCFail => mkCT 2 (msg_cannot_open path) 2
    | OCDir => mkCT 2 (msg_read_error path) 2
    | OCFile data => file_trace (map bv_unsigned data)
    end.

Definition canon_traces (argv : list (list Z)) (fs : Fs) : list ctrace :=
  [ctrace_of argv fs false; ctrace_of argv fs true].

Definition canonT (argv : list (list Z)) (fs : Fs) : list event -> Prop :=
  fun tr => exists ct, In ct (canon_traces argv fs) /\ is_prefix tr (ct_events fs ct).

Lemma canonT_iff : forall argv fs tr,
  canonT argv fs tr <-> exists ok, is_prefix tr (ct_events fs (ctrace_of argv fs ok)).
Proof.
  intros argv fs tr. split.
  - intros (ct & Hin & Hp). cbn in Hin. destruct Hin as [<-|[<-|[]]]; eauto.
  - intros ([|] & Hp); eexists; split; [|exact Hp| |exact Hp]; cbn; auto.
Qed.

Lemma canonT_nil : forall argv fs, canonT argv fs [].
Proof. intros. exists (ctrace_of argv fs false). split; [left; reflexivity| apply is_prefix_nil]. Qed.

Lemma evw_app : forall fd l1 l2, evw fd (l1 ++ l2) = evw fd l1 ++ evw fd l2.
Proof. intros. unfold evw. apply map_app. Qed.

Lemma evws_cons : forall c cs, evws (c :: cs) = evw (fst c) (snd c) ++ evws cs.
Proof. intros c [|c' cs]; [cbn; rewrite app_nil_r; reflexivity| reflexivity]. Qed.

Lemma evws_app : forall cs1 cs2, evws (cs1 ++ cs2) = evws cs1 ++ evws cs2.
Proof.
  induction cs1 as [|c cs1 IH]; intros cs2; [reflexivity|].
  rewrite <- app_comm_cons, !evws_cons, IH, app_assoc. reflexivity.
Qed.

Lemma evws_one : forall fd bs, evws [(fd, bs)] = evw fd bs.
Proof. reflexivity. Qed.

Lemma evws_call_chunks_nil : forall calls, evws (call_chunks [] calls) = evw 1 (zeros_out calls).
Proof.
  intros [|k]; [reflexivity|]. unfold call_chunks. rewrite !evws_app.
  assert (H : forall n, evws (repeat (2, @nil Z) n) = []).
  { induction n as [|n IHn]; [reflexivity|]. cbn [repeat]. rewrite evws_cons, IHn. reflexivity. }
  rewrite H. cbn [evws fst snd evw map app]. reflexivity.
Qed.

Lemma zeros_out_S : forall n, zeros_out (S n) = [48; 10] ++ zeros_out n.
Proof. reflexivity. Qed.

