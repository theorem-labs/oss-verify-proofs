(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.ZApi ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZApiL ubsan_halts.Spec.ZHarnessL
  ubsan_halts.Spec.ZApiC ubsan_halts.Spec.ZHarnessC ubsan_halts.Spec.ZInstC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.RelSpecF.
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
  evws (ct_chunks ct) ++ [ExitEv (Z_to_bv 64 (ct_code ct)) (Fs.fs_observe fs)].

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

Definition ALLOCINJ_EXIT : Z := 77.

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
       | Some msg => mkCT 2 msg ALLOCINJ_EXIT
       | None => mkCTc (call_chunks (harness_msg (payload_of data)) (cfg_calls data)) 0
       end.

Inductive oclass : Type := OCFail | OCDir | OCFile (data : list byte) | OCBig.

(*          (lps         ,                  0623 R3 CALL A; the mgz-afw1 b3 form): the driver's read-only open of
   argv[1] resolves the name from the process's cwd in the inode tree (Fs.resolve_res at the read-only word, as
   Lib/NodesA's open_ent): a folder (its read answers EISDIR), a file's bytes by its inode, /dev/null (no bytes),
   /dev/urandom (OCBig: its reads never end, so the driver refuses the input as too big), else no descriptor. *)
Definition open_class (path : list Z) (cwd : Fs.path) (fs : Fs) : oclass :=
  let p := map (Z_to_bv 8) path in
  if (path_max <=? length p)%nat then OCFail
  else match p with
       | [] => OCFail
       | _ :: _ => match Fs.wr_res (Fs.resolve_res (RelSpecF.oword_md 0) fs cwd p) with
                   | Fs.RFound _ Fs.EDir => OCDir
                   | Fs.RFound _ (Fs.EFile i) => OCFile (fs_ino_data fs i)
                   | Fs.RFound _ (Fs.EDev Fs.DevNull) => OCFile []
                   | Fs.RFound _ (Fs.EDev Fs.DevUrandom) => OCBig
                   | _ => OCFail
                   end
       end.

Definition ctrace_of (argv : list (list Z)) (cwd : Fs.path) (fs : Fs) (ok : bool) : ctrace :=
  if negb (Z.of_nat (length argv) =? 2) then mkCT 2 (msg_usage (nth 0 argv [])) 2
  else
    let path := nth 1 argv [] in
    match (if ok then open_class path cwd fs else OCFail) with
    | OCFail => mkCT 2 (msg_cannot_open path) 2
    | OCDir => mkCT 2 (msg_read_error path) 2
    | OCFile data => file_trace (map bv_unsigned data)
    | OCBig => mkCT 2 msg_too_big 2
    end.

Definition canon_traces (argv : list (list Z)) (cwd : Fs.path) (fs : Fs) : list ctrace :=
  [ctrace_of argv cwd fs false; ctrace_of argv cwd fs true].

Definition canonT (argv : list (list Z)) (cwd : Fs.path) (fs : Fs) : list event -> Prop :=
  fun tr => exists ct, In ct (canon_traces argv cwd fs) /\ is_prefix tr (ct_events fs ct).

Lemma canonT_iff : forall argv cwd fs tr,
  canonT argv cwd fs tr <-> exists ok, is_prefix tr (ct_events fs (ctrace_of argv cwd fs ok)).
Proof.
  intros argv cwd fs tr. split.
  - intros (ct & Hin & Hp). cbn in Hin. destruct Hin as [<-|[<-|[]]]; eauto.
  - intros ([|] & Hp); eexists; split; [|exact Hp| |exact Hp]; cbn; auto.
Qed.

Lemma canonT_nil : forall argv cwd fs, canonT argv cwd fs [].
Proof. intros. exists (ctrace_of argv cwd fs false). split; [left; reflexivity| apply is_prefix_nil]. Qed.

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

