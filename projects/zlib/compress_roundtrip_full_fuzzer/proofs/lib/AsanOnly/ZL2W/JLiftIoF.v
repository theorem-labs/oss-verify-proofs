(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.JLiftIoF: the node NFstat at JM, on ZL2W/JLiftIo (Required).  NEW.
    The v6 harness's file pass calls fstat(fd, st) (RtM2FileDefsJK.rta_fstat_specJK); musl's fstat is
    fstatat(fd, "", st, AT_EMPTY_PATH), which issues the node NFstat fd kb on a buffer kb in its own frame.  The
    model's step there is Lib/Nodes' guarded one: [nstep_rt] where Lib/Nodes' nsafe holds (an opened kind with a usable
    stat pin; hypothesis [H_fstat]), no step elsewhere.  Kernel side: ZL2W/FstatCharJ.fstat_char (Lib/Nodes'
    fstat_facts without minv).  Every answer of lps is a refusal (no write) or one 128-byte delivery at kb; the model
    is kept or gains one stat pin.  The model relation sees fstat through [MR_vm] (MR's two models differ in their
    address space only) and [MR_pin] (a stat pin added on both sides keeps MR).  [JM_node_fstat] is
    ZL2W/JLiftIoN.JM_node_openN's shape at JLiftIo.JM_nodeE. *)

From Stdlib Require Import ZArith NArith List Lia Bool FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Stat.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import Prelude.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Fs Require Import Stat.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.SpinAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.MState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Exec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesA_wv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.Decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.Lib.RomBlind.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.OpenGuard.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.FO.FOCore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.FO.RzCfg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.JLiftIo.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.FstatCharJ.
Import ListNotations.
Local Notation asegs := RtImageA.rta_psegs.

(** ** fstat's answers and models *)

(** a model with another address space *)
Definition with_vmF (v : VmState) (m : Model) : Model :=
  mkModelOf (m_fd m) v (m_io m) (m_fsys m) (m_proc m) (m_lim m) (m_time m).

Lemma with_vmF_eta : forall m, with_vmF (m_vm m) m = m.
Proof. intros [fd vm io fs proc lim tm]. reflexivity. Qed.

Lemma with_vmF_twice : forall v w m, with_vmF v (with_vmF w m) = with_vmF v m.
Proof. reflexivity. Qed.

Lemma with_vmF_pin : forall v id sp m, with_vmF v (with_statpin id sp m) = with_statpin id sp (with_vmF v m).
Proof. reflexivity. Qed.

(** check_fstat's answers: a refusal or one 128-byte delivery at the buffer; no event; the model kept or one stat
    pin more (Lib/Nodes' check_fstat_shape, with the effect named) *)
Lemma fst_shape : forall i fd sb eff mo mo' evs,
  check_fstat i fd sb eff mo = CheckOk mo' evs ->
  evs = [] /\ (mo' = mo \/ exists id sp, mo' = with_statpin id sp mo)
  /\ ((exists r, eff = mkEffect r [] []) \/ (exists bs, eff = mkEffect (Z_to_bv 64 0) [(sb, bs)] [] /\ length bs = 128%nat)).
Proof.
  intros i fd sb eff mo mo' evs H. unfold check_fstat in H.
  destruct (fd_lookup (m_fds mo) fd) as [e|];
    [| apply check_ret_only_ok_iff in H as (-> & -> & ->);
       split; [reflexivity|]; split; [left; reflexivity| left; eexists; reflexivity]].
  destruct e; try discriminate H;
  unfold check_fstat_devnull, check_fstat_urandom, check_fstat_devfd, check_fstat_chrdev,
    check_fstat_pinned, check_fstat_file, check_fstat_dir in H;
  repeat match type of H with
    | context [if ?b then _ else _] => destruct b
    | context [match read_bytes_map ?w ?a ?n with _ => _ end] => destruct (read_bytes_map w a n)
    | context [match statpin_lookup ?pins ?id with _ => _ end] => destruct (statpin_lookup pins id)
  end;
  first [ discriminate H
        | apply check_ret_only_ok_iff in H as (-> & -> & ->);
          split; [reflexivity|]; split; [left; reflexivity| left; eexists; reflexivity]
        | apply check_fstat_deliver_gen_ok in H as (bs & -> & -> & Hwf & _ & _ & ->);
          split; [reflexivity|]; split;
          [ unfold file_pin_after, pinned_after, dir_pin_after;
            repeat match goal with |- context [if ?b then _ else _] => destruct b end;
            first [left; reflexivity | right; eexists _, _; reflexivity]
          | right; exists bs; split; [reflexivity|];
            destruct (Nat.eqb_spec (length bs) 128) as [L|L]; [exact L|];
            unfold stat_buf_wf in Hwf; apply Nat.eqb_neq in L; rewrite L in Hwf; discriminate Hwf ] ].
Qed.

(** check_fstat reads its model's address space nowhere (ZL2/RtPairADrv's check_fstat_vm, at [with_vmF]) *)
Lemma fst_deliver_vm : forall ok sb held (post post' : _ -> Model) (f : Model -> Model) eff m' evs,
  check_fstat_deliver_gen ok sb held post eff = CheckOk m' evs ->
  (forall bs, post' bs = f (post bs)) ->
  check_fstat_deliver_gen ok sb held post' eff = CheckOk (f m') evs.
Proof.
  intros ok sb held post post' f [r ws zs us cs cps] m' evs H Hp. unfold check_fstat_deliver_gen in H |- *.
  destruct ws as [|[a bs] [|? ?]]; destruct zs as [|? ?]; destruct us as [|? ?]; destruct cs as [|? ?];
    destruct cps as [|? ?]; cbn beta iota in H |- *; try discriminate H.
  destruct held as [b0|];
    repeat match type of H with context [if ?b then _ else _] => destruct b end; try discriminate H;
    injection H as <- <-; rewrite Hp; reflexivity.
Qed.

Lemma fst_check_vm : forall i fd sb eff mo mo' evs v,
  check_fstat i fd sb eff mo = CheckOk mo' evs -> check_fstat i fd sb eff (with_vmF v mo) = CheckOk (with_vmF v mo') evs.
Proof.
  intros i fd sb eff mo mo' evs v H.
  assert (E1 : m_fds (with_vmF v mo) = m_fds mo) by reflexivity.
  assert (E2 : m_fs (with_vmF v mo) = m_fs mo) by reflexivity.
  assert (E3 : m_statpins (with_vmF v mo) = m_statpins mo) by reflexivity.
  unfold check_fstat in H |- *. rewrite E1.
  destruct (fd_lookup (m_fds mo) fd) as [e|].
  2: { apply check_ret_only_ok_iff in H as (He & -> & ->). apply check_ret_only_ok_iff.
       split; [exact He| split; reflexivity]. }
  destruct e; try discriminate H;
    unfold check_fstat_devnull, check_fstat_urandom, check_fstat_devfd, check_fstat_chrdev,
      check_fstat_pinned, check_fstat_file, check_fstat_dir in H |- *;
    rewrite ?E2, ?E3;
    repeat match type of H with
      | context [if ?b then _ else _] => destruct b
      | context [match read_bytes_map ?w ?a ?n with _ => _ end] => destruct (read_bytes_map w a n)
      | context [match statpin_lookup ?pins ?id with _ => _ end] => destruct (statpin_lookup pins id)
    end;
    first [ discriminate H
          | apply check_ret_only_ok_iff in H as (He & -> & ->); apply check_ret_only_ok_iff;
            split; [exact He| split; reflexivity]
          | eapply (fst_deliver_vm _ _ _ _ _ (with_vmF v)); [exact H|]; intros bs;
            try unfold file_pin_after; try unfold pinned_after; try unfold dir_pin_after;
            repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity ].
Qed.

Lemma fst_check_vm_iff : forall i fd sb eff mo mo' evs v,
  check_fstat i fd sb eff (with_vmF v mo) = CheckOk mo' evs <->
  exists mo'', check_fstat i fd sb eff mo = CheckOk mo'' evs /\ mo' = with_vmF v mo''.
Proof.
  intros i fd sb eff mo mo' evs v. split.
  - intros H. exists (with_vmF (m_vm mo) mo').
    pose proof (fst_check_vm i fd sb eff _ _ evs (m_vm mo) H) as H2.
    rewrite with_vmF_twice, with_vmF_eta in H2. split; [exact H2|].
    rewrite with_vmF_twice.
    destruct (fst_shape _ _ _ _ _ _ _ H) as (_ & [-> | (id & sp & ->)] & _); reflexivity.
  - intros (mo'' & H & ->). exact (fst_check_vm i fd sb eff mo mo'' evs v H).
Qed.

Lemma vm_same_statpin : forall id sp mo, vm_same mo (with_statpin id sp mo).
Proof. intros. repeat split; reflexivity. Qed.

Lemma fst_io2 : forall (sb : word) eff,
  ((exists r, eff = mkEffect r [] []) \/ (exists bs, eff = mkEffect (Z_to_bv 64 0) [(sb, bs)] [] /\ length bs = 128%nat)) ->
  io_eff eff.
Proof. intros sb eff [(r & ->) | (bs & -> & _)]; apply io_eff_mkEffect. Qed.

(** an answer writes only the 128 bytes at the buffer *)
Lemma fst_avoid : forall (H : word -> bool) sb eff, 0 <= sb -> sb + 128 <= 2^64 ->
  (forall i, 0 <= i < 128 -> H (wa (sb + i)) = false) ->
  ((exists r, eff = mkEffect r [] []) \/
   (exists bs, eff = mkEffect (Z_to_bv 64 0) [(Z_to_bv 64 sb, bs)] [] /\ length bs = 128%nat)) ->
  ranges_avoid H (syscall_effect_accesses eff).
Proof.
  intros H sb eff H0 H1 Hvis [(r & ->) | (bs & -> & L)].
  - unfold syscall_effect_accesses. cbn. apply ranges_avoid_nil'.
  - unfold syscall_effect_accesses. cbn [eff_copyins eff_writes app write_accesses].
    apply ranges_avoid_cons; [|apply ranges_avoid_nil'].
    rewrite L. apply (range_avoids_of_visible H sb 128); [lia| lia|]. intros j Hj. apply Hvis. lia.
Qed.

(** fstat's guard is decided (ZL2/RtSafeX's fstat_safe_dec, its text) *)
Lemma usable_stat_pin_decF : forall mo id ok,
  OpenGuard.usable_stat_pin mo id ok \/ ~ OpenGuard.usable_stat_pin mo id ok.
Proof.
  intros mo id ok. unfold OpenGuard.usable_stat_pin.
  destruct (statpin_lookup (m_statpins mo) id) as [sp|] eqn:E3.
  - destruct (Uapi.stat_buf_wf (sp_bytes sp) && ok (sp_bytes sp)) eqn:E4.
    + left. intros sp' H. injection H as <-. exact E4.
    + right. intros H. rewrite (H sp eq_refl) in E4. discriminate E4.
  - left. intros sp' H. discriminate H.
Qed.

Lemma fstat_safe_decF : forall mo fd, fstat_safe mo fd \/ ~ fstat_safe mo fd.
Proof.
  intros mo fd. unfold fstat_safe.
  destruct (fd_lookup (m_fds mo) fd) as [e|] eqn:E1.
  2: { right. intros (e & id & ok & H & _). discriminate H. }
  destruct (OpenGuard.open_pin mo fd e) as [[id ok]|] eqn:E2.
  2: { right. intros (e' & id & ok & H & H2 & _). injection H as <-. rewrite E2 in H2. discriminate H2. }
  destruct (usable_stat_pin_decF mo id ok) as [U|U].
  - left. exists e, id, ok. split; [reflexivity|]. split; [exact E2| exact U].
  - right. intros (e' & id' & ok' & H & H2 & H3). injection H as <-. rewrite E2 in H2. injection H2 as <- <-.
    exact (U H3).
Qed.

(** the guard reads no address space *)
Lemma fstat_safe_vm : forall v mo fd, fstat_safe (with_vmF v mo) fd <-> fstat_safe mo fd.
Proof. intros v mo fd. reflexivity. Qed.

(** the node certificate of fstat: it reads no user memory (its answer reads the destination's writability only) *)
Lemma blind_80 : forall segs ms mo x8 r, bv_unsigned x8 = 80 -> RomBlind.blind segs ms mo x8 r.
Proof. intros segs ms mo x8 r E. Time (RomBlind.noread_blind E). Qed.

Section JLiftIoF.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Context {St : Type}.

Hypothesis ARTM_ms : forall Σ, mat_stable (ARTM RT Σ).
Hypothesis ARTM_vm : forall Σ mo mo', vm_same mo mo' -> ARTM RT Σ mo -> ARTM RT Σ mo'.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
(** the model and the config's kernel model differ in their address space only, and a stat pin added to both keeps
    the relation *)
Hypothesis MR_vm : forall mm mo, MR mm mo -> mm = with_vmF (m_vm mm) mo.
Hypothesis MR_pin : forall mm mo id sp, MR mm mo -> MR (with_statpin id sp mm) (with_statpin id sp mo).
Hypothesis H_noexit : forall n mo code mo', match n with NExit _ => False | _ => True end -> ~ nexit n mo code mo'.
(** the model's fstat: not silent, and [nstep_rt] where Lib/Nodes' nsafe holds *)
Hypothesis H_fstat_ns : forall fd sb, ~ silent (NFstat fd sb).
Hypothesis H_fstat : forall fd sb mo rsp mo' evs,
  step (NFstat fd sb) mo rsp mo' evs <-> nsafe (NFstat fd sb) mo /\ nstep_rt (NFstat fd sb) mo rsp mo' evs.

Local Notation JMs := (JM step nexit silent MR RT (St := St)).

(** FSTAT at the trap: where the descriptor is not safe the model takes no step (the stuck arm); where it is, every
    answer of lps (a refusal, or the delivery of 128 bytes at the buffer, the model kept or one stat pin more) is the
    model's, at every MR-related model *)
Lemma JM_node_fstat : forall {A} (dec : resp -> option A) fd sb s Σ ms1, at_node asegs (NFstat fd sb) ms1 ->
  JMs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys (NFstat fd sb) dec) s
    (fun a s' Σ' ms' => Σ' = Σ /\ s' = s /\ exists rsp, dec rsp = Some a /\ ms' = nret ms1 rsp) Σ ms1.
Proof using step nexit silent MR RT St ARTM_ms ARTM_vm MR_mat MR_vm MR_pin H_noexit H_fstat_ns H_fstat.
  intros A dec fd sb s Σ ms1 Hat. pose proof Hat as (Hsvc & Hfd & Ha0 & Ha1 & Hlo & W).
  apply (JLiftIo.JM_nodeE step nexit silent MR RT ARTM_ms ARTM_vm MR_mat (NFstat fd sb) dec s Σ ms1 (Z_to_bv 64 80)
           Hsvc (H_fstat_ns fd sb)
           (fun ms mo _ _ _ r _ => blind_80 asegs ms mo (Z_to_bv 64 80) r ltac:(rewrite unsigned_lit by lia; reflexivity)));
    [| intros mo code mo'; apply H_noexit; exact I].
  intros ms mo mm0 HG HMR0.
  destruct (fstat_safe_decF mo (Z_to_bv 64 fd)) as [Gd | NG].
  2:{ left. intros mm HMR rsp mo' ev Hst. apply H_fstat in Hst. apply NG. destruct Hst as [Hs _].
      rewrite (MR_vm _ _ HMR) in Hs. exact Hs. }
  right.
  pose proof HG as HG0. unfold GH, ASTA in HG0. destruct HG0 as (Hmc & HPm & _ & _). cbn [cfg_ms cfg_model] in HPm.
  pose proof Hmc as (_ & _ & Hh & _).
  pose proof (AST_off asegs SEGTOP_A asegs_below _ _ _ _ HG) as HH. cbn [cfg_model] in HH.
  set (H := HID (rt_allow RT Σ) mo) in *.
  assert (Hsvc' : ms_svc_pending ms = Some (Z_to_bv 64 80)) by (rewrite <- (restrict_svc H ms), <- HPm; exact Hsvc).
  assert (Ha0' : areg ms 10 = Z_to_bv 64 fd) by (rewrite <- (restrict_areg H ms 10), <- HPm; exact Ha0).
  assert (Ha1' : areg ms 11 = Z_to_bv 64 sb) by (rewrite <- (restrict_areg H ms 11), <- HPm; exact Ha1).
  assert (W' : wr_at asegs (mrestrict H (ms_mem ms)) sb STAT_SIZE) by (rewrite <- restrict_mem, <- HPm; exact W).
  destruct (wr_at_restrict asegs H HH _ _ _ W') as [Wf Hvis]. pose proof Wf as (Hb0 & _ & _).
  assert (Hatr : at_node asegs (NFstat fd sb) ms).
  { cbn [at_node]. split; [exact Hsvc'|]. split; [exact Hfd|]. split; [exact Ha0'|]. split; [exact Ha1'|].
    split; [exact Hlo| exact Wf]. }
  destruct (FstatCharJ.fstat_char asegs ms mo fd sb Hatr Gd) as [Hc Hnu]. cbv zeta in Hc, Hnu.
  set (inp := sys_input asegs ms (Z_to_bv 64 80)) in *.
  assert (Hoff : injected_family_off alloc_forced_cfg inp = false).
  { apply (nonalloc_family_on asegs (NFstat fd sb) ms (Z_to_bv 64 80) I Hatr). exact Hsvc'. }
  assert (HB : 0 <= sb /\ sb + 128 <= 2^64) by (unfold STAT_SIZE in *; lia).
  set (Ix := {x : SyscallEffect * Model |
               check_fstat fstat_in0 (Z_to_bv 64 fd) (Z_to_bv 64 sb) (fst x) mo = CheckOk (snd x) [] }).
  exists Ix, (fun _ _ => True), (fun _ i => fst (proj1_sig i)), (fun _ i => snd (proj1_sig i)), (fun _ => []),
    (fun mm i => with_vmF (m_vm mm) (snd (proj1_sig i))).
  split; [intros [[e m'] Hk] _; apply Hc; exact Hk|].
  split.
  { intros e m' ev Hs _. apply Hc in Hs. pose proof (fst_shape _ _ _ _ _ _ _ Hs) as (-> & _ & _).
    exists (exist _ (e, m') Hs). split; [exact I| split; [reflexivity| split; reflexivity]]. }
  split.
  { intros e m' ev Hs. apply Hc in Hs. destruct (fst_shape _ _ _ _ _ _ _ Hs) as (_ & [-> | (id & sp & ->)] & _);
      exact Hh. }
  split; [exact Hnu|].
  split.
  { intros [[e m'] Hk] _. cbn [proj1_sig fst snd] in Hk |- *. destruct (fst_shape _ _ _ _ _ _ _ Hk) as (_ & _ & Hsh).
    apply (fst_avoid H sb e (proj1 HB) (proj2 HB)); [| exact Hsh].
    intros j Hj. apply Hvis. unfold STAT_SIZE. lia. }
  split; [intros i _; unfold rz_cfg; apply spurious_refusal_family_on; exact Hoff|].
  split.
  { intros [[e m'] Hk] _. cbn [proj1_sig fst snd] in Hk |- *.
    destruct (fst_shape _ _ _ _ _ _ _ Hk) as (_ & [-> | (id & sp & ->)] & _);
      [apply vm_same_refl| apply vm_same_statpin]. }
  split.
  { intros [[e m'] Hk] _. cbn [proj1_sig fst snd] in Hk |- *. destruct (fst_shape _ _ _ _ _ _ _ Hk) as (_ & _ & Hsh).
    exact (fst_io2 _ e Hsh). }
  split.
  { intros mm HMR rsp mo' evs. pose proof (MR_vm _ _ HMR) as Ev. cbv beta.
    revert Ev. generalize (m_vm mm). intros v Ev. subst mm.
    rewrite H_fstat. cbn [nstep_rt nstep]. split.
    - intros (_ & e & <- & Hk). apply fst_check_vm_iff in Hk. destruct Hk as (m0 & Hk & ->).
      pose proof (fst_shape _ _ _ _ _ _ _ Hk) as (-> & _ & _).
      exists (exist _ (e, m0) Hk). cbn [proj1_sig fst snd]. split; [exact I|].
      split; [reflexivity|]. split; reflexivity.
    - intros ([[e m0] Hk] & _ & -> & -> & ->). cbn [proj1_sig fst snd] in Hk |- *.
      split; [exact Gd|]. exists e. split; [reflexivity|]. exact (fst_check_vm _ _ _ _ _ _ _ v Hk). }
  intros mm [[e m0] Hk] HMR _. cbn [proj1_sig fst snd] in Hk |- *.
  destruct (fst_shape _ _ _ _ _ _ _ Hk) as (_ & [-> | (id & sp & ->)] & _).
  - rewrite <- (MR_vm _ _ HMR). exact HMR.
  - rewrite with_vmF_pin, <- (MR_vm _ _ HMR). exact (MR_pin _ _ id sp HMR).
Qed.

End JLiftIoF.
