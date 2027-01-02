(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.JLiftIoG (          ,           ;     item 4, getcwd part, step 2): the node NGetcwd at JM, on TODAY's
    ZL2W/JLiftIo (Required).  NEW.
    The v6 harness's file pass calls getcwd(buf, 2) (RtM2FileDefsJK.rta_getcwd_specJK); musl's getcwd issues the
    node NGetcwd.  Lib/Nodes' nsafe is True there, so the model's step is NodesRt's [nstep_rt] with no guard
    (hypothesis [H_getcwd]).  Kernel side: ZL2W/GetcwdCharJ.getcwd_char (Lib/Nodes' getcwd_facts without minv).
    lps answers the injected -ENOMEM or the one answer of the working directory ([gc_effF], two answers indexed by a
    bool), keeps the model, and writes only the caller's buffer; MR reads the working directory only through
    [MR_cwd].  [JM_node_getcwd] is JLiftIo.JM_node_read's shape at JLiftIo.JM_nodeE. *)

From Stdlib Require Import ZArith NArith List Lia Bool FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.SpinAlg
  Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Exec ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes
  Core.Lib.NodesRt Asan.Lib.RzCPS Asan.Lib.NodesA Asan.Lib.NodesA_wv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.Decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.Lib.RomBlind.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.FO.FOCore Core.FO.RzCfg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.JLiftIo Asan.ZL2W.GetcwdCharJ.
Import ListNotations.
Local Notation asegs := RtImageA.rta_psegs.

(** getcwd's two answers at a model: the injected -ENOMEM ([true]), or the working directory's one answer *)
Definition gc_effF (buf size : Z) (mo : Model) (b : bool) : SyscallEffect :=
  if b then efferr ENOMEM
  else if Nat.ltb path_max (getcwd_len (m_cwd mo)) then efferr ENAMETOOLONG
  else if (size <? Z.of_nat (getcwd_len (m_cwd mo)))%Z then efferr ERANGE
  else mkEffect (Z_to_bv 64 (Z.of_nat (getcwd_len (m_cwd mo))))
                (delivered_writes (Z_to_bv 64 buf) (getcwd_bytes (m_cwd mo))) [].

Lemma gc_strip : forall buf size mo b, strip (gc_effF buf size mo b) = gc_effF buf size mo b.
Proof.
  intros buf size mo b. unfold gc_effF. destruct b; [reflexivity|].
  destruct (Nat.ltb path_max (getcwd_len (m_cwd mo))); [reflexivity|].
  destruct (size <? Z.of_nat (getcwd_len (m_cwd mo)))%Z; reflexivity.
Qed.

Lemma gc_rel_iff : forall buf size mo eff, getcwd_rel buf size mo eff <-> exists b, eff = gc_effF buf size mo b.
Proof.
  intros buf size mo eff. unfold getcwd_rel, gc_effF. split.
  - intros [-> | H]; [exists true; reflexivity|]. exists false. revert H.
    destruct (Nat.ltb path_max (getcwd_len (m_cwd mo))); [intros ->; reflexivity|].
    destruct (size <? Z.of_nat (getcwd_len (m_cwd mo)))%Z; intros ->; reflexivity.
  - intros [[|] ->]; [left; reflexivity| right].
    destruct (Nat.ltb path_max (getcwd_len (m_cwd mo))); [reflexivity|].
    destruct (size <? Z.of_nat (getcwd_len (m_cwd mo)))%Z; reflexivity.
Qed.

Lemma gc_io : forall buf size mo b, io_eff (gc_effF buf size mo b).
Proof.
  intros buf size mo b. unfold gc_effF, efferr, eff0. destruct b; [apply io_eff_mkEffect|].
  destruct (Nat.ltb path_max (getcwd_len (m_cwd mo))); [apply io_eff_mkEffect|].
  destruct (size <? Z.of_nat (getcwd_len (m_cwd mo)))%Z; apply io_eff_mkEffect.
Qed.

(** the node certificate of getcwd: it reads no user memory (NodesA.blind_233's form at the call number 17) *)
Lemma blind_17 : forall segs ms mo x8 r, bv_unsigned x8 = 17 -> RomBlind.blind segs ms mo x8 r.
Proof. intros segs ms mo x8 r E. Time (RomBlind.noread_blind E). Qed.

Lemma gc_cwd : forall buf size a b c, m_cwd a = m_cwd b -> gc_effF buf size a c = gc_effF buf size b c.
Proof. intros buf size a b c E. unfold gc_effF. rewrite E. reflexivity. Qed.

(** an answer writes only below buf + size: the working directory's bytes when they fit *)
Lemma gc_avoid : forall (H : word -> bool) ms buf size mo b,
  at_node asegs (NGetcwd buf size) ms -> 0 <= buf ->
  (forall i, 0 <= i < size -> H (wa (buf + i)) = false) ->
  ranges_avoid H (syscall_effect_accesses (gc_effF buf size mo b)).
Proof.
  intros H ms buf size mo b Hat Hb0 Hvis. pose proof Hat as (_ & _ & _ & Hsz & Hbs & _).
  unfold gc_effF, efferr, eff0.
  destruct b; [apply ranges_avoid_nil'|].
  destruct (Nat.ltb path_max (getcwd_len (m_cwd mo))); [apply ranges_avoid_nil'|].
  destruct (size <? Z.of_nat (getcwd_len (m_cwd mo)))%Z eqn:Es; [apply ranges_avoid_nil'|].
  apply Z.ltb_ge in Es. rewrite <- getcwd_bytes_length in Es.
  unfold syscall_effect_accesses. cbn [eff_copyins eff_writes app].
  destruct (getcwd_bytes (m_cwd mo)) as [|c cs] eqn:Ebs; cbn [delivered_writes write_accesses]; [apply ranges_avoid_nil'|].
  apply ranges_avoid_cons; [|apply ranges_avoid_nil'].
  apply (range_avoids_of_visible H buf (length (c :: cs))); [lia| lia|].
  intros j Hj. apply Hvis. lia.
Qed.

Section JLiftIoG.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Context {St : Type}.

Hypothesis ARTM_ms : forall Σ, mat_stable (ARTM RT Σ).
Hypothesis ARTM_vm : forall Σ mo mo', vm_same mo mo' -> ARTM RT Σ mo -> ARTM RT Σ mo'.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis MR_cwd : forall mm mo, MR mm mo -> m_cwd mo = m_cwd mm.
Hypothesis H_noexit : forall n mo code mo', match n with NExit _ => False | _ => True end -> ~ nexit n mo code mo'.
(** the model's getcwd: not silent, and NodesRt's node relation (Lib/Nodes' nsafe is True at NGetcwd) *)
Hypothesis H_getcwd_ns : forall buf size, ~ silent (NGetcwd buf size).
Hypothesis H_getcwd : forall buf size mo rsp mo' evs,
  step (NGetcwd buf size) mo rsp mo' evs <-> nstep_rt (NGetcwd buf size) mo rsp mo' evs.

Local Notation JMs := (JM step nexit silent MR RT (St := St)).

(** GETCWD at the trap: lps's two answers (the injected -ENOMEM, or the working directory's answer) are the model's,
    at every MR-related model; nothing but the caller's buffer is written and the model is kept *)
Lemma JM_node_getcwd : forall {A} (dec : resp -> option A) buf size s Σ ms1, at_node asegs (NGetcwd buf size) ms1 ->
  JMs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys (NGetcwd buf size) dec) s
    (fun a s' Σ' ms' => Σ' = Σ /\ s' = s /\ exists rsp, dec rsp = Some a /\ ms' = nret ms1 rsp) Σ ms1.
Proof.
  intros A dec buf size s Σ ms1 Hat. pose proof Hat as (Hsvc & Ha0 & Ha1 & Hsz & Hbs & W).
  apply (JLiftIo.JM_nodeE step nexit silent MR RT ARTM_ms ARTM_vm MR_mat (NGetcwd buf size) dec s Σ ms1 (Z_to_bv 64 17)
           Hsvc (H_getcwd_ns buf size) (fun ms mo _ _ _ r _ => blind_17 asegs ms mo (Z_to_bv 64 17) r ltac:(rewrite unsigned_lit by lia; reflexivity)));
    [| intros mo code mo'; apply H_noexit; exact I].
  intros ms mo mm0 HG HMR0. right.
  pose proof HG as HG0. unfold GH, ASTA in HG0. destruct HG0 as (Hmc & HPm & _ & _). cbn [cfg_ms cfg_model] in HPm.
  pose proof Hmc as (_ & _ & Hh & _).
  pose proof (AST_off asegs SEGTOP_A asegs_below _ _ _ _ HG) as HH. cbn [cfg_model] in HH.
  set (H := HID (rt_allow RT Σ) mo) in *.
  assert (Hsvc' : ms_svc_pending ms = Some (Z_to_bv 64 17)) by (rewrite <- (restrict_svc H ms), <- HPm; exact Hsvc).
  assert (Ha0' : areg ms 10 = Z_to_bv 64 buf) by (rewrite <- (restrict_areg H ms 10), <- HPm; exact Ha0).
  assert (Ha1' : areg ms 11 = Z_to_bv 64 size) by (rewrite <- (restrict_areg H ms 11), <- HPm; exact Ha1).
  assert (W' : wr_at asegs (mrestrict H (ms_mem ms)) buf size) by (rewrite <- restrict_mem, <- HPm; exact W).
  destruct (wr_at_restrict asegs H HH _ _ _ W') as [Wf Hvis]. pose proof Wf as (Hb0 & _ & _).
  assert (Hatr : at_node asegs (NGetcwd buf size) ms).
  { cbn [at_node]. split; [exact Hsvc'|]. split; [exact Ha0'|]. split; [exact Ha1'|]. split; [exact Hsz|].
    split; [exact Hbs| exact Wf]. }
  destruct (GetcwdCharJ.getcwd_char asegs ms mo buf size Hatr) as [Hc Hnu]. cbv zeta in Hc, Hnu.
  set (inp := sys_input asegs ms (Z_to_bv 64 17)) in *.
  assert (Hoff : injected_family_off alloc_forced_cfg inp = false).
  { apply (nonalloc_family_on asegs (NGetcwd buf size) ms (Z_to_bv 64 17) I Hatr). exact Hsvc'. }
  exists bool, (fun _ _ => True), (fun m b => gc_effF buf size m b), (fun m _ => m), (fun _ => []), (fun mm _ => mm).
  split.
  { intros b _. apply Hc. split; [reflexivity|]. split; [reflexivity|]. split; [apply gc_strip|].
    apply gc_rel_iff. exists b. reflexivity. }
  split.
  { intros e m' ev Hs _. apply Hc in Hs. destruct Hs as (-> & -> & _ & Hr). apply gc_rel_iff in Hr.
    destruct Hr as [b ->]. exists b. split; [exact I| split; [reflexivity| split; reflexivity]]. }
  split.
  { intros e m' ev Hs. apply Hc in Hs. destruct Hs as (-> & _). exact Hh. }
  split; [exact Hnu|].
  split; [intros b _; exact (gc_avoid H ms buf size mo b Hatr Hb0 Hvis)|].
  split; [intros i _; unfold rz_cfg; apply spurious_refusal_family_on; exact Hoff|].
  split; [intros _ _; apply vm_same_refl|].
  split; [intros b _; apply gc_io|].
  split.
  { intros mm HMR rsp mo' evs. rewrite H_getcwd. cbn [nstep_rt nstep]. pose proof (MR_cwd _ _ HMR) as Ec. split.
    - intros (-> & -> & Hr). apply gc_rel_iff in Hr. destruct Hr as [b ->]. exists b. split; [exact I|].
      split; [rewrite gc_strip; apply gc_cwd; symmetry; exact Ec|]. split; reflexivity.
    - intros (b & _ & -> & -> & ->). split; [reflexivity|]. split; [reflexivity|]. apply gc_rel_iff. exists b.
      rewrite gc_strip. apply gc_cwd. exact Ec. }
  intros mm _ HMR _. exact HMR.
Qed.

End JLiftIoG.
