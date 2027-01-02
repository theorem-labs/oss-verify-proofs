(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.JLiftIoGP (          ,           ;               item 4 /     section 4, the getcwd part): the node
    NGetcwd at JM WITH its answer named.  NEW.
    ZL2W/JLiftIoG.JM_node_getcwd's post says only [dec rsp = Some a]: after getcwd(buf, 2) ASan's interceptor runs
    internal_strlen over the buffer, so the walk back needs the answer itself (the bytes, and their NUL).  Three
    lemmas, each its model's text with ONE more conjunct:
    - [JM_nodeEP]: ZL2W/JLiftIo.JM_nodeE with a predicate [P] that every valid answer meets, named in the post;
    - [JM_sys_of_nodeP]: ZL2W/JLiftIo.JM_sys_of_node whose return stretch is asked only at answers meeting [P];
    - [JM_node_getcwdP]: ZL2W/JLiftIoG.JM_node_getcwd at [gc_ans buf size rsp] (the answer is one of lps's,
      JLiftIoG.gc_effF at some model and some branch). *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.JLiftIo Asan.ZL2W.GetcwdCharJ
  AsanOnly.ZL2W.JLiftIoG.
Import ListNotations.
Local Notation asegs := RtImageA.rta_psegs.

(** getcwd's answers: one of lps's, at some model and some branch *)
Definition gc_ans (buf size : Z) (rsp : resp) : Prop :=
  exists (mo : Model) (b : bool), rsp = JLiftIoG.gc_effF buf size mo b.

Section JLiftIoGP.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Context {St : Type}.

Hypothesis ARTM_ms : forall Σ, mat_stable (ARTM RT Σ).
Hypothesis ARTM_vm : forall Σ mo mo', vm_same mo mo' -> ARTM RT Σ mo -> ARTM RT Σ mo'.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.

Local Notation JMs := (JM step nexit silent MR RT (St := St)).

(** [JLiftIo.JM_nodeE], with a predicate [P] of every valid answer named in the post *)
Lemma JM_nodeEP : forall {A} n (dec : resp -> option A) (P : resp -> Prop) s Σ ms1 x8,
  ms_svc_pending ms1 = Some x8 -> ~ silent n ->
  (forall ms mo mm0, GH RT Σ ms1 (mkCfg ms mo) -> MR mm0 mo ->
     forall r, RomBlind.mext (ms_rom ms) r -> RomBlind.blind asegs ms mo x8 r) ->
  (forall ms mo mm0, GH RT Σ ms1 (mkCfg ms mo) -> MR mm0 mo ->
     (forall mm, MR mm mo -> forall rsp mo' ev, ~ step n mm rsp mo' ev)
     \/ (exists (Ix : Type) (valid : Model -> Ix -> Prop) (effF : Model -> Ix -> SyscallEffect)
               (mdlF : Model -> Ix -> Model) (evsF : Ix -> list event) (stepF : Model -> Ix -> Model),
         (forall i, valid mo i -> syscall_spec (sys_input asegs ms x8) mo (Ok (effF mo i) (mdlF mo i) (evsF i)))
         /\ (forall e m' ev, syscall_spec (sys_input asegs ms x8) mo (Ok e m' ev) ->
               ~ spurious_refusal_cfg rz_cfg (sys_input asegs ms x8) mo e ->
               exists i, valid mo i /\ e = effF mo i /\ m' = mdlF mo i /\ ev = evsF i)
         /\ (forall e m' ev, syscall_spec (sys_input asegs ms x8) mo (Ok e m' ev) -> m_halted m' = None)
         /\ ~ syscall_spec (sys_input asegs ms x8) mo Unmodeled
         /\ (forall i, valid mo i -> ranges_avoid (HID (rt_allow RT Σ) mo) (syscall_effect_accesses (effF mo i)))
         /\ (forall i, valid mo i -> ~ spurious_refusal_cfg rz_cfg (sys_input asegs ms x8) mo (effF mo i))
         /\ (forall i, valid mo i -> vm_same mo (mdlF mo i))
         /\ (forall i, valid mo i -> io_eff (effF mo i))
         /\ (forall mm, MR mm mo -> forall rsp mo' evs,
               step n mm rsp mo' evs <-> exists i, valid mo i /\ rsp = strip (effF mo i) /\ mo' = stepF mm i
                                                  /\ evs = evsF i)
         /\ (forall mm i, MR mm mo -> valid mo i -> MR (stepF mm i) (mdlF mo i))
         /\ (forall i, valid mo i -> P (strip (effF mo i))))) ->
  (forall mo code mo', ~ nexit n mo code mo') ->
  JMs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys n dec) s
    (fun a s' Σ' ms' => Σ' = Σ /\ s' = s /\ exists rsp, dec rsp = Some a /\ ms' = nret ms1 rsp /\ P rsp)
    Σ ms1.
Proof using ARTM_ms ARTM_vm MR_mat.
  intros A n dec P s Σ ms1 x8 Hsvc1 Hnsil Hbl Hcfg Hnx [ms mo] HG mm0 K0 HMR0 Hu0 Hp0 Hs0 Hleaf0.
  pose proof HG as HG0. unfold GH, ASTA in HG0. destruct HG0 as (Hmc & HPm & (HART & _) & HZ). cbn [cfg_ms cfg_model] in *.
  pose proof Hmc as (_ & _ & Hh & _).
  assert (Hsvc : ms_svc_pending ms = Some x8) by (rewrite <- (restrict_svc (HID (rt_allow RT Σ) mo) ms), <- HPm; exact Hsvc1).
  destruct (Hcfg ms mo mm0 HG HMR0) as [Hst|(Ix & valid & effF & mdlF & evsF & stepF & Hsound & Hcompl & Hnoh & Hnoun & Hav
                                            & Hns & Hvm & Hio & Hstep & HMRs & HP)].
  { refine (JLiftIo.J_stuck step nexit silent MR n dec s _ (mkCfg ms mo) Hnsil _ mm0 K0 HMR0 Hu0 Hp0 Hs0 Hleaf0).
    intros mm HMR. split; [exact (Hst mm HMR)| apply Hnx]. }
  set (I' := {i : Ix | valid mo i}).
  set (KM := fun (i : I') mo' => (ARTM RT Σ mo' /\ True) /\ (forall mm, MR mm mo -> MR (stepF mm (proj1_sig i)) mo')).
  destruct (ast_node_core_fo asegs SEGTOP_A (rt_allow RT Σ) (eq ms1) (fun mo => ARTM RT Σ mo /\ True)
              I' (fun i => evsF (proj1_sig i)) (fun i => eq (nret ms1 (strip (effF mo (proj1_sig i))))) KM ms mo x8
              (fun i => effF mo (proj1_sig i)) (fun i => mdlF mo (proj1_sig i)) HG Hsvc) as (nx & Hnd & Hnxa).
  - intros [i Hv]. exact (Hsound i Hv).
  - intros e m' ev Hsp Hnsp. destruct (Hcompl e m' ev Hsp Hnsp) as (i & Hv & -> & -> & ->). exists (exist _ i Hv). auto.
  - exact Hnoh.
  - exact Hnoun.
  - intros [i Hv]. exact (Hvm i Hv).
  - intros [i Hv]. exact (Hio i Hv).
  - intros [i Hv]. exact (Hav i Hv).
  - intros [i Hv]. cbn [proj1_sig]. rewrite HPm. reflexivity.
  - intros [i Hv]. split; [split; [exact (ARTM_vm Σ mo _ (Hvm i Hv) HART)| exact I]|]. intros mm Hm. exact (HMRs mm i Hm Hv).
  - intros i. intros mo' mo'' Hs ((H1 & H2) & H3). split; [split; [exact (ARTM_ms Σ mo' mo'' Hs H1)| exact I]|].
    intros mm Hm. exact (MR_mat _ _ _ (H3 mm Hm) Hs).
  - intros [i Hv]. exact (Hns i Hv).
  - assert (HGn : forall i, GH RT Σ (nret ms1 (strip (effF mo (proj1_sig i)))) (nx i)).
    { intros i. destruct (Hnxa i) as (H1 & H2 & ((H3 & H3') & _) & H4). unfold GH, ASTA.
      split; [exact H1|]. split; [exact H2|]. split; [split; [exact H3| exact H3']| exact H4]. }
    assert (HMRn : forall i mm, MR mm mo -> MR (stepF mm (proj1_sig i)) (cfg_model (nx i))).
    { intros i mm Hm. destruct (Hnxa i) as (_ & _ & (_ & H3) & _). exact (H3 mm Hm). }
    refine (J_node asegs step nexit silent MR A n dec s _ (mkCfg ms mo) I' (fun i => evsF (proj1_sig i)) nx Hnsil Hnd
              (JLiftIo.rz_cert_of_blind ms mo x8 Hsvc (Hbl ms mo mm0 HG HMR0)) _
              mm0 K0 HMR0 Hu0 Hp0 Hs0 Hleaf0).
    intros mm HMR. cbn [cfg_model] in HMR. split; [|split].
    + intros [i Hv]. exists (strip (effF mo i)), (stepF mm i).
      split; [apply (proj2 (Hstep mm HMR _ _ _)); exists i; auto|].
      split; [exact (HMRn (exist _ i Hv) mm HMR)|].
      intros a Ea. exists Σ, (nret ms1 (strip (effF mo i))). split; [exact (HGn (exist _ i Hv))|].
      split; [reflexivity|]. split; [reflexivity|]. exists (strip (effF mo i)).
      split; [exact Ea| split; [reflexivity| exact (HP i Hv)]].
    + intros rsp mo' ev Hst. apply (Hstep mm HMR) in Hst. destruct Hst as (i & Hv & -> & -> & ->).
      exists (exist _ i Hv). split; [reflexivity|]. split; [exact (HMRn (exist _ i Hv) mm HMR)|].
      intros a Ea. exists Σ, (nret ms1 (strip (effF mo i))). split; [exact (HGn (exist _ i Hv))|].
      split; [reflexivity|]. split; [reflexivity|]. exists (strip (effF mo i)).
      split; [exact Ea| split; [reflexivity| exact (HP i Hv)]].
    + intros code mo'. apply Hnx.
Qed.

(** [JLiftIo.JM_sys_of_node], the return stretch asked only at the answers the node lemma names *)
Lemma JM_sys_of_nodeP : forall {A} n (dec : resp -> option A) (P : machine_state -> resp -> Prop) s
    (Q : A -> St -> machine_state -> Prop) Σ ms,
  (forall ms1, at_node asegs n ms1 ->
     JMs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys n dec) s
       (fun a s' Σ' ms' => Σ' = Σ /\ s' = s /\ exists rsp, dec rsp = Some a /\ ms' = nret ms1 rsp /\ P ms1 rsp)
       Σ ms1) ->
  evt asegs (fun ms1 => at_node asegs n ms1 /\
                        forall rsp a, dec rsp = Some a -> P ms1 rsp -> evt asegs (Q a s) (nret ms1 rsp)) ms ->
  JMs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys n dec) s (fun a s' Σ' ms' =>
    Σ' = Σ /\ Q a s' ms') Σ ms.
Proof using ARTM_ms MR_mat.
  intros A n dec P s Q Σ ms Hnode Hevt.
  apply (JM_evt step nexit silent MR RT ARTM_ms MR_mat A _ s _ _ Σ ms Hevt).
  intros ms1 (Hat & Hk).
  apply (JLiftIo.JM_act_eq step nexit silent MR RT
           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.mbind (St := St)
              (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys (St := St) n dec)
              (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.mret (St := St))));
    [apply JLiftIo.msys_mret_r|].
  apply (JM_bind step nexit silent MR RT A A _ _ s _ _ Σ ms1 (Hnode ms1 Hat)).
  intros a s' Σ' ms' (-> & -> & rsp & Ea & -> & HP).
  apply (JM_evt step nexit silent MR RT ARTM_ms MR_mat A _ s _ _ Σ _ (Hk rsp a Ea HP)).
  intros ms'' HQ. apply JM_ret. split; [reflexivity| exact HQ].
Qed.

Hypothesis MR_cwd : forall mm mo, MR mm mo -> m_cwd mo = m_cwd mm.
Hypothesis H_noexit : forall n mo code mo', match n with NExit _ => False | _ => True end -> ~ nexit n mo code mo'.
(** the model's getcwd: not silent, and NodesRt's node relation (Lib/Nodes' nsafe is True at NGetcwd) *)
Hypothesis H_getcwd_ns : forall buf size, ~ silent (NGetcwd buf size).
Hypothesis H_getcwd : forall buf size mo rsp mo' evs,
  step (NGetcwd buf size) mo rsp mo' evs <-> nstep_rt (NGetcwd buf size) mo rsp mo' evs.

(** GETCWD at the trap, as JLiftIoG.JM_node_getcwd, and the answer is one of lps's ([gc_ans]) *)
Lemma JM_node_getcwdP : forall {A} (dec : resp -> option A) buf size s Σ ms1, at_node asegs (NGetcwd buf size) ms1 ->
  JMs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys (NGetcwd buf size) dec) s
    (fun a s' Σ' ms' => Σ' = Σ /\ s' = s /\ exists rsp, dec rsp = Some a /\ ms' = nret ms1 rsp /\ gc_ans buf size rsp)
    Σ ms1.
Proof using ARTM_ms ARTM_vm MR_mat MR_cwd H_noexit H_getcwd_ns H_getcwd.
  intros A dec buf size s Σ ms1 Hat. pose proof Hat as (Hsvc & Ha0 & Ha1 & Hsz & Hbs & W).
  apply (JM_nodeEP (NGetcwd buf size) dec (gc_ans buf size) s Σ ms1 (Z_to_bv 64 17)
           Hsvc (H_getcwd_ns buf size)
           (fun ms mo _ _ _ r _ => JLiftIoG.blind_17 asegs ms mo (Z_to_bv 64 17) r ltac:(rewrite unsigned_lit by lia; reflexivity)));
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
  exists bool, (fun _ _ => True), (fun m b => JLiftIoG.gc_effF buf size m b), (fun m _ => m), (fun _ => []), (fun mm _ => mm).
  split.
  { intros b _. apply Hc. split; [reflexivity|]. split; [reflexivity|]. split; [apply JLiftIoG.gc_strip|].
    apply JLiftIoG.gc_rel_iff. exists b. reflexivity. }
  split.
  { intros e m' ev Hs _. apply Hc in Hs. destruct Hs as (-> & -> & _ & Hr). apply JLiftIoG.gc_rel_iff in Hr.
    destruct Hr as [b ->]. exists b. split; [exact I| split; [reflexivity| split; reflexivity]]. }
  split.
  { intros e m' ev Hs. apply Hc in Hs. destruct Hs as (-> & _). exact Hh. }
  split; [exact Hnu|].
  split; [intros b _; exact (JLiftIoG.gc_avoid H ms buf size mo b Hatr Hb0 Hvis)|].
  split; [intros i _; unfold rz_cfg; apply spurious_refusal_family_on; exact Hoff|].
  split; [intros _ _; apply vm_same_refl|].
  split; [intros b _; apply JLiftIoG.gc_io|].
  split.
  { intros mm HMR rsp mo' evs. rewrite H_getcwd. cbn [nstep_rt nstep]. pose proof (MR_cwd _ _ HMR) as Ec. split.
    - intros (-> & -> & Hr). apply JLiftIoG.gc_rel_iff in Hr. destruct Hr as [b ->]. exists b. split; [exact I|].
      split; [rewrite JLiftIoG.gc_strip; apply JLiftIoG.gc_cwd; symmetry; exact Ec|]. split; reflexivity.
    - intros (b & _ & -> & -> & ->). split; [reflexivity|]. split; [reflexivity|]. apply JLiftIoG.gc_rel_iff. exists b.
      rewrite JLiftIoG.gc_strip. apply JLiftIoG.gc_cwd. exact Ec. }
  split; [intros mm _ HMR _; exact HMR|].
  intros b _. unfold gc_ans. exists mo, b. rewrite JLiftIoG.gc_strip. reflexivity.
Qed.

End JLiftIoGP.
