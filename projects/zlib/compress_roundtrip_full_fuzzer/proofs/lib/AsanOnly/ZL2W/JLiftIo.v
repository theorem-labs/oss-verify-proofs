(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.JLiftIo (unit-d,           ; SHARED-SITES row JM_of_implM_io,          ).  NEW.  WORK IN PROGRESS.
    The I/O nodes at JM, in implM_sys's shape, so that the A world's implM twins (DiagIoA, DiagVprA, ...) re-walk at
    JM by replacing [implM_sys] with [JM_sys_of_node] and a node lemma.
    - [JM_act_eq]: JM reads an act only through [act s].
    - [JM_sys_of_node]: from a node lemma at the trap and implM_sys's premise, the JM triple with [Σ' = Σ].
    - [JM_node1]: the node lemma for a node with ONE answer at each config (close, ...), by RzCPS.ast_node_core and
      ImplJAProofs.J_node.
    The J instance is a parameter.  MR is kept abstract under four facts that hold of both candidate instances,
    [same_but_materialized] and [same_but_materialized] plus "fds 1 and 2 are FdChannel" (                 ). *)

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
Import ListNotations.
Local Notation asegs := RtImageA.rta_psegs.

Section JLiftIo.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Context {St : Type}.

(** the instance facts *)
Hypothesis ARTM_ms : forall Σ, mat_stable (ARTM RT Σ).
Hypothesis ARTM_vm : forall Σ mo mo', vm_same mo mo' -> ARTM RT Σ mo -> ARTM RT Σ mo'.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
(** r2 (F1, ImplJA r1): the lift's I/O nodes are not silent; prog_free asks for an answer only at non-silent nodes *)
Hypothesis H_io_ns : forall n,
  match n with NWritev _ _ | NOpen _ | NRead _ _ _ | NClose _ | NIoctl _ _ | NExit _ => ~ silent n | _ => True end.

Local Notation JMs := (JM step nexit silent MR RT (St := St)).

(** JM reads an act only through [act s] *)
Lemma JM_act_eq : forall {A} (a1 a2 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.M
  St A) s Q Σ ms, a1 s = a2 s -> JMs a1 s Q Σ ms -> JMs a2 s Q Σ ms.
Proof.
  intros A a1 a2 s Q Σ ms E H c HG. specialize (H c HG). unfold J in *. rewrite <- E. exact H.
Qed.

Lemma msys_mret_r : forall {A} n (dec : resp -> option A) (s : St),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.mbind (St := St)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys (St := St) n dec)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.mret (St := St)) s =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys (St := St) n dec s.
Proof.
  intros A n dec s. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.mbind,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.mret, enode, ebind. cbn [bind].
  f_equal. apply functional_extensionality. intros r. destruct (dec r) as [a|]; reflexivity.
Qed.

(** implM_sys at JM: the node lemma at the trap, then the return stretch by JM_evt *)
Lemma JM_sys_of_node : forall {A} n (dec : resp -> option A) s (Q : A -> St -> machine_state -> Prop) Σ ms,
  (forall ms1, at_node asegs n ms1 ->
     JMs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys n dec) s (fun a s' Σ' ms'
       => Σ' = Σ /\ s' = s /\ exists rsp, dec rsp = Some a /\ ms' = nret ms1 rsp)
       Σ ms1) ->
  evt asegs (fun ms1 => at_node asegs n ms1 /\
                        forall rsp a, dec rsp = Some a -> evt asegs (Q a s) (nret ms1 rsp)) ms ->
  JMs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys n dec) s (fun a s' Σ' ms' =>
    Σ' = Σ /\ Q a s' ms') Σ ms.
Proof using ARTM_ms MR_mat.
  intros A n dec s Q Σ ms Hnode Hevt.
  apply (JM_evt step nexit silent MR RT ARTM_ms MR_mat A _ s _ _ Σ ms Hevt).
  intros ms1 (Hat & Hk).
  apply (JM_act_eq (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.mbind (St := St)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys (St := St) n dec)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.mret (St := St)))); [apply
    msys_mret_r|].
  apply (JM_bind step nexit silent MR RT A A _ _ s _ _ Σ ms1 (Hnode ms1 Hat)).
  intros a s' Σ' ms' (-> & -> & rsp & Ea & ->).
  apply (JM_evt step nexit silent MR RT ARTM_ms MR_mat A _ s _ _ Σ _ (Hk rsp a Ea)).
  intros ms'' HQ. apply JM_ret. split; [reflexivity| exact HQ].
Qed.

(** the model-side instance facts: MR is [same_but_materialized] at least, and keeps any change that leaves fds 1
    and 2 alone (true of both candidate instances) *)
(** r3 (      's MRS,          ): MR equates the fd tables and the files, and is kept by an fd-table update
    that leaves fds 1 and 2 alone; true of MRJ and of MRS (whose VM maps may differ) *)
Hypothesis MR_fdfs : forall mm mo, MR mm mo -> m_fds mo = m_fds mm /\ m_fs mo = m_fs mm.
Hypothesis MR_wfds : forall mm mo f, MR mm mo ->
  fd_lookup f (Z_to_bv 64 1) = fd_lookup (m_fds mo) (Z_to_bv 64 1) ->
  fd_lookup f (Z_to_bv 64 2) = fd_lookup (m_fds mo) (Z_to_bv 64 2) -> MR (with_fds f mm) (with_fds f mo).

Lemma sbm_fds : forall mm mo, same_but_materialized mm mo -> m_fds mo = m_fds mm.
Proof. unfold same_but_materialized. intros mm mo ->. destruct mm as [fd [maps lazy mat] io fs proc lim tm]. reflexivity. Qed.

Lemma sbm_with_fds : forall f mm mo, same_but_materialized mm mo -> same_but_materialized (with_fds f mm) (with_fds f mo).
Proof. unfold same_but_materialized. intros f mm mo ->. destruct mm as [fd [maps lazy mat] io fs proc lim tm]. reflexivity. Qed.

(** a node with ONE answer at each config: its effect [effF mo] and model [mdlF mo] at the config's kernel model [mo],
    the model's answer [stepF mm] at any [mm] MR-related to [mo] *)
(*            (   ): the node certificate of AS/ShapeAlg's rz_node (ImplJA.J_node_stmt's new premise), from the
   call's ROM-blindness at the node's config; the node lemmas below take that blindness as a premise *)
Lemma rz_cert_of_blind : forall ms mo x8, ms_svc_pending ms = Some x8 ->
  (forall r, RomBlind.mext (ms_rom ms) r -> RomBlind.blind asegs ms mo x8 r) -> rz_cert asegs (mkCfg ms mo).
Proof.
  intros ms mo x8 Hsvc Hb x8' Hx' _ r Hr. cbn [cfg_ms cfg_model] in Hx', Hr |- *.
  rewrite Hsvc in Hx'. injection Hx' as <-. exact (Hb r Hr).
Qed.

Lemma JM_node1 : forall {A} n (dec : resp -> option A) s Σ ms1 x8
    (effF : Model -> SyscallEffect) (mdlF : Model -> Model) (stepF : Model -> Model),
  ms_svc_pending ms1 = Some x8 -> ~ silent n ->
  (forall ms mo, GH RT Σ ms1 (mkCfg ms mo) -> forall r, RomBlind.mext (ms_rom ms) r -> RomBlind.blind asegs ms mo x8 r) ->
  (forall ms mo, restrict (HID (rt_allow RT Σ) mo) ms = ms1 -> m_halted mo = None ->
     forall r, syscall_spec (sys_input asegs ms x8) mo r <-> r = Ok (effF mo) (mdlF mo) []) ->
  (forall mo, vm_same mo (mdlF mo)) ->
  (forall mo, io_eff (effF mo)) ->
  (forall mo, syscall_effect_accesses (effF mo) = []) ->
  (forall mm mo, MR mm mo -> forall rsp mo' evs,
     step n mm rsp mo' evs <-> (rsp = strip (effF mo) /\ mo' = stepF mm /\ evs = [])) ->
  (forall mm mo, MR mm mo -> MR (stepF mm) (mdlF mo)) ->
  (forall mo code mo', ~ nexit n mo code mo') ->
  JMs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys n dec) s (fun a s' Σ' ms' =>
    Σ' = Σ /\ s' = s /\ exists rsp, dec rsp = Some a /\ ms' = nret ms1 rsp)
    Σ ms1.
Proof using ARTM_ms ARTM_vm MR_mat.
  intros A n dec s Σ ms1 x8 effF mdlF stepF Hsvc1 Hnsil Hbl Hspec Hvm Hio Hacc Hstep HMRs Hnx [ms mo] HG.
  pose proof HG as HG0. unfold GH, ASTA in HG0. destruct HG0 as (Hmc & HPm & (HART & _) & HZ). cbn [cfg_ms cfg_model] in *.
  pose proof Hmc as (_ & _ & Hh & _).
  assert (Hsvc : ms_svc_pending ms = Some x8) by (rewrite <- (restrict_svc (HID (rt_allow RT Σ) mo) ms), <- HPm; exact Hsvc1).
  pose proof (Hspec ms mo (eq_sym HPm) Hh) as Hchar.
  set (KM := fun mo' => (ARTM RT Σ mo' /\ True) /\ (forall mm, MR mm mo -> MR (stepF mm) mo')).
  destruct (ast_node_core asegs SEGTOP_A (rt_allow RT Σ) (eq ms1) (fun mo => ARTM RT Σ mo /\ True)
              unit (fun _ => []) (fun _ => eq (nret ms1 (strip (effF mo)))) (fun _ => KM) ms mo x8
              (fun _ => effF mo) (fun _ => mdlF mo) HG Hsvc) as (nx & Hnd & Hnxa).
  - intros []. apply Hchar. reflexivity.
  - intros r Hr. exists tt. apply Hchar. exact Hr.
  - intros []. apply Hvm.
  - intros []. apply Hio.
  - intros []. rewrite Hacc. apply ranges_avoid_nil'.
  - intros []. rewrite HPm. reflexivity.
  - intros []. split; [split; [exact (ARTM_vm Σ mo _ (Hvm mo) HART)| exact I]|]. intros mm Hm. exact (HMRs mm mo Hm).
  - intros []. intros mo' mo'' Hs ((H1 & H2) & H3). split; [split; [exact (ARTM_ms Σ mo' mo'' Hs H1)| exact I]|].
    intros mm Hm. exact (MR_mat _ _ _ (H3 mm Hm) Hs).
  - intros []. exact (unique_not_spurious _ _ _ _ _ _ Hchar).
  - assert (HGn : GH RT Σ (nret ms1 (strip (effF mo))) (nx tt)).
    { destruct (Hnxa tt) as (H1 & H2 & ((H3 & H3') & _) & H4). unfold GH, ASTA.
      split; [exact H1|]. split; [exact H2|]. split; [split; [exact H3| exact H3']| exact H4]. }
    assert (HMRn : forall mm, MR mm mo -> MR (stepF mm) (cfg_model (nx tt))).
    { intros mm Hm. destruct (Hnxa tt) as (_ & _ & (_ & H3) & _). exact (H3 mm Hm). }
    apply (J_node asegs step nexit silent MR A n dec s _ (mkCfg ms mo) unit (fun _ => []) nx Hnsil Hnd (rz_cert_of_blind ms mo x8 Hsvc (Hbl ms mo HG))).
    intros mm HMR. cbn [cfg_model] in HMR. split; [|split].
    + intros []. exists (strip (effF mo)), (stepF mm). split; [apply (proj2 (Hstep mm mo HMR _ _ _)); auto|].
      split; [exact (HMRn mm HMR)|].
      intros a Ea. exists Σ, (nret ms1 (strip (effF mo))). split; [exact HGn|].
      split; [reflexivity|]. split; [reflexivity|]. exists (strip (effF mo)). split; [exact Ea| reflexivity].
    + intros rsp mo' ev Hst. apply (Hstep mm mo HMR) in Hst. destruct Hst as (-> & -> & ->).
      exists tt. split; [reflexivity|]. split; [exact (HMRn mm HMR)|].
      intros a Ea. exists Σ, (nret ms1 (strip (effF mo))). split; [exact HGn|].
      split; [reflexivity|]. split; [reflexivity|]. exists (strip (effF mo)). split; [exact Ea| reflexivity].
    + intros code mo'. apply Hnx.
Qed.

(** a node at which the model has no answer: J holds, since prog_free fails *)
Lemma J_stuck : forall {A} n (dec : resp -> option A) s (Q : A -> St -> config -> Prop) c, ~ silent n ->
  (forall mm, MR mm (cfg_model c) -> (forall rsp mo' ev, ~ step n mm rsp mo' ev) /\ (forall code mo', ~ nexit n mm code mo')) ->
  J asegs step nexit silent MR (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys n
    dec) s Q c.
Proof.
  intros A n dec s Q c Hnsil H mm K HMR Hu Hp. exfalso.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys, enode in Hp. cbn
    [prog_free] in Hp. destruct Hp as (Hns & _).
  destruct (Hns Hnsil) as [(rsp & mo' & ev & Hst)|(code & mo' & Hx)].
  - exact (proj1 (H mm HMR) rsp mo' ev Hst).
  - exact (proj2 (H mm HMR) code mo' Hx).
Qed.

(** a node with the answers [i : I] valid at the config's kernel model [mo] ([valid mo i]): effect [effF mo i], model
    [mdlF mo i], events [evsF i], the model's answer [stepF mm i] at any [mm] MR-related to [mo]; or no model answer
    at all ([stuck]) *)
Lemma JM_nodeN : forall {A} n (dec : resp -> option A) s Σ ms1 x8 (Ix : Type) (valid : Model -> Ix -> Prop)
    (effF : Model -> Ix -> SyscallEffect) (mdlF : Model -> Ix -> Model) (evsF : Ix -> list event)
    (stepF : Model -> Ix -> Model),
  ms_svc_pending ms1 = Some x8 -> ~ silent n ->
  (forall ms mo, GH RT Σ ms1 (mkCfg ms mo) -> forall r, RomBlind.mext (ms_rom ms) r -> RomBlind.blind asegs ms mo x8 r) ->
  (forall ms mo, GH RT Σ ms1 (mkCfg ms mo) ->
     (forall mm, MR mm mo -> forall rsp mo' ev, ~ step n mm rsp mo' ev)
     \/ ((forall i, valid mo i -> syscall_spec (sys_input asegs ms x8) mo (Ok (effF mo i) (mdlF mo i) (evsF i)))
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
         /\ (forall mm i, MR mm mo -> valid mo i -> MR (stepF mm i) (mdlF mo i)))) ->
  (forall mo code mo', ~ nexit n mo code mo') ->
  JMs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys n dec) s (fun a s' Σ' ms' =>
    Σ' = Σ /\ s' = s /\ exists rsp, dec rsp = Some a /\ ms' = nret ms1 rsp)
    Σ ms1.
Proof using ARTM_ms ARTM_vm MR_mat.
  intros A n dec s Σ ms1 x8 Ix valid effF mdlF evsF stepF Hsvc1 Hnsil Hbl Hcfg Hnx [ms mo] HG.
  pose proof HG as HG0. unfold GH, ASTA in HG0. destruct HG0 as (Hmc & HPm & (HART & _) & HZ). cbn [cfg_ms cfg_model] in *.
  pose proof Hmc as (_ & _ & Hh & _).
  assert (Hsvc : ms_svc_pending ms = Some x8) by (rewrite <- (restrict_svc (HID (rt_allow RT Σ) mo) ms), <- HPm; exact Hsvc1).
  destruct (Hcfg ms mo HG) as [Hst|(Hsound & Hcompl & Hnoh & Hnoun & Hav & Hns & Hvm & Hio & Hstep & HMRs)].
  { apply J_stuck; [exact Hnsil|]. intros mm HMR. split; [exact (Hst mm HMR)| apply Hnx]. }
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
    apply (J_node asegs step nexit silent MR A n dec s _ (mkCfg ms mo) I' (fun i => evsF (proj1_sig i)) nx Hnsil Hnd
             (rz_cert_of_blind ms mo x8 Hsvc (Hbl ms mo HG))).
    intros mm HMR. cbn [cfg_model] in HMR. split; [|split].
    + intros [i Hv]. exists (strip (effF mo i)), (stepF mm i).
      split; [apply (proj2 (Hstep mm HMR _ _ _)); exists i; auto|].
      split; [exact (HMRn (exist _ i Hv) mm HMR)|].
      intros a Ea. exists Σ, (nret ms1 (strip (effF mo i))). split; [exact (HGn (exist _ i Hv))|].
      split; [reflexivity|]. split; [reflexivity|]. exists (strip (effF mo i)). split; [exact Ea| reflexivity].
    + intros rsp mo' ev Hst. apply (Hstep mm HMR) in Hst. destruct Hst as (i & Hv & -> & -> & ->).
      exists (exist _ i Hv). split; [reflexivity|]. split; [exact (HMRn (exist _ i Hv) mm HMR)|].
      intros a Ea. exists Σ, (nret ms1 (strip (effF mo i))). split; [exact (HGn (exist _ i Hv))|].
      split; [reflexivity|]. split; [reflexivity|]. exists (strip (effF mo i)). split; [exact Ea| reflexivity].
    + intros code mo'. apply Hnx.
Qed.

(** [JM_nodeN] with the answer data chosen per config (an effect may carry the run's own copy-in ranges) *)
Lemma JM_nodeE : forall {A} n (dec : resp -> option A) s Σ ms1 x8,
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
         /\ (forall mm i, MR mm mo -> valid mo i -> MR (stepF mm i) (mdlF mo i)))) ->
  (forall mo code mo', ~ nexit n mo code mo') ->
  JMs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys n dec) s (fun a s' Σ' ms' =>
    Σ' = Σ /\ s' = s /\ exists rsp, dec rsp = Some a /\ ms' = nret ms1 rsp)
    Σ ms1.
Proof using ARTM_ms ARTM_vm MR_mat.
  intros A n dec s Σ ms1 x8 Hsvc1 Hnsil Hbl Hcfg Hnx [ms mo] HG mm0 K0 HMR0 Hu0 Hp0 Hs0 Hleaf0.
  pose proof HG as HG0. unfold GH, ASTA in HG0. destruct HG0 as (Hmc & HPm & (HART & _) & HZ). cbn [cfg_ms cfg_model] in *.
  pose proof Hmc as (_ & _ & Hh & _).
  assert (Hsvc : ms_svc_pending ms = Some x8) by (rewrite <- (restrict_svc (HID (rt_allow RT Σ) mo) ms), <- HPm; exact Hsvc1).
  destruct (Hcfg ms mo mm0 HG HMR0) as [Hst|(Ix & valid & effF & mdlF & evsF & stepF & Hsound & Hcompl & Hnoh & Hnoun & Hav & Hns & Hvm & Hio & Hstep & HMRs)].
  { refine (J_stuck n dec s _ (mkCfg ms mo) Hnsil _ mm0 K0 HMR0 Hu0 Hp0 Hs0 Hleaf0). intros mm HMR. split; [exact (Hst mm HMR)| apply Hnx]. }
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
              (rz_cert_of_blind ms mo x8 Hsvc (Hbl ms mo mm0 HG HMR0)) _
              mm0 K0 HMR0 Hu0 Hp0 Hs0 Hleaf0).
    intros mm HMR. cbn [cfg_model] in HMR. split; [|split].
    + intros [i Hv]. exists (strip (effF mo i)), (stepF mm i).
      split; [apply (proj2 (Hstep mm HMR _ _ _)); exists i; auto|].
      split; [exact (HMRn (exist _ i Hv) mm HMR)|].
      intros a Ea. exists Σ, (nret ms1 (strip (effF mo i))). split; [exact (HGn (exist _ i Hv))|].
      split; [reflexivity|]. split; [reflexivity|]. exists (strip (effF mo i)). split; [exact Ea| reflexivity].
    + intros rsp mo' ev Hst. apply (Hstep mm HMR) in Hst. destruct Hst as (i & Hv & -> & -> & ->).
      exists (exist _ i Hv). split; [reflexivity|]. split; [exact (HMRn (exist _ i Hv) mm HMR)|].
      intros a Ea. exists Σ, (nret ms1 (strip (effF mo i))). split; [exact (HGn (exist _ i Hv))|].
      split; [reflexivity|]. split; [reflexivity|]. exists (strip (effF mo i)). split; [exact Ea| reflexivity].
    + intros code mo'. apply Hnx.
Qed.

(** [JM_nodeN] at ONE answer per config, or none *)
Lemma JM_node1s : forall {A} n (dec : resp -> option A) s Σ ms1 x8
    (effF : Model -> SyscallEffect) (mdlF : Model -> Model) (stepF : Model -> Model),
  ms_svc_pending ms1 = Some x8 -> ~ silent n ->
  (forall ms mo, GH RT Σ ms1 (mkCfg ms mo) -> forall r, RomBlind.mext (ms_rom ms) r -> RomBlind.blind asegs ms mo x8 r) ->
  (forall ms mo, GH RT Σ ms1 (mkCfg ms mo) ->
     (forall mm, MR mm mo -> forall rsp mo' ev, ~ step n mm rsp mo' ev)
     \/ ((forall r, syscall_spec (sys_input asegs ms x8) mo r <-> r = Ok (effF mo) (mdlF mo) [])
         /\ ranges_avoid (HID (rt_allow RT Σ) mo) (syscall_effect_accesses (effF mo))
         /\ vm_same mo (mdlF mo) /\ io_eff (effF mo)
         /\ (forall mm, MR mm mo -> forall rsp mo' evs,
               step n mm rsp mo' evs <-> (rsp = strip (effF mo) /\ mo' = stepF mm /\ evs = []))
         /\ (forall mm, MR mm mo -> MR (stepF mm) (mdlF mo)))) ->
  (forall mo code mo', ~ nexit n mo code mo') ->
  JMs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys n dec) s (fun a s' Σ' ms' =>
    Σ' = Σ /\ s' = s /\ exists rsp, dec rsp = Some a /\ ms' = nret ms1 rsp)
    Σ ms1.
Proof using ARTM_ms ARTM_vm MR_mat.
  intros A n dec s Σ ms1 x8 effF mdlF stepF Hsvc Hnsil Hbl Hcfg Hnx.
  apply (JM_nodeN n dec s Σ ms1 x8 unit (fun _ _ => True) (fun mo _ => effF mo) (fun mo _ => mdlF mo) (fun _ => [])
           (fun mm _ => stepF mm) Hsvc Hnsil Hbl); [|exact Hnx].
  intros ms mo HG. destruct (Hcfg ms mo HG) as [Hst|(Hchar & Hav & Hvm & Hio & Hstep & HMRs)]; [left; exact Hst| right].
  pose proof HG as (Hmc & _). pose proof Hmc as (_ & _ & Hh & _).
  split; [intros [] _; apply Hchar; reflexivity|].
  split; [intros e m' ev Hsp _; apply Hchar in Hsp; apply Ok_inj in Hsp as (-> & -> & ->); exists tt; auto|].
  split; [intros e m' ev Hsp; apply Hchar in Hsp; apply Ok_inj in Hsp as (_ & -> & _);
          destruct Hvm as (_ & _ & _ & Hx & _); rewrite Hx; exact Hh|].
  split; [intros Hsp; apply Hchar in Hsp; discriminate Hsp|].
  split; [intros [] _; exact Hav|].
  split; [intros [] _; exact (unique_not_spurious _ _ _ _ _ _ Hchar)|].
  split; [intros [] _; exact Hvm|].
  split; [intros [] _; exact Hio|].
  split.
  - intros mm HMR rsp mo' evs. rewrite (Hstep mm HMR).
    split; [intros (-> & -> & ->); exists tt; auto| intros ([] & _ & -> & -> & ->); auto].
  - intros mm [] HMR _. exact (HMRs mm HMR).
Qed.

(** the instance's node relation and exit relation at the I/O nodes (true of A4's nstep_ok and Lib/Nodes' nexit) *)
Hypothesis H_close : forall fd mo rsp mo' evs, step (NClose fd) mo rsp mo' evs <-> nstep_rt (NClose fd) mo rsp mo' evs.
Hypothesis H_noexit : forall n mo code mo', match n with NExit _ => False | _ => True end -> ~ nexit n mo code mo'.

Lemma fd_remove_keep12 : forall fds fd, 3 <= fd < 2^32 -> forall k, (k = 1 \/ k = 2) ->
  fd_lookup (fd_remove fds (Z_to_bv 64 fd)) (Z_to_bv 64 k) = fd_lookup fds (Z_to_bv 64 k).
Proof.
  intros fds fd Hfd k Hk. rewrite fd_lookup_remove.
  destruct (bv_eqb (Z_to_bv 64 fd) (Z_to_bv 64 k)) eqn:E; [|reflexivity]. exfalso.
  apply bv_eqb_eq in E. apply (f_equal bv_unsigned) in E. rewrite !unsigned_lit in E by lia. lia.
Qed.

(** CLOSE at the trap: one answer, 0 or EBADF by the fd table *)
Definition close_eff (fd : Z) (mo : Model) : SyscallEffect :=
  match fd_lookup (m_fds mo) (Z_to_bv 64 fd) with
  | Some _ => mkEffect (Z_to_bv 64 0) [] []
  | None => mkEffect (errno_ret EBADF) [] []
  end.
Definition close_mdl (fd : Z) (mo : Model) : Model :=
  match fd_lookup (m_fds mo) (Z_to_bv 64 fd) with
  | Some _ => with_fds (fd_remove (m_fds mo) (Z_to_bv 64 fd)) mo
  | None => mo
  end.

Lemma JM_node_close : forall {A} (dec : resp -> option A) fd s Σ ms1, at_node asegs (NClose fd) ms1 ->
  JMs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys (NClose fd) dec) s
    (fun a s' Σ' ms' => Σ' = Σ /\ s' = s /\ exists rsp, dec rsp = Some a /\ ms' = nret ms1 rsp) Σ ms1.
Proof using ARTM_ms ARTM_vm MR_mat H_io_ns MR_fdfs MR_wfds H_close H_noexit.
  intros A dec fd s Σ ms1 (Hsvc & Hfd & Ha0).
  apply (JM_node1 (NClose fd) _ s Σ ms1 (Z_to_bv 64 57) (close_eff fd) (close_mdl fd) (close_mdl fd) Hsvc (H_io_ns (NClose fd))
           (fun ms mo _ r _ => blind_lit asegs ms mo r 57%Z ltac:(lia))).
  - intros ms mo HR Hh r. rewrite <- HR, restrict_areg in Ha0.
    rewrite syscall_spec_57 by reflexivity. rewrite in_a0_si, Ha0.
    rewrite fd32_id by (rewrite unsigned_lit; lia).
    unfold close_eff, close_mdl. destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [e|] eqn:Hl.
    + exact (close_outcome _ _ _ _ _ Hl).
    + exact (close_ebadf_outcome _ _ _ _ Hl).
  - intros mo. unfold close_mdl. destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)); [apply vm_same_with_fds| apply vm_same_refl].
  - intros mo. unfold close_eff. destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)); apply io_eff_mkEffect.
  - intros mo. unfold close_eff. destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)); reflexivity.
  - intros mm mo HMR rsp mo' evs. rewrite H_close. cbn [nstep_rt nstep].
    unfold close_eff, close_mdl. rewrite (proj1 (MR_fdfs _ _ HMR)).
    destruct (fd_lookup (m_fds mm) (Z_to_bv 64 fd)); unfold efferr, eff0; rewrite ?strip_mkEffect;
      (split; [intros (-> & _ & -> & ->); repeat split| intros (-> & -> & ->); repeat split; try lia]).
  - intros mm mo HMR. pose proof (MR_fdfs _ _ HMR) as Hs. unfold close_mdl. rewrite (proj1 Hs).
    destruct (fd_lookup (m_fds mm) (Z_to_bv 64 fd)).
    + apply MR_wfds; [exact HMR| |];
        cbn [m_fds with_fds]; rewrite (proj1 Hs); apply fd_remove_keep12; auto.
    + exact HMR.
  - intros mo code mo'. apply H_noexit. exact I.
Qed.

Lemma sbm_fs : forall mm mo, same_but_materialized mm mo -> m_fs mo = m_fs mm.
Proof. unfold same_but_materialized. intros mm mo ->. destruct mm as [fd [maps lazy mat] io fs proc lim tm]. reflexivity. Qed.

Lemma fd_insert_keep12 : forall fds fd e, 3 <= fd < 2^32 -> forall k, (k = 1 \/ k = 2) ->
  fd_lookup (fd_insert fds (Z_to_bv 64 fd) e) (Z_to_bv 64 k) = fd_lookup fds (Z_to_bv 64 k).
Proof.
  intros fds fd e Hfd k Hk. rewrite fd_lookup_insert.
  destruct (bv_eqb (Z_to_bv 64 fd) (Z_to_bv 64 k)) eqn:E; [|reflexivity]. exfalso.
  apply bv_eqb_eq in E. apply (f_equal bv_unsigned) in E. rewrite !unsigned_lit in E by lia. lia.
Qed.

(** READ's one answer at a kernel model, as a function of its fd table and files: the effect and the new fd entry *)
Definition read_ans (fd buf count : Z) (m : Model) : option (SyscallEffect * option FdEntry) :=
  match fd_lookup (m_fds m) (Z_to_bv 64 fd) with
  | None => Some (mkEffect (errno_ret EBADF) [] [], None)
  | Some (FdDir _) => Some (mkEffect (errno_ret EISDIR) [] [], None)
  | Some (FdFile p off) =>
      (*          (lps         ): a read-only file descriptor names its inode; its bytes are the inode's *)
      if rw_pos_einvalb off count then Some (mkEffect (errno_ret EINVAL) [] [], None)
      else let bs := file_read (Fs.fs_ino_data (m_fs m) p) off (Z_to_bv 64 count) in
           Some (mkEffect (len_word bs) (delivered_writes (Z_to_bv 64 buf) bs) [],
                 Some (FdFile p (off + len_word bs)%bv))
  | Some _ => None
  end.

Definition ans_mdl (fd : Z) (e : option FdEntry) (m : Model) : Model :=
  match e with None => m | Some ent => with_fds (fd_insert (m_fds m) (Z_to_bv 64 fd) ent) m end.

Definition read_effF fd buf count (m : Model) : SyscallEffect :=
  match read_ans fd buf count m with Some p => fst p | None => mkEffect (Z_to_bv 64 0) [] [] end.
Definition read_mdlF fd buf count (m : Model) : Model :=
  match read_ans fd buf count m with Some p => ans_mdl fd (snd p) m | None => m end.

Lemma read_ans_sbm : forall fd buf count mm mo, m_fds mo = m_fds mm /\ m_fs mo = m_fs mm ->
  read_ans fd buf count mo = read_ans fd buf count mm.
Proof. intros fd buf count mm mo Hs. unfold read_ans. rewrite (proj1 Hs), (proj2 Hs). reflexivity. Qed.

Lemma read_ans_nstep : forall fd buf count mm rsp mo' evs,
  match read_ans fd buf count mm with
  | Some (eff, e) => nstep (NRead fd buf count) mm rsp mo' evs <-> (rsp = strip eff /\ mo' = ans_mdl fd e mm /\ evs = [])
  | None => ~ nstep (NRead fd buf count) mm rsp mo' evs
  end.
Proof.
  intros fd buf count mm rsp mo' evs. unfold read_ans. cbn [nstep].
  destruct (fd_lookup (m_fds mm) (Z_to_bv 64 fd)) as [ent|]; [destruct ent|];
    try (intros (_ & Hf); exact Hf);
    try (unfold efferr, eff0; cbn [ans_mdl]; rewrite strip_mkEffect;
         split; [intros (-> & -> & ->); auto| intros (-> & -> & ->); auto]; fail).
  destruct (rw_pos_einvalb offset count).
  - unfold efferr, eff0; cbn [ans_mdl]; rewrite strip_mkEffect;
      split; [intros (-> & -> & ->); auto| intros (-> & -> & ->); auto].
  - cbn [ans_mdl]. rewrite strip_mkEffect.
    split; [intros (-> & -> & ->); auto| intros (-> & -> & ->); auto].
Qed.

Lemma read_ans_io : forall fd buf count m eff e, read_ans fd buf count m = Some (eff, e) -> io_eff eff.
Proof.
  intros fd buf count m eff e Ea. unfold read_ans in Ea.
  destruct (fd_lookup (m_fds m) (Z_to_bv 64 fd)) as [ent|]; [destruct ent|]; try discriminate Ea;
    try (injection Ea as <- _; apply io_eff_mkEffect).
  destruct (rw_pos_einvalb offset count); [injection Ea as <- _; apply io_eff_mkEffect|].
  injection Ea as <- _. apply io_eff_mkEffect.
Qed.

Lemma read_ans_spec : forall ms mo fd buf count eff e,
  ms_svc_pending ms = Some (Z_to_bv 64 63) -> 3 <= fd < 2^32 -> areg ms 10 = Z_to_bv 64 fd ->
  areg ms 11 = Z_to_bv 64 buf -> areg ms 12 = Z_to_bv 64 count -> 0 < count <= 0x7ffff000 ->
  buf + count <= 0x800000000000 -> wr_at asegs (ms_mem ms) buf count ->
  read_ans fd buf count mo = Some (eff, e) ->
  forall r, syscall_spec (sys_input asegs ms (Z_to_bv 64 63)) mo r <-> r = Ok eff (ans_mdl fd e mo) [].
Proof.
  intros ms mo fd buf count eff e Hsvc Hfd Ha0 Ha1 Ha2 Hcnt Hbuf Wf Ea r.
  pose proof Wf as (Hb0 & _ & _).
  rewrite syscall_spec_63 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, Ha0, Ha1, Ha2.
  rewrite fd32_id by (rewrite unsigned_lit; lia).
  assert (Hacc : access_okb (Z_to_bv 64 buf) (bv_unsigned (Z_to_bv 64 count)) = true)
    by (apply access_okb_wr; unfold TASK_SIZE; lia).
  unfold read_ans in Ea. destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [ent|] eqn:Hl; [destruct ent|];
    try discriminate Ea.
  - destruct (rw_pos_einvalb offset count) eqn:Hpos.
    + injection Ea as <- <-. cbn [ans_mdl].
      apply (read_file_einval_outcome _ _ _ _ _ _ i offset Hl Hacc). rewrite unsigned_lit by lia. exact Hpos.
    + set (data := Fs.fs_ino_data (m_fs mo) i) in *.
      assert (Hfs : Fs.fs_ino_data (m_fs mo) i = data) by reflexivity.
      injection Ea as <- <-. cbn [ans_mdl].
      assert (Hlen : Z.of_nat (length (file_read data offset (Z_to_bv 64 count))) <= count).
      { rewrite file_read_unguarded, length_firstn. unfold word_to_nat. rewrite unsigned_lit by lia. lia. }
      destruct (wr_at_read_bytes_map asegs ms buf count (len_word (file_read data offset (Z_to_bv 64 count))) Wf)
        as [w Hw].
      { unfold len_word. rewrite unsigned_lit; lia. }
      assert (Hcl : Z_to_bv 64 (rw_count_clamp (Z_to_bv 64 count)) = Z_to_bv 64 count).
      { rewrite rw_count_clamp_small by (unfold MAX_RW_COUNT; rewrite unsigned_lit; lia). apply Z_to_bv_bv_unsigned. }
      assert (Hpos' : rw_pos_einvalb offset (bv_unsigned (Z_to_bv 64 count)) = false)
        by (rewrite unsigned_lit by lia; exact Hpos).
      pose proof (read_file_outcome (Z_to_bv 64 fd) (Z_to_bv 64 buf) (Z_to_bv 64 count) (sys_input asegs ms (Z_to_bv 64 63))
                    mo r i offset data w Hl Hacc Hpos' Hfs) as R.
      rewrite Hcl in R. apply R. rewrite in_wmem_si. exact Hw.
  - injection Ea as <- <-. cbn [ans_mdl]. exact (read_dir_outcome _ _ _ _ _ _ _ Hl Hacc).
  - injection Ea as <- <-. cbn [ans_mdl]. exact (read_ebadf_outcome _ _ _ _ _ _ Hl).
Qed.

Lemma read_ans_avoid : forall (H : word -> bool) fd buf count m eff e,
  0 <= buf -> buf + count <= 0x800000000000 -> 0 < count ->
  (forall i, 0 <= i < count -> H (wa (buf + i)) = false) ->
  read_ans fd buf count m = Some (eff, e) -> ranges_avoid H (syscall_effect_accesses eff).
Proof.
  intros H fd buf count m eff e Hb0 Hbuf Hcnt Hvis Ea. unfold read_ans in Ea.
  destruct (fd_lookup (m_fds m) (Z_to_bv 64 fd)) as [ent|]; [destruct ent|]; try discriminate Ea;
    try (injection Ea as <- _; apply ranges_avoid_nil'; fail).
  destruct (rw_pos_einvalb offset count); [injection Ea as <- _; apply ranges_avoid_nil'|].
  set (data := Fs.fs_ino_data (m_fs m) i) in *. injection Ea as <- _.
  assert (Hlen : Z.of_nat (length (file_read data offset (Z_to_bv 64 count))) <= count).
  { rewrite file_read_unguarded, length_firstn. unfold word_to_nat. rewrite unsigned_lit by lia. lia. }
  unfold syscall_effect_accesses. cbn [eff_copyins eff_writes app].
  destruct (file_read data offset (Z_to_bv 64 count)) as [|b bs'] eqn:Ebs;
    cbn [delivered_writes write_accesses]; [apply ranges_avoid_nil'|].
  apply ranges_avoid_cons; [|apply ranges_avoid_nil'].
  apply (range_avoids_of_visible H buf (length (b :: bs'))); [lia| lia|].
  intros j Hj. apply Hvis. lia.
Qed.

Hypothesis H_read : forall fd buf count mo rsp mo' evs,
  step (NRead fd buf count) mo rsp mo' evs <-> nstep_rt (NRead fd buf count) mo rsp mo' evs.

(** READ at the trap: one answer by the fd entry, or none (the model has none) *)
Lemma JM_node_read : forall {A} (dec : resp -> option A) fd buf count s Σ ms1, at_node asegs (NRead fd buf count) ms1 ->
  JMs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys (NRead fd buf count) dec) s
    (fun a s' Σ' ms' => Σ' = Σ /\ s' = s /\ exists rsp, dec rsp = Some a /\ ms' = nret ms1 rsp) Σ ms1.
Proof using ARTM_ms ARTM_vm MR_mat H_io_ns MR_fdfs MR_wfds H_noexit H_read.
  intros A dec fd buf count s Σ ms1 Hat. pose proof Hat as (Hsvc & Hfd & Ha0 & Ha1 & Ha2 & Hcnt & Hbuf & W).
  apply (JM_node1s (NRead fd buf count) dec s Σ ms1 (Z_to_bv 64 63) (read_effF fd buf count) (read_mdlF fd buf count)
           (read_mdlF fd buf count) Hsvc (H_io_ns (NRead fd buf count))
           (fun ms mo _ r _ => blind_lit asegs ms mo r 63%Z ltac:(lia))); [| intros mo code mo'; apply H_noexit; exact I].
  intros ms mo HG. pose proof HG as HG0. unfold GH, ASTA in HG0. destruct HG0 as (Hmc & HPm & _ & _).
  cbn [cfg_ms cfg_model] in HPm.
  pose proof (AST_off asegs SEGTOP_A asegs_below _ _ _ _ HG) as HH. cbn [cfg_model] in HH.
  set (H := HID (rt_allow RT Σ) mo) in *.
  assert (Hsvc' : ms_svc_pending ms = Some (Z_to_bv 64 63)) by (rewrite <- (restrict_svc H ms), <- HPm; exact Hsvc).
  assert (Ha0' : areg ms 10 = Z_to_bv 64 fd) by (rewrite <- (restrict_areg H ms 10), <- HPm; exact Ha0).
  assert (Ha1' : areg ms 11 = Z_to_bv 64 buf) by (rewrite <- (restrict_areg H ms 11), <- HPm; exact Ha1).
  assert (Ha2' : areg ms 12 = Z_to_bv 64 count) by (rewrite <- (restrict_areg H ms 12), <- HPm; exact Ha2).
  assert (W' : wr_at asegs (mrestrict H (ms_mem ms)) buf count) by (rewrite <- restrict_mem, <- HPm; exact W).
  destruct (wr_at_restrict asegs H HH _ _ _ W') as [Wf Hvis]. pose proof Wf as (Hb0 & _ & _).
  destruct (read_ans fd buf count mo) as [[eff e]|] eqn:Ea.
  - right.
    assert (EF : read_effF fd buf count mo = eff) by (unfold read_effF; rewrite Ea; reflexivity).
    assert (EM : read_mdlF fd buf count mo = ans_mdl fd e mo) by (unfold read_mdlF; rewrite Ea; reflexivity).
    rewrite EF, EM.
    split; [exact (read_ans_spec ms mo fd buf count eff e Hsvc' Hfd Ha0' Ha1' Ha2' Hcnt Hbuf Wf Ea)|].
    split; [exact (read_ans_avoid H fd buf count mo eff e Hb0 Hbuf (proj1 Hcnt) Hvis Ea)|].
    split; [destruct e; cbn [ans_mdl]; [apply vm_same_with_fds| apply vm_same_refl]|].
    split; [exact (read_ans_io fd buf count mo eff e Ea)|].
    split.
    + intros mm HMR rsp mo' evs. rewrite H_read. cbn [nstep_rt].
      pose proof (read_ans_nstep fd buf count mm rsp mo' evs) as N.
      rewrite <- (read_ans_sbm fd buf count mm mo (MR_fdfs _ _ HMR)), Ea in N.
      unfold read_mdlF. rewrite <- (read_ans_sbm fd buf count mm mo (MR_fdfs _ _ HMR)), Ea. exact N.
    + intros mm HMR. pose proof (MR_fdfs _ _ HMR) as Hs. unfold read_mdlF.
      rewrite <- (read_ans_sbm fd buf count mm mo Hs), Ea. cbn [snd].
      destruct e as [ent|]; cbn [ans_mdl]; [|exact HMR].
      rewrite (proj1 Hs).
      apply MR_wfds; [exact HMR| |];
        cbn [m_fds with_fds]; rewrite (proj1 Hs); apply fd_insert_keep12; auto.
  - left. intros mm HMR rsp mo' ev Hst. rewrite H_read in Hst. cbn [nstep_rt] in Hst.
    pose proof (read_ans_nstep fd buf count mm rsp mo' ev) as N.
    rewrite <- (read_ans_sbm fd buf count mm mo (MR_fdfs _ _ HMR)), Ea in N. exact (N Hst).
Qed.

(** OPEN (        , CALL C; lps         , the v6 driver): the node NOpenR, the driver main's read-only openat
    (Spec/Driver, W5P/P/Driver_rt).  The v5 NOpen section is gone: the v6 driver does not open by NOpen.
    Kernel side: Lib/NodesA's read-only open kit (open_char, open_spec_copyins, open_eff_avoids), copied here at an
    [open_at0] state (NodesA's [open_at] less its ".." conjunct, which no lemma of the kit reads), suffix _j.
    Model side: the model opens only where the open is safe ([open_guard]: a free descriptor and a modeled
    resolution), hypothesis [H_openR].  The free descriptor cannot be a fact of MR: MR is kept by every answer, and
    each open fills one of the table's 4096 slots. *)
Definition open_at0 (path : list byte) (ms : machine_state) : Prop :=
  ms_svc_pending ms = Some (Z_to_bv 64 56) /\ areg ms 10 = Z_to_bv 64 (-100) /\
  Z.ldiff (bv_unsigned (areg ms 12)) open_ignored_flags = 0 /\ ~ In (Z_to_bv 8 0) path /\
  path_has_slash path = false /\
  ms_rom ms = seg_rom asegs /\ bytes_at asegs (ms_mem ms) (bv_unsigned (areg ms 11)) (path ++ [Z_to_bv 8 0]).

Lemma open_reads_avoid_j : forall (H : word -> bool) ms path,
  open_at0 path ms ->
  (forall i, (i < length (path ++ [Z_to_bv 8 0]))%nat -> H (wa (bv_unsigned (areg ms 11) + Z.of_nat i)) = false) ->
  ranges_avoid H (open_reads (sys_input asegs ms (Z_to_bv 64 56)) (areg ms 11)).
Proof.
  intros H ms path (Hsvc & Ha0 & Hfl & Hnz & Hsl & Hrom & Hp) Hvis. unfold open_reads.
  apply ranges_avoid_cons; [|apply ranges_avoid_nil'].
  pose proof (bytes_at_in _ _ _ _ Hrom Hp) as Hin.
  pose proof (cstr_access_len_le path (in_mem (sys_input asegs ms (Z_to_bv 64 56))) (bv_unsigned (areg ms 11)) path_max Hin Hnz) as Hle.
  pose proof Hp as (Hb0 & Hb1 & _). rewrite length_app in Hb1. cbn [length] in Hb1.
  rewrite <- (wa_unsigned_id (areg ms 11)).
  apply (range_avoids_of_visible H _ _); [lia| lia|]. intros k Hk. apply Hvis. rewrite length_app. cbn [length]. lia.
Qed.

Lemma open_at_cstr_j : forall ms path, open_at0 path ms ->
  bv_unsigned (areg ms 11) + Z.of_nat (length path) < TASK_SIZE ->
  (path = [] /\ read_cstr (in_mem (sys_input asegs ms (Z_to_bv 64 56))) (areg ms 11) = CstrOk [])
  \/ ((path_max <= length path)%nat /\ read_cstr (in_mem (sys_input asegs ms (Z_to_bv 64 56))) (areg ms 11) = CstrTooLong)
  \/ (path <> [] /\ (length path < path_max)%nat
      /\ read_cstr (in_mem (sys_input asegs ms (Z_to_bv 64 56))) (areg ms 11) = CstrOk path).
Proof.
  intros ms path (Hsvc & Ha0 & Hfl & Hnz & Hsl & Hrom & Hp) Hts.
  pose proof (bytes_at_in _ _ _ _ Hrom Hp) as Hin.
  change (in_mem (sys_input asegs ms (Z_to_bv 64 56))) with (ms_read_byte ms).
  rewrite <- (wa_unsigned_id (areg ms 11)). unfold read_cstr.
  destruct (Nat.leb_spec0 path_max (length path)) as [Hlong|Hshort].
  - right; left. split; [exact Hlong|].
    apply (read_cstr_aux_toolong_bytes_in path_max path); [exact Hlong| exact Hnz | intros _; lia |].
    apply bytes_in_app in Hin as [Hin _]. exact Hin.
  - assert (Hc : read_cstr_aux (ms_read_byte ms) (wa (bv_unsigned (areg ms 11))) path_max = CstrOk path).
    { apply (read_cstr_aux_bytes_in path path_max); [lia|exact Hnz|exact Hts|exact Hin]. }
    rewrite Hc. destruct path as [|b q].
    + left. split; reflexivity.
    + right; right. split; [discriminate|]. split; [lia| reflexivity].
Qed.

(** THE READ-ONLY OPEN at an [open_at0] state, on any name, with a free descriptor. *)
Lemma open_char_j : forall ms mo path,
  open_at0 path ms ->
  bv_unsigned (areg ms 11) + Z.of_nat (length path) < TASK_SIZE ->
  (path <> [] -> (length path < path_max)%nat -> lowest_fd_none (m_fds mo) = false /\ res_modeled (RelSpecF.ores_of 0 mo path)) ->
  let i := sys_input asegs ms (Z_to_bv 64 56) in
  ~ syscall_spec i mo Unmodeled /\
  (forall eff mo' evs, syscall_spec i mo (Ok eff mo' evs) -> evs = [] /\ orel0x path mo (with_copyins [] eff) mo') /\
  (forall rsp mo', orel0x path mo rsp mo' -> exists eff, with_copyins [] eff = rsp /\ syscall_spec i mo (Ok eff mo' [])).
Proof.
  intros ms mo path Hat Hts Hmd. cbv zeta.
  pose proof Hat as (Hsvc & Ha0 & Hfl & Hnz & Hsl & Hrom & Hp).
  assert (Hsp : forall o, syscall_spec (sys_input asegs ms (Z_to_bv 64 56)) mo o <->
                  openat_spec AT_FDCWD32 (areg ms 11) (areg ms 12) (sys_input asegs ms (Z_to_bv 64 56)) mo o).
  { intros o. rewrite syscall_spec_56 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, Ha0.
    rewrite AT_FDCWD32_eq. reflexivity. }
  destruct (open_at_cstr_j ms path Hat Hts) as [(-> & Hc) | [(Hl & Hc) | (Hne & Hl & Hc)]].
  - assert (Hsh : (read_cstr (in_mem (sys_input asegs ms (Z_to_bv 64 56))) (areg ms 11) = CstrTooLong /\ ENOENT = ENAMETOOLONG)
                  \/ (read_cstr (in_mem (sys_input asegs ms (Z_to_bv 64 56))) (areg ms 11) = CstrOk [] /\ ENOENT = ENOENT))
      by (right; split; [exact Hc| reflexivity]).
    split; [|split].
    + intros H. apply Hsp in H. exact (openat_short_modeled _ _ _ _ _ _ Hfl Hsh H).
    + intros eff mo' evs H. apply Hsp in H. exact (openat_short_sound _ _ _ _ _ _ Hfl Hsh eff mo' evs H).
    + intros rsp mo' Hr. destruct (openat_short_complete AT_FDCWD32 _ _ _ _ _ Hfl Hsh rsp mo' Hr) as (eff & E & H).
      exists eff. split; [exact E| apply Hsp; exact H].
  - assert (Hsh : (read_cstr (in_mem (sys_input asegs ms (Z_to_bv 64 56))) (areg ms 11) = CstrTooLong
                   /\ ENAMETOOLONG = ENAMETOOLONG)
                  \/ (read_cstr (in_mem (sys_input asegs ms (Z_to_bv 64 56))) (areg ms 11) = CstrOk []
                      /\ ENAMETOOLONG = ENOENT))
      by (left; split; [exact Hc| reflexivity]).
    assert (Eo : forall rsp mo', orel0x path mo rsp mo' <-> oshort ENAMETOOLONG mo rsp mo').
    { intros rsp mo'. unfold orel0x.
      replace (path_max <=? length path)%nat with true by (symmetry; apply Nat.leb_le; exact Hl). reflexivity. }
    split; [|split].
    + intros H. apply Hsp in H. exact (openat_short_modeled _ _ _ _ _ _ Hfl Hsh H).
    + intros eff mo' evs H. apply Hsp in H. rewrite Eo. exact (openat_short_sound _ _ _ _ _ _ Hfl Hsh eff mo' evs H).
    + intros rsp mo' Hr. apply Eo in Hr. destruct (openat_short_complete AT_FDCWD32 _ _ _ _ _ Hfl Hsh rsp mo' Hr) as (eff & E & H).
      exists eff. split; [exact E| apply Hsp; exact H].
  - pose proof (proc_self_fd_noslash path Hsl) as Hpfd. destruct (Hmd Hne Hl) as [Hfree Hmd'].
    split; [|split].
    + intros H. apply Hsp in H.
      exact (openat_o_modeled _ _ _ _ _ path 0 eq_refl Hfl eq_refl Hc Hne Hpfd Hfree Hmd' H).
    + intros eff mo' evs H. apply Hsp in H. rewrite (orel0x_plain path mo _ _ Hne Hl).
      exact (openat_o_sound _ _ _ _ _ path 0 eq_refl Hfl eq_refl Hc Hne Hpfd Hfree eff mo' evs H).
    + intros rsp mo' Hr. apply (orel0x_plain path mo _ _ Hne Hl) in Hr.
      destruct (openat_o_complete _ _ _ _ _ path 0 eq_refl Hfl eq_refl Hc Hne Hpfd Hfree rsp mo' Hmd' Hr) as (eff & E & H).
      exists eff. split; [exact E| apply Hsp; exact H].
Qed.

(** The copy-in ledger of every answer: the name read ([open_reads]), or one of getname_flags' allocation reads. *)
Lemma open_spec_copyins_j : forall ms mo path eff mo' evs,
  open_at0 path ms -> bv_unsigned (areg ms 11) + Z.of_nat (length path) < TASK_SIZE ->
  (path <> [] -> (length path < path_max)%nat -> lowest_fd_none (m_fds mo) = false) ->
  syscall_spec (sys_input asegs ms (Z_to_bv 64 56)) mo (Ok eff mo' evs) ->
  eff_copyins eff = open_reads (sys_input asegs ms (Z_to_bv 64 56)) (areg ms 11)
  \/ In (eff_copyins eff) (Namei.getname_alloc_reads [] (in_mem (sys_input asegs ms (Z_to_bv 64 56))) (areg ms 11)).
Proof.
  intros ms mo path eff mo' evs Hat Hts Hfree H.
  pose proof Hat as (Hsvc & Ha0 & Hfl & Hnz & Hsl & Hrom & Hp).
  rewrite syscall_spec_56 in H by reflexivity.
  rewrite in_a0_si, in_a1_si, in_a2_si, Ha0, AT_FDCWD32_eq in H.
  unfold openat_spec in H. apply bind_input_iff in H. cbv beta in H. unfold Namei.getname_refusals in H.
  destruct H as [H | (_ & reads & e & Hr & _ & Ho & _)].
  - apply record_copyins_iff in H. destruct H as (ce & Hc & ->). left.
    cbn [eff_copyins with_copyins].
    assert (Hce : eff_copyins ce = []).
    { destruct (open_at_cstr_j ms path Hat Hts) as [(-> & Hs) | [(Hl & Hs) | (Hne & Hl & Hs)]].
      - apply (proj1 (osh_core_iff AT_FDCWD32 _ _ _ _ ENOENT Hfl (or_intror (conj Hs eq_refl)) _)) in Hc.
        injection Hc as -> _ _. reflexivity.
      - apply (proj1 (osh_core_iff AT_FDCWD32 _ _ _ _ ENAMETOOLONG Hfl (or_introl (conj Hs eq_refl)) _)) in Hc.
        injection Hc as -> _ _. reflexivity.
      - pose proof (proc_self_fd_noslash path Hsl) as Hpfd.
        apply (proj1 (o_core_iff AT_FDCWD32 _ _ _ _ path 0 Hfl eq_refl Hs Hne Hpfd (Hfree Hne Hl) _)) in Hc.
        destruct Hc as [Hb | (_ & es & e & _ & _ & Ho & _)].
        + apply (proj1 (obody_iff _ _ _ _ _ path 0 eq_refl Hfl eq_refl Hs Hne Hpfd _)) in Hb.
          exact (read_arm_noci _ _ _ _ _ _ Hb).
        + injection Ho as -> _ _. reflexivity. }
    rewrite Hce, app_nil_r. reflexivity.
  - injection Ho as -> _ _. right. exact Hr.
Qed.

(** getname_flags re-copies only a name of EMBEDDED_NAME_MAX bytes or more. *)
Lemma recopies_long_j : forall ms path, open_at0 path ms ->
  bv_unsigned (areg ms 11) + Z.of_nat (length path) < TASK_SIZE ->
  Namei.getname_recopies (in_mem (sys_input asegs ms (Z_to_bv 64 56))) (areg ms 11) = true ->
  (Namei.embedded_name_max <= length path)%nat.
Proof.
  intros ms path (Hsvc & Ha0 & Hfl & Hnz & Hsl & Hrom & Hp) Hts Er.
  destruct (Nat.le_gt_cases Namei.embedded_name_max (length path)) as [Hle|Hgt]; [exact Hle|]. exfalso.
  pose proof (bytes_at_in _ _ _ _ Hrom Hp) as Hb.
  assert (Ec : read_cstr_aux (in_mem (sys_input asegs ms (Z_to_bv 64 56))) (areg ms 11) Namei.embedded_name_max = CstrOk path).
  { rewrite <- (wa_unsigned_id (areg ms 11)).
    apply (read_cstr_aux_bytes_in path Namei.embedded_name_max); [exact Hgt| exact Hnz| exact Hts| exact Hb]. }
  (* the rewrite stays in the goal: [rewrite Ec in Er] cost the kernel 25 s at Qed *)
  revert Er. unfold Namei.getname_recopies. rewrite Ec. intros Er. exact (Bool.diff_false_true Er).
Qed.

Lemma getname_reads_avoid_j : forall (H : word -> bool) ms path reads,
  open_at0 path ms -> bv_unsigned (areg ms 11) + Z.of_nat (length path) < TASK_SIZE ->
  (forall i, (i < length (path ++ [Z_to_bv 8 0]))%nat -> H (wa (bv_unsigned (areg ms 11) + Z.of_nat i)) = false) ->
  In reads (Namei.getname_alloc_reads [] (in_mem (sys_input asegs ms (Z_to_bv 64 56))) (areg ms 11)) ->
  ranges_avoid H reads.
Proof.
  intros H ms path reads Hat Hts Hvis Hin.
  unfold Namei.getname_alloc_reads in Hin. destruct (Namei.getname_recopies _ _) eqn:Er.
  - destruct Hin as [<- | [<- | []]]; [apply ranges_avoid_nil'|].
    pose proof (recopies_long_j ms path Hat Hts Er) as Hlong.
    pose proof Hat as (_ & _ & _ & _ & _ & _ & Hp).
    pose proof Hp as (Hb0 & Hb1 & _). rewrite length_app in Hb1. cbn [length] in Hb1.
    apply ranges_avoid_cons; [|apply ranges_avoid_nil'].
    rewrite <- (wa_unsigned_id (areg ms 11)).
    apply (range_avoids_of_visible H _ _); [lia| lia|]. intros k Hk. apply Hvis. rewrite length_app. cbn [length]. lia.
  - destruct Hin as [<- | []]. apply ranges_avoid_nil'.
Qed.

Lemma open_eff_avoids_j : forall (H : word -> bool) ms mo path eff mo' evs,
  open_at0 path ms -> bv_unsigned (areg ms 11) + Z.of_nat (length path) < TASK_SIZE ->
  (path <> [] -> (length path < path_max)%nat -> lowest_fd_none (m_fds mo) = false) ->
  (forall i, (i < length (path ++ [Z_to_bv 8 0]))%nat -> H (wa (bv_unsigned (areg ms 11) + Z.of_nat i)) = false) ->
  syscall_spec (sys_input asegs ms (Z_to_bv 64 56)) mo (Ok eff mo' evs) -> eff_writes eff = [] ->
  ranges_avoid H (syscall_effect_accesses eff).
Proof.
  intros H ms mo path eff mo' evs Hat Hts Hfree Hvis Hs Hw.
  unfold syscall_effect_accesses. rewrite Hw. cbn [write_accesses]. rewrite app_nil_r.
  destruct (open_spec_copyins_j ms mo path eff mo' evs Hat Hts Hfree Hs) as [E | Hin].
  - rewrite E. exact (open_reads_avoid_j H ms path Hat Hvis).
  - exact (getname_reads_avoid_j H ms path _ Hat Hts Hvis Hin).
Qed.

(** the safety of the read-only open at a model is Lib/Nodes' [nsafe (NOpenR path)] (   ): one of the two short names,
    or a nonempty short name with no /proc/self/fd form, a modeled resolution and a free descriptor; decidable *)
Lemma nsafe_openR_dec : forall path m, nsafe (NOpenR path) m \/ ~ nsafe (NOpenR path) m.
Proof.
  intros path m. cbn [nsafe].
  destruct (orel0x_cases path) as [(Hne & Hl) | Hs]; [| left; left; exact Hs].
  assert (Hns : ~ (path = [] \/ (path_max <= length path)%nat)) by (intros [E|E]; [exact (Hne E)| lia]).
  destruct (proc_self_fd path) eqn:Ep; [right; intros [X|(_ & _ & X & _)]; [exact (Hns X)| discriminate X]|].
  destruct (lowest_fd_none (m_fds m)) eqn:Ef; [right; intros [X|(_ & _ & _ & _ & X)]; [exact (Hns X)| discriminate X]|].
  destruct (RelSpecF.ores_of 0 m path) as [k e| | | | | |] eqn:Er;
    first [ left; right; split; [exact Hne|]; split; [exact Hl|]; split; [reflexivity|]; split; [exact I| reflexivity]
          | right; intros [X|(_ & _ & _ & X & _)]; [exact (Hns X)| exact X] ].
Qed.

Lemma nstep_openR : forall path m rsp m' evs, nstep_rt (NOpenR path) m rsp m' evs <-> evs = [] /\ orel0x path m rsp m'.
Proof. intros. reflexivity. Qed.

Lemma open_free : forall m, lowest_fd_none (m_fds m) = false -> fd_lookup (m_fds m) (alloc_fd (m_fds m)) = None.
Proof.
  intros m Hf. unfold lowest_fd_none in Hf.
  destruct (fd_lookup (m_fds m) (alloc_fd (m_fds m))); [discriminate Hf| reflexivity].
Qed.

Lemma open_mdl_neq : forall ent m, fd_lookup (m_fds m) (alloc_fd (m_fds m)) = None -> open_mdl ent m <> m.
Proof.
  intros ent m Hf E. apply (f_equal (fun x => fd_lookup (m_fds x) (alloc_fd (m_fds m)))) in E.
  cbv beta in E. rewrite open_mdl_fds, fd_lookup_insert, bv_eqb_refl, Hf in E. cbv beta iota in E. discriminate E.
Qed.

Lemma open_mdl_inj : forall ent ent' m, open_mdl ent m = open_mdl ent' m -> ent = ent'.
Proof.
  intros ent ent' m E. apply (f_equal (fun x => fd_lookup (m_fds x) (alloc_fd (m_fds m)))) in E.
  cbv beta in E. rewrite !open_mdl_fds, !fd_lookup_insert, bv_eqb_refl in E. cbv beta iota in E.
  injection E as E1. exact E1.
Qed.

(** the open relation reads its model only through the fd table, the files and the cwd: an answer at [a] is the same
    answer at [b] (a fd-table-free effect), the model kept on both sides or bound to the resolution's entry on both *)
Lemma orel0x_tr : forall path a b rsp a',
  m_fds a = m_fds b -> m_fs a = m_fs b -> m_cwd a = m_cwd b -> orel0x path a rsp a' ->
  (exists r, rsp = mkEffect r [] []) /\
  ((a' = a /\ orel0x path b rsp b)
   \/ (exists ent, open_ent path (m_cwd a) (m_fs a) = Some ent /\ fd_lookup (m_fds a) (alloc_fd (m_fds a)) = None
                   /\ a' = open_mdl ent a /\ orel0x path b rsp (open_mdl ent b))).
Proof.
  intros path a b rsp a' Ef Efs Ec H.
  assert (Eo : RelSpecF.oerrs 0 a path = RelSpecF.oerrs 0 b path)
    by (unfold RelSpecF.oerrs; rewrite Efs, Ec; reflexivity).
  assert (Er : RelSpecF.ores_of 0 a path = RelSpecF.ores_of 0 b path)
    by (unfold RelSpecF.ores_of; rewrite Efs, Ec; reflexivity).
  destruct (orel0x_cases path) as [(Hne & Hl) | Hs].
  2:{ destruct (orel0x_short path a rsp a' Hs H) as [-> (e & -> & _)].
      split; [exists (errno_ret e); reflexivity|]. left. split; [reflexivity|].
      unfold orel0x in H |- *. destruct (path_max <=? length path)%nat eqn:Ep.
      - destruct H as [Hr _]. split; [exact Hr| reflexivity].
      - destruct path as [|c q].
        + destruct H as [Hr _]. split; [exact Hr| reflexivity].
        + exfalso. apply Nat.leb_gt in Ep. destruct Hs as [Hs|Hs]; [discriminate Hs| lia]. }
  apply (orel0x_plain path a _ _ Hne Hl) in H.
  destruct H as [(e & He & -> & ->) | H].
  { split; [exists (errno_ret e); reflexivity|]. left. split; [reflexivity|].
    apply (orel0x_plain path b _ _ Hne Hl). left. exists e. rewrite <- Eo. auto. }
  change (resolved_rel a (RelSpecF.ores_of 0 a path) rsp a') in H.
  assert (Eoe : open_ent path (m_cwd a) (m_fs a) =
                match RelSpecF.ores_of 0 a path with
                | Fs.RFound k Fs.EDir => Some (FdDir k)
                | Fs.RFound _ (Fs.EFile ino) => Some (FdFile ino (Z_to_bv 64 0))
                | Fs.RFound _ (Fs.EDev Fs.DevNull) => Some (FdDevNull true false)
                | Fs.RFound _ (Fs.EDev Fs.DevUrandom) => Some (FdUrandom true false)
                | _ => None
                end).
  { rewrite open_ent_ores. replace (path_max <=? length path)%nat with false by (symmetry; apply Nat.leb_gt; exact Hl).
    destruct path as [|c q]; [congruence| reflexivity]. }
  assert (Hb : forall rsp' b', resolved_rel b (RelSpecF.ores_of 0 b path) rsp' b' -> orel0x path b rsp' b').
  { intros rsp' b' Hr. apply (orel0x_plain path b _ _ Hne Hl). right. exact Hr. }
  rewrite <- Er in Hb. rewrite Eoe. clear Eoe.
  destruct (RelSpecF.ores_of 0 a path) as [k e| | | | | |]; [destruct e as [ino| |d|lk]; [| |destruct d|] | | | | | |];
    cbn [resolved_rel] in H, Hb |- *; try contradiction.
  all: try (destruct H as [-> ->]; split; [unfold efferr_r; eexists; reflexivity|];
            left; split; [reflexivity| apply Hb; split; reflexivity]; fail).
  all: unfold open_ok_rel in H, Hb; destruct H as [(e & He & -> & ->) | (Hf & -> & ->)];
       [ split; [unfold efferr_r; eexists; reflexivity|]; left; split; [reflexivity| apply Hb; left; exists e; auto]
       | split; [eexists; reflexivity|]; right; eexists; split; [reflexivity|]; split; [exact Hf|];
         split; [reflexivity|]; apply Hb; right; unfold open_mdl; rewrite <- Ef; split; [exact Hf| split; reflexivity] ].
Qed.

Lemma avoid_copyins_mk : forall (H : word -> bool) R r, ranges_avoid H R ->
  ranges_avoid H (syscall_effect_accesses (with_copyins R (mkEffect r [] []))).
Proof. intros H R r HR. unfold syscall_effect_accesses. cbn. rewrite app_nil_r. exact HR. Qed.

Hypothesis MR_std : forall mm mo, MR mm mo ->
  fd_lookup (m_fds mo) (Z_to_bv 64 1) <> None /\ fd_lookup (m_fds mo) (Z_to_bv 64 2) <> None.
(**          (CALL C): MR equates the cwd (MRS: m_fsys equal), and is kept when both sides drop the same stat pin
    (a device's open; MRS: m_proc equal) *)
Hypothesis MR_cwd : forall mm mo, MR mm mo -> m_cwd mo = m_cwd mm.
Hypothesis MR_unpin : forall mm mo n, MR mm mo -> MR (with_fd_unpinned n mm) (with_fd_unpinned n mo).
(**          (CALL C): the model's open is not silent, and the model opens only where the open is safe *)
Hypothesis H_openR_ns : forall path, ~ silent (NOpenR path).
Hypothesis H_openR : forall path mo rsp mo' evs,
  step (NOpenR path) mo rsp mo' evs <-> nsafe (NOpenR path) mo /\ nstep_rt (NOpenR path) mo rsp mo' evs.

Lemma nsafe_openR_MR : forall path mm mo, MR mm mo -> (nsafe (NOpenR path) mm <-> nsafe (NOpenR path) mo).
Proof using MR_fdfs MR_cwd.
  intros path mm mo HMR. destruct (MR_fdfs _ _ HMR) as [Ef Efs]. pose proof (MR_cwd _ _ HMR) as Ec.
  cbn [nsafe]. unfold RelSpecF.ores_of. rewrite Ef, Efs, Ec. reflexivity.
Qed.

Lemma alloc_keep12 : forall fds ent, fd_lookup fds (alloc_fd fds) = None ->
  fd_lookup fds (Z_to_bv 64 1) <> None -> fd_lookup fds (Z_to_bv 64 2) <> None -> forall k, (k = 1 \/ k = 2) ->
  fd_lookup (fd_insert fds (alloc_fd fds) ent) (Z_to_bv 64 k) = fd_lookup fds (Z_to_bv 64 k).
Proof.
  intros fds ent Hfree H1 H2 k Hk. rewrite fd_lookup_insert.
  destruct (bv_eqb (alloc_fd fds) (Z_to_bv 64 k)) eqn:E; [|reflexivity]. exfalso.
  apply bv_eqb_eq in E. rewrite E in Hfree. destruct Hk as [-> | ->]; contradiction.
Qed.

(** OPEN at the trap (NOpenR, a name with no slash): where the open is unsafe ([nsafe],    ) the model takes no step
    (the stuck arm); where it is safe (a free descriptor is asked only for a nonempty short name), every answer of lps (an errno, or the lowest free fd bound to the resolution's entry, a
    device also unpinned) is the model's, at every MR-related model *)
(*            (   ): the openat node's blindness, from the path scan at the node's config *)
Lemma blind_open_gh : forall Σ ms1 path ms mo, at_node asegs (NOpenR path) ms1 ->
  GH RT Σ ms1 (mkCfg ms mo) -> forall r, RomBlind.mext (ms_rom ms) r -> RomBlind.blind asegs ms mo (Z_to_bv 64 56) r.
Proof.
  intros Σ ms1 path ms mo Hat HG r Hr. pose proof Hat as (Hsvc & Ha0 & Hfl & Hnz & Hrom & Hp & Hlo).
  pose proof HG as HG0. unfold GH, ASTA in HG0. destruct HG0 as (Hmc & HPm & _ & _). cbn [cfg_ms cfg_model] in HPm.
  pose proof (AST_off asegs SEGTOP_A asegs_below _ _ _ _ HG) as HH. cbn [cfg_model] in HH.
  set (H := HID (rt_allow RT Σ) mo) in *.
  assert (Hp' : bytes_at asegs (mrestrict H (ms_mem ms)) (bv_unsigned (areg ms 11)) (path ++ [Z_to_bv 8 0])).
  { rewrite <- restrict_mem, <- (restrict_areg H ms 11), <- HPm. exact Hp. }
  destruct (bytes_at_restrict asegs H HH _ _ _ Hp') as [Hpr _].
  assert (Hromr : ms_rom ms = seg_rom asegs) by (rewrite <- Hrom, HPm; reflexivity).
  assert (Hlor : bv_unsigned (areg ms 11) + Z.of_nat (length path) < TASK_SIZE).
  { rewrite <- (restrict_areg H ms 11), <- HPm. unfold TASK_SIZE. lia. }
  pose proof (bytes_at_in _ _ _ _ Hromr Hpr) as Hin.
  assert (Hscan : read_cstr_aux (ms_read_byte ms) (areg ms 11) (S (length path)) = CstrOk path).
  { rewrite <- (wa_unsigned_id (areg ms 11)).
    apply (read_cstr_aux_bytes_in path (S (length path))); [lia|exact Hnz|exact Hlor|exact Hin]. }
  assert (E : bv_unsigned (Z_to_bv 64 56) = 56%Z) by (rewrite unsigned_lit by lia; reflexivity).
  exact (RomBlind.blind_56 asegs ms mo _ r (S (length path)) path E Hr Hscan).
Qed.

Lemma JM_node_open : forall {A} (dec : resp -> option A) path s Σ ms1,
  at_node asegs (NOpenR path) ms1 -> path_has_slash path = false ->
  JMs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys (NOpenR path) dec) s
    (fun a s' Σ' ms' => Σ' = Σ /\ s' = s /\ exists rsp, dec rsp = Some a /\ ms' = nret ms1 rsp) Σ ms1.
Proof using ARTM_ms ARTM_vm MR_mat MR_fdfs MR_wfds MR_std MR_cwd MR_unpin H_noexit H_openR H_openR_ns.
  intros A dec path s Σ ms1 Hat Hsl. pose proof Hat as (Hsvc & Ha0 & Hfl & Hnz & Hrom & Hp & Hlo).
  apply (JM_nodeE (NOpenR path) dec s Σ ms1 (Z_to_bv 64 56) Hsvc (H_openR_ns path)
           (fun ms mo _ HG _ => blind_open_gh Σ ms1 path ms mo Hat HG));
    [| intros mo code mo'; apply H_noexit; exact I].
  intros ms mo mm0 HG HMR0.
  destruct (nsafe_openR_dec path mo) as [Gd | NG].
  2:{ left. intros mm HMR rsp mo' ev Hst. apply H_openR in Hst. apply NG.
      exact (proj1 (nsafe_openR_MR path mm mo HMR) (proj1 Hst)). }
  right.
  pose proof HG as HG0. unfold GH, ASTA in HG0. destruct HG0 as (Hmc & HPm & _ & _). cbn [cfg_ms cfg_model] in HPm.
  pose proof Hmc as (_ & _ & Hh & _).
  pose proof (AST_off asegs SEGTOP_A asegs_below _ _ _ _ HG) as HH. cbn [cfg_model] in HH.
  set (H := HID (rt_allow RT Σ) mo) in *.
  assert (Hp' : bytes_at asegs (mrestrict H (ms_mem ms)) (bv_unsigned (areg ms 11)) (path ++ [Z_to_bv 8 0])).
  { rewrite <- restrict_mem, <- (restrict_areg H ms 11), <- HPm. exact Hp. }
  destruct (bytes_at_restrict asegs H HH _ _ _ Hp') as [Hpr Hvis].
  assert (Hromr : ms_rom ms = seg_rom asegs) by (rewrite <- Hrom, HPm; reflexivity).
  assert (Hlor : bv_unsigned (areg ms 11) + Z.of_nat (length path) < TASK_SIZE).
  { rewrite <- (restrict_areg H ms 11), <- HPm. unfold TASK_SIZE. lia. }
  assert (Hatr : at_node asegs (NOpenR path) ms).
  { cbn [at_node].
    split; [rewrite <- (restrict_svc H ms), <- HPm; exact Hsvc|].
    split; [rewrite <- (restrict_areg H ms 10), <- HPm; exact Ha0|].
    split; [rewrite <- (restrict_areg H ms 12), <- HPm; exact Hfl|].
    split; [exact Hnz|]. split; [exact Hromr|]. split; [exact Hpr|].
    rewrite <- (restrict_areg H ms 11), <- HPm. exact Hlo. }
  assert (Hat0 : open_at0 path ms).
  { destruct Hatr as (X1 & X2 & X3 & X4 & X5 & X6 & _).
    exact (conj X1 (conj X2 (conj X3 (conj X4 (conj Hsl (conj X5 X6)))))). }
  pose proof Gd as Gd0.
  assert (Hlong : path <> [] -> (length path < path_max)%nat ->
                  lowest_fd_none (m_fds mo) = false /\ res_modeled (RelSpecF.ores_of 0 mo path)).
  { intros Hne Hl. cbn [nsafe] in Gd.
    destruct Gd as [[E|E] | (_ & _ & _ & Hm & Hf)]; [exfalso; exact (Hne E)| exfalso; lia| split; [exact Hf| exact Hm]]. }
  assert (Hfree : path <> [] -> (length path < path_max)%nat -> lowest_fd_none (m_fds mo) = false)
    by (intros Hne Hl; exact (proj1 (Hlong Hne Hl))).
  assert (HfrE : forall ent, open_ent path (m_cwd mo) (m_fs mo) = Some ent ->
                 fd_lookup (m_fds mo) (alloc_fd (m_fds mo)) = None).
  { intros ent Hoe. destruct (open_ent_some path mo ent Hoe) as (Hne & Hl & _). exact (open_free mo (Hfree Hne Hl)). }
  pose proof (open_char_j ms mo path Hat0 Hlor Hlong) as Hch. cbv zeta in Hch. destruct Hch as (Hnu & Hsnd & Hcmp).
  set (inp := sys_input asegs ms (Z_to_bv 64 56)) in *.
  assert (Hoff : injected_family_off alloc_forced_cfg inp = false).
  { apply (nonalloc_family_on asegs (NOpenR path) ms (Z_to_bv 64 56) I Hatr). exact (proj1 Hatr). }
  assert (Hcls : forall eff mo' evs, syscall_spec inp mo (Ok eff mo' evs) ->
            evs = [] /\ io_eff eff /\ eff_writes eff = [] /\ strip eff = with_copyins [] eff /\
            ((mo' = mo /\ orel0x path mo (with_copyins [] eff) mo)
             \/ (exists ent, open_ent path (m_cwd mo) (m_fs mo) = Some ent /\ mo' = open_mdl ent mo
                             /\ orel0x path mo (with_copyins [] eff) (open_mdl ent mo)))).
  { intros eff mo' evs Hs. destruct (Hsnd eff mo' evs Hs) as [-> Hr].
    destruct (orel0x_tr path mo mo _ mo' eq_refl eq_refl eq_refl Hr) as [(r & Er) Hsh].
    destruct (wc0_facts eff r Er) as [Hio Hw].
    split; [reflexivity|]. split; [exact Hio|]. split; [exact Hw|].
    split; [rewrite <- (strip_with_copyins [] eff), Er; reflexivity|].
    destruct Hsh as [(-> & Hr2) | (ent & Hoe & _ & -> & Hr2)]; [left; auto| right; exists ent; auto]. }
  set (Ix := sum {eff : SyscallEffect | syscall_spec inp mo (Ok eff mo [])}
                 {x : SyscallEffect * FdEntry | open_ent path (m_cwd mo) (m_fs mo) = Some (snd x)
                                                /\ syscall_spec inp mo (Ok (fst x) (open_mdl (snd x) mo) [])}).
  exists Ix, (fun _ _ => True),
    (fun _ i => match i with inl x => proj1_sig x | inr x => fst (proj1_sig x) end),
    (fun _ i => match i with inl _ => mo | inr x => open_mdl (snd (proj1_sig x)) mo end),
    (fun _ => []),
    (fun mm i => match i with inl _ => mm | inr x => open_mdl (snd (proj1_sig x)) mm end).
  split; [intros [[eff Hs] | [[eff ent] (Hoe & Hs)]] _; exact Hs|].
  split.
  { intros e m' ev Hs _. destruct (Hcls e m' ev Hs) as (-> & _ & _ & _ & [(-> & _) | (ent & Hoe & -> & _)]).
    - exists (inl (exist _ e Hs)). split; [exact I| split; [reflexivity| split; reflexivity]].
    - exists (inr (exist _ (e, ent) (conj Hoe Hs))). split; [exact I| split; [reflexivity| split; reflexivity]]. }
  split.
  { intros e m' ev Hs. destruct (Hcls e m' ev Hs) as (_ & _ & _ & _ & [(-> & _) | (ent & _ & -> & _)]).
    - exact Hh.
    - unfold open_mdl. destruct (Decode.dev_ent ent); exact Hh. }
  split; [exact Hnu|].
  split.
  { intros [[eff Hs] | [[eff ent] (Hoe & Hs)]] _; cbn [proj1_sig fst snd];
      destruct (Hcls _ _ _ Hs) as (_ & _ & Hw & _);
      exact (open_eff_avoids_j H ms mo path eff _ [] Hat0 Hlor Hfree Hvis Hs Hw). }
  split; [intros i _; unfold rz_cfg; apply spurious_refusal_family_on; exact Hoff|].
  split; [intros [x|x] _; [apply vm_same_refl| apply vm_same_open_mdl]|].
  split; [intros [[eff Hs] | [[eff ent] (Hoe & Hs)]] _; cbn [proj1_sig fst snd];
          exact (proj1 (proj2 (Hcls _ _ _ Hs)))|].
  split.
  { intros mm HMR rsp mo' evs. destruct (MR_fdfs _ _ HMR) as [Ef Efs]. pose proof (MR_cwd _ _ HMR) as Ec.
    rewrite H_openR, nstep_openR. split.
    - intros (_ & -> & Hr).
      destruct (orel0x_tr path mm mo rsp mo' (eq_sym Ef) (eq_sym Efs) (eq_sym Ec) Hr)
        as [(r & Er) [(-> & Hr2) | (ent & Hoe & _ & -> & Hr2)]].
      + destruct (Hcmp _ _ Hr2) as (eff & E & Hs).
        exists (inl (exist _ eff Hs)). cbn [proj1_sig]. split; [exact I|].
        split; [transitivity (strip (with_copyins [] eff)); [rewrite E, Er; reflexivity| reflexivity]|]. split; reflexivity.
      + destruct (Hcmp _ _ Hr2) as (eff & E & Hs).
        assert (Hoe' : open_ent path (m_cwd mo) (m_fs mo) = Some ent) by (rewrite Ec, Efs; exact Hoe).
        exists (inr (exist _ (eff, ent) (conj Hoe' Hs))). cbn [proj1_sig fst snd]. split; [exact I|].
        split; [transitivity (strip (with_copyins [] eff)); [rewrite E, Er; reflexivity| reflexivity]|]. split; reflexivity.
    - intros ([[eff Hs] | [[eff ent] (Hoe & Hs)]] & _ & -> & -> & ->); cbn [proj1_sig fst snd].
      + split; [exact (proj2 (nsafe_openR_MR path mm mo HMR) Gd0)|]. split; [reflexivity|].
        destruct (Hcls _ _ _ Hs) as (_ & _ & _ & Est & [(_ & Hr) | (ent & Hoe2 & Eq & _)]).
        * destruct (orel0x_tr path mo mm _ mo Ef Efs Ec Hr) as [_ [(_ & Hr2) | (ent & _ & Hf & Eq & _)]].
          -- rewrite Est. exact Hr2.
          -- exfalso. exact (open_mdl_neq ent mo Hf (eq_sym Eq)).
        * exfalso. exact (open_mdl_neq ent mo (HfrE ent Hoe2) (eq_sym Eq)).
      + split; [exact (proj2 (nsafe_openR_MR path mm mo HMR) Gd0)|]. split; [reflexivity|].
        cbn [fst snd] in Hs, Hoe. destruct (Hcls _ _ _ Hs) as (_ & _ & _ & Est & [(Eq & _) | (ent' & _ & Eq & Hr)]).
        * exfalso. exact (open_mdl_neq ent mo (HfrE ent Hoe) Eq).
        * apply open_mdl_inj in Eq. subst ent'.
          destruct (orel0x_tr path mo mm _ _ Ef Efs Ec Hr) as [_ [(Eq & _) | (ent' & _ & Hf & Eq & Hr2)]].
          -- exfalso. exact (open_mdl_neq ent mo (HfrE ent Hoe) Eq).
          -- apply open_mdl_inj in Eq. subst ent'. rewrite Est. exact Hr2. }
  intros mm [[eff Hs] | [[eff ent] (Hoe & Hs)]] HMR _; cbn [proj1_sig fst snd].
  - exact HMR.
  - destruct (MR_fdfs _ _ HMR) as [Ef _]. destruct (MR_std _ _ HMR) as [H1 H2].
    pose proof (HfrE ent Hoe) as Hfr. rewrite Ef in Hfr, H1, H2. unfold open_mdl. rewrite Ef.
    destruct (Decode.dev_ent ent).
    + apply MR_wfds; [apply MR_unpin; exact HMR| |];
        change (m_fds (with_fd_unpinned (alloc_fd (m_fds mm)) mo)) with (m_fds mo); rewrite Ef;
        [exact (alloc_keep12 (m_fds mm) ent Hfr H1 H2 1 (or_introl eq_refl))
        | exact (alloc_keep12 (m_fds mm) ent Hfr H1 H2 2 (or_intror eq_refl))].
    + apply MR_wfds; [exact HMR| |]; rewrite Ef;
        [exact (alloc_keep12 (m_fds mm) ent Hfr H1 H2 1 (or_introl eq_refl))
        | exact (alloc_keep12 (m_fds mm) ent Hfr H1 H2 2 (or_intror eq_refl))].
Qed.

Hypothesis H_writev : forall fd bufs mo rsp mo' evs,
  step (NWritev fd bufs) mo rsp mo' evs <-> nstep_rt (NWritev fd bufs) mo rsp mo' evs.
Hypothesis MR_chan : forall mm mo, MR mm mo -> forall k, (k = 1 \/ k = 2) ->
  fd_lookup (m_fds mo) (Z_to_bv 64 k) = Some (FdChannel (Z_to_bv 64 k)).

(*            (   ): the writev node's blindness, from at_node's NWritev bytes at the node's config, the channel
   (MR_chan) and macct's reader *)
Lemma blind_writev_gh : forall Σ ms1 fd bufs ms mo mm0, at_node asegs (NWritev fd bufs) ms1 ->
  GH RT Σ ms1 (mkCfg ms mo) -> MR mm0 mo ->
  forall r, RomBlind.mext (ms_rom ms) r -> RomBlind.blind asegs ms mo (Z_to_bv 64 66) r.
Proof using MR_chan.
  intros Σ ms1 fd bufs ms mo mm0 Hat1 HG HMR0 r Hr.
  pose proof HG as HG0. unfold GH, ASTA in HG0. destruct HG0 as (Hmc & HPm & _ & _). cbn [cfg_ms cfg_model] in HPm.
  pose proof Hmc as (_ & _ & _ & _ & _ & Hrd).
  pose proof (AST_off asegs SEGTOP_A asegs_below _ _ _ _ HG) as HH. cbn [cfg_model] in HH.
  rewrite HPm in Hat1.
  destruct (writev_at_transfer asegs _ ms fd bufs HH Hat1) as [Hat' _].
  pose proof Hat' as (_ & Hfd & _).
  assert (Hw : w_is0 (Z_to_bv 64 fd) = false) by (destruct Hfd as [-> | ->]; reflexivity).
  assert (E : bv_unsigned (Z_to_bv 64 66) = 66%Z) by (rewrite unsigned_lit by lia; reflexivity).
  exact (RomBlind.blind_66 asegs ms mo _ r fd bufs (Z_to_bv 64 fd) E Hr Hat' (MR_chan mm0 mo HMR0 fd Hfd) Hw Hrd).
Qed.

(** WRITEV on fd 1 or 2 at the trap: any count k in 1..|bytes| (or 0 for no bytes), fds 1 and 2 channels by MR *)
Lemma JM_node_writev : forall {A} (dec : resp -> option A) fd bufs s Σ ms1, at_node asegs (NWritev fd bufs) ms1 ->
  JMs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys (NWritev fd bufs) dec) s
    (fun a s' Σ' ms' => Σ' = Σ /\ s' = s /\ exists rsp, dec rsp = Some a /\ ms' = nret ms1 rsp) Σ ms1.
Proof using ARTM_ms ARTM_vm MR_mat H_io_ns H_noexit H_writev MR_chan.
  intros A dec fd bufs s Σ ms1 Hat1.
  assert (Hsvc1 : ms_svc_pending ms1 = Some (Z_to_bv 64 66)) by exact (proj1 Hat1).
  apply (JM_nodeE (NWritev fd bufs) dec s Σ ms1 (Z_to_bv 64 66) Hsvc1 (H_io_ns (NWritev fd bufs))
           (fun ms mo mm0 HG HMR0 => blind_writev_gh Σ ms1 fd bufs ms mo mm0 Hat1 HG HMR0));
    [| intros mo code mo'; apply H_noexit; exact I].
  intros ms mo mm0 HG HMR0. right.
  pose proof HG as HG0. unfold GH, ASTA in HG0. destruct HG0 as (Hmc & HPm & _ & _). cbn [cfg_ms cfg_model] in HPm.
  pose proof Hmc as (_ & _ & Hh & _ & _ & Hrd).
  pose proof (AST_off asegs SEGTOP_A asegs_below _ _ _ _ HG) as HH. cbn [cfg_model] in HH.
  set (H := HID (rt_allow RT Σ) mo) in *.
  rewrite HPm in Hat1.
  destruct (writev_at_transfer asegs _ ms fd bufs HH Hat1) as [Hat' (iovs & Hiov & Hvisa & HF)].
  pose proof Hat' as (Hsvc & Hfd & Ha0 & Ha2 & Hcnt & Htot & Hrom & Hiotop & _).
  unfold MAX_RW_COUNT in Htot.
  assert (Hfdl : fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdChannel (Z_to_bv 64 fd))) by exact (MR_chan mm0 mo HMR0 fd Hfd).
  assert (Hbufs : Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\
                               bv_unsigned (fst iov) + Z.of_nat (length bs) <= 0x800000000000 /\
                               bytes_at asegs (ms_mem ms) (bv_unsigned (fst iov)) bs) iovs bufs).
  { eapply Forall2_impl; [|exact HF]. intros iov bs (Hl & Ht & Hb & _). auto. }
  destruct (iovs_ok_of_at asegs _ _ _ Hrom Hbufs ltac:(lia)) as [Hok HlenT].
  pose proof (Forall2_length Hbufs) as Hleq.
  assert (Hw : w_is0 (Z_to_bv 64 fd) = false) by (destruct Hfd as [-> | ->]; reflexivity).
  set (i := sys_input asegs ms (Z_to_bv 64 66)).
  assert (Hsp : forall o, syscall_spec i mo o <->
            writev_spec (Z_to_bv 64 fd) (areg ms 11) (Z_to_bv 64 (Z.of_nat (length iovs))) i mo o).
  { intros o. subst i. rewrite syscall_spec_66 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, Ha0, Ha2, Hleq.
    rewrite fd32_id by (rewrite unsigned_lit; destruct Hfd; lia). reflexivity. }
  assert (Hcnt32 : iovcnt32 (Z_to_bv 64 (Z.of_nat (length iovs))) = Z_to_bv 64 (Z.of_nat (length iovs))).
  { unfold iovcnt32, abi_low32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. }
  assert (Himp : import_iovecs (in_mem i) (areg ms 11) (iovcnt32 (Z_to_bv 64 (Z.of_nat (length iovs)))) = ImpOk iovs).
  { rewrite Hcnt32. subst i. rewrite in_mem_si. rewrite <- (wa_unsigned_id (areg ms 11)).
    pose proof (bytes_at_in _ _ _ _ Hrom Hiov) as Hin.
    apply (import_iovecs_bytes_in iovs bufs); [exact Hin| exact HlenT| lia | unfold TASK_SIZE; lia | unfold MAX_RW_COUNT; lia]. }
  set (bs := concat bufs) in *.
  assert (Htotal : iovs_total iovs = Z.of_nat (length bs)) by (subst bs; eapply iovs_total_ok; exact Hok).
  assert (Hg : gather_iovecs (in_mem i) iovs = Some bs) by (subst i bs; rewrite in_mem_si; apply gather_iovecs_ok; exact Hok).
  set (CA := import_iovecs_accesses (in_mem i) (areg ms 11) (iovcnt32 (Z_to_bv 64 (Z.of_nat (length iovs))))).
  assert (HavCA : ranges_avoid H CA).
  { subst CA. rewrite Hcnt32. rewrite <- (wa_unsigned_id (areg ms 11)). pose proof Hiov as (Hb0 & Hb1 & _).
    rewrite length_iovec_bytes in Hb1, Hvisa.
    apply import_iovecs_accesses_avoid; [lia| lia| lia|]. intros k Hk. apply Hvisa. lia. }
  assert (HavP : forall k, ranges_avoid H (iov_prefix_accesses iovs k)).
  { intros k. apply (iov_prefix_accesses_avoid _ iovs bufs k).
    clear -HF HlenT. induction HF as [|iov bs0 iovs bufs (Hl & Ht & Hb & Hv) _ IH]; [constructor|].
    inversion HlenT as [|? ? ? ? (_ & Hlen63 & _) HT']; subst. constructor; [|apply IH; exact HT'].
    pose proof Hb as (Hb0 & Hb1 & _). split; [exact Hl|]. split; [exact Hlen63|]. split; [exact Hb0|]. split; [lia| exact Hv]. }
  assert (Hoff : injected_family_off alloc_forced_cfg i = false).
  { apply (nonalloc_family_on asegs (NWritev fd bufs) ms (Z_to_bv 64 66) I Hat'). exact Hsvc. }
  destruct (Nat.eq_dec (length bs) 0) as [Hz|Hnz].
  - assert (Hchar : forall o, syscall_spec i mo o <-> o = Ok (with_copyins CA (mkEffect (Z_to_bv 64 0) [] [])) mo []).
    { intros o. rewrite Hsp. apply (writev_chan_zero_outcome _ _ _ i mo o (Z_to_bv 64 fd) iovs Hfdl Hw Himp).
      rewrite Htotal, Hz. reflexivity. }
    exists nat, (fun _ k => k = 0%nat), (fun _ _ => with_copyins CA (mkEffect (Z_to_bv 64 0) [] [])), (fun mo' _ => mo'),
      (fun k => map (WriteEv (Z_to_bv 64 fd)) (firstn k bs)), (fun mm _ => mm).
    split; [intros k ->; apply Hchar; reflexivity|].
    split; [intros e m' ev Hsp' _; apply Hchar in Hsp'; apply Ok_inj in Hsp' as (-> & -> & ->); exists 0%nat; auto|].
    split; [intros e m' ev Hsp'; apply Hchar in Hsp'; apply Ok_inj in Hsp' as (_ & -> & _); exact Hh|].
    split; [intros Hsp'; apply Hchar in Hsp'; discriminate Hsp'|].
    split; [intros k _; apply avoid_copyins_mk; exact HavCA|].
    split; [intros k _; unfold rz_cfg; apply spurious_refusal_family_on; exact Hoff|].
    split; [intros k _; apply vm_same_refl|].
    split; [intros k _; apply io_eff_copyins, io_eff_mkEffect|].
    split.
    + intros mm HMR rsp mo' evs. rewrite H_writev. cbn [nstep_rt nstep]. fold bs. split.
      * intros (-> & [(Hb & -> & ->)|(k & Hk & _)]); [|lia].
        exists 0%nat. rewrite strip_with_copyins. unfold eff0. auto.
      * intros (k & -> & -> & -> & ->). split; [reflexivity|]. left.
        split; [apply length_zero_iff_nil; exact Hz|]. rewrite strip_with_copyins. unfold eff0. auto.
    + intros mm k HMR _. exact HMR.
  - assert (Hchar : forall o, syscall_spec i mo o <->
              exists k, (1 <= k <= length bs)%nat /\
                o = Ok (mkEffectU (Z_to_bv 64 (Z.of_nat k)) [] [] [] [] (CA ++ iov_prefix_accesses iovs k))
                       mo (map (WriteEv (Z_to_bv 64 fd)) (firstn k bs))).
    { intros o. rewrite Hsp.
      apply (writev_chan_outcome _ _ _ i mo o (Z_to_bv 64 fd) iovs bs Hfdl Hw Hrd Himp); [|exact Hg| lia].
      rewrite Htotal. unfold MAX_RW_COUNT. subst bs. lia. }
    exists nat, (fun _ k => (1 <= k <= length bs)%nat),
      (fun _ k => mkEffectU (Z_to_bv 64 (Z.of_nat k)) [] [] [] [] (CA ++ iov_prefix_accesses iovs k)), (fun mo' _ => mo'),
      (fun k => map (WriteEv (Z_to_bv 64 fd)) (firstn k bs)), (fun mm _ => mm).
    split; [intros k Hk; apply Hchar; exists k; auto|].
    split; [intros e m' ev Hsp' _; apply Hchar in Hsp' as (k & Hk & Hsp'); apply Ok_inj in Hsp' as (-> & -> & ->);
            exists k; auto|].
    split; [intros e m' ev Hsp'; apply Hchar in Hsp' as (k & _ & Hsp'); apply Ok_inj in Hsp' as (_ & -> & _); exact Hh|].
    split; [intros Hsp'; apply Hchar in Hsp' as (k & _ & Hsp'); discriminate Hsp'|].
    split; [intros k _; unfold syscall_effect_accesses; cbn [eff_copyins eff_writes write_accesses]; rewrite app_nil_r;
            apply ranges_avoid_app; [exact HavCA| apply HavP]|].
    split; [intros k _; unfold rz_cfg; apply spurious_refusal_family_on; exact Hoff|].
    split; [intros k _; apply vm_same_refl|].
    split; [intros k _; repeat split; reflexivity|].
    split.
    + intros mm HMR rsp mo' evs. rewrite H_writev. cbn [nstep_rt nstep]. fold bs. split.
      * intros (-> & [(Hb & _ & _)|(k & Hk & -> & ->)]); [exfalso; apply Hnz; rewrite Hb; reflexivity|].
        exists k. unfold eff0. auto.
      * intros (k & Hk & -> & -> & ->). split; [reflexivity|]. right. exists k. unfold eff0. auto.
    + intros mm k HMR _. exact HMR.
Qed.

Hypothesis H_ioctl : forall fd req mo rsp mo' evs,
  step (NIoctl fd req) mo rsp mo' evs <-> nstep_rt (NIoctl fd req) mo rsp mo' evs.

(*            (   ): the ioctl node's blindness at a channel fd (MR_chan) *)
Lemma blind_ioctl_gh : forall Σ ms1 fd ms mo mm0, areg ms1 10 = Z_to_bv 64 fd -> (fd = 1 \/ fd = 2) ->
  GH RT Σ ms1 (mkCfg ms mo) -> MR mm0 mo ->
  forall r, RomBlind.mext (ms_rom ms) r -> RomBlind.blind asegs ms mo (Z_to_bv 64 29) r.
Proof using MR_chan.
  intros Σ ms1 fd ms mo mm0 Ha0 Hfd HG HMR0 r _.
  pose proof HG as HG0. unfold GH, ASTA in HG0. destruct HG0 as (_ & HPm & _ & _). cbn [cfg_ms cfg_model] in HPm.
  assert (Ha0' : areg ms 10 = Z_to_bv 64 fd)
    by (rewrite <- (restrict_areg (HID (rt_allow RT Σ) mo) ms 10), <- HPm; exact Ha0).
  pose proof (MR_chan mm0 mo HMR0 fd Hfd) as Hl.
  assert (E : bv_unsigned (Z_to_bv 64 29) = 29%Z) by (rewrite unsigned_lit by lia; reflexivity).
  apply (RomBlind.blind_29 asegs ms mo _ r (Z_to_bv 64 fd) E).
  rewrite Ha0', fd32_id by (rewrite unsigned_lit; lia). exact Hl.
Qed.

(** IOCTL (TIOCGWINSZ) on fd 1 or 2 at the trap: ENOTTY, a channel is no tty *)
Lemma JM_node_ioctl : forall {A} (dec : resp -> option A) fd req s Σ ms1,
  at_node asegs (NIoctl fd req) ms1 -> (fd = 1 \/ fd = 2) ->
  JMs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys (NIoctl fd req) dec) s
    (fun a s' Σ' ms' => Σ' = Σ /\ s' = s /\ exists rsp, dec rsp = Some a /\ ms' = nret ms1 rsp) Σ ms1.
Proof using ARTM_ms ARTM_vm MR_mat H_io_ns H_noexit MR_chan H_ioctl.
  intros A dec fd req s Σ ms1 (Hsvc & Hfd0 & Hreq & Ha0 & Ha1) Hfd.
  apply (JM_nodeE (NIoctl fd req) dec s Σ ms1 (Z_to_bv 64 29) Hsvc (H_io_ns (NIoctl fd req))
           (fun ms mo mm0 HG HMR0 => blind_ioctl_gh Σ ms1 fd ms mo mm0 Ha0 Hfd HG HMR0));
    [| intros mo code mo'; apply H_noexit; exact I].
  intros ms mo mm0 HG HMR0. right.
  pose proof HG as HG0. unfold GH, ASTA in HG0. destruct HG0 as (Hmc & HPm & _ & _). cbn [cfg_ms cfg_model] in HPm.
  pose proof Hmc as (_ & _ & Hh & _).
  set (H := HID (rt_allow RT Σ) mo) in *.
  assert (Ha0' : areg ms 10 = Z_to_bv 64 fd) by (rewrite <- (restrict_areg H ms 10), <- HPm; exact Ha0).
  assert (Ha1' : areg ms 11 = Z_to_bv 64 req) by (rewrite <- (restrict_areg H ms 11), <- HPm; exact Ha1).
  pose proof (MR_chan mm0 mo HMR0 fd Hfd) as Hl.
  assert (Hchar : forall r, syscall_spec (sys_input asegs ms (Z_to_bv 64 29)) mo r <-> r = Ok (efferr ENOTTY) mo []).
  { intros r. rewrite syscall_spec_29 by reflexivity. rewrite in_a0_si, in_a1_si, Ha0', Ha1'. subst req.
    rewrite fd32_id by (rewrite unsigned_lit; lia).
    apply (ioctl_tty_outcome _ _ _ _ _ _ Hl); [discriminate|]. vm_compute. reflexivity. }
  exists unit, (fun _ _ => True), (fun _ _ => efferr ENOTTY), (fun mo' _ => mo'), (fun _ => []), (fun mm _ => mm).
  split; [intros [] _; apply Hchar; reflexivity|].
  split; [intros e m' ev Hsp _; apply Hchar in Hsp; apply Ok_inj in Hsp as (-> & -> & ->); exists tt; auto|].
  split; [intros e m' ev Hsp; apply Hchar in Hsp; apply Ok_inj in Hsp as (_ & -> & _); exact Hh|].
  split; [intros Hsp; apply Hchar in Hsp; discriminate Hsp|].
  split; [intros [] _; apply ranges_avoid_nil'|].
  split; [intros [] _; exact (unique_not_spurious _ _ _ _ _ _ Hchar)|].
  split; [intros [] _; apply vm_same_refl|].
  split; [intros [] _; apply io_eff_mkEffect|].
  split.
  - intros mm HMR rsp mo' evs. rewrite H_ioctl. cbn [nstep_rt nstep]. unfold efferr, eff0. rewrite strip_mkEffect.
    split; [intros (-> & -> & ->); exists tt; auto| intros ([] & _ & -> & -> & ->); auto].
  - intros mm [] HMR _. exact HMR.
Qed.

(** EXIT at the trap: the run's one exit event is the model's, whatever the post (the node is a leaf) *)
Hypothesis H_exitN : forall c mo code mo', nexit (NExit c) mo code mo' <->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Nodes.nexit (NExit c) mo code mo'.
Hypothesis H_exitS : forall c mo rsp mo' evs, ~ step (NExit c) mo rsp mo' evs.

Lemma JM_node_exit : forall {A} (dec : resp -> option A) code s (Q : A -> St -> rts RT -> machine_state -> Prop) Σ ms1,
  at_node asegs (NExit code) ms1 -> JMs
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys (NExit code) dec) s Q Σ ms1.
Proof using MR_fdfs H_exitN H_exitS.
  intros A dec code s Q Σ ms1 (Hsvc & Ha0) [ms mo] HG mm K HMR Hu Hp Hs Hleaf.
  pose proof HG as HG0. unfold GH, ASTA in HG0. destruct HG0 as (Hmc & HPm & HPM & HZ). cbn [cfg_ms cfg_model] in *.
  assert (HG' : AST SEGTOP_A (rt_allow RT Σ) (eq ms1) (eq mo) (mkCfg ms mo)).
  { split; [exact Hmc|]. split; [exact HPm|]. split; [reflexivity| exact HZ]. }
  pose proof (ast_exit asegs SEGTOP_A asegs_wx asegs_below (rt_allow RT Σ) (eq ms1) (eq mo) (mkCfg ms mo) (Z_to_bv 64 code)
                (m_fs mo) HG') as R.
  assert (Hfs : m_fs mo = m_fs mm) by exact (proj2 (MR_fdfs _ _ HMR)).
  eapply rz_conseq; [apply R; [intros ms' <-; split; [exact Hsvc| exact Ha0]| intros mo' <-; reflexivity]|].
  intros tr. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys, enode. cbn
    [tsem]. split.
  - intros Ht. left. exists (bv_and (Z_to_bv 64 code) (Z_to_bv 64 255)), (with_halted (bv_and (Z_to_bv 64 code) (Z_to_bv 64 255)) mm).
    split; [apply H_exitN; cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Nodes.nexit];
      auto|].
    change (m_fs (with_halted (bv_and (Z_to_bv 64 code) (Z_to_bv 64 255)) mm)) with (m_fs mm). rewrite <- Hfs.
    unfold t_exit, t_emit, t_nil in Ht. destruct Ht as [Hpre|(tr' & -> & ->)]; [exact Hpre|].
    rewrite app_nil_r. apply is_prefix_refl.
  - intros [(code' & mo' & Hx & Hpre)|(rsp & mo' & evs & Hst & _)]; [|exfalso; exact (H_exitS _ _ _ _ _ Hst)].
    apply H_exitN in Hx. cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Nodes.nexit] in
      Hx. destruct Hx as [-> ->].
    change (m_fs (with_halted (bv_and (Z_to_bv 64 code) (Z_to_bv 64 255)) mm)) with (m_fs mm) in Hpre. rewrite <- Hfs in Hpre.
    unfold t_exit, t_emit. left. exact Hpre.
Qed.

(* ------------------------------------------------------------------------- *)
(* The lift: an implM triple whose tree issues only I/O nodes is a JM triple *)
(* ------------------------------------------------------------------------- *)

(** the I/O nodes the lift takes (each has its node lemma above) *)
Definition io_ok (n : node) : Prop :=
  match n with
  | NWritev _ _ | NClose _ | NRead _ _ _ | NExit _ => True
  | NIoctl fd _ => fd = 1 \/ fd = 2
  | _ => False
  end.

Fixpoint all_io {R} (t : itree node R) : Prop :=
  match t with
  | Ret _ => True
  | Vis n k => io_ok n /\ forall rsp, all_io (k rsp)
  | Pick _ => False
  end.

Lemma JM_node_io : forall {A} (dec : resp -> option A) n s Σ ms1, io_ok n -> at_node asegs n ms1 ->
  JMs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys n dec) s
    (fun a s' Σ' ms' => Σ' = Σ /\ s' = s /\ exists rsp, dec rsp = Some a /\ ms' = nret ms1 rsp) Σ ms1.
Proof using ARTM_ms ARTM_vm MR_mat H_io_ns MR_fdfs MR_wfds H_close H_noexit H_read H_writev MR_chan H_ioctl
  H_exitN H_exitS.
  intros A dec n s Σ ms1 Hio Hat. destruct n; cbn [io_ok] in Hio; try contradiction.
  - exact (JM_node_writev dec _ _ s Σ ms1 Hat).
  - exact (JM_node_read dec _ _ _ s Σ ms1 Hat).
  - exact (JM_node_close dec _ s Σ ms1 Hat).
  - exact (JM_node_ioctl dec _ _ s Σ ms1 Hat Hio).
  - exact (JM_node_exit dec _ s _ Σ ms1 Hat).
Qed.

Lemma JM_leaf : forall {A} (a : A) s s' (Q : A -> St -> rts RT -> machine_state -> Prop) Σ ms,
  Q a s' Σ ms -> JMs (fun _ => Ret (Exc.Ok (a, s'))) s Q Σ ms.
Proof.
  intros A a s s' Q Σ ms HQ c HG mm K HMR _ _ _ Hleaf. cbn [tsem kexc fst snd].
  exact (Hleaf [] a s' mm c (conj eq_refl (conj eq_refl eq_refl)) (ex_intro _ Σ (ex_intro _ ms (conj HG HQ))) HMR).
Qed.

Theorem JM_of_impl : forall {A} (t : itree node (Exc.exc (A * St))) s (Q : A -> St -> machine_state -> Prop) Σ ms,
  all_io t -> impl asegs (at_node asegs) t (epost (fun p => Q (fst p) (snd p))) ms ->
  JMs (fun _ => t) s (fun a s' Σ' ms' => Σ' = Σ /\ Q a s' ms') Σ ms.
Proof using ARTM_ms ARTM_vm MR_mat H_io_ns MR_fdfs MR_wfds H_close H_noexit H_read H_writev MR_chan H_ioctl
  H_exitN H_exitS.
  intros A t. induction t as [r|n k IH|k IH]; intros s Q Σ ms Hall Himp.
  - destruct r as [|[a s']].
    + exact (JM_unr step nexit silent MR RT s _ Σ ms).
    + cbn [impl epost fst snd] in Himp.
      apply (JM_evt step nexit silent MR RT ARTM_ms MR_mat _ _ s _ _ Σ ms Himp).
      intros ms' HQ. apply JM_leaf. split; [reflexivity| exact HQ].
  - cbn [all_io] in Hall. destruct Hall as (Hio & Hk). cbn [impl] in Himp.
    apply (JM_evt step nexit silent MR RT ARTM_ms MR_mat _ _ s _ _ Σ ms Himp). intros ms1 (Hat & Hk1).
    apply (JM_act_eq (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.mbind (St := St)
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys (St := St) n (fun r => Some
      r)) (fun rsp _ => k rsp))).
    { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.mbind,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys, enode, ebind. cbn [bind].
      first [reflexivity| f_equal; apply functional_extensionality; intros r; reflexivity]. }
    apply (JM_bind step nexit silent MR RT _ _ _ _ s _ _ Σ ms1 (JM_node_io (fun r => Some r) n s Σ ms1 Hio Hat)).
    intros a s' Σ' ms' (-> & -> & rsp & Ea & ->). injection Ea as ->.
    apply IH; [apply Hk| apply Hk1].
  - cbn [all_io] in Hall. contradiction.
Qed.

(** THE LIFT (SHARED-SITES row JM_of_implM_io): an implM triple of an act whose tree issues only I/O nodes
    ([all_io]) is the JM triple with the same post and the runtime state kept *)
Corollary JM_of_implM : forall {A} (act :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.M St A) s (Q : A -> St ->
  machine_state -> Prop) Σ ms,
  all_io (act s) -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.implM asegs act s Q
    ms -> JMs act s (fun a s' Σ' ms' => Σ' = Σ /\ Q a s' ms') Σ ms.
Proof using ARTM_ms ARTM_vm MR_mat H_io_ns MR_fdfs MR_wfds H_close H_noexit H_read H_writev MR_chan H_ioctl
  H_exitN H_exitS.
  intros A act s Q Σ ms Hall Himp. apply (JM_act_eq (fun _ => act s)); [reflexivity|].
  apply JM_of_impl; [exact Hall| exact Himp].
Qed.

End JLiftIo.
