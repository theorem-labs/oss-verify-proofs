(** * ZL2W.RtCfHomeAX — rider R1 of pc-inflate's            (text 1335a1e5) at the AX instance (g-residue,
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
                ;           s3: the harness walk takes ASan's FAKE-stack arm at the         inflate call).  NEW.

    e2's caller-chain premise at the round-trip head is
      exists ras, In (        :: bv_unsigned ra :: ras) SITE_TRACES /\ uw_chain USTACK_TOP m sp s0 ras.
    SITE_TRACES has exactly two traces that start         ([       ] from ALLOC_RAS and l.103 [       ;        ]), so
    the premise needs ra =         and then ras = [], where it is fp_stop sp s0.

    At the harness's inflate call (       , UA_ic_s1w.ica_s1w_stmt's post) the registers are ra =        ,
    s0 = R and a0 = R + 120, where R is the round trip's run state, and the harness walk (RtM2IcWA / RtM2IcWJK)
    carries R's home: RtShome.shome at R.  At AX a home lies in the HELD FAKE FRAME (ffrAX: the frame is the
    config's class-5 slot rcX_ff c), and envAX puts that whole frame below lo (rcX_ff c + rta_ff_size <= lo <= sp).
    So s0 <= sp and fp_stop holds by its first disjunct.  This needs no offset (      's cf_slot_envAX asks
    s0 = rcX_ff c + 512, which is true too, but is not needed): only that s0 points into the held fake frame.

    Why the FAKE arm is the one taken: the home at R exists only on the fake arm.  The harness entry walk
    (UA_rt_entry_plan_r3 segment 1) reads the use-after-return flag through the GOT and needs it 1 (envA5 /
    RtM2ShA.sha_consts, the instance fact KSH at every ART state); __asan_stack_malloc_5's decline (the REAL arm,
    answer 0) is refuted in UA_rt_plan_chainJK.pca_realJK (the decline's post makes every state a release state;
    LFREL, at AX RtEnvAXLawsJK2.ffrelAX_nonvac, refutes that), and RtEnvAXFs' rtAX_fsm_any hands out the slot
    rt_ff5 = rcX_ff > 0. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtImageA RtKitA RtM2ShA RtM2FsA RtEnvA0 RtEnvA5 RtEnvAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtShome.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_unwind_chain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
(* kitfix4 alias stage: Module UW := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_unwind_chain expanded *)
(* kitfix4 alias stage: Module RI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface expanded *)
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section CfHome.
Context {St ptr : Type}.
Variable addr : ptr -> Z.
Variable rts : Type.
Variable ART : rts -> mem -> Prop.
Variable rt_live : rts -> list (Z * Z).
Variable rt_frames : rts -> list (Z * nat).
Variable rt_sp0 : rts -> Z.
Variable rt_ceil : rts -> Z.
Variable rt_slot5 : rts -> Z -> Prop.
Variable rt_cstatic : Z -> Prop.
Variable rt_flag5 : rts -> Z -> Z.
Variable rt_allowB : rts -> Prop.

Local Notation envX := (envAX (St := St) addr rts ART rt_live rt_frames rt_sp0 rt_ceil rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation shomeX := (RtShome.shome (ffrAX (St := St)) (ffheldAX (St := St) rts ART rt_frames rt_flag5)).

(** a frame pointer into the held fake frame stops ASan's unwinder at any call made below lo *)
Lemma cf_home_envAX : forall (c : rcX) (s : St) (m : mem) (O : list (ptr * Z)) (sp tp s0 : word) (lo n : Z),
  envX c s m O sp tp lo -> shomeX c s m (bv_unsigned s0) n -> 0 <= n ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_unwind_chain.fp_stop (bv_unsigned sp) (bv_unsigned s0).
Proof.
  intros c s m O sp tp s0 lo n
    (Σ & _ & _ & _ & LOSP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FFL & _)
    (FF & (EFF & _) & _ & H1 & H2) N.
  subst FF. left. unfold rta_ff_size in *. lia.
Qed.

(** e2's caller-chain premise at the round-trip head, word for word, from the call's return address and the home *)
Lemma cf_inflate_rt_AX : forall (c : rcX) (s : St) (m : mem) (O : list (ptr * Z)) (ra sp tp s0 : word) (lo n : Z),
  envX c s m O sp tp lo -> shomeX c s m (bv_unsigned s0) n -> 0 <= n -> bv_unsigned ra = 0x8794c ->
  exists ras, In (0x85234 :: bv_unsigned ra :: ras) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.SITE_TRACES
              /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_unwind_chain.uw_chain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.USTACK_TOP m (bv_unsigned sp) (bv_unsigned s0) ras.
Proof.
  intros c s m O ra sp tp s0 lo n E H N ER. exists []. split.
  - rewrite ER. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.SITE_TRACES. apply in_or_app. right. cbn [In]. repeat (first [left; reflexivity | right]).
  - cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_unwind_chain.uw_chain]. exact (cf_home_envAX c s m O sp tp s0 lo n E H N).
Qed.

(** the converse reading of SITE_TRACES: the premise pins the return address (so a K contract that quantifies ra
    must carry it) *)
Lemma site_trace_rt_ra : forall (r : Z) (ras : list Z), In (0x85234 :: r :: ras) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.SITE_TRACES -> r = 0x8794c /\ ras = [].
Proof.
  intros r ras H. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.SITE_TRACES, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ALLOC_RAS in H. cbn [map app In] in H.
  repeat match goal with H : _ \/ _ |- _ => destruct H as [H|H] end.
  all: try discriminate H; try contradiction H.
  all: inversion H; subst; split; reflexivity.
Qed.
End CfHome.
