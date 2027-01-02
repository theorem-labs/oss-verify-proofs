(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): ZL2/RtMainJB.v from ZL2/RtMainJA.v, stage md5                                  *)
(** * ZL2.RtMainJB — the ASan top's main statement at       's config-level judgment J (R1, option 2, "the ghost in
      the refinement relation":                             s1;        W5D/ImplJA.v j-r0         , its s4 / s5).
                    ,              NEW, beside W5P/P/Driver_ifaceA (rmain_stmtA stays byte for byte).

    - [rmain_stmtJ run]: rmain_stmtA's binders and premises (valid_sp, ceil_ok, valid_argv, valid_envp,
      entry_stack_fits), then       's walk-level judgment [JM] of the SAME model term as rmain_stmtA
      (Driver_rt.main_model .. raw_mallocA raw_freeA
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.Layout.g_read_stage .. (argv_Z argv),
        from ps_init (reservedZ asegs)), at the
      runtime ghost [Σ] and the entry machine state [ms], with the post [at_exitJ code s' Σ' ms'] at the exit
      ghost [Σ'] (r1,                A5 composes main with unit-d's exit twin exit_implJ by JM_bind, and that pre
      needs ART at the ghost; A5 instantiates at_exitJ :=       's W5D/DrvMainJ1 EXITMJ, DrvMainA1.EXITM's body at
      the ghost without its exists; r0 a23551c9 had the post [at_exitA code s' ms'], the ghost unconstrained).
    - The entry [at_mainJ .. Σ ms] is A5's to instantiate (      ): the HandoffSTARTM hole states, i.e.
      exists usp ap, DrvMainA1.STARTM .. Σ usp ap ms; JM itself adds the ASan accounting (ASTA at Σ, as GH) per
      config, so STARTM + ASTA is exactly        's start_startm / hs_hole_startm premise.
    - The judgment's instance parameters [step], [nexit], [silent], [MR] stay parameters here, as rmain_stmtA's image
      parameters did;       's j-r0 s6 names the instance (nstep_ok; mem_node plus NMadvise; same_but_materialized, reflexive-transitive).
    - The   's added check (       s1.3): rmain_stmtJ does NOT imply rmain_stmtA, and no lemma here claims it.
      In one line (       j-r0 s5): rmain_stmtJ no longer says that the restricted machine reaches each model node
      with that node's syscall in its registers (implM's at_node chain); it says that the configuration's trace set
      is the model's, exactly.  The observable claim (the trace set, and the exit through at_exitJ) does not get
      weaker: J gives the run's trace set exactly, where implM reached traces only through Lib/ITree's plain
      adequacy, which does not apply on the ASan image's lazy maps.
    - A4 (ZL2/RtPairA r3) is about the model term only, so it is untouched. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.STree ubsan_halts.Spec.Malloc ubsan_halts.Spec.Monad ubsan_halts.Spec.Stdio ubsan_halts.Spec.ZApi
  ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZInst ubsan_halts.Spec.ZTarget ubsan_halts.Spec.Target
  ubsan_halts.Spec.Driver ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Driver_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Driver_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Target_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5P.P.Driver_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Import ListNotations.
Open Scope Z_scope.
Local Notation asegs := RtImageB.rtb_psegs.

Section WithCeilingJ. Context {CE__ : Ceiling} {RN__ : RunRnd} {AR__ : AsanRes}.

Section ImageJ.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Variable at_mainJ : word -> list (list byte) -> list (list byte) -> word -> rts RT -> machine_state -> Prop.
Variable at_exitJ : Z -> PState -> rts RT -> machine_state -> Prop.

Definition rmain_stmtJ (run : Z -> list Z -> M PState Z) : Prop :=
  forall (sp0 : word) (argv envp : list (list byte)) (uid : word) (Σ : rts RT) (ms : machine_state),
    valid_sp sp0 -> ceil_ok sp0 -> valid_argv argv -> valid_envp envp ->
    entry_stack_fits sp0 argv envp ->
    at_mainJ sp0 argv envp uid Σ ms ->
    @ImplJA.JM step nexit silent MR RT PState Z
      (Driver_rt.main_model Driver_rt.io raw_mallocA raw_freeA
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.Layout.g_read_stage alloc_init run
        alloc_count (argv_Z argv))
      (ps_init (reservedZ asegs))
      (fun code s' Σ' ms' => at_exitJ code s' Σ' ms') Σ ms.
End ImageJ.
End WithCeilingJ.
