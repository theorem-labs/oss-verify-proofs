(** * W5D.A4EAw — R1 piece 3b (      ,           ), part 2: A4E at A5's own program.  NEW.
    [WmA] is W5D/AsmTopRtJ's [Wm] body, word for word (its Section's cu / u2win are arguments here); [WmA_whole] checks
    that it IS ZL2/RtPairA's generic whole program at               's ASan allocator record [alA] (RtMSpecAPair);
    [a4e_wm] is W5D/A4EA's [a4e_core] there, with T's meaning as the one premise about T (T argv fs is the plain side's
    tsem at the PARTNER state (s1, mo1)). *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import ITree Nodes NodesRt Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Prog.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Driver.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Import Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Import RtMSpec RtPairSim RtPairA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecAPair.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.A4EA.
(* kitfix4 alias stage: Module SM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad expanded *)
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)
(* kitfix4 alias stage: Module RMSAP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecAPair expanded *)
(* kitfix4 alias stage: Module DIA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_ifaceA expanded *)
Import ListNotations.
Import ITree.Exc.

Local Notation knil := (kexc (fun (_ : Empty_set) (_ : PState) (_ : Model) => t_nil)).

Section A4EW.
(* r10 (a1spec-r10a on): the ASan model reads the runtime's two reservations through {AR__ : AsanRes}; A5 builds the
   instance from the start-up layout (W5D/InvMainGlueA.AR_main) *)
Context {CE__ : Ceiling} {RN__ : RunRnd} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes}.

(** AsmTopRtJ's [Wm] body, word for word *)
Definition WmA (cu : list Z -> Z -> Z * list Z * Z) (u2win : list Z -> Z -> bool) (fuel : nat) (argv : list (list byte))
    : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.M PState Empty_set :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mbind (W5P.P.Driver_rt.main_model W5P.P.Driver_rt.io OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.raw_mallocA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.raw_freeA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_ifaceA.pstageA alloc_init
              (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_ifaceA.run_gA (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.rt_prog_sA cu u2win fuel)) alloc_count (argv_Z argv))
           (fun code => Spec.Driver.exit_model (Spec.Driver.io_S ps_so set_so_ps) code).

(** it IS A4's generic whole program at the ASan allocator record [alA] (conversion, as RtMSpecAPair's Examples).
    One care: Wm's exit is Spec/Driver's [exit_model] at Spec's [io_S], A4's at W5P/P/Driver_rt's [io] (the round
    trip's too-big message).  exit_model reads only the record's [io_exit] field, the same [stdout_exit_flush] in both,
    so the projection is reduced FIRST: a direct conversion compares the two records' [io_diag] fields and unfolds
    stderr_fprintf (Driver_rt's own note at s_diag_spec; a 60 s limit hit here at a4e3). *)
Example WmA_whole : forall cu u2win fuel argv,
  WmA cu u2win fuel argv = rt_whole_g OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecAPair.alA cu u2win OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_ifaceA.pstageA fuel (argv_Z argv).
Proof.
  intros. unfold WmA, rt_whole_g, rt_main_g, Spec.Driver.exit_model.
  cbn [Spec.Driver.io_exit Spec.Driver.io_S W5P.P.Driver_rt.io W5P.P.Driver_rt.io_S].
  reflexivity.
Qed.

(** A4E at A5's program *)
Theorem a4e_wm : rt_pairA_traces_stmt ->
  forall (PhiP PhiA : node -> Model -> Prop) (HP HA : list (bptr * Z) -> PState -> Model -> Prop) (alP' : rt_alloc),
    alloc_laws PhiP HP alP' -> alloc_laws PhiA HA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecAPair.alA ->
    forall cu u2win (stP : Z) (fuel : nat) (argv : list (list byte)) (s0 s1 : PState) (mo1 mo2 : Model) (T : TSet),
      HP [] s1 mo1 -> HA [] s0 mo2 -> OBS s1 mo1 s0 mo2 ->
      tglob nstep_ok PhiP (rt_whole_g alP' cu u2win stP fuel (argv_Z argv) s1) mo1 ->
      tglob nstep_ok PhiA (WmA cu u2win fuel argv s0) mo2 ->
      (forall tr, ~ tstuck nstep_ok (rt_whole_g alP' cu u2win stP fuel (argv_Z argv) s1) mo1 tr) ->
      (forall tr, ~ tstuck nstep_ok (WmA cu u2win fuel argv s0) mo2 tr) ->
      t_eq T (tsem nstep_ok nexit (rt_whole_g alP' cu u2win stP fuel (argv_Z argv) s1) mo1 knil) ->
      t_eq (tsem nstep_ok nexit (WmA cu u2win fuel argv s0) mo2 knil) T.
Proof.
  intros PAIR PhiP PhiA HP HA alP' LP LA cu u2win stP fuel argv s0 s1 mo1 mo2 T H1 H2 HO G1 G2 N1 N2 HT.
  rewrite (WmA_whole cu u2win fuel argv) in G2, N2 |- *.
  eapply t_eq_trans;
    [exact (a4e_core PAIR PhiP PhiA HP HA alP' OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecAPair.alA LP LA cu u2win stP OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_ifaceA.pstageA fuel (argv_Z argv)
              s1 s0 mo1 mo2 H1 H2 HO G1 G2 N1 N2)|].
  apply t_eq_sym. exact HT.
Qed.
End A4EW.
