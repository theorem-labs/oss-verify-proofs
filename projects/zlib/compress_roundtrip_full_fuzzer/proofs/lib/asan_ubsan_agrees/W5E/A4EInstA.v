(*               (          ): W5E/A4EInstA.v from W5D/A4EInstA.v, stage md5                                  *)
(** * W5E.A4EInstA — A4E in AsmTopRtJ r6's form, at the instance (      ,           ; R1 rows 3b + PT).  NEW.
    The hole's model state is [clear_mat mo] (JInstS, mtop at MRS); the hole's FRAME (       's startup_rtAH_target_fr:
    the hole model's non-VM parts are the ASan run's initial model's on [inp], with the tid set) gives the plain
    partner, the plain run's initial model on the same [inp] with the same tid, and A4E is A4EAw's a4e_wm there:
    - [a4e_inst]: from A4's trace theorem, both allocators' laws, the two start facts at the partner and at the hole,
      both tglob, NO refusal stop on either side, and T's meaning at the partner, the ASan main program's trace set
      at the hole is T.
    What stays a premise, by owner: A4 (live, RtPairADrv.rt_pairA_traces), alloc_laws at alP (         's plain
    bridge) / at alA (              's asan_laws), HP [] at the plain main entry (the plain wiring), HA [] at the hole
    (HA_init), tglob PhiP (the plain top) / PhiA (tglob_PhiA), the two no-stop facts (the NR theorem, its plain twin),
    the frame (       ), and T's definition (the top). *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes NodesRt Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import RtMSpec RtPairSim RtPairA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecAPair.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.JInstS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.A4EA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.A4EAw.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.A5PartnerA.
Module RMSAP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecAPair.
Import ListNotations.
Import ITree.Exc.

Local Notation knil := (kexc (fun (_ : Empty_set) (_ : PState) (_ : Model) => t_nil)).

(** the stdout buffer at every program start is the same *)
Lemma ps_so_init : forall r1 r2, ps_so (ps_init r1) = ps_so (ps_init r2).
Proof. intros. reflexivity. Qed.

Section A4EInst.
(* r10: at the AsanRes instance A5 builds from the start-up layout (W5D/InvMainGlueA.AR_main) *)
Context {CE__ : Ceiling} {RN__ : RunRnd} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.AsanRes}.

Theorem a4e_inst : rt_pairA_traces_stmt ->
  forall (PhiP PhiA : node -> Model -> Prop) (HP HA : list (bptr * Z) -> PState -> Model -> Prop) (alP' : rt_alloc),
    alloc_laws PhiP HP alP' -> alloc_laws PhiA HA RMSAP.alA ->
    forall cu u2win (stP : Z) (fuel : nat) (argv : list (list byte))
           (rP : list (word * word)) (bP mbP spP : word) (limP : Z)
           (rA : list (word * word)) (bA mbA spA : word) (limA : Z)
           (sP s0 : PState) (inp : ProcInput) (t : word) (mo : Model) (T : TSet),
      (* the hole's frame (       's startup_rtAH_target_fr, through mstrip_proc_eq) *)
      strip_eq mo (with_tid t (init_model rA bA mbA spA limA inp)) ->
      ps_so sP = ps_so s0 ->
      HP [] sP (with_tid t (init_model rP bP mbP spP limP inp)) -> HA [] s0 (clear_mat mo) ->
      tglob nstep_ok PhiP (rt_whole_g alP' cu u2win stP fuel (argv_Z argv) sP)
        (with_tid t (init_model rP bP mbP spP limP inp)) ->
      tglob nstep_ok PhiA (WmA cu u2win fuel argv s0) (clear_mat mo) ->
      (forall tr, ~ tstuck nstep_ok (rt_whole_g alP' cu u2win stP fuel (argv_Z argv) sP)
                         (with_tid t (init_model rP bP mbP spP limP inp)) tr) ->
      (forall tr, ~ tstuck nstep_ok (WmA cu u2win fuel argv s0) (clear_mat mo) tr) ->
      t_eq T (tsem nstep_ok nexit (rt_whole_g alP' cu u2win stP fuel (argv_Z argv) sP)
                (with_tid t (init_model rP bP mbP spP limP inp)) knil) ->
      t_eq (tsem nstep_ok nexit (WmA cu u2win fuel argv s0) (clear_mat mo) knil) T.
Proof.
  intros PAIR PhiP PhiA HP HA alP' LP LA cu u2win stP fuel argv rP bP mbP spP limP rA bA mbA spA limA sP s0 inp t mo T
    HF Hso H1 H2 G1 G2 N1 N2 HT.
  exact (a4e_wm PAIR PhiP PhiA HP HA alP' LP LA cu u2win stP fuel argv s0 sP
           (with_tid t (init_model rP bP mbP spP limP inp)) (clear_mat mo) T H1 H2
           (OBS_of_strip sP s0 _ _ Hso (hole_partner_strip mo rA bA mbA spA limA rP bP mbP spP limP inp t HF))
           G1 G2 N1 N2 HT).
Qed.
End A4EInst.
