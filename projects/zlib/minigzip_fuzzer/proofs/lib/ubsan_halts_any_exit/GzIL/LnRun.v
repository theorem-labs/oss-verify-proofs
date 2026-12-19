(*         2026-11-02 (HNE-2 plain P5a, gzio): the line's machine runs as gzio's. The ported J6P walks state their runs
   with the top-level CatSim.msteps over a PropExec.mkst state (the FP registers from the FPState context); gzio's
   implM proofs reason with Lib.Exec.msteps / evt over Lib.MState.MS states. Both are the same steps of lps's
   RiscvSemantics.step: a CatSim run is an Exec run, and mkst at the FP state (F, fc) is MS at (F, fc) with no
   reservation. NEW. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require PropExec CatSim.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Exec MState.

Lemma msteps_line_gz : forall segs a b, CatSim.msteps segs a b -> Exec.msteps segs a b.
Proof.
  intros segs a b H. induction H as [ms | ms ms' ms'' Hs Hstep _ IH].
  - apply Exec.msteps_refl.
  - eapply Exec.msteps_cons; [exact (conj Hs Hstep) | exact IH].
Qed.

Lemma evt_of_line_msteps : forall segs (Q : machine_state -> Prop) a b,
  CatSim.msteps segs a b -> Q b -> Exec.evt segs Q a.
Proof. intros segs Q a b H HQ. exists b. split; [exact (msteps_line_gz segs a b H) | exact HQ]. Qed.

Lemma mkst_MS : forall (F : bvmap 5 word) (fc : bv 32) (R : bvmap 5 word) (pc : word) (m ro : word -> option byte),
  @PropExec.mkst (PropExec.mkFP F fc) R pc m ro = MState.MS R F pc fc None m ro.
Proof. reflexivity. Qed.
