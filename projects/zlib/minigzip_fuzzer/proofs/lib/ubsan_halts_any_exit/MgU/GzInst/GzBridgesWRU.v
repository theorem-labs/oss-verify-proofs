(** * MgU.GzInst.GzBridgesWRU — the keep variants of gz_comp's error-tail callees at MU's GzEnvW (S6, 2026-11-13; a
      PROPOSAL for S3's tree: the MU twin of        's plain GzInst/GzBridgesWR,      road (B))

    The 1.4 GzU/UGzCompE carries a refused write through its error tail by keep variants: [gz_error_stmt_r]
    (GzR/GzWriteApiE) and [UGzCompE.strerror_spec_ru] (GzWriteApiE.strerror_spec_r's text at MU's strerror entry).
    At W, [wr_refused] is MU's GzBridgesWEU [wr_refusedW], which reads only the ghost's fd table and file system, and
    neither callee's model moves either.  So each keep variant is its base contract with a model-only fact added,
    exactly as in the plain text, whose model-side lemmas ([tleaves], [fdfs_keep] and its closure lemmas, W's
    [g_malloc] / [g_free], gz_error's model) are used as they are:
    - [implM_keepLS], [cc_keepWU]: GzBridgesWR's [implM_keepL] / [cc_keepW] for any segments, at MU's genvW / gframeW;
    - [wr_all_keepWU]: [wr_all] of MU's [wr_refusedW] reads only the fd table and the file system;
    - [strerror_ru_of_baseU], [gz_error_r_of_baseU]: the two keep variants from the base contracts.
    No frame law is used. No Axiom, no Admitted. NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling
  SysStep Nodes ITree Exec Tac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzWriteApiE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require GzBridgesWR.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv GzEnvW GzBridgesWEU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require GzReadCallsG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require UGzCompE.
Import ListNotations.
Import OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.ITree.Exc.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** A leaf property joins any [implM] post (GzBridgesWR.implM_keepL, for any segments). *)
Lemma implM_keepLS : forall (segs : list Segment) {A} (m : M GSt A) s (Q : A -> GSt -> machine_state -> Prop)
    (W : GSt -> Prop) ms,
  implM segs m s Q ms ->
  GzBridgesWR.tleaves (fun r => match r with Ok p => W (snd p) | Unr => True end) (m s) ->
  implM segs m s (fun a s' ms' => Q a s' ms' /\ W s') ms.
Proof.
  intros segs A m s Q W ms H L. unfold implM in *. revert ms H L. generalize (m s) as t.
  induction t as [r|n k IH|k IH]; intros ms H L; cbn [impl GzBridgesWR.tleaves] in *.
  - eapply evt_mono; [exact H|]. intros ms' HQ. destruct r as [|[a s']]; cbn in *; [exact I| split; assumption].
  - eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp. exact (IH rsp _ (Hk rsp) (L rsp)).
  - destruct H as [bs H]. exists bs. exact (IH bs _ H (L bs)).
Qed.

(** [wr_all] of MU's [wr_refusedW] reads only the fd table and the file system. *)
Lemma wr_all_keepWU : forall (L : list (Z * Z)) s s', gs_fds s' = gs_fds s -> gs_fs s' = gs_fs s ->
  wr_all wr_refusedW s L -> wr_all wr_refusedW s' L.
Proof.
  intros L s s' E1 E2 H. unfold wr_all in *. eapply Forall_impl; [| exact H].
  intros [fd n] (p & off & data & G & Fp & R). exists p, off, data. unfold gfd in *. rewrite E1, E2. cbn [fst snd].
  split; [exact G|]. split; [exact Fp| exact R].
Qed.

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** A call contract at MU's GzEnvW over an act that keeps the fd table and the file system keeps any [W] of those. *)
Lemma cc_keepWU : forall (segs : list Segment) {A} pc stk O (act : M GSt A) X K O'
    (pre : gcl -> GSt -> mem -> word -> word -> word -> word -> word -> word -> word -> word -> word -> Prop)
    (R : A -> GSt -> mem -> word -> Prop) (W : GSt -> Prop),
  GzBridgesWR.fdfs_keep act -> (forall s s', gs_fds s' = gs_fds s -> gs_fs s' = gs_fs s -> W s -> W s') ->
  call_contract segs genvW gframeW pc stk O act X K O' pre R ->
  call_contract segs genvW gframeW pc stk O act X K O'
    (fun c s m sp a0 a1 a2 a3 a4 a5 a6 a7 => pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 /\ W s)
    (fun r s' m' a0' => R r s' m' a0' /\ W s').
Proof.
  intros segs A pc stk O act X K O' pre R W HK HW H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
    s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Henv [Hpre Ws] Hlo Hsp Hfc.
  pose proof (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c
                s lo Henv Hpre Hlo Hsp Hfc) as Hi.
  pose proof (implM_keepLS segs act s _ (fun s' => gs_fds s' = gs_fds s /\ gs_fs s' = gs_fs s) _ Hi (HK s)) as Hj.
  eapply implM_mono; [exact Hj|]. intros r s' ms' [HQ [E1 E2]].
  unfold gz_post in *.
  destruct HQ as (x0 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17
                  & E & H1 & H2 & H3 & H4 & H5).
  exists x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17. cbv beta.
  split; [exact E|]. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|].
  split; [exact H5| exact (HW s s' E1 E2 Ws)].
Qed.

Context {DS IS : Type}.
Variable gops : gz_ops (M GSt) gptr DS IS.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
Hypothesis GBIND : forall A B (x : M GSt A) (f : A -> M GSt B), gbind gops x f = mbind x f.
Hypothesis GMALLOC : forall n, GzBridgesWR.fdfs_keep (gmalloc gops n).
Hypothesis GFREE : forall o, GzBridgesWR.fdfs_keep (gfree gops o).

(** strerror at MU's entry, the refusals kept: UGzCompE's [strerror_spec_ru] from MU's base contract. *)
Lemma strerror_ru_of_baseU : forall ss,
  MgU.GzR.GzReadCallsG.strerror_spec UImage.usegs gops ss genvW gframeW ->
  UGzCompE.strerror_spec_ru gops genvW gframeW ss wr_refusedW.
Proof using GRET.
  intros ss H L O Kx e He.
  apply (cc_keepWU _ _ _ O (gret gops tt) [] Kx (fun _ => O) _ _ (fun s => wr_all wr_refusedW s L));
    [rewrite GRET; apply GzBridgesWR.fdfs_keep_ret| exact (wr_all_keepWU L)| exact (H O Kx e He)].
Qed.

(** gz_error, the refusals kept (for any segments; UGzCompE takes it at its [usegs]). *)
Lemma gz_error_r_of_baseU : forall (segs : list Segment) pc_of stack_of,
  gz_error_stmt segs gops pc_of stack_of gaddr genvW gframeW ->
  gz_error_stmt_r segs gops pc_of stack_of gaddr genvW gframeW wr_refusedW.
Proof using GRET GBIND GMALLOC GFREE.
  intros segs pc_of stack_of H L g err msg M Orest nxt inp outp start skip how eof past rst pad0 pad1
    H1 H2 H3 H4 H5 H6 H7 H8 H9. cbv zeta.
  apply (cc_keepWU _ _ _ _ (gz_error gops g err msg) [] _ _ _ _ (fun s => wr_all wr_refusedW s L));
    [exact (GzBridgesWR.fdfs_keep_gz_error gops GRET GBIND GMALLOC GFREE g err msg)| exact (wr_all_keepWU L)|].
  exact (H g err msg M Orest nxt inp outp start skip how eof past rst pad0 pad1 H1 H2 H3 H4 H5 H6 H7 H8 H9).
Qed.

End WithCeiling.
