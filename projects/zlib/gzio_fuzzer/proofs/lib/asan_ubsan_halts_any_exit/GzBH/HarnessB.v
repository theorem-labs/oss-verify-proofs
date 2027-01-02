(* SPDX-License-Identifier: MIT *)
(* zlib 1.4 read-side credit rows and cr_pcr_rows14 ported from projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAH/HarnessA.v ; nothing else changed *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require R_unwind_chain.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require D_defs.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** LLVMFuzzerTestOneInput on the ASan image, and the return address of its one call (target_run); the patches
    leave both where they are (only the harness's own code and what follows it change). *)
Definition harness_entry_A : Z := 0x865d0.
Definition harness_ret_A : Z := 0x864cc.

(** What the driver gives the harness: free stack, runtime credits, live-chunk room, fake-frame depth. *)
Definition FUZZ_STACK_GZ : Z := 0x40000.
Definition FUZZ_CR_GZ : Z := 2 ^ 34.
Definition FUZZ_LIVE_GZ : Z := 50.
Definition FUZZ_FK_GZ : nat := 10.
(** The harness's own fake frame: one credit. *)
Definition HARNESS_FRAME_CR : Z := 1.


Section HarnessB.
Context {St ptr DS IS Cl : Type}.
Variable gops : gz_ops (@M St) ptr DS IS.
Variable hops : h_ops (@M St).
Variable gfuel : nat.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
(** The client's own live chunks and fake frames (GzB/GzContractsB's). *)
Variable cl_live : Cl -> list (Z * Z).
Variable cl_frames : Cl -> list (Z * nat).
Variable RT : rt_sig.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.

Local Notation envA := (env_A addr env cl_live cl_frames RT).

Definition fuzz_gz : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z)
         (Σ : rts RT) (PMc : Model -> Prop) (cf : config) (d : list Z) (Data : Z),
  envA Σ c s m [] sp tp lo ->
  lo + FUZZ_STACK_GZ <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  ra = wz harness_ret_A -> R_unwind_chain.fp_stop (bv_unsigned sp) (bv_unsigned s0) ->
  a0 = wz Data -> a1 = wz (zlen d) ->
  bytes_at bsegs m Data (gz_bytes d) -> Forall (fun x => 0 <= x < 256) d -> client c s sp Data (zlen d) ->
  0 < Data -> Data + zlen d <= lo -> zlen d < 2 ^ 26 ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n) [(Data, zlen d)] ->
  (0 < zlen d -> exists p n, In (p, n) (cl_live c) /\ p <= Data /\ Data + zlen d <= p + n) ->
  (exists v, rw_cells bsegs m D_defs.ERRNO_A [C4 v]) ->
  (exists g, ro_cells bsegs m D_iface.SSP_GUARD [C8 g]) ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ m -> call_ok RT Σ m sp lo -> bv_unsigned sp <= rt_ceil RT Σ ->
  (length (rt_frames RT Σ) + FUZZ_FK_GZ <= FRAMES_MAX)%nat -> FUZZ_CR_GZ <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + FUZZ_LIVE_GZ <= LIVE_MAX ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc harness_entry_A m)) cf ->
  implMA bsegs node nstep obsF (fuzz_one_p gops hops gfuel d) s
    (fun r s' cf' => exists Σ' : rts RT,
       ASTA RT Σ' (fun _ => True)
         (fun ms' => gz_post bsegs (envA Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                       c s m lo ERRNO_IV [] (fun _ => [])
                       (fun r0 _ m' a0' => a0' = gzw r0 /\ exists v, rw_cells bsegs m' D_defs.ERRNO_A [C4 v]) r s' ms'
                     /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms')) cf'
       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - FUZZ_CR_GZ <= rt_credit RT Σ'
       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ))%nat)
    cf.

End HarnessB.

(** The fake-stack credit budget ([credit_budget]), at the instance's counts. *)
Definition credit_budget (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) : Prop :=
  (forall fn, (fk_of fn < FUZZ_FK_GZ)%nat /\ 0 <= cr_of fn)
  /\ (forall fn1 fn2 fn3 fn4, HARNESS_FRAME_CR + cr_of fn1 + cr_of fn2 + cr_of fn3 + cr_of fn4 <= FUZZ_CR_GZ).

(** The decoded plan has at most two operations: four gz calls per run (gzopen, the two, gzclose). *)

(** Any counts with at most one nested fake frame and at most a quarter of the budget (less the harness's own
    credit) per function satisfy it: CRED at the final [fk_of] / [cr_of] table, once each function's [cr_of]
    (its fake frames and its mallocs' [mcost] charges) is bounded. *)

(** a function's own fake frame (counts:
    one for gzgetc, gzgetc_, gzputc and gzprintf) and, when a path of the call table reaches deflate's family
    (deflateInit2_ from gz_init, deflate / deflateReset from gz_comp, deflateParams from gzsetparams, deflateEnd from
    gzclose_w), the deflate family's ZA_FRAMES = 8 (GzBInst/GzCalleeTabB's cfkA).  The edges: gz_comp, gz_zero and
    gz_write over gz_init / gz_comp; gzfwrite, gzputs over gz_write; gzputc over gz_write and gz_zero (+ its own);
    gzvprintf over gz_init / gz_comp / gz_zero, gzprintf over gzvprintf (+ its own); gzflush over gz_zero / gz_comp;
    gzsetparams; gzclose_w over gz_zero / gz_comp; gzclose over gzclose_w.  The read side reaches no deflate call. *)
Definition fk_pcr (fn : gz_fn) : nat :=
  match fn with
  | FGzgetc | FGzgetc_ => 1%nat
  | FGz_init | FGz_comp | FGz_zero | FGz_write | FGzfwrite | FGzputs | FGzvprintf | FGzflush | FGzsetparams
  | FGzclose_w | FGzclose => 8%nat
  | FGzputc | FGzprintf => 9%nat
  | _ => 0%nat
  end.

(** The rows the gz proofs' fake-frame premises read (deflate's family at 8; the callee orders, a caller's own frame
    one more). *)

Definition mc1_A : Z := 134217728.
(** ZA_DINITG_COST (A/Zg_dinit_ifaceGA), written by its sizes (2 ^ 16: the relocation pass moves a
    literal in the text range). *)
Definition crd_A : Z := mcost 5968 + 4 * mcost (2 ^ 16) + 16.
Definition cri_A : Z := 3 * mc1_A + crd_A.

Lemma crd_A_val : crd_A = 473956368.
Proof. unfold crd_A, mcost. reflexivity. Qed.

Lemma cri_A_val : cri_A = 876609552.
Proof. unfold cri_A, mc1_A. rewrite crd_A_val. reflexivity. Qed.
Definition cr_pcr (fn : gz_fn) : Z :=
  match fn with
  | FGzopen | FGz_open => 2 * mc1_A
  | FGz_error | FGz_avail | FGzclose_r | FGzseek64 => mc1_A
  | FGzbuffer | FGzrewind | FGztell | FGzoffset | FGzeof | FGzerror | FGzclearerr => 0
  | FGzseek => mc1_A + 3328
  | FGz_init | FGz_write | FGz_zero | FGz_comp => cri_A
  | FGzputs => cri_A + 208 + mc1_A
  | FGzfwrite => cri_A + 3328 + mc1_A
  | FGzflush => 2 * cri_A + 12 + mc1_A
  | FGzsetparams => 2 * cri_A + 15 + mc1_A
  | FGzputc => 2 * cri_A + 14 + mc1_A
  | FGzvprintf => 2 * cri_A + 13631500 + 2 * mc1_A
  | FGzprintf => 2 * cri_A + 13631501 + 2 * mc1_A
  | FGzclose | FGzclose_w => 2 * cri_A + 12 + mc1_A
  | FGz_look | FGzdirect => 4 * mc1_A
  (* zlib 1.4, the read side on the empty file:
     gz_fetch = gz_look + gz_decomp (GzB/PGzfetchB's Hres); gz_read = gz_fetch + 2 gz_error (its inlined gz_skip's
     and its copy loop's end of input: GzBS/PGz_readBK's Hres); gzread / gzfread sit on gz_read; gzungetc = gz_look +
     gz_fetch + gz_error (GzB/PGzungetcOkB); gzgets = 2 gz_fetch + gz_error (GzB/PGzgetsOkB); gzgetc = gz_read +
     gz_error + 1 (GzB/PGzgetcOkB).  1.3.1's rows were 5 / 6 / 7 / 7 + 1 small mallocs. *)
  (* ON THE COMBINED IMAGE gz_skip is a function of its own,
     with a credit budget of at least gz_fetch + gz_error = 7 (PGzskipB's Hres).  It is no gz_fn and has no row
     here; its callers' rows carry it:
     gz_read = skip + gz_fetch + gz_error = 14 (GzBS/PGz_readBK's Hres; A: 8), gzread / gzfread on it (14);
     gzungetc = gz_look + skip + gz_error = 12 (GzB/PGzungetcOkB's Hres; A: 11); gzgets = gz_fetch + skip = 13 (as
     A); gzgetc / gzgetc_ = gz_read + gz_error + 1 = 15 + 1 (A's form of the sum, kept; A: 9 + 1). *)
  | FGzungetc => 12 * mc1_A
  | FGz_decomp => 2 * mc1_A
  | FGz_fetch => 6 * mc1_A
  | FGz_read | FGzread | FGzfread => 14 * mc1_A
  | FGzgets => 13 * mc1_A
  | FGzgetc | FGzgetc_ => 15 * mc1_A + 1
  end.

Lemma credit_budget_pcr : credit_budget fk_pcr cr_pcr.
Proof.
  unfold credit_budget, FUZZ_FK_GZ, FUZZ_CR_GZ, HARNESS_FRAME_CR. split.
  - intros fn. destruct fn; cbn [fk_pcr cr_pcr]; rewrite ?cri_A_val; unfold mc1_A; lia.
  - intros fn1 fn2 fn3 fn4.
    assert (B : forall fn, 0 <= cr_pcr fn <= 4294967295)
      by (intros fn; destruct fn; cbn [cr_pcr]; rewrite ?cri_A_val; unfold mc1_A; lia).
    pose proof (B fn1). pose proof (B fn2). pose proof (B fn3). pose proof (B fn4). lia.
Qed.

(** The rows' leaf premises (for the instance's composition): gz_error's and gzopen's mallocs (PGz_errorB's
    [Hcr_e], PGz_openB2's [Hcr2]), gz_look's three (PGzlookOkB), gz_init's (PGzinitB, at CRD = [crd_A]), the read
    side's orders, gzclose's and gzseek's table facts (CR_CLOSE_A's at C = 1, K = 12, PHI0 = 0; CR_SEEK_A's). *)
Lemma cr_pcr_rows :
  mcost 1 <= cr_pcr FGz_error /\ 2 * mcost 1 <= cr_pcr FGzopen
  /\ 2 * 134217728 + mcost 7176 + cr_pcr FGz_avail <= cr_pcr FGz_look
  /\ 2 * 134217728 + crd_A + cr_pcr FGz_error <= cr_pcr FGz_init
  /\ cr_pcr FGz_look + cr_pcr FGz_error <= cr_pcr FGzungetc
  /\ cr_pcr FGz_look <= cr_pcr FGz_fetch /\ cr_pcr FGz_fetch <= cr_pcr FGz_read
  /\ cr_pcr FGz_read <= cr_pcr FGzread /\ cr_pcr FGz_read <= cr_pcr FGzfread
  /\ cr_pcr FGz_read + 1 <= cr_pcr FGzgetc /\ cr_pcr FGz_read + 1 <= cr_pcr FGzgetc_
  /\ cr_pcr FGz_fetch <= cr_pcr FGzgets /\ cr_pcr FGz_look <= cr_pcr FGzdirect
  /\ cr_pcr FGz_error <= cr_pcr FGzclose_r /\ cr_pcr FGzclose_r <= cr_pcr FGzclose
  /\ 2 * (cr_pcr FGz_init + 1 * 0) + 12 + cr_pcr FGz_error <= cr_pcr FGzclose
  /\ cr_pcr FGzrewind <= cr_pcr FGzseek64 /\ cr_pcr FGzseek64 <= cr_pcr FGzseek
  /\ cr_pcr FGzrewind + (1 + 12) * 256 <= cr_pcr FGzseek
  /\ (forall fn, 0 <= cr_pcr fn).
Proof.
  assert (M1 : mcost 1 = 134217728) by (unfold mcost; reflexivity).
  assert (M2 : mcost 7176 = 134217728) by (unfold mcost; reflexivity).
  rewrite M1, M2, crd_A_val. cbn [cr_pcr]. rewrite ?cri_A_val. unfold mc1_A.
  repeat split; try lia.
  intros fn. destruct fn; cbn [cr_pcr]; rewrite ?cri_A_val; unfold mc1_A; lia.
Qed.

(** the credit premises of GzB/PGzfetchB, GzBS/PGz_readBK,
    GzB/PGzungetcOkB, GzB/PGzgetsOkB and GzB/PGzgetcOkB at the table. *)
Lemma cr_pcr_rows14 :
  cr_pcr FGz_look + cr_pcr FGz_decomp <= cr_pcr FGz_fetch
  /\ cr_pcr FGz_fetch + cr_pcr FGz_error + cr_pcr FGz_error <= cr_pcr FGz_read
  /\ cr_pcr FGz_decomp + cr_pcr FGz_error <= cr_pcr FGz_read
  /\ cr_pcr FGz_look + cr_pcr FGz_fetch + cr_pcr FGz_error <= cr_pcr FGzungetc
  /\ cr_pcr FGz_fetch + cr_pcr FGz_fetch + cr_pcr FGz_error <= cr_pcr FGzgets
  /\ cr_pcr FGz_read + cr_pcr FGz_error + 1 <= cr_pcr FGzgetc
  /\ cr_pcr FGz_read + cr_pcr FGz_error + 1 <= cr_pcr FGzgetc_.
Proof. cbn [cr_pcr]. unfold mc1_A. repeat split; lia. Qed.
