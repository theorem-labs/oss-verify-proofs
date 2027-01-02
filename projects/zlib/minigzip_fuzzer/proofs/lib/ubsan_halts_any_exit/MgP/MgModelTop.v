(** * MgP.MgModelTop — minigzip_fuzzer's program model is safe at forced_only (            , 2026-11-03; TL 18:14Z
      item 3)

    [prog_mg_model_ok]: GzM/MDriver's [prog_g_model_ok] for MgProg's [prog_mg] (minigzip's adapter over        's
    [mg_fuzz_one] at gr_opsMg), from MgHrun's two hypotheses: [HCALL] (one call keeps the fd table and fsinv and
    returns 0 or -1; S3's top plus the fd-table clause, note 18:25Z) and [OUT] (the adapter's line).  [fsinv] (the
    file-system premise on minigzip's names) stays abstract, as in MDriver. NEW. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode Ceiling Image.
(*        m26 (#2049): launch clauses 2 and 3 in Lib/WalkSafe's form, LEMMA HYPOTHESES ONLY *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import WalkSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe STree Malloc Stdio Driver Prog KInv KStep KStepC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioHarness GzioNodes GzioNodesFO.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzProg GzOpenMg GzOpsMg GzModelsRS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MOwn MDriver MSafeFO.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgP Require Import MgProg MgDriver MgHrun.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Section MgTop.
Context {CE__ : Ceiling}.
Variable rstage : Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Variable strerror : Z -> list Z.
Variable out : list Z -> Monad.M GSt unit.
Local Notation gops := (gr_opsMg vsnprintf).
Variable fsinv : Fs.Fs -> Prop.

Hypothesis HCALL : forall Y d, Forall (fun b => 0 <= b < 256) d ->
  mspec_fo (hinvM fsinv Y) (mg_fuzz_one gops gfuel strerror d) (fun rc s mo => hinvM fsinv Y s mo /\ (rc = 0 \/ rc = -1)).
Hypothesis OUT : forall X F FS l, (l = [48; 10] \/ l = [45; 49; 10]) ->
  mspec_fo (own_k X F FS) (out l) (fun _ => own_k X F FS).

Theorem prog_mg_model_ok : forall segs pc ph lim en inp,
  segs_ok segs ->
  valid_entry (mkImage segs pc ph) en inp ->
  valid_input_either inp ->
  fsinv (in_fs inp) ->
  (*        m26 (MgDriver m23 / MDriver p7d1): launch clauses 3 and 2, LEMMA HYPOTHESES ONLY (                     ) *)
  cwd_off_rootb (in_cwd inp) = true -> links_off_proc_sysb (in_fs inp) = true ->
  bv_unsigned (en_sp en) - stack_max_size = alloc_ceiling ->
  let mo := with_vdso (Vdso.vdso_run_init (StackLayout.ed_vdso (en_draw en))) (init_model (segments_reserved segs) (en_brk en) (en_mmap_base en) (en_sp en) lim inp) in
  leaves_unreachable_m nstep_fo (prog_mg gops gfuel strerror out segs rstage mo (in_argv inp)) mo
  /\ tsafe nstep_fo nsafe (prog_mg gops gfuel strerror out segs rstage mo (in_argv inp)) mo.
Proof.
  exact (prog_r_model_ok rstage (run_mg gops gfuel strerror out) fsinv
           (mg_hrun vsnprintf gfuel strerror out fsinv HCALL OUT)).
Qed.

End MgTop.
