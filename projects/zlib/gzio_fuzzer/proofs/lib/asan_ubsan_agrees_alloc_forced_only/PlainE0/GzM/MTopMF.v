(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState ITree Nodes Decode Ceiling Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad MSafe STree Malloc Stdio Driver Prog KInv KStep KStepC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MOwn MHandle MDriver MApiS MHarnessP MHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzM Require Import MHarnessMF MDriverMF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section TopMF.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Context {ISI__ : MHandle.ISInv IS}.
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).
Variables (dsinv : bool -> DS -> Prop) (obound : gzst gptr DS IS -> Z).
Variable wcost : Z -> Z.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> Monad.M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> Monad.M GSt Z.
Variable i_init2 : Monad.M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> Monad.M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> Monad.M GSt Z.
Variable gfuel : nat.
Variable out : list Z -> Monad.M GSt unit.
Variable rstage : Z.
Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                               i_reset i_end).
Local Notation hops := (hzops out).

Hypothesis ROWS : api_rows dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                    d_end i_init2 i_inflate i_reset i_end gfuel.
Hypothesis PF80 : pf80 vsnprintf.
Hypothesis OUT : forall X F FS l, (l = [48; 10] \/ l = [45; 49; 10]) ->
  mspec (own_k X F FS) (out l) (fun _ => own_k X F FS).
Variables OB WMAX : Z.
Hypothesis OB0 : forall g : gzst gptr DS IS, g_size g = 0 -> s_ain (g_strm g) = 0 -> g_seek g = 0 -> obound g <= OB.
Hypothesis WC : forall k, 0 <= k <= KMAX -> wcost k <= WMAX.
Hypothesis WMAX_nn : 0 <= WMAX.
Hypothesis CAP : OB + 3 * WMAX < WFILE_MAX.

(** The patched harness, called as [main_model] calls [run]. *)
Definition run_p (cfg : Z) (payload : list Z) : Monad.M GSt Z := target_run_p gops hops gfuel payload [cfg].

Theorem gz_prog_p_model_ok_mf : forall segs pc ph lim en inp,
  segs_ok segs ->
  valid_entry (mkImage segs pc ph) en inp ->
  valid_input_either inp ->
  gz_fs_ok (in_fs inp) ->
  bv_unsigned (en_sp en) - stack_max_size = alloc_ceiling ->
  let mo := with_vdso (Vdso.vdso_run_init (StackLayout.ed_vdso (en_draw en)))
              (init_model (segments_reserved segs) (en_brk en) (en_mmap_base en) (en_sp en) lim inp) in
  leaves_unreachable_m nstep (prog_run rstage run_p segs mo (in_argv inp)) mo
  /\ tsafe nstep nsafe (prog_run rstage run_p segs mo (in_argv inp)) mo.
Proof.
  intros segs pc ph lim en inp Hsegs Hve Hvi Hfs Htop.
  refine (prog_run_model_ok_mf rstage run_p gz_fs_ok _ segs pc ph lim en inp Hsegs Hve Hvi Hfs Htop).
  intros X cfg payload FS HFS Hd. unfold run_p.
  exact (h_target_run_p_mf dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
           d_end i_init2 i_inflate i_reset i_end gfuel out ROWS PF80 OUT OB WMAX OB0 WC WMAX_nn CAP
           X payload [cfg] FS HFS Hd).
Qed.

End TopMF.
