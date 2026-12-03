(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/D_main.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 71 of its 106 lines of code are new or changed and 141 lines of the source are left out. *)
(** * GzBDrv.D_topG — gzio's driver from main's entry, composed, and [T_gz]'s two exit facts

    [drv_realizes_g]: GzBDrv/D_mainG's [main_realizesG] with its file branch [FILE_G] discharged by GzBDrv/D_fileG's
    [file_cpsE_g]; what is left are the driver's contracts (A/D_main's, with the open at forced_only, gzio's line and
    exit contracts [vprintf_line_icontract] / [exit_contract_l], and one harness call [fuzz_one_g]) and the
    call's facts: its result is 0 or -1, and the file systems it starts on keep [FSOK].
    [T_gz_no_kill] / [T_gz_exits]: [T_NOKILL] / [T_EXITS] of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzHaltsA.v at [T := T_gz rc_of fs_of], for any [rc_of]
    and [fs_of]: the run writes, then exits with 0 or 2.  [T_gz_nil]: [T_NIL] of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzHaltsA.v (the empty trace is in). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ImageA RzCPS NodesA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim Canon Stdio Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_iface D_defs D_kit D_libiface D_clx D_trdefs D_trpro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import SoLines.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAT Require Import RzMustExitA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBDrv Require Import DrvT DrvDefs D_mainG D_fileG.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section TopG.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Variable XENV : mem -> Prop.
Variable XENV_FP : list (Z * Z).
Variable LIB : mem -> Prop.
Variable rc_of : list Z -> Fs -> Z.
Variable fs_of : Fs -> Fs.
Variable FSOK : Fs -> Prop.
Hypothesis AF : art_facts RT.
Hypothesis AF_DRV : forall Σ m, ART RT Σ m -> drv_consts m.
Hypothesis CLS : close_contract RT.
Hypothesis MAL : malloc_contract_ok RT.
Hypothesis FRE : free_contract_ok RT.
Hypothesis FRN : free_null_contract_ok RT.
Hypothesis MCP : memcpy_icontract RT e_memcpy.
Hypothesis RFILE : read_icontract_file RT.
Hypothesis RDIR : read_icontract_dir RT.
Hypothesis FPR : fprintf_stderr_icontract RT OUT_rep ERR_rep IO_FP.
Hypothesis FWR : fwrite_stderr_icontract RT OUT_rep ERR_rep IO_FP.
Hypothesis OPCF : open_contract_fo RT.
Hypothesis OPR : open_refused_contract RT.
Hypothesis FUZZ : fuzz_one_g RT OUT_rep ERR_rep IO_FP LIB rc_of fs_of FSOK.
Hypothesis VPRL : vprintf_line_icontract RT OUT_rep ERR_rep IO_FP.
Hypothesis EXC : exit_contract RT XENV OUT_rep ERR_rep.
Hypothesis EXCL : exit_contract_l RT OUT_rep ERR_rep XENV.
Hypothesis RC01 : forall d FS, rc_of d FS = 0 \/ rc_of d FS = -1.
Hypothesis FSOK_of : forall FS, FSOK FS -> FSOK (fs_of FS).
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis XENV_loc : fp_local XENV_FP XENV.
Hypothesis LIB_loc : fp_local LIB_FP LIB.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis XENV_img : forall x, in_ranges XENV_FP x -> client_static x /\ ~ drv_cell x /\ outside IO_FP x /\ outside LIB_FP x.
Hypothesis XTR : tr_xenv XENV XENV_FP.

Theorem drv_realizes_g : forall argvb fs, valid_argv argvb -> FSOK fs ->
  forall c, START RT OUT_rep ERR_rep XENV LIB argvb fs c -> rz bsegs c (T_gz rc_of fs_of argvb fs).
Proof using AF AF_DRV CLS MAL FRE FRN MCP RFILE RDIR FPR FWR OPCF OPR FUZZ VPRL EXC EXCL RC01 FSOK_of OUT_loc ERR_loc XENV_loc
  LIB_loc IO_img XENV_img XTR.
  intros argvb fs VARGV HFS.
  exact (main_realizesG RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB argvb fs rc_of fs_of AF AF_DRV MAL RDIR FPR OPCF OPR EXC VARGV
           OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
           (file_cpsE_g RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB argvb fs rc_of fs_of FSOK AF AF_DRV CLS MAL FRE FRN MCP RFILE FPR
              FWR FUZZ VPRL EXC EXCL RC01 FSOK_of HFS VARGV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img XTR)).
Qed.

End TopG.

(** [T_gz]'s exit facts. *)

Lemma is_prefix_in : forall {A : Type} (l1 l2 : list A) (x : A), is_prefix l1 l2 -> In x l1 -> In x l2.
Proof.
  intros A l1. induction l1 as [|a l1 IH]; intros l2 x Hp Hin; [destruct Hin|].
  destruct l2 as [|b l2]; [destruct Hp|]. destruct Hp as [-> Hp].
  destruct Hin as [-> | Hin]; [left; reflexivity| right; exact (IH l2 x Hp Hin)].
Qed.

Lemma evws_write : forall cs e, In e (evws cs) -> exists fd b, e = WriteEv fd b.
Proof.
  assert (EW : forall fd bs e, In e (evw fd bs) -> exists fd' b, e = WriteEv fd' b).
  { intros fd bs e H. unfold evw in H. apply in_map_iff in H as (b & <- & _). eexists; eexists; reflexivity. }
  intros cs. induction cs as [|c cs IH]; intros e H; [destruct H|].
  destruct cs as [|c' cs'].
  - exact (EW _ _ e H).
  - change (evws (c :: c' :: cs')) with (evw (fst c) (snd c) ++ evws (c' :: cs')) in H.
    apply in_app_or in H as [H|H]; [exact (EW _ _ e H)| exact (IH e H)].
Qed.

Lemma ct_events_in : forall FS ct e, In e (ct_events FS ct) ->
  (exists fd b, e = WriteEv fd b) \/ e = ExitEv (Z_to_bv 64 (ct_code ct)) FS.
Proof.
  intros FS ct e H. unfold ct_events in H. apply in_app_or in H as [H|[H|[]]].
  - left. exact (evws_write _ e H).
  - right. symmetry. exact H.
Qed.

Lemma gz_ctrace_code : forall rc_of fs_of argv FS,
  ct_code (fst (gz_ctrace_of rc_of fs_of argv FS)) = 0 \/ ct_code (fst (gz_ctrace_of rc_of fs_of argv FS)) = 2.
Proof.
  intros rc_of fs_of argv FS. unfold gz_ctrace_of.
  destruct (negb (Z.of_nat (length argv) =? 2)); [right; reflexivity|]. cbv zeta.
  destruct (open_class (nth 1 argv []) FS); [right; reflexivity| right; reflexivity| apply gz_file_trace_code].
Qed.

Theorem T_gz_no_kill : forall rc_of fs_of argv FS, no_kill (T_gz rc_of fs_of argv FS).
Proof.
  intros rc_of fs_of argv FS tr sig f HT Hin. unfold T_gz, gz_events in HT.
  destruct (ct_events_in _ _ _ (is_prefix_in _ _ _ HT Hin)) as [(fd & b & E)|E]; discriminate E.
Qed.

Theorem T_gz_exits : forall rc_of fs_of argv FS, exits_in AnyExit.codes (T_gz rc_of fs_of argv FS).
Proof.
  intros rc_of fs_of argv FS tr code f HT Hin. unfold T_gz, gz_events in HT.
  destruct (ct_events_in _ _ _ (is_prefix_in _ _ _ HT Hin)) as [(fd & b & E)|E]; [discriminate E|].
  injection E as -> _. apply in_byte_codes.
  destruct (gz_ctrace_code rc_of fs_of (argv_Z argv) FS) as [-> | ->]; lia.
Qed.

Theorem T_gz_nil : forall rc_of fs_of argv FS, T_gz rc_of fs_of argv FS [].
Proof. intros rc_of fs_of argv FS. unfold T_gz. apply is_prefix_nil. Qed.
