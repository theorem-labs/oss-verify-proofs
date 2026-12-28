(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: copied from lib/Reusable/YL0x.v. *)
(* Modified by Theorem Labs, 2026-11: copied from proofs/libreac/fuzz_scene/lib/Reusable/YL0x_cfw.v, with its module paths, module names and addresses changed. *)
(* Modified by Theorem Labs, 2026-10: ported from libreac/fuzz_decode proofs/libreac/fuzz_decode/lib/U/Reusable/YL0x_cfw.v for libdiginet/fuzz_decode; 3 image values moved to fuzz_decode's binaries by symbol and offset (provenance/evidence/k2/k2-values.tsv); module path OSSVerify.Proofs.libdiginet.fuzz_decode.lib. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the ProcInput repack of the last four files; stack_tail_end, auxv_bytes_range and the argv rewrites as in the plain twins; the hypothesis theorems over the ProcInput launch); internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-12: module names: AgreeLift and 15 other modules in place of removed files with the same code; Reusable.YK0h and 14 other modules in place of removed files that only loaded them. *)
From OSSVerify.Proofs.libdiginet.fuzz_decode.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool String.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.libdiginet.fuzz_decode.lib.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YK1a YK15 YK0k YK0n
  YP0n.
From OSSVerify.Proofs.libdiginet.fuzz_decode.lib.Reusable Require Import YP0m YP0e YP09 YP02 YP0l YP0k YP06 YP08 YP03
  YP0f YP04.
From OSSVerify.Proofs.libdiginet.fuzz_decode.lib.Reusable Require Import YO05 YO00.
From OSSVerify.libdiginet.fuzz_decode.images Require Import Ubsan.
From OSSVerify.Proofs.libdiginet.fuzz_decode.lib.Reusable Require Import YN3v.
From OSSVerify.Proofs.libdiginet.fuzz_decode.lib.U.Reusable Require Import YH00 YH01 YH03 YN3e YN35 YN3f YN3g YN34 YN3i
  YN3b YL0v YL0k YL0p.
From OSSVerify.Proofs.libdiginet.fuzz_decode.lib.Reusable Require Import YM05.
From OSSVerify.Proofs.libdiginet.fuzz_decode.lib.Reusable Require Import YO0d.
From OSSVerify.Proofs.libdiginet.fuzz_decode.lib.U.Reusable Require Import YH02 YL0x.
From OSSVerify.Proofs.libdiginet.fuzz_decode.lib.Reusable Require Import YK15_cfw YP03_cfw.
From OSSVerify.Proofs.libdiginet.fuzz_decode.lib.U.Reusable Require Import YN35_cfw SymTac_cfw YL0v_cfw YL0p_cfw.
From OSSVerify.Proofs.libdiginet.fuzz_decode.lib Require Import SlotAgree AgreeLift.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope bv_scope.
Open Scope Z_scope.
Section a. Context {fx : YK11.FPState} {rc : YM05.RunCeil}.
Section b.
Local Set Default Proof Using "All".
Variable sp : word.
Variable a0 path : list byte.
Variable inp : ProcInput.
Variables mbase brk : word.
Variable tid : word.
Variable rnd : EntryDraw.
Local Notation envp := (in_envp inp) (only parsing).
Hypothesis Hargv : in_argv inp = [a0; path].
Hypothesis Hsp : valid_sp sp.
Hypothesis Hva : valid_argv [a0; path].
Hypothesis Hve : valid_envp envp.
Hypothesis Hvl : valid_launch inp.
Hypothesis Hlau : entry_launch_ok_va Sv48 (mkEntry sp brk mbase rnd) inp.
Hypothesis Hfits : entry_stack_fits sp [a0; path] envp.
Lemma HvaI : valid_argv (in_argv inp). Proof. rewrite Hargv. exact Hva. Qed.
Hypothesis Hlen60 : Z.of_nat (length path) <= 60.
Theorem src0_read_error_cf : forall (E : env) ms model,
env_agree 10 (E_main sp inp tid rnd) E ->
st_ok src0segs E ss_rderr ms ->
runs_at (bv_unsigned sp) (ms_mem ms) (runs_main true sp inp rnd) ->
m_halted model = None -> m_vm_lazy model = [] -> fdchan (Z_to_bv 64 2) (Z_to_bv 64 2) model ->
crealizes src0_msyms (mkCfg ms model) (diag (msg_read_error path) (m_fs model)).
Proof.
intros E ms model HEA HS HR Hh Hlz Hfd2. unfold runs_main in HR. rewrite Hargv in HR.
pose proof (stack_tail_end src0segs Ubsan_phdrs inp mbase Ubsan_init_pc sp brk rnd Hsp HvaI Hve Hvl Hlau) as STE. rewrite ?Hargv in STE.
unfold diag, wr, ex, ch_stderr. rewrite msg_read_error_eq.
pose proof (layout_facts src0segs Ubsan_phdrs inp mbase Ubsan_init_pc sp brk rnd Hsp HvaI Hve Hvl Hlau) as L. rewrite ?Hargv in L. pose proof (auxv_bytes_range (kb_rseq (in_kernel inp))) as ARL. unfold SP_LO, SP_HI in L.
pose proof (z_argv_bounds src0segs Ubsan_phdrs inp mbase Ubsan_init_pc sp brk rnd Hsp HvaI Hve Hvl Hlau 1 ltac:(rewrite ?Hargv; cbn; lia)) as B1. rewrite ?Hargv in B1. cbn [nth] in B1.
pose proof (argv_no_nul src0segs Ubsan_phdrs inp mbase Ubsan_init_pc sp brk rnd Hsp HvaI Hve Hvl Hlau 1 ltac:(rewrite ?Hargv; cbn; lia)) as Hnul1. rewrite ?Hargv in Hnul1. cbn [nth] in Hnul1.
pose proof (argv_str_len src0segs Ubsan_phdrs inp mbase Ubsan_init_pc sp brk rnd Hsp HvaI Hve Hvl Hlau 1 ltac:(rewrite ?Hargv; cbn; lia)) as Hlen1. rewrite ?Hargv in Hlen1. cbn [nth] in Hlen1.
pose proof (ew0 src0segs Ubsan_phdrs inp mbase Ubsan_init_pc sp brk rnd Hsp HvaI Hve Hvl Hlau 1 ltac:(lia) (xw_main inp rnd tid) (xd_main rnd)) as H0.
change (E0 _ _ _ _ _ _ _ _) with (E_main sp inp tid rnd) in H0. rewrite ?Hargv in H0.
pose proof (ew2' src0segs Ubsan_phdrs inp mbase Ubsan_init_pc sp brk rnd Hsp HvaI Hve Hvl Hlau 1 ltac:(lia) (xw_main inp rnd tid) (xd_main rnd) ltac:(rewrite ?Hargv; cbn; lia)) as H2.
change (E0 _ _ _ _ _ _ _ _) with (E_main sp inp tid rnd) in H2. rewrite ?Hargv in H2.
pose proof (z_argv_fits src0segs Ubsan_phdrs inp mbase Ubsan_init_pc sp brk rnd Hsp HvaI Hve Hvl Hlau 1 ltac:(rewrite ?Hargv; cbn; lia)) as F1. rewrite ?Hargv in F1. cbn [nth] in F1. unfold SP_HI in F1.
rewrite <- (proj1 HEA 0%nat ltac:(lia)) in H0. rewrite <- (proj1 HEA 2%nat ltac:(lia)) in H2.
eapply crz_conseq; [| apply (shape_1 (strB "cli: read error on ") path nl)].
csym_run_to_with src0tbl_ok HS 0x1c3d8.
cfpf_memchr HS HR 2%nat 3%nat 2%nat 27%nat path.
csym_run_with src0tbl_ok HS.
cfpf_lbu_nul HS HR 2%nat 2%nat 27%nat path.
csym_run3_with src0tbl_ok HS.
sym_add_fact HS 27%nat (mkAF 0 60 0). { atom_fact_lit. }
csym_run3_to_with src0tbl_ok HS 0x1be98.
fpf_split_window HS (-541).
cfpf_memcpy_str HS HR HW 2%nat 27%nat 33%nat path (-541).
csym_run3_with src0tbl_ok HS.
sym_assume_with3 src0tbl_ok HS true.
{ rewrite U_neg_off, U_SLit by (evalE; unfold M64; lia). evalE.
change (zcanon 1) with 1. apply negb_true_iff. apply Z.ltb_ge. lia. }
csym_run3_to_with src0tbl_ok HS 0x1be98.
cfpf_memcpy_lit HS HR HW HK 27%nat 44%nat nl rodata_nl2_src1 (-541).
csym_run3_with src0tbl_ok HS.
sym_assume_with3 src0tbl_ok HS false.
{ rewrite U_add_off_atom, !U_off by (evalE; unfold M64; lia). evalE. apply Z.eqb_neq. lia. }
csym_run3_with src0tbl_ok HS.
cwl_writev2 HS Hfd2 55%nat.
{ rewrite iovcnt_val, U_add_off_atom, !U_off by (evalE; unfold M64; lia). evalE.
rewrite (proj2 (Z.eqb_neq _ _)) by lia. reflexivity. }
{ rewrite U_SLit. change (zcanon 0) with 0. lia. }
{ rdn_buf HS HK. }
{ reflexivity. }
{ rewrite U_SLit, U_off by (evalE; unfold M64; lia). evalE. change (zcanon 0) with 0. lia. }
{ rewrite !U_off by (evalE; unfold M64; lia). evalE. lia. }
{ rewrite !U_off by (evalE; unfold M64; lia). evalE. lia. }
{ rewrite !U_SLit. change (zcanon 0) with 0. lia. }
{ rewrite !U_SLit. change (zcanon 0) with 0. evalE. lia. }
csrc0_exit_tac HS.
Qed.
End b.
Theorem src0_read_error_hyp_cf : read_error_hyp_cf.
Proof.
unfold read_error_hyp_cf. intros sp inp mbase brk a0 path tid rnd E ms model Hargv Hsp Hva Hve Hvl Hlau Hfits Htid Hlen HEA HS HR Hh Hlz Hch.
exact (src0_read_error_cf sp a0 path inp mbase brk tid rnd Hargv Hsp Hva Hve Hvl Hlau Hfits Hlen E ms model HEA HS HR Hh Hlz Hch).
Qed.
End a.
