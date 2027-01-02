(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YH02.v, with its module paths and addresses changed. *)
(* Modified by Theorem Labs, 2026-10: ported from libreac/fuzz_decode proofs/libreac/fuzz_decode/lib/U/Reusable/YH02.v for libdiginet/fuzz_transport; 2 image values moved to fuzz_transport's binaries by symbol and offset (provenance/evidence/kit-relocation/values.tsv); module path OSSVerify.Proofs.libdiginet.fuzz_transport.lib. *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-12: module names: Reusable.YN03 in place of a removed file with the same code; Reusable.YK11 and 6 other modules in place of removed files that only loaded them. *)
(* Modified by Theorem Labs, 2026-12: its Require sentences are grouped by folder. *)
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.Reusable Require Import YK11 YP09 YO0i YO0f YO0d YN03 YM05.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.U.Reusable Require Import YH00 YH03.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.
Section a. Context {fx : YK11.FPState} {rc : YM05.RunCeil}.
Definition src0_tp : Z := 0x43420.
Definition src0_mpcs : malloc_pcs :=
MPcs src0_A_libc_malloc_impl src0_A_libc_free src0_A_get_meta src0_A_nontrivial_free src0_A_alloc_meta
src0_A_alloc_slot src0_A_enframe src0_A_vm_wait src0_A_mmap src0_A_mprotect src0_A_munmap
src0_A_syscall_ret src0_A_errno_location src0_A_stack_chk_fail src0_A_lock src0_A_unlock
src0_A_memcpy src0_A_memset None None.
Definition src0_msyms : malloc_syms :=
MSyms src0segs src0_mpcs src0_A_malloc src0_A_free None src0_D_malloc_context src0_D_malloc_lock src0_D_libc
src0_D_got_stack_chk_guard src0_D_stack_chk_guard None
src0_D_size_classes src0_D_small_cnt_tab src0_D_med_cnt_tab src0_D_debruijn32 src0_tp (-164) None src0_vmlock 32.
Lemma src0_syms_check : syms_check src0_msyms = true.
Proof. vm_compute. reflexivity. Qed.
Theorem src0_syms_ok : syms_ok src0_msyms.
Proof. apply syms_ok_of_check. apply src0_syms_check. Qed.
End a.
