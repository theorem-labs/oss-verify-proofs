(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Exec ITree Nodes RegsEquiv Image Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import TopLevel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require F_fpglue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad MSafe Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzOps GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzC3 Require Import GzVsOf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzDA Require Br_qzd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUW Require UW_DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUInst Require Import UStackTable UBudgets.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUInst Require UOblUm.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUD Require Import UDrvGzDefs UImplGzClosed UTop UModels.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import Tgt_gzio_fuzzer_ubsan.
Open Scope Z_scope.

Local Notation VS := (gvs_of U.F_fpglue.FPP_gz).
Local Notation CE_ en := (ceiling_of_sp (bv_unsigned (en_sp en))).

Theorem impl_u_inst : forall (gfuel : nat) (lim : Z) (en : ExecEntry) (inp : ProcInput),
  valid_entry (mkImage usegs Tgt_gzio_fuzzer_ubsan.M.init_pc Tgt_gzio_fuzzer_ubsan.M.phdrs) en inp ->
  valid_input inp ->
  impl usegs (at_node usegs)
    (@prog_g (CE_ en) UDS UIS
       (@ggops (CE_ en) UDS UIS um_strerror VS (@um_d_init2 (CE_ en)) um_d_deflate um_d_reset um_d_params
          (@um_d_end (CE_ en)) (@um_i_init2 (CE_ en)) um_i_inflate um_i_reset (@um_i_end (CE_ en)))
       ghops gfuel usegs ustage (mo0 usegs lim en inp) (in_argv inp))
    (epost (fun (_ : unit) (_ : machine_state) => True))
    (ms0 usegs Tgt_gzio_fuzzer_ubsan.M.init_pc Tgt_gzio_fuzzer_ubsan.M.phdrs en inp).
Proof.
  intros gfuel lim en inp Hve Hvi.
  exact (impl_gz_closed um_strerror VS (@um_d_init2 (CE_ en)) um_d_deflate um_d_reset um_d_params (@um_d_end (CE_ en))
           (@um_i_init2 (CE_ en)) um_i_inflate um_i_reset (@um_i_end (CE_ en)) gfuel (gzio_gz_stack_u ucs uxs)
           ltac:(pose proof (gzio_STK_u ucs uxs FGzopen); lia) ugzsb en inp (mo0 usegs lim en inp)
           (fun RN__ => fuzz_one_gz_ok_u um_strerror VS (@um_d_init2 (CE_ en)) um_d_deflate um_d_reset um_d_params
                          (@um_d_end (CE_ en)) (@um_i_init2 (CE_ en)) um_i_inflate um_i_reset (@um_i_end (CE_ en)) gfuel
                          ucs uxs (UW_DInstance.zrdf gaddr Br_qzd.dinvq) um_zri um_d_tin um_d_tout um_i_tin um_i_tout
                          um_dblocks um_iblocks (@UOblUm.um_obl (CE_ en) RN__ gfuel))
           (gfd_ok_init usegs (segments_reserved usegs) (en_brk en) (en_mmap_base en) (en_sp en) lim inp) Hve Hvi).
Qed.
