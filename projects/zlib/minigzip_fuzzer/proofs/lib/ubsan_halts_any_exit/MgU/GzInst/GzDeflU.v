(** * MgU.GzInst.GzDeflU — minigzip's deflate callee contracts at MU, at [gr_zrdU] (              , U2 (iii), 2026-11-04;
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
      TL 05:20Z item 2 / 05:32Z item 4)

    gzio-UBSan's GzUW/UW_DSpecsI ([deflate_spec_i], [dreset_spec_i], [dend_spec_i]) and GzUW/UW_DInit2Spec
    ([dinit2_spec_ok]), relocated GU -> MU by U2's pipeline (stage-d1r), at minigzip's instance: the model functions are
    [GzOblMg.gr_opsMg]'s, the pcs MgU/Gz/GzPcU's [gzio_callee_pc_u] (both by reflexivity), the stream relation
    [GzZrdU.gr_zrdU] (= UW_DInstance.zrdf gaddr Br_qzd.dinvq) and the image [ImageU.usegs] (U6's).  What stays a premise
    is what the U6 assembly supplies at MU's env: the env laws, free / malloc / fresh, and the callee stack budgets.
    No Axiom, no Admitted.  NEW. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Cells Step Frame Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees GzDeflCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzModelsRS GzOblMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Br_qzd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require DInstance.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Z_drep Z_defl_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzUW Require UW_DInstance UW_DSpecsI UW_DInit2Spec UW_DEnd UW_DReset UW_DInit2
  UW_Br_qz.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzZrdU.
Import ListNotations.
Open Scope Z_scope.

Section DeflU.
Context {CE__ : Ceiling} {Cl : Type}.
Local Notation mem := (word -> option byte).
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Local Notation gops := (gr_opsMg vsnprintf).
Variable cstack_of : gz_callee -> Z.
Variable env : Cl -> GSt -> mem -> list (gptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> GSt -> GSt -> mem -> mem -> word -> list (Z * Z) -> Prop.
(** the env laws at MU *)
Hypothesis L_mi : law_mem_inv ImageU.usegs env.
Hypothesis L_stk : law_stk ImageU.usegs env.
Hypothesis L_sep : law_stack_sep gaddr env.
Hypothesis L_perm : law_perm env.
Hypothesis L_own : law_own_write ImageU.usegs gaddr env frame.
Hypothesis L_push : law_push ImageU.usegs gaddr env.
Hypothesis L_pop : law_pop ImageU.usegs env.
Hypothesis L_loc : law_frame_local ImageU.usegs env frame.
Hypothesis L_refl : law_frame_refl frame.
Hypothesis L_trans : law_frame_trans frame.
Hypothesis L_mono : law_frame_mono frame.
Hypothesis L_above : law_frame_above frame.
Hypothesis L_heap : law_heap_below gaddr env.
Hypothesis L_img : law_heap_img gaddr env 0x10000 (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z).
Hypothesis L_loimg : law_lo_img env (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z).
Hypothesis L_pos : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => 0 < fst iv) (fp_of gaddr O).
Hypothesis L_sp : law_sp_bound env.
Hypothesis L_relro : law_relro env OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U.Z_drep.RELRO_LO
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U.Z_drep.RELRO_HI.
Hypothesis L_align : law_owned_align gaddr env.
(** the callees the deflate walks call, at MU *)
Hypothesis FREE : free_spec ImageU.usegs gops gzio_callee_pc_u cstack_of gaddr env frame.
Hypothesis MALLOC : malloc_spec ImageU.usegs gops gzio_callee_pc_u cstack_of gaddr env frame.
Hypothesis FRESH : gfresh_spec ImageU.usegs gops gaddr.
(** the callee stack budgets (               05:28Z item 3: deflateReset needs 192 at MU) *)
Hypothesis STK_FREE : 0 <= cstack_of CFree.
Hypothesis STK_MALLOC : 0 <= cstack_of CMalloc.
Hypothesis STK_END : 32 + cstack_of CFree <= cstack_of CDeflateEnd.
Hypothesis STK_RESET : UW_DReset.Z_DRESET_STACKU <= cstack_of CDeflateReset.
Hypothesis STK_DEFL : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U.Z_defl_iface.Z_DEFLATE_IN_STACK <= cstack_of CDeflate.
(*        2026-11-12 (zlib 1.4): deflateInit2_'s frame is 80 bytes at MU (GzUW/UW_DInit2Spec's premises: 80 and 112;
   were 64 and 96 at 1.3.1) *)
Hypothesis STK_INIT2M : 80 + cstack_of CMalloc <= cstack_of CDeflateInit2_.
Hypothesis STK_INIT2F : 112 + cstack_of CFree <= cstack_of CDeflateInit2_.
Hypothesis STK_INIT2R : 192 <= cstack_of CDeflateInit2_.

Local Ltac dsolve := first [ assumption | solve [intros; reflexivity] | exact UW_Br_qz.dinvq_init ].

Theorem gr_dend_spec_U :
  dend_spec ImageU.usegs gops gzio_callee_pc_u cstack_of gaddr gr_zrdU gr_dblocks env frame.
Proof. eapply UW_DSpecsI.dend_spec_i; dsolve. Qed.

Theorem gr_dreset_spec_U :
  dreset_spec ImageU.usegs gops gzio_callee_pc_u cstack_of gaddr gr_zrdU gr_d_tin gr_d_tout gr_dblocks env frame.
Proof. eapply UW_DSpecsI.dreset_spec_i; dsolve. Qed.

Theorem gr_deflate_spec_U :
  deflate_spec ImageU.usegs gops gzio_callee_pc_u cstack_of gaddr gr_zrdU gr_d_tin gr_d_tout gr_dblocks env frame.
Proof. eapply UW_DSpecsI.deflate_spec_i; dsolve. Qed.

Theorem gr_dinit2_spec_U :
  dinit2_spec ImageU.usegs gops gzio_callee_pc_u cstack_of gaddr gr_zrdU gr_d_tin gr_d_tout gr_dblocks env frame.
Proof. eapply UW_DInit2Spec.dinit2_spec_ok; dsolve. Qed.

End DeflU.
