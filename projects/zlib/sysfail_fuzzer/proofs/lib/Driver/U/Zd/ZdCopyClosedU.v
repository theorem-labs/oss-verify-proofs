(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RF_malloc_spec RF_free_spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require HookRawUProof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflPend.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmt2DU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdCopyU.
Local Open Scope Z_scope.

 
Definition DEQ_DC14_row : Prop :=
  forall s1 s2 b0 bw bp bh bb gw gp gb gw' gp' gb', ZdDeqU.DEQs s1 s2 -> DeflPend.PH s1 ->
    0 < ds_w_size s1 -> 0 <= ds_strstart s1 - ds_insert s1 < 2 ^ 32 -> 0 <= ds_high_water s1 <= 2 * ds_w_size s1 ->
    0 <= ds_pending_out s1 -> ds_pending_out s1 + ds_pending s1 <= 4 * ds_lit_bufsize s1 ->
    0 <= ds_lit_bufsize s1 -> ds_lit_bufsize s1 + ds_sym_next s1 <= 4 * ds_lit_bufsize s1 ->
    ZdDeqU.DEQs (DeflPend.dcpy14 s1 b0 bw bp bh bb gw gp gb) (DeflPend.dcpy14 s2 b0 bw bp bh bb gw' gp' gb').
Definition RDI_DC14_row : Prop :=
  forall ds z b0 bw bp bh bb gw gp gb, ZdRdiDefU.dsk_rdi ds z -> DeflPend.PH ds ->
    0 < ds_w_size ds -> 0 <= ds_strstart ds - ds_insert ds < 2 ^ 32 -> 0 <= ds_high_water ds <= 2 * ds_w_size ds ->
    0 <= ds_pending_out ds -> ds_pending_out ds + ds_pending ds <= 4 * ds_lit_bufsize ds ->
    0 <= ds_lit_bufsize ds -> ds_lit_bufsize ds + ds_sym_next ds <= 4 * ds_lit_bufsize ds ->
    ZdRdiDefU.dsk_rdi (DeflPend.dcpy14 ds b0 bw bp bh bb gw gp gb) z.
Definition PH_DEQ_row : Prop := forall s1 s2, ZdDeqU.DEQs s1 s2 -> DeflPend.PH s1.

Theorem copy_closed : forall rc : runConstT, DEQ_DC14_row -> RDI_DC14_row -> PH_DEQ_row ->
  @ZdStmt2DU.deflateCopy_stmtU rc ZdRepU.srep_def.
Proof.
  intros rc DEQ RDI PHD.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdCopyU.copy_ok; [| | | exact DEQ| exact RDI| exact PHD].
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.HookRawUProof.zalloc_hook_denied_ok;
      first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_malloc_spec.rmalloc_spec
            | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_free_spec.rfree_spec_proof ].
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.HookRawUProof.zalloc_hook_granted_ok;
      first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_malloc_spec.rmalloc_spec
            | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_free_spec.rfree_spec_proof ].
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.HookRawUProof.zfree_hook_raw_ok;
      first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_malloc_spec.rmalloc_spec
            | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_free_spec.rfree_spec_proof ].
Qed.
