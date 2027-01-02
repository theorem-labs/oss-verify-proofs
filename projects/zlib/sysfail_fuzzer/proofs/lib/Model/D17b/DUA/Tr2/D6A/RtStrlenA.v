(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require STower.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require ABase AImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require CalleeI6a.
Import ListNotations.
Local Open Scope Z_scope.

Lemma rt_real_slotsA : forall m, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.artcells m -> CalleeI6a.rt_real_slots m.
Proof.
  intros m AC. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.artcells in AC.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AImg.asegs with s6a_segs in AC.
  repeat match type of AC with _ /\ _ => let H := fresh "C" in destruct AC as [H AC] end.
  unfold CalleeI6a.rt_real_slots. split; [| split].
  -  
    unfold cell. change (zw AddrA.d__ZN14__interception11real_strlenE) with (wa (AddrA.d__ZN14__interception11real_strlenE + Z.of_nat 0)). rewrite <- ov_rdn.
    lazymatch goal with H : rw_cells _ _ AddrA.d__ZN14__interception11real_strlenE _ |- _ =>
      rewrite (rw_cells_readn s6a_segs m AddrA.d__ZN14__interception11real_strlenE _ 0 _ 8 H eq_refl eq_refl) end.
    cbn [Cells.cbytes].
    f_equal; try (apply STower.bytes_eq_of_unsigned'; vm_compute; reflexivity).
  -  
    lazymatch goal with H : rw_cells _ _ (AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0xf8) _ |- _ => destruct H as [[_ BA] _] end.
    cbn [Cells.cells_bytes Cells.cbytes] in BA. rewrite app_nil_r in BA.
    unfold cell.
    lazymatch goal with |- PropExec.rdn _ _ ?a _ = _ => replace a with (wa ((AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0xf8) + Z.of_nat 3)) by reflexivity end.
     
    rewrite <- ov_rdn.
    rewrite (bytes_at_ov_read s6a_segs m (AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0xf8) _ 3 1 BA ltac:(rewrite length_le8; lia)).
    f_equal; try (apply STower.bytes_eq_of_unsigned'; vm_compute; reflexivity).
  -  
    assumption.
Qed.
