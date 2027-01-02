(*                         (claim              , RTSL's input; RULING     names kept): r2 port of the 11-15        
   D17b/D6A/RtStrlenA.v (replay-free) to D17b/DUA/Tr2/D6A/RtStrlenA.v = relabel_a1 + repath_a1 (          's tools),
   statements and proofs unchanged (7 symbol + offset relabels). r2's ABase.artcells keeps REAL(strlen)'s cell, the word
   at common flags + 0xf8 (every byte 1: the intercept flag is its byte 3) and asan_inited's two bytes. *)
(* reloc14 5ef7096122e5e87ca7ee5a7436d1000a *)
(*           (ASan layer, r0           ,                RTSL): the three cells the strlen interceptor reads
   (CalleeI6a.rt_real_slots: REAL(strlen), the intercept flag, asan_inited) from ABase.artcells, which fix2 extends by
   REAL(strlen)'s slot ([a1115] = strlen [a1115], the set-16 ELF's .data). The intercept flag is byte 3 of artcells'
   word at [a1115] (common flags + 248), asan_inited is artcells' own cell. So a Section hypothesis
   `forall L RNG st LB m, AHEAPa L RNG st LB m -> rt_real_slots m` is
   [fun L RNG st LB m H => rt_real_slotsA m (AMalloc_iface.AI_rtcells AI L RNG st LB m H)]. *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import PropExec Mem Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CalleeI6a.
Import ListNotations.
Local Open Scope Z_scope.

Lemma rt_real_slotsA : forall m, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.artcells m -> CalleeI6a.rt_real_slots m.
Proof.
  intros m AC. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.artcells in AC.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs with s6a_segs in AC.
  repeat match type of AC with _ /\ _ => let H := fresh "C" in destruct AC as [H AC] end.
  unfold CalleeI6a.rt_real_slots. split; [| split].
  - (* REAL(strlen): artcells' cell at [a1115] *)
    unfold cell. change (zw AddrA.d__ZN14__interception11real_strlenE) with (wa (AddrA.d__ZN14__interception11real_strlenE + Z.of_nat 0)). rewrite <- ov_rdn.
    lazymatch goal with H : rw_cells _ _ AddrA.d__ZN14__interception11real_strlenE _ |- _ =>
      rewrite (rw_cells_readn s6a_segs m AddrA.d__ZN14__interception11real_strlenE _ 0 _ 8 H eq_refl eq_refl) end.
    cbn [Cells.cbytes].
    f_equal; try (apply STower.bytes_eq_of_unsigned'; vm_compute; reflexivity).
  - (* the intercept flag: byte 3 of the word at [a1115] *)
    lazymatch goal with H : rw_cells _ _ (AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0xf8) _ |- _ => destruct H as [[_ BA] _] end.
    cbn [Cells.cells_bytes Cells.cbytes] in BA. rewrite app_nil_r in BA.
    unfold cell.
    lazymatch goal with |- PropExec.rdn _ _ ?a _ = _ => replace a with (wa ((AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0xf8) + Z.of_nat 3)) by reflexivity end.
    (* MemRel.cell reads with the top-level PropExec.rdn, Lib.Mem with Lib.PropExec's: meet at ov_read_bytes *)
    rewrite <- ov_rdn.
    rewrite (bytes_at_ov_read s6a_segs m (AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0xf8) _ 3 1 BA ltac:(rewrite length_le8; lia)).
    f_equal; try (apply STower.bytes_eq_of_unsigned'; vm_compute; reflexivity).
  - (* asan_inited *)
    assumption.
Qed.
