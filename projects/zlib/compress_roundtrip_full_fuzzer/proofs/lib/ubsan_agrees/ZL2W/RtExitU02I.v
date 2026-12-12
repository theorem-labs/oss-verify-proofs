(** * ZL2W.RtExitU02I — the UBSan twin of unit-d's                sections 3 and 6 (       ,           ,          
    s2).  NEW.
    The UBSan whole model (ZL2W/RtWireU.rtu_whole) has one exit node, and it carries status 0 or 2 ([P02]).
    RtExit02I is reused AS IS for everything image-free (unit-d       ): tok / mok, NOX / P02, the Stdio, allocator,
    harness and zlib lemmas, mok_run_g, mok_rt_prog_s, mok_exit_model, tok_tsafe.  Two things are restated:
    - [mok_read_allU] / [mok_mainU]: RtExit02I's mok_read_all / mok_main with cli.c's read_stage a VARIABLE [pst]
      (RtExit02I fixes plain's Driver_rt.pstage; the UBSan image's is RtTopUStmt.PSTAGE_U).  The proofs are
      unit-d's, unchanged;
    - [mok_rtu_whole] / [tsafe_rtu_whole_P02]: RtExit02I's mok_rt_whole / tsafe_rt_whole_P02 at RtWireU's names.
    unit-d's OOM cure is kept: the hint database never unfolds a constant, and the two loop fuels stay opaque. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import ITree Nodes Decode Ceiling NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec Require Prog Driver.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg ubsan_agrees.ZL2.RtMSpec ubsan_agrees.ZL2.RtPairSim ubsan_agrees.ZL2.RtPairA ubsan_agrees.ZL2.RtPairMem.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.Driver_rt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.Target_rt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtMainUStmt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtWireU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_agrees.ZL2W.RtExit02 plain_halts.ZL2W.RtExit02G ubsan_agrees.ZL2W.RtExit02I.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module DRU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.Driver_rt expanded *)
(* kitfix4 alias stage: Module WU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtWireU expanded *)

(** the two loop fuels are never computed here *)
Local Opaque OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.Driver_rt.READ_FUEL WV_FUEL.

(** RtExit02I's hint set, re-declared (its hints are local to it) *)
#[local] Hint Constants Opaque : mokdb.
#[local] Hint Resolve mok_stdio_writev mok_rd_so mok_upd_so mok_stdout_stdio_write mok_stdout_writefn
  mok_stdout_towrite mok_stdout_fwritex mok_out_pieces mok_stdout_vprintf mok_stdout_exit_flush mok_stderr_pieces
  mok_stderr_fprintf mok_stderr_fwrite mok_s_diag mok_io_diag : mokdb.

Local Notation St := Prog.PState.

(** ** 3'. The driver's main returns 0 or 2, at any read_stage address *)
Section MainU.
Context {ptr : Type}.
Variable pst : Z.
Variable drv_malloc : Z -> @M St (option ptr).
Variable drv_free : ptr -> @M St unit.
Variable alloc_init : Z -> @M St unit.
Variable run : Z -> list Z -> @M St Z.
Variable alloc_count : @M St Z.
Hypothesis Hm : forall n, mok NOX (fun _ => True) (drv_malloc n).
Hypothesis Hf : forall p, mok NOX (fun _ => True) (drv_free p).
Hypothesis Hi : forall b, mok NOX (fun _ => True) (alloc_init b).
Hypothesis Hr : forall c p, mok NOX (fun r => r = 0 \/ r = 2) (run c p).
Hypothesis Hc : mok NOX (fun n => n = 0) alloc_count.
#[local] Hint Resolve Hm Hf Hi : mokdb.

Lemma mok_read_allU : forall path, mok NOX (fun _ => True) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.Driver_rt.read_all OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.Driver_rt.io drv_malloc drv_free pst path).
Proof. intros. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.Driver_rt.read_all. mokt; try unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.Driver_rt.read_loop_body; mokt. Qed.
#[local] Hint Resolve mok_read_allU : mokdb.

Local Ltac dif := cbv beta iota zeta; match goal with |- mok _ _ (if ?b then _ else _) => destruct b end.

Lemma mok_mainU : forall argv,
  mok NOX (fun r => r = 0 \/ r = 2) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.Driver_rt.main_model OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.Driver_rt.io drv_malloc drv_free pst alloc_init run alloc_count argv).
Proof.
  intros argv. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.Driver_rt.main_model. dif.
  { apply (mok_bindT NOX); [apply mok_io_diag|]. intros _. apply (mok_ret NOX). lia. }
  apply (mok_bindT NOX); [apply mok_read_allU|]. intros [|buf content]; cbv beta iota zeta.
  { apply (mok_ret NOX). lia. }
  dif.
  { apply (mok_bindT NOX); [apply mok_io_diag|]. intros _. apply (mok_bindT NOX); [apply Hf|]. intros _.
    apply (mok_ret NOX). lia. }
  dif.
  { apply (mok_bindT NOX); [apply mok_io_diag|]. intros _. apply (mok_bindT NOX); [apply Hf|]. intros _.
    apply (mok_ret NOX). lia. }
  apply (mok_bindT NOX); [apply Hi|]. intros _. cbv beta.
  apply (mok_bind NOX _ _ (fun r => r = 0 \/ r = 2)); [apply Hr|]. intros status Hs. cbv beta.
  apply (mok_bind NOX _ _ (fun r => r = 0 \/ r = 2)).
  { dif.
    - apply (mok_bind NOX _ _ (fun n => n = 0)); [exact Hc|]. intros n ->. apply (mok_ret NOX).
      vm_compute. left. reflexivity.
    - apply (mok_ret NOX). exact Hs. }
  intros st' Hst. cbv beta. apply (mok_bindT NOX); [apply Hf|]. intros _. apply (mok_ret NOX). exact Hst.
Qed.
End MainU.

(** ** 6'. The UBSan whole program: its one exit carries 0 or 2 *)
Section InstU.
Context {CE__ : Ceiling}.

Theorem mok_rtu_whole : forall fuel argv, mok P02 (fun _ => True) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtWireU.rtu_whole fuel argv).
Proof.
  intros fuel argv. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtWireU.rtu_whole. apply (mok_bindT P02); [apply (mok_sys P02); [exact I| intros; exact I]|].
  intros _. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtWireU.rtu_main_exit. apply (mok_bind P02 _ _ (fun r => r = 0 \/ r = 2)).
  - apply (mok_monoP NOX P02); [exact NOX_P02|]. apply mok_mainU.
    + exact mok_raw_malloc.
    + exact mok_raw_free.
    + intros b. unfold Prog.alloc_init. apply (mok_ret NOX). exact I.
    + intros c p. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtWireU.rtu_run. apply mok_run_g. intros d. apply mok_rt_prog_s.
    + unfold Prog.alloc_count. apply (mok_ret NOX). reflexivity.
  - intros code Hc. apply mok_exit_model. exact Hc.
Qed.

(** the tsafe form the exit lemma takes *)
Corollary tsafe_rtu_whole_P02 : forall fuel argv s mo,
  tsafe nstep_rt (fun n _ => P02 n) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtWireU.rtu_whole fuel argv s) mo.
Proof. intros fuel argv s mo. exact (tok_tsafe P02 _ _ nstep_rt mo (mok_rtu_whole fuel argv s)). Qed.

End InstU.
