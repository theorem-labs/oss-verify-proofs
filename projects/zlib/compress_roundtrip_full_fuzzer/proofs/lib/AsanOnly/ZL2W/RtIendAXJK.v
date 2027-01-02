(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d            a14 (          s2): ISR_ENDA at the 1.4 inflate_state: the window pointer is at state + 88 (1.3.1: + 72), as RtIEndRepAX.isrA_end states it; source md5                                  *)
(** * ZL2W.RtIendAXJK — the AX inflate end twin's K bridge (g-residue,           ;           "init / end twins").  NEW.
    [rta_iend_AXJK]: RtM2ZDefsJK.rta_iend_specJK at the AX instance (env envAX, link glk2, cost 0: inflateEnd only
    frees), from ZL2W/RtIendJ's two arms (inflateEnd_JWA with a window, inflateEnd_J0A without) by JM_mono, with the
    glue RtW5AGlueAX (frameAX_w5a at the post's live list, envAXS_w5a) and RtDinitAXJK's env facts, as RtDendAXJK.
    - the chunks: the stream's owned blocks are distinct and live, so the runtime's live list is a permutation of them
      and a rest [base] (RtDendAXJK.perm_split_of_incl), RtIendJ's Permutation premise;
    - the answer: inflateEnd's model result is Z_OK, the register's [wint Z_OK] is [rwint 0].
    The inflate stream rep is ABSTRACT here, as in RtIinitAXJK: [isr] / [isown] are section variables, and this arm
    reads one named fact, [ISR_ENDA], an elimination of [isr] into RtIendJ's premises (the stream's 112 bytes with its
    state pointer, the state's first 12 bytes and its window field, and the owned blocks up to order).  The AX rep
    (g-residue's, after pc-inflate's e2 lock) discharges it with ISR_INITA / ISOWN_A.
    Other named hypotheses: RtIendJ's (AF AXF FREEC MR_mat), the glue's (KCS KS KC K5 KSH), ART_fr_det,
    and the instance's stack budget [ZSTK]. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Exec ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  AsanOnly.ZL2W.RtM2ShA AsanOnly.ZL2W.RtM2FsA AsanOnly.ZL2W.RtEnvA0 AsanOnly.ZL2W.RtEnvA5 AsanOnly.ZL2W.RtEnvAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.RT_iface
  AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtShome AsanOnly.ZL2W.RtM2ZDefsA
  Core.ZL2W.RtM2ZDefs AsanOnly.ZL2W.RtM2ZDefsJK AsanOnly.ZL2W.GzCallJ AsanOnly.ZL2W.RtEnvAXLawsJK2
  AsanOnly.ZL2W.RtW5AGlueAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtIendJ AsanOnly.ZL2W.RtDinitAXJK
  AsanOnly.ZL2W.RtDendAXJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.Zh_kit AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.D_clx AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.GzIA.IA_EndR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.MallocCoreJ Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.GzI.IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.Tac.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

 Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.map_cbv_get ::= let g := lazymatch
   goal with |- ?g => g end in let g' := eval cbv beta iota delta [LinuxProcessSemantics.Riscv.Prelude.tget
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Frame.mkR] in g in
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.set_concl g'. Ltac
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.map_cbv_set ::= let g := lazymatch goal
   with |- ?g => g end in let g' := eval cbv beta iota delta [LinuxProcessSemantics.Riscv.Prelude.tset
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Frame.mkR] in g in
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.set_concl g'. Ltac
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.solve_load ::= first [
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.solve_load_base |
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.solve_load_image ]. Ltac
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.mem_after_store ::= lazymatch goal with
   | |- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Exec.evt ?segs ?Q
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.MState.MS ?R ?F ?pc ?fc ?rv
   (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem ?m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (?A + Stdlib.ZArith.BinInt.Z.of_nat
   ?kn)) ?bs) ?ro) => let c' :=
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.cell_of_bytes bs in let n := eval cbv
   in (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.csize c') in lazymatch goal with |
   H : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells segs m A ?cs0 |- _ =>
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_gc;
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.split_for_access H segs m A cs0 kn n;
   let cs := lazymatch type of H with
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells _ _ _ ?cs => cs end in let c
   := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.eval_cell_at cs kn in lazymatch c
   with Corelib.Init.Datatypes.Some ?c0 => let HB := fresh "HB" in let kz := eval cbv in (Stdlib.ZArith.BinInt.Z.of_nat
   kn) in first [ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_worthy cs;
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_get
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_szC A cs H ltac:(fun L S s =>
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_bound
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_bound segs m
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells A cs L H ltac:(fun B sn =>
   pose proof (B : (0 <= A /\ A + Stdlib.ZArith.BinInt.Z.of_nat sn <= 2 ^ 64)%Z) as HB; change
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells segs m A L) in H; try
   lazymatch goal with | HI : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.mem_inv segs
   m |- _ => apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.mem_inv_store_cbytes
   segs m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)) c') in HI; [ | exact Corelib.Init.Logic.I | apply
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_store_ok segs m A L kn c0 _
   H); [ exact (@Corelib.Init.Logic.eq_refl (Corelib.Init.Datatypes.option
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell) (Corelib.Init.Datatypes.Some
   c0)) | reflexivity ] ] end; change bs with
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c'); let H' := fresh "CH" in
   pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_write segs m A L
   kn c0 c' H (@Corelib.Init.Logic.eq_refl (Corelib.Init.Datatypes.option
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell) (Corelib.Init.Datatypes.Some
   c0)) (@Corelib.Init.Logic.eq_refl Corelib.Init.Datatypes.nat n) Corelib.Init.Logic.I) as H'; clear H; let cs' := eval
   cbv beta iota zeta delta [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell_upd
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.csize Stdlib.Arith.PeanoNat.Nat.eqb
   Stdlib.Arith.PeanoNat.Nat.sub] in
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell_upd cs kn c') in
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_succ A L
   constr:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell_upd L kn c') s H'
   ltac:(fun L' S' => change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells
   segs (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat
   kn)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c')) A cs') in H'; let T
   := fresh "zhT" in pose proof (Corelib.Init.Logic.I :
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.ztgt A s kz) as T;
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.store_ctx_pose
   Corelib.Init.Datatypes.true (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c') ltac:(fun _ _ _ =>
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.transport_chunks segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c');
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.footprint_after_store segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c'))
   ltac:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.transport_chunks segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c');
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.footprint_after_store segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c')); clear T; let m' := fresh
   "m" in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.gen_mem
   (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat
   kn)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c')) m'; clear HB; try
   clear m; try rename H' into H))) | pose proof
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_bound segs m A cs H) as HB;
   cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cells_size
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.csize Stdlib.Arith.PeanoNat.Nat.add]
   in HB; try lazymatch goal with | HI :
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.mem_inv segs m |- _ => apply
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.mem_inv_store_cbytes segs m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat
   kn)) c') in HI; [ | exact Corelib.Init.Logic.I | apply
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_store_ok segs m A cs kn c0 _
   H); [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.cells_cbv; reflexivity |
   reflexivity] ] end; change bs with
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c'); let H' := fresh "CH" in
   pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_write segs m A cs
   kn c0 c' H ltac:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.cells_cbv;
   reflexivity) ltac:(reflexivity) Corelib.Init.Logic.I) as H'; clear H; cbv beta iota zeta delta
   [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell_upd
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.csize Stdlib.Arith.PeanoNat.Nat.eqb
   Stdlib.Arith.PeanoNat.Nat.sub] in H';
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.store_ctx_pose
   Corelib.Init.Datatypes.true (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c') ltac:(fun _ _ _ =>
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.transport_chunks segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c');
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.footprint_after_store segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c'))
   ltac:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.transport_chunks segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c');
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.footprint_after_store segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c')); let m' := fresh "m" in
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.gen_mem
   (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat
   kn)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c')) m'; clear HB; try
   clear m; try rename H' into H ] end end end. Ltac
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.mem_after_store_opt ::= lazymatch goal
   with | |- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Exec.evt ?segs _
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.MState.MS _ _ _ _ _
   (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem ?m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (?A + Stdlib.ZArith.BinInt.Z.of_nat
   _)) _) _) => match goal with | H :
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells segs m A _ |- _ =>
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.mem_after_store | _ => idtac end | _ =>
   idtac end.
 Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true). Ltac
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.map_cbv_get ::= let g := lazymatch goal
   with |- ?g => g end in let g' := eval cbv beta iota delta [LinuxProcessSemantics.Riscv.Prelude.tget
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Frame.mkR] in g in
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.set_concl g'. Ltac
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.map_cbv_set ::= let g := lazymatch goal
   with |- ?g => g end in let g' := eval cbv beta iota delta [LinuxProcessSemantics.Riscv.Prelude.tset
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Frame.mkR] in g in
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.set_concl g'. Ltac
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.solve_load ::= first [
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.solve_load_base |
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.solve_load_image ]. Ltac
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.mem_after_store ::= lazymatch goal with
   | |- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Exec.evt ?segs ?Q
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.MState.MS ?R ?F ?pc ?fc ?rv
   (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem ?m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (?A + Stdlib.ZArith.BinInt.Z.of_nat
   ?kn)) ?bs) ?ro) => let c' :=
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.cell_of_bytes bs in let n := eval cbv
   in (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.csize c') in lazymatch goal with |
   H : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells segs m A ?cs0 |- _ =>
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_gc;
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.split_for_access H segs m A cs0 kn n;
   let cs := lazymatch type of H with
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells _ _ _ ?cs => cs end in let c
   := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.eval_cell_at cs kn in lazymatch c
   with Corelib.Init.Datatypes.Some ?c0 => let HB := fresh "HB" in let kz := eval cbv in (Stdlib.ZArith.BinInt.Z.of_nat
   kn) in first [ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_worthy cs;
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_get
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_szC A cs H ltac:(fun L S s =>
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_bound
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_bound segs m
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells A cs L H ltac:(fun B sn =>
   pose proof (B : (0 <= A /\ A + Stdlib.ZArith.BinInt.Z.of_nat sn <= 2 ^ 64)%Z) as HB; change
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells segs m A L) in H; try
   lazymatch goal with | HI : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.mem_inv segs
   m |- _ => apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.mem_inv_store_cbytes
   segs m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)) c') in HI; [ | exact Corelib.Init.Logic.I | apply
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_store_ok segs m A L kn c0 _
   H); [ exact (@Corelib.Init.Logic.eq_refl (Corelib.Init.Datatypes.option
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell) (Corelib.Init.Datatypes.Some
   c0)) | reflexivity ] ] end; change bs with
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c'); let H' := fresh "CH" in
   pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_write segs m A L
   kn c0 c' H (@Corelib.Init.Logic.eq_refl (Corelib.Init.Datatypes.option
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell) (Corelib.Init.Datatypes.Some
   c0)) (@Corelib.Init.Logic.eq_refl Corelib.Init.Datatypes.nat n) Corelib.Init.Logic.I) as H'; clear H; let cs' := eval
   cbv beta iota zeta delta [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell_upd
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.csize Stdlib.Arith.PeanoNat.Nat.eqb
   Stdlib.Arith.PeanoNat.Nat.sub] in
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell_upd cs kn c') in
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_succ A L
   constr:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell_upd L kn c') s H'
   ltac:(fun L' S' => change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells
   segs (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat
   kn)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c')) A cs') in H'; let T
   := fresh "zhT" in pose proof (Corelib.Init.Logic.I :
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.ztgt A s kz) as T;
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.store_ctx_pose
   Corelib.Init.Datatypes.true (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c') ltac:(fun _ _ _ =>
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.transport_chunks segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c');
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.footprint_after_store segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c'))
   ltac:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.transport_chunks segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c');
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.footprint_after_store segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c')); clear T; let m' := fresh
   "m" in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.gen_mem
   (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat
   kn)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c')) m'; clear HB; try
   clear m; try rename H' into H))) | pose proof
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_bound segs m A cs H) as HB;
   cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cells_size
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.csize Stdlib.Arith.PeanoNat.Nat.add]
   in HB; try lazymatch goal with | HI :
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.mem_inv segs m |- _ => apply
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.mem_inv_store_cbytes segs m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat
   kn)) c') in HI; [ | exact Corelib.Init.Logic.I | apply
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_store_ok segs m A cs kn c0 _
   H); [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.cells_cbv; reflexivity |
   reflexivity] ] end; change bs with
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c'); let H' := fresh "CH" in
   pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_write segs m A cs
   kn c0 c' H ltac:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.cells_cbv;
   reflexivity) ltac:(reflexivity) Corelib.Init.Logic.I) as H'; clear H; cbv beta iota zeta delta
   [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell_upd
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.csize Stdlib.Arith.PeanoNat.Nat.eqb
   Stdlib.Arith.PeanoNat.Nat.sub] in H';
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.store_ctx_pose
   Corelib.Init.Datatypes.true (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c') ltac:(fun _ _ _ =>
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.transport_chunks segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c');
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.footprint_after_store segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c'))
   ltac:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.transport_chunks segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c');
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.footprint_after_store segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c')); let m' := fresh "m" in
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.gen_mem
   (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat
   kn)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c')) m'; clear HB; try
   clear m; try rename H' into H ] end end end. Ltac
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.mem_after_store_opt ::= lazymatch goal
   with | |- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Exec.evt ?segs _
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.MState.MS _ _ _ _ _
   (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem ?m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (?A + Stdlib.ZArith.BinInt.Z.of_nat
   _)) _) _) => match goal with | H :
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells segs m A _ |- _ =>
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.mem_after_store | _ => idtac end | _ =>
   idtac end.
 Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.map_cbv_get ::= let g := lazymatch
   goal with |- ?g => g end in let g' := eval cbv beta iota delta [LinuxProcessSemantics.Riscv.Prelude.tget
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Frame.mkR] in g in
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.set_concl g'. Ltac
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.map_cbv_set ::= let g := lazymatch goal
   with |- ?g => g end in let g' := eval cbv beta iota delta [LinuxProcessSemantics.Riscv.Prelude.tset
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Frame.mkR] in g in
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.set_concl g'. Ltac
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.solve_load ::= first [
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.solve_load_base |
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.solve_load_image ]. Ltac
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.mem_after_store ::= lazymatch goal with
   | |- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Exec.evt ?segs ?Q
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.MState.MS ?R ?F ?pc ?fc ?rv
   (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem ?m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (?A + Stdlib.ZArith.BinInt.Z.of_nat
   ?kn)) ?bs) ?ro) => let c' :=
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.cell_of_bytes bs in let n := eval cbv
   in (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.csize c') in lazymatch goal with |
   H : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells segs m A ?cs0 |- _ =>
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_gc;
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.split_for_access H segs m A cs0 kn n;
   let cs := lazymatch type of H with
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells _ _ _ ?cs => cs end in let c
   := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.eval_cell_at cs kn in lazymatch c
   with Corelib.Init.Datatypes.Some ?c0 => let HB := fresh "HB" in let kz := eval cbv in (Stdlib.ZArith.BinInt.Z.of_nat
   kn) in first [ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_worthy cs;
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_get
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_szC A cs H ltac:(fun L S s =>
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_bound
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_bound segs m
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells A cs L H ltac:(fun B sn =>
   pose proof (B : (0 <= A /\ A + Stdlib.ZArith.BinInt.Z.of_nat sn <= 2 ^ 64)%Z) as HB; change
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells segs m A L) in H; try
   lazymatch goal with | HI : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.mem_inv segs
   m |- _ => apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.mem_inv_store_cbytes
   segs m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)) c') in HI; [ | exact Corelib.Init.Logic.I | apply
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_store_ok segs m A L kn c0 _
   H); [ exact (@Corelib.Init.Logic.eq_refl (Corelib.Init.Datatypes.option
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell) (Corelib.Init.Datatypes.Some
   c0)) | reflexivity ] ] end; change bs with
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c'); let H' := fresh "CH" in
   pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_write segs m A L
   kn c0 c' H (@Corelib.Init.Logic.eq_refl (Corelib.Init.Datatypes.option
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell) (Corelib.Init.Datatypes.Some
   c0)) (@Corelib.Init.Logic.eq_refl Corelib.Init.Datatypes.nat n) Corelib.Init.Logic.I) as H'; clear H; let cs' := eval
   cbv beta iota zeta delta [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell_upd
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.csize Stdlib.Arith.PeanoNat.Nat.eqb
   Stdlib.Arith.PeanoNat.Nat.sub] in
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell_upd cs kn c') in
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_succ A L
   constr:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell_upd L kn c') s H'
   ltac:(fun L' S' => change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells
   segs (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat
   kn)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c')) A cs') in H'; let T
   := fresh "zhT" in pose proof (Corelib.Init.Logic.I :
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.ztgt A s kz) as T;
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.store_ctx_pose
   Corelib.Init.Datatypes.true (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c') ltac:(fun _ _ _ =>
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.transport_chunks segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c');
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.footprint_after_store segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c'))
   ltac:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.transport_chunks segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c');
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.footprint_after_store segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c')); clear T; let m' := fresh
   "m" in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.gen_mem
   (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat
   kn)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c')) m'; clear HB; try
   clear m; try rename H' into H))) | pose proof
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_bound segs m A cs H) as HB;
   cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cells_size
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.csize Stdlib.Arith.PeanoNat.Nat.add]
   in HB; try lazymatch goal with | HI :
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.mem_inv segs m |- _ => apply
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.mem_inv_store_cbytes segs m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat
   kn)) c') in HI; [ | exact Corelib.Init.Logic.I | apply
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_store_ok segs m A cs kn c0 _
   H); [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.cells_cbv; reflexivity |
   reflexivity] ] end; change bs with
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c'); let H' := fresh "CH" in
   pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_write segs m A cs
   kn c0 c' H ltac:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.cells_cbv;
   reflexivity) ltac:(reflexivity) Corelib.Init.Logic.I) as H'; clear H; cbv beta iota zeta delta
   [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell_upd
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.csize Stdlib.Arith.PeanoNat.Nat.eqb
   Stdlib.Arith.PeanoNat.Nat.sub] in H';
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.store_ctx_pose
   Corelib.Init.Datatypes.true (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c') ltac:(fun _ _ _ =>
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.transport_chunks segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c');
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.footprint_after_store segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c'))
   ltac:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.transport_chunks segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c');
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.footprint_after_store segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c')); let m' := fresh "m" in
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.gen_mem
   (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat
   kn)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c')) m'; clear HB; try
   clear m; try rename H' into H ] end end end. Ltac
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.mem_after_store_opt ::= lazymatch goal
   with | |- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Exec.evt ?segs _
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.MState.MS _ _ _ _ _
   (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem ?m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (?A + Stdlib.ZArith.BinInt.Z.of_nat
   _)) _) _) => match goal with | H :
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells segs m A _ |- _ =>
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.mem_after_store | _ => idtac end | _ =>
   idtac end.
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageA.rta_psegs.

(** inflateEnd only frees: the caller pays nothing *)
Definition iend_costAX {I : Type} (Ob : list
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr * Z)) (is : I) (S : Z) : Z := 0.

Section IendAXJK.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sig.
(** ZL2W/RtIendJ's hypotheses *)
Hypothesis AF : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.art_facts RT.
Hypothesis AXF : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.ZA_kit.art_xfacts RT.
Hypothesis FREEC : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.MallocCoreJ.free_coreJ step
  nexit silent MR RT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Prog.ps_so
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_free_k.
Hypothesis MR_mat : forall mm mo mo', MR mm mo ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.AS.AsanAcct.same_but_materialized mo mo' -> MR mm mo'.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation zA := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.rzc_specA cu u2win).
Local Notation rts := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rts RT).
Variable rt_slot5 : rts -> Z -> Prop.
Variable rt_cstatic : Z -> Prop.
Variable rt_flag5 : rts -> Z -> Z.
Variable rt_allowB : rts -> Prop.

(** the inflate stream rep, abstract, with the one fact this arm reads: [isr] gives RtIendJ's premises.  The stream's
    112 bytes hold its state pointer; the state block starts with the stream pointer and the mode (a live mode, 16180
    to 16211) and holds the window pointer at +72; the owned blocks are the state (7160 bytes) and, when the model's
    stream has a window, the window, in either order. *)
Variable isr : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zIS zA -> mem -> Z -> Prop.
Variable isown : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zIS zA -> list
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr * Z).
(** r2 (g-residue           ,         s2): the stream's public 48 bytes come from the K pre (its zpub), not from isr *)
Hypothesis ISR_ENDA : forall (is : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zIS zA) (m
  : mem) (S ni ai ti no ao to : Z) (p1 p2 : list byte), isr is m S ->
  rw_cells psegs m S (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.Zlib_iface.zs_pub ni ai ti
    no ao to p1 p2) ->
  exists (msgp adl md : Z) (jdt jrs : list byte) (ps :
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr),
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.GzI.IRealS.ii_s is = ps
    /\ rw_cells psegs m S (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_EndR.iar_strmF
      ni ai ti no ao to p1 p2 msgp (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr ps)
      jdt adl jrs)
    /\ rw_cells psegs m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr ps) [C8
      (Z_to_bv 64 S); C4 (Z_to_bv 64 md)] /\ 16180 <= md <= 16211
    /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr ps mod 8 = 0
    /\ ((exists (pw : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr) (nw : Z),
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.GzI.IRealS.ii_w is = Some pw
           /\ rw_cells psegs m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr ps + 88)
             [C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr pw))] /\ 0
             <= nw
           /\ Permutation (map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr)
             (isown is)) [(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr pw, nw);
             (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr ps, 7176)])
        \/ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.GzI.IRealS.ii_w is = None /\ rw_cells psegs m
          (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr ps + 88) [C8 (Z_to_bv 64 0)]
           /\ Permutation (map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr)
             (isown is)) [(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr ps, 7176)])).

(** RtW5AGlueAX's instance facts (       confirms each at RTBA) *)
Hypothesis KCS : forall a, rt_cstatic a ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.client_static a.
Hypothesis KS : forall (Σ Σ' : rts) (m m' : mem) x,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT Σ m ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT Σ' m' -> mem_inv psegs m ->
    mem_inv psegs m' ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ' =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT Σ' =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT Σ ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_vsh RT Σ' =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_vsh RT Σ ->
  ((OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT Σ -
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.STACK_WIN <= x <
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.USTACK_TOP)
   \/ (exists p n, In (p, n) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live
     RT Σ) /\ In (p, n) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT Σ')
     /\ p <= x < p + n)) ->
  m' (wa (shad x)) = m (wa (shad x)) /\ (wview psegs m (wa (shad x)) <> None -> wview psegs m' (wa (shad x)) <> None).
Hypothesis KC : forall (Σ Σ' : rts) (m m' : mem) f a,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT Σ m ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT Σ' m' -> mem_inv psegs m ->
    mem_inv psegs m' ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ = [(f, 5%nat)] ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ' =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ ->
  (f + 2040 <= a < f + 2048 \/ a = rt_flag5 Σ f) ->
  m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
Hypothesis K5 : forall (Σ Σ' : rts) (m m' : mem),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT Σ m ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT Σ' m' ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ' =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT Σ' =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT Σ ->
  (forall f, rt_slot5 Σ f -> rt_slot5 Σ' f) /\ (forall f, rt_flag5 Σ' f = rt_flag5 Σ f) /\ (rt_allowB Σ -> rt_allowB Σ').
Hypothesis KSH : forall (Σ : rts) (m : mem),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT Σ m -> sha_consts m.
(** RtEnvAXFs's frames fact and RtEnvAXLawsJK's slot placement *)
Hypothesis ART_fr_det : forall (Σ Σ' : rts) (m : mem),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT Σ m ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT Σ' m ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ'.
(** live blocks lie apart from the held frame: AF's af_frames_range at the K entry's one frame (          ,
                   witness table option (a): one runtime premise fewer, and it holds at RTC as well) *)
Lemma live_ff_apart_AF : forall Σ m p n f,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT Σ m -> In (p, n)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT Σ) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ = [(f, 5%nat)] -> p +
    n <= f \/ f + rta_ff_cls <= p.
Proof.
  intros Σ m p n f AR Hp FR.
  assert (Hf : In (f, 5%nat) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames
    RT Σ)) by (rewrite FR; left; reflexivity).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.af_frames_range RT AF Σ m
    f 5%nat AR Hf) as (_ & _ & _ & FL).
  pose proof (FL p n Hp) as H. change
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.fs_size 5) with 2048 in H. unfold
    rta_ff_cls. lia.
Qed.
(** the instance's stack budget for inflateEnd (its 64-byte frame and the free's) *)
Variable zstk : RtM2ZDefs.rt_zcallee -> Z.
Hypothesis ZSTK : 64 + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.RT_STACK <= zstk
  RtM2ZDefs.ZIEnd.

Local Notation envX := (envAX (St :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Prog.PState)
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr rts
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT)
                        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_ceil RT)
                          rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation glXP := (envAXS (St :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Prog.PState)
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr rts
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT)
                        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_ceil RT)
                          rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation glk2X := (RtEnvAXLawsJK2.glk2 (St :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Prog.PState) RT
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT)
                          (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT)
                            (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_ceil
                            RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation ffheldX := (ffheldAX (St :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Prog.PState) rts
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT) rt_flag5).

Theorem rta_iend_AXJK :
  @RtM2ZDefsJK.rta_iend_specJK step nexit silent MR RT
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Prog.PState
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr rcX zA
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr
    envX (frameAX (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Prog.PState))
      (clientAX (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Prog.PState)) zstk isr
      isown glk2X iend_costAX
    (ffrAX (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Prog.PState)) ffheldX.
Proof.
  unfold RtM2ZDefsJK.rta_iend_specJK, GzCallJ.call_contractJ2.
  intros kcr rrm Ob is S COST.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ.
  intros _ GL PRE LOS SPA FRM0.
  destruct GL as ((GLX & KC1 & RM1) & CE1).
  destruct PRE as (-> & ISR & (ni & ai & ti & no & ao & to & p1 & p2 & PUBX) & S0 & (CLI & S8) & HOME & ACC).
  pose proof GLX as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  pose proof HOME as (FF & (EFF & _) & _ & HS1 & HS2). subst FF.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDinitAXJK.held_frames_AX RT
    rt_flag5 ART_fr_det Σ c s m S 112 ART0 HOME) as FR1.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.af_sp0_range RT AF Σ m
    ART0) as SP0R.
  assert (TPE : tp = Z_to_bv 64 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.D_defs.TP_A) by
    (rewrite ETP; reflexivity).
  assert (ING : In (rcX_ff c, 5%nat)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ)) by (rewrite FR1;
    left; reflexivity).
  assert (FS5 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.fs_size 5 = 2048) by
    reflexivity.
  (* the stream's chunks, distinct and live *)
  rewrite map_app in ND, INCL.
  set (ch := map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr) (isown is)) in
    *.
  rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDinitAXJK.fp_of_app in APO. apply
    Forall_app in APO. destruct APO as (APO & _).
  assert (NDL : List.NoDup (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT
    Σ)).
  { apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDinitAXJK.nodup_of_fst. intros l1 p n
    l2 E. exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.ZA_kit.xf_live_nodup RT AXF Σ
    m l1 p n l2 ART0 E). }
  assert (ICH : incl ch (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT
    Σ)).
  { intros x Hx. apply INCL. apply in_or_app. left. apply in_or_app. right. exact Hx. }
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDendAXJK.perm_split_of_incl ch
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT Σ)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDendAXJK.nodup_mid _ _ _ ND) NDL ICH) as
    (base & LVP).
  assert (INB : forall x, In x (map (oblk
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr) Ob ++ rcX_live c) -> In x base).
  { intros x Hx. assert (Hl : In x
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT Σ)).
    { apply INCL. apply in_app_iff in Hx. apply in_app_iff. destruct Hx as [H|H]; [left; apply in_or_app; left; exact H| right; exact H]. }
    pose proof (Permutation_in _ LVP Hl) as H. apply in_app_iff in H. destruct H as [H|H]; [| exact H].
    exfalso. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDendAXJK.nodup_mid_disj _ _
      _ x ND H Hx). }
  assert (IBS : forall x, In x base -> In x
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT Σ)).
  { intros x Hx. apply (Permutation_in _ (Permutation_sym LVP)). apply in_or_app. right. exact Hx. }
  (* the rep's end facts, and RtIendJ's walk at either arm *)
  destruct (ISR_ENDA is m S ni ai ti no ao to p1 p2 ISR PUBX) as (msgp & adl & md & jdt & jrs & ps & EPS
                                       & CELLS & GA & MD & A8 & ARM).
  eapply JM_mono with (Q := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIendJ.iendJ_post RT
    Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo m S base
                              ni ai ti no ao to p1 p2 s).
  { destruct ARM as [(pw & nw & IW & GW & NW & PCH) | (IW & GW & PCH)].
    - assert (LV : Permutation (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live
      RT Σ) ([(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr pw, nw);
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr ps, 7176)] ++ base))
        by (eapply perm_trans; [exact LVP| apply Permutation_app_tail; exact PCH]).
      exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIendJ.inflateEnd_JWA step nexit
        silent MR RT AF AXF FREEC MR_mat cu u2win
               Σ ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
               S (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr ps)
                 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr pw) nw (rcX_ff c)
                 5%nat md msgp adl base ni ai ti no ao to p1 p2 jdt jrs lo
               is pw ps s IW EPS eq_refl eq_refl eq_refl TPE CELLS GA GW MD LV A8 NW ING HS1
               ltac:(rewrite FS5; unfold rta_ff_size in HS2; lia) S8 ACC ART0 MI0 STK0
               ltac:(unfold STACK_WIN_X in SP0LO; unfold
                 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.STACK_WIN; lia)
                 ltac:(lia)
               ltac:(unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.USTACK_TOP
                 in *; lia) SPA).
    - assert (LV : Permutation (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live
      RT Σ) ([(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr ps, 7176)] ++ base))
        by (eapply perm_trans; [exact LVP| apply Permutation_app_tail; exact PCH]).
      exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIendJ.inflateEnd_J0A step nexit
        silent MR RT AF AXF FREEC MR_mat cu u2win
               Σ ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
               S (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr ps) (rcX_ff c) 5%nat
                 md msgp adl base ni ai ti no ao to p1 p2 jdt jrs lo
               is ps s IW EPS eq_refl eq_refl TPE CELLS GA GW MD LV A8 ING HS1
               ltac:(rewrite FS5; unfold rta_ff_size in HS2; lia) S8 ACC ART0 MI0 STK0
               ltac:(unfold STACK_WIN_X in SP0LO; unfold
                 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.STACK_WIN; lia)
                 ltac:(lia)
               ltac:(unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.USTACK_TOP
                 in *; lia) SPA). }
  intros r s' Σ' ms' POST.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIendJ.iendJ_post in POST.
  destruct POST as (ER & (m' & RET & AFT & PRES & (jj & CELL')) & LVP' & EFR & ESP & EVS & ECR & ESO). subst r.
  destruct RET as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & EMS). subst ms'.
  destruct AFT as (ART' & MI' & STK').
  assert (IBS' : forall x, In x base -> In x
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT Σ')).
  { intros x Hx. exact (Permutation_in _ (Permutation_sym LVP') Hx). }
  assert (SL : RTA_SEGTOP <= S) by (pose proof
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDinitAXJK.seg_le_shtop as Q; destruct FFR
    as [(F1 & _)| F2]; lia).
  assert (LIB' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.L_libA.LIB_A m').
  { apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.L_libA.LIB_A_loc m m' LIBm). intros a
    Ha. apply (PRES a).
    - right; left. exact (proj1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.D_clx.LIB_img _
      Ha)).
    - pose proof (LIB_FP_mid _ Ha) as R. cbn [outside]. split; [| exact I]. lia. }
  assert (ENVS' : glXP Σ' c s' m' Ob sp tp lo).
  { apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtW5AGlueAX.envAXS_w5a
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr RT rt_slot5 rt_cstatic rt_flag5
    rt_allowB K5 KSH c s s' m m'
             (Ob ++ isown is) Ob sp tp lo Σ Σ' GLX ART' MI' STK' EFR ESP EVS).
    - intros x Hx. apply IBS'. apply INB. exact Hx.
    - exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDendAXJK.nodup_drop_mid _ _ _ ND).
    - exact APO.
    - exact LIB'. }
  assert (FRAME : frameAX (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Prog.PState)
    c s s' m m' sp [(S, S + 112)]).
  { apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtW5AGlueAX.frameAX_w5a
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr RT rt_slot5 rt_cstatic rt_flag5
    rt_allowB KCS KS KC c s s' m m'
             (Ob ++ isown is) sp tp lo Σ Σ' [(S, S + 112)] base GLX ART' MI' EFR ESP EVS FR1).
    - intros x Hx. apply INB. apply in_or_app. right. exact Hx.
    - exact IBS.
    - exact IBS'.
    - intros a HC Ho. exact (PRES a HC Ho).
    - intros a HC Ho W. unfold wview in *. rewrite (PRES a HC Ho). exact W. }
  assert (KEEP : keeps psegs (fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr Ob)
    m m').
  { intros xw Hx. destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDinitAXJK.fp_in_A
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr Ob (bv_unsigned xw) Hx) as (q & Hq &
    Hr).
    assert (Hl : In (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr q) base) by
      (apply INB; apply in_or_app; left; apply in_map; exact Hq).
    pose proof (live_ff_apart_AF Σ m _ _ (rcX_ff c) ART0 (IBS _ Hl) FR1) as AP.
    assert (EQ : m' xw = m xw).
    { apply (PRES xw).
      - right; right; left. exists (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr (fst
        q)), (snd q). split; [exact Hl| lia].
      - cbn [outside]. split; [| exact I]. unfold
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.Zlib_iface.ZS_SIZEOF, rta_ff_cls,
        rta_ff_size in *. lia. }
    split; [exact EQ|]. intros W. unfold wview in *. rewrite EQ. exact W. }
  (* the stream's 112 bytes *)
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.rw_cells_forget psegs m' _ _
    CELL') as (jk & CB112).
  unfold GzCallJ.gz_postJ2, gz_post. cbn [ms_mem].
  split.
  - do 18 eexists. split; [reflexivity|].
    split; [exact FRM0|].
    split; [exists Σ'; exact ENVS'|].
    split; [exact FRAME|].
    split; [exact KEEP|].
    split; [reflexivity|]. split; [lia|]. exists jk. exact CB112.
  - split; [split; [exact ENVS'| split]|].
    + unfold iend_costAX. lia.
    + rewrite (Permutation_length LVP'). pose proof (Permutation_length LVP) as LL. rewrite length_app in LL.
      rewrite length_app in RM1. unfold ch in LL. rewrite length_map in LL. lia.
    + rewrite <- CE1. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_ceil.
      rewrite EVS. reflexivity.
Qed.
End IendAXJK.
