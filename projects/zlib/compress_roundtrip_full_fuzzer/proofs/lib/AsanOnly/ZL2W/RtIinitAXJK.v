(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [A14] g-residue            DEV draft (ASan 1.4 edition): the state block is 7176 bytes (mcost 7176, ISOWN_A, the layout facts); ISR_INITA takes             's iar_repR14 at the round trip's allocator (IAR_ZALLOC / IAR_ZFREE / opaque 0; RtIinitJ14_cells         , folding into RtIinitJ 1.4) in place of iar_repR + iar_keptR; RtIinitJ 1.4's post is read as (.. REP & LEN & ADL), KEPT dropped (                    s3). Not built. *)
(** * ZL2W.RtIinitAXJK — the AX inflate init twin's K bridge (g-residue,           ;           "init / end twins").  NEW.
    [rta_iinit_AXJK]: RtM2ZDefsJK.rta_iinit_specJK at the AX instance (env envAX, link glk2, cost mcost 7176, need 1),
    from ZL2W/RtIinitJ.inflateInit2_JA by JM_mono, with the glue RtW5AGlueAX (frameAX_w5a at the pre's live list,
    envAXS_w5a) and RtDinitAXJK's env facts.  The inflate stream rep is ABSTRACT here: [isr] / [isown] are section
    variables with the two facts this arm reads, named so the AX rep can be defined later and discharge them
    (          owner question; pc-inflate         the rep must meet W5AC/AI/Z_zriA.zr_iA at the         inflate call):
    - [ISR_INITA]: inflateInit2_'s post cells (       's iar_repR) give isr of the model's fresh state;
    - [ISOWN_A]: the fresh state owns its one block, the state, at 7176 bytes.
    Other named hypotheses: RtIinitJ's (AF MALLC MR_mat MR_clV MSET; V class since           ,          ), AXF, the glue's (KCS KS KC K5 KSH), ART_fr_det,
    ART_live_place, H_VER (the version byte's shadow, as the dinit bridge's), and the instance's
    stack budget [ZSTK].
    r2 (g-residue           , REPLACE;            g-residue carries this file): ISR_INITA takes unit-d's D2 premise
    list (       s3) plus [Z.of_nat (length junk) = 7176] (notes/iinit-len), so the AX rep discharges it
    (RtIInitRepAX.isrA_init_kept, by exact).  Over        's RtIinitJ REPLACE (b663d288): the post's three new
    conjuncts KEPT / LEN / ADL feed it; the raw adler cell is the K pre's S+96 word carried by ADL
    (RtIinitRepA.iz_wb_adler); the five layout facts are [iinit_layAX] from the home, the env and the new block's
    placement. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtIinitJ
  AsanOnly.ZL2W.RtIinitJ14_cells AsanOnly.ZL2W.RtDinitAXJK AsanOnly.ZL2W.RtDendAXJK Core.ZL2W.RtM2MemDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.Zh_kit AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.D_clx AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.GzIA.IA_InitR
  AsanOnly.W5A.GzIA.IA_ResetR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.MallocCoreJ Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.RT_vmgrow
  AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMProg Core.ZL2.I3Init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.GzI.IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.Lib.Fcsr0 ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5AC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_drep Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.ZIface ubsan_halts.Z.ZApiInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZG.ZTaintI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtIinitRepA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtJMcpsP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
#[local] Existing Instance harness_allocator.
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

Definition iinit_costAX (O : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr * Z))
  (S iwb : Z) : Z := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.mcost 7176.
Definition iinit_needAX (O : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr * Z))
  (S iwb : Z) : Z := 1.

(** r2: ISR_INITA's five layout facts (W5A/A/ZG_irep.ilay_okA's, at the fresh state) from the stream's home in the
    held fake frame, the env's placement of the frame, and the new block's placement (ART_live_place, and AF's
    live-vs-frame range) *)
Lemma iinit_layAX : forall (S A FF : Z),
  RTA_SEGTOP <= S -> S mod 8 = 0 -> FF <= S -> S + 112 <= FF + rta_ff_size - 8 -> FF + rta_ff_size <= UTOP ->
  ((RTA_SEGTOP <= FF /\ FF + rta_ff_cls <= shad 0) \/ SHTOP <= FF) ->
  0 < A -> A mod 16 = 0 -> A + 7176 <
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.USTACK_TOP -> RTA_SEGTOP <= A ->
    apart_shA (A, A + 7176) ->
  (A + 7176 <= FF \/ FF + rta_ff_cls <= A) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5A.A.ZG_irep.ichunk_ok
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_iimgA.haII A 7176 /\
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5A.A.ZG_irep.istrm_ok
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_iimgA.haII S /\
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart S 112 A 7176 /\
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.A.ZG_drep.sh_apart S A 7176
  /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.A.ZG_drep.sh_apart S S 112.
Proof.
  intros S A FF SL S8 HS1 HS2 FFU FFR A0 A16 AT AL ASH AFF.
  assert (ET : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5A.A.ZG_irep.ii_top
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_iimgA.haII = RTA_SEGTOP) by reflexivity.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5A.A.ZG_irep.ichunk_ok,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5A.A.ZG_irep.istrm_ok,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.A.ZG_drep.sh_apart. rewrite ET.
  unfold apart_shA, SHTOP in *. cbn [fst snd] in ASH.
  unfold shad, SHB, UTOP, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.USTACK_TOP,
    RTA_SEGTOP, rta_ff_size, rta_ff_cls in *.
  split; [lia|]. split; [lia|]. split; [lia|]. split; lia.
Qed.

Section IinitAXJK.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sig.
(** ZL2W/RtIinitJ's hypotheses *)
Hypothesis AF : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.art_facts RT.
Hypothesis MALLC : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.MallocCoreJ.malloc_coreJ step
  nexit silent MR RT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Prog.ps_so
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_malloc_k.
Hypothesis MR_mat : forall mm mo mo', MR mm mo ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.AS.AsanAcct.same_but_materialized mo mo' -> MR mm mo'.
Hypothesis MR_P : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtJMcpsP.mr_pcl
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_vmgrow.vmgrow_stable MR RT.
Hypothesis MSET : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_ifaceV.memset_icontractV RT
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.e_asan_memset.
(** the runtime's live addresses are distinct (the post's NoDup) *)
Hypothesis AXF : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.ZA_kit.art_xfacts RT.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation zA := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.rzc_specA cu u2win).
Local Notation rts := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rts RT).
Variable rt_slot5 : rts -> Z -> Prop.
Variable rt_cstatic : Z -> Prop.
Variable rt_flag5 : rts -> Z -> Z.
Variable rt_allowB : rts -> Prop.

(** the inflate stream rep, abstract, with the two facts this arm reads *)
Variable isr : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zIS zA -> mem -> Z -> Prop.
Variable isown : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zIS zA -> list
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr * Z).
Hypothesis ISR_INITA : forall (m : mem) (S A wb : Z) (junk : list byte),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.iar_wb_ok wb ->
  RtIinitJ14_cells.iar_repR14 m S A wb
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.IAR_ZALLOC
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.IAR_ZFREE 0 ->
  (* [A14] no kept bytes at 1.4: inflateInit2_ memsets the state *)
  Z.of_nat (length junk) = 7176 ->
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.iar_wrap wb = 0 -> rw_cells psegs
    m (S + 96) [C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZIface.zs_adler
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZApiInst.iz_z
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZG.ZTaintI.zi_init_wb wb))))]) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5A.A.ZG_irep.ichunk_ok
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_iimgA.haII A 7176 ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5A.A.ZG_irep.istrm_ok
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_iimgA.haII S ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart S 112 A 7176 ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.A.ZG_drep.sh_apart S A 7176 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.A.ZG_drep.sh_apart S S 112 ->
  isr (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.I3Init.iW
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.fit 7176 (map bv_unsigned junk))
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.bA A, A) wb) m S.
Hypothesis ISOWN_A : forall (j : list Z) (A wb : Z), isown
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.I3Init.iW j
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.bA A, A) wb) =
  [((OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.bA A, A), 7176)].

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
Hypothesis ART_fr_det : forall (Σ Σ' : rts) (m : mem),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT Σ m ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT Σ' m ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ'.
Hypothesis ART_live_place : forall Σ m p n,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT Σ m -> In (p, n)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT Σ) ->
  RTA_SEGTOP <= p /\ p + n <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT
    Σ - STACK_WIN_X /\ apart_shA (p, p + n).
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
Hypothesis H_VER : forall (Σ : rts) (m : mem),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT Σ m -> acc psegs m
  RtM2ZDefsA.RZA_VERSION 1.
Variable zstk : RtM2ZDefs.rt_zcallee -> Z.
Hypothesis ZSTK : 256 + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.RT_STACK <=
  zstk RtM2ZDefs.ZIInit.   (* [A14] g-residue 11-11 (          s1): 1.4 frames 112 + 144 *)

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

Theorem rta_iinit_AXJK :
  @RtM2ZDefsJK.rta_iinit_specJK step nexit silent MR RT
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Prog.PState
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr rcX zA
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr
    envX (frameAX (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Prog.PState))
      (clientAX (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Prog.PState)) zstk isr
      isown glk2X iinit_costAX iinit_needAX
    (ffrAX (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Prog.PState)) ffheldX.
Proof.
  unfold RtM2ZDefsJK.rta_iinit_specJK, GzCallJ.call_contractJ2.
  intros kcr rrm O S iwb COST NEED.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ.
  intros _ GL PRE LOS SPA FRM0.
  destruct GL as ((GLX & KC1 & RM1) & CE1).
  destruct PRE as (-> & -> & -> & -> & (j52 & jdt & jrs & ZI0) & S0 & S64 & RIWB & IOK & (CLI & S8) & HOME & ACC).
  pose proof GLX as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  pose proof HOME as (FF & (EFF & _) & _ & HS1 & HS2). subst FF.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDinitAXJK.held_frames_AX RT
    rt_flag5 ART_fr_det Σ c s m S 112 ART0 HOME) as FR1.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.af_sp0_range RT AF Σ m
    ART0) as SP0R.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDinitAXJK.zinit_recastA m S j52 jdt
    jrs ZI0) as (ti & no & ao & to & p1 & p2 & jmsg & jstate & j24 & ZS).
  assert (TPE : tp = Z_to_bv 64 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.D_defs.TP_A) by
    (rewrite ETP; reflexivity).
  assert (ING : In (rcX_ff c, 5%nat)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ)) by (rewrite FR1;
    left; reflexivity).
  assert (FS5 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.fs_size 5 = 2048) by
    reflexivity.
  assert (LIVB : Z.of_nat (length
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT Σ)) <
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.LIVE_MAX) by (unfold iinit_needAX
    in NEED; lia).
  assert (CRED : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.mcost 7176 <=
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_credit RT Σ) by (unfold
    iinit_costAX in COST; lia).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIinitJ.inflateInit2_JA step nexit
    silent MR RT AF MALLC MR_mat MR_P MSET cu u2win iwb) as JA.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIinitJ.inflateInit2_JMstmt in JA.
  specialize (JA Σ ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 S) (Z_to_bv 64 iwb) (Z_to_bv 64 RtM2ZDefsA.RZA_VERSION) (Z_to_bv 64 112)
                 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S (rcX_ff c) 5%nat 0 0 ti no ao to p1 p2
                 jmsg jstate j24 lo s IOK eq_refl eq_refl eq_refl eq_refl TPE ZS
                   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDinitAXJK.rva_vby m MI0)
                   (H_VER Σ m ART0) ING HS1
                 ltac:(rewrite FS5; unfold rta_ff_size in HS2; lia) S8 ACC LIVB CRED ART0 MI0 STK0
                 ltac:(unfold STACK_WIN_X in SP0LO; unfold
                   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.STACK_WIN; lia)
                   ltac:(lia)
                 ltac:(unfold
                   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.USTACK_TOP in *;
                   lia) SPA).
  eapply JM_mono; [exact JA|].
  intros r s' Σ' ms' POST.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIinitJ.iinitJ_post in POST.
  destruct POST as (A & junk & ER & (m' & RET & AFT & PRES & PUB & REP & LEN & ADL) & ELV & EFR & ESP & EVS & ECR & A0 & A16 & AT & ESO).
  subst r.
  destruct RET as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & EMS). subst ms'.
  destruct AFT as (ART' & MI' & WM & STK').
  unfold GzCallJ.gz_postJ2, gz_post. cbn [ms_mem fst snd Z.eqb].
  rewrite (ISOWN_A (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.fit 7176 (map
    bv_unsigned junk)) A iwb).
  set (ON := O ++ [((OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.bA A, A), 7176)]) in *.
  (* the post's live list and owned list *)
  assert (CH : map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr)
    [((OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.bA A, A), 7176)] = [(A, 7176)]) by
    reflexivity.
  assert (NDL' : List.NoDup (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT
    Σ')).
  { apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDinitAXJK.nodup_of_fst. intros l1 p n
    l2 E. exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.ZA_kit.xf_live_nodup RT AXF Σ'
    m' l1 p n l2 ART' E). }
  rewrite ELV in NDL'.
  assert (INCL' : incl (map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr) ON ++
    rcX_live c) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT Σ')).
  { unfold ON. rewrite map_app, CH, ELV. change ((A, 7176) ::
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT Σ) with ([(A, 7176)] ++
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT Σ).
    apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDinitAXJK.incl_ins. exact INCL. }
  assert (ND' : List.NoDup (map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr)
    ON ++ rcX_live c)).
  { unfold ON. rewrite map_app, CH. apply
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDinitAXJK.nodup_ins _ _ _
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT Σ)); [exact NDL'| exact
    ND| exact INCL]. }
  assert (APO' : Forall apart_shA (fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr
    ON)).
  { unfold ON. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDinitAXJK.fp_of_app.
    apply Forall_app. split; [exact APO|].
    constructor; [| constructor].
    assert (HA : In (A, 7176) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live
      RT Σ')) by (rewrite ELV; left; reflexivity).
    destruct (ART_live_place Σ' m' A 7176 ART' HA) as (_ & _ & HAp). exact HAp. }
  assert (SL : RTA_SEGTOP <= S) by (pose proof
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDinitAXJK.seg_le_shtop as Q; destruct FFR
    as [(F1 & _)| F2]; lia).
  assert (LIB' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.L_libA.LIB_A m').
  { apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.L_libA.LIB_A_loc m m' LIBm). intros a
    Ha. apply (PRES a).
    - right; left. exact (proj1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.D_clx.LIB_img _
      Ha)).
    - pose proof (LIB_FP_mid _ Ha) as R. cbn [outside]. split; [| exact I]. lia. }
  assert (ENVS' : glXP Σ' c s' m' ON sp tp lo).
  { exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtW5AGlueAX.envAXS_w5a
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr RT rt_slot5 rt_cstatic rt_flag5
    rt_allowB K5 KSH c s s' m m' O ON sp tp lo Σ Σ'
             GLX ART' MI' STK' EFR ESP EVS INCL' ND' APO' LIB'). }
  assert (FRAME : frameAX (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Prog.PState)
    c s s' m m' sp [(S, S + 112)]).
  { apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtW5AGlueAX.frameAX_w5a
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr RT rt_slot5 rt_cstatic rt_flag5
    rt_allowB KCS KS KC c s s' m m' O sp tp lo Σ Σ'
             [(S, S + 112)] (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT
               Σ) GLX ART' MI' EFR ESP EVS FR1).
    - intros x Hx. apply INCL. apply in_or_app. right. exact Hx.
    - intros x Hx. exact Hx.
    - intros x Hx. rewrite ELV. right. exact Hx.
    - intros a HC Ho. exact (PRES a HC Ho).
    - intros a _ _ W. exact (WM a W). }
  assert (KEEP : keeps psegs (fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr O) m
    m').
  { intros xw Hx. destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDinitAXJK.fp_in_A
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr O (bv_unsigned xw) Hx) as (q & Hq &
    Hr).
    assert (Hl : In (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr q)
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT Σ)) by (apply INCL;
      apply in_or_app; left; apply in_map; exact Hq).
    pose proof (live_ff_apart_AF Σ m _ _ (rcX_ff c) ART0 Hl FR1) as AP.
    split; [| apply WM].
    apply (PRES xw).
    - right; right; left. exists (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr (fst
      q)), (snd q). split; [exact Hl| lia].
    - cbn [outside]. split; [| exact I]. unfold
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.Zlib_iface.ZS_SIZEOF, rta_ff_cls,
      rta_ff_size in *. lia. }
  (* the stream's 112 bytes: the public 48 and the private 64 *)
  assert (CB112 : exists j : list byte, rw_cells psegs m' S [CB 112 j]).
  { pose proof REP as (_ & jdt' & jad' & jrs' & PRIV).
    unfold RtIinitJ14_cells.iar_privR14, RtIinitJ14_cells.iar_adler14 in PRIV. revert PRIV. destruct (RtIinitJ14_cells.iar_wrap14 iwb =? 0); intros PRIV.
    - pose proof (proj2 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.Zh_kit.rw_cells_app m'
      S _ _) (conj PUB PRIV)) as ALL.
      destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.rw_cells_forget psegs m' _
        _ ALL) as (jj & Hj). exists jj. exact Hj.
    - pose proof (proj2 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.Zh_kit.rw_cells_app m'
      S _ _) (conj PUB PRIV)) as ALL.
      destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.rw_cells_forget psegs m' _
        _ ALL) as (jj & Hj). exists jj. exact Hj. }
  assert (ET0 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zc_itin zA
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.I3Init.iW
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.fit 7176 (map bv_unsigned junk))
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.bA A, A) iwb) = 0)
    by (unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.rzc_specA; cbn
      [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zc_itin]; unfold
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.GzI.IRealS.i_tin; rewrite
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.I3Init.iW_z; reflexivity).
  assert (EO0 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zc_itout zA
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.I3Init.iW
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.fit 7176 (map bv_unsigned junk))
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.bA A, A) iwb) = 0)
    by (unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.rzc_specA; cbn
      [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zc_itout]; unfold
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.GzI.IRealS.i_tout; rewrite
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.I3Init.iW_z; reflexivity).
  (* r2: ISR_INITA's new premises.  The raw adler cell: the K pre's S+96 word (zinit_cellsA's eighth cell, 0) carried
     to m' by ADL; at wrap 0 the model's adler is 0 (RtIinitRepA.iz_wb_adler) *)
  assert (AD0 : rw_cells psegs m (S + 96) [C8 (Z_to_bv 64 0)]).
  { unfold RtM2ZDefsA.zinit_cellsA in ZI0.
    pose proof (proj1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.Zh_kit.rw_cells_app m S
      [C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 52 j52; C8 (Z_to_bv 64 RtM2ZDefsA.RZA_ZALLOC);
       C8 (Z_to_bv 64 RtM2ZDefsA.RZA_ZFREE); C8 (Z_to_bv 64 0); CB 8 jdt] [C8 (Z_to_bv 64 0); CB 8 jrs]) ZI0) as (_ & Z2).
    pose proof (proj1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.Zh_kit.rw_cells_app m _
      [C8 (Z_to_bv 64 0)] [CB 8 jrs]) Z2) as (Z3 & _). exact Z3. }
  assert (RAW : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.iar_wrap iwb = 0 ->
                rw_cells psegs m' (S + 96) [C8 (Z_to_bv 64
                  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZIface.zs_adler
                  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZApiInst.iz_z
                  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZG.ZTaintI.zi_init_wb iwb))))]).
  { intros W0. cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZApiInst.iz_z
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZG.ZTaintI.zi_init_wb]. rewrite
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIinitRepA.iz_wb_adler, W0. exact (ADL W0
    (Z_to_bv 64 0) AD0). }
  (* the five layout facts *)
  pose proof HOME as (FF2 & (EFF2 & _ & FFU) & _ & _ & _). subst FF2.
  assert (HA' : In (A, 7176) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live
    RT Σ')) by (rewrite ELV; left; reflexivity).
  destruct (ART_live_place Σ' m' A 7176 ART' HA') as (AL & _ & ASH).
  assert (FR1' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ' =
    [(rcX_ff c, 5%nat)]) by (rewrite EFR; exact FR1).
  pose proof (live_ff_apart_AF Σ' m' A 7176 (rcX_ff c) ART' HA' FR1') as AFF.
  destruct (iinit_layAX S A (rcX_ff c) SL S8 HS1 HS2 FFU FFR A0 A16 AT AL ASH AFF) as (ICH & ISO & APA & SHA & SHS).
  split.
  - do 18 eexists. split; [reflexivity|].
    split; [exact FRM0|].
    split; [exists Σ'; exact ENVS'|].
    split; [exact FRAME|].
    split; [exact KEEP|].
    split; [reflexivity|]. split; [lia|]. split.
    + intros _. split; [exact (ISR_INITA m' S A iwb junk IOK REP LEN RAW ICH ISO APA SHA SHS)|]. rewrite ET0, EO0. split; [reflexivity|]. split; [reflexivity|].
      exists no, ao, p1, p2. exact PUB.
    + exact CB112.
  - split; [split; [exact ENVS'| split]|].
    + unfold iinit_costAX. lia.
    + rewrite ELV. unfold ON. rewrite length_app. cbn [length]. lia.
    + rewrite <- CE1. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_ceil.
      rewrite EVS. reflexivity.
Qed.
End IinitAXJK.
