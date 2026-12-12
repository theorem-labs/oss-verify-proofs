(** * ZL2W.RtReadAXJK — the read callee's K spec at AX (mmap-port,           ;           FUZZJ (A2),        "a NEW J
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
    read walk for a heap destination").  NEW.
    [rta_read_AXJK]: RtM2FileDefsJK.rta_read_specJK at the AX instance (e := RtMSpecA.reffA, env := envAX, frame :=
    frameAX, the link RtEnvAXLawsJK2.glk2), from my J text ZL2W/DiagIoJH.read_implJH (READJH_RTBA in ZL2W/DrvJRtbaH
    at RTBA) by JM_bind and JM_ret over RtMSpec.s_read.  The destination is the owned block (b, k), a live heap block:
    - checked_dst / call_ok at the pre: the block is live (envAX's incl), so it is accessible and client memory;
    - the post: read's munch footprint is the interceptor's 2304 stack bytes plus either the errno cell or the bytes
      read; every byte frameAX keeps, every other owned block and the libc cells lie off both (the live blocks' place
      and disjointness from AF, the slot's place from ART_live_ff_apart / ART_flag_place), so env (envAXS_w5a at the
      same runtime state), frame and keeps are read off the munch, as in ZL2W/RtCloseAXJK.
    Named hypotheses: [READJH], [AF], [K5] [KSH], RtEnvAXLawsJK2's [ART_flag_place] and [ART_live_ff_apart] word for
    word, [ERRNS] (pending: see RtCloseAXJK's header; mmap-port's        erratum), [FSTK] (the call's stack covers
    call_ok's RT_STACK), [COSTC]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs plain_halts.Gz.GzRel plain_halts.Gz.GzContracts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtImageA RtKitA RtM2ShA RtM2FsA RtEnvA0 RtEnvA5 RtEnvAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtM2FileDefs RtM2FileDefsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtM2Defs RtM2FileDefsJK GzCallJ RtEnvAXLawsJK2 RtW5AGlueAX RtDinitAXJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require DiagIoJH RtCloseAXJK.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_libiface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.L_libA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvErrnoA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMProg.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Fcsr0 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Decode.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_dkitG.slia_W5R_P_Z_dkitG. (* slia pin (        applier): winner W5R/P/Z_dkitG.v *)
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* kitfix4 alias stage: Module RI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface expanded *)
(* kitfix4 alias stage: Module DDF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs expanded *)
(* kitfix4 alias stage: Module DLI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_libiface expanded *)
(* kitfix4 alias stage: Module LLA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.L_libA expanded *)
(* kitfix4 alias stage: Module DEA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvErrnoA expanded *)
(* kitfix4 alias stage: Module IJP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs expanded *)
(* kitfix4 alias stage: Module RMSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec expanded *)
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)
(* kitfix4 alias stage: Module RMP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMProg expanded *)
(* kitfix4 alias stage: Module PRG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog expanded *)
(* kitfix4 alias stage: Module SM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad expanded *)
(* kitfix4 alias stage: Module FC0 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Fcsr0 expanded *)
(* kitfix4 alias stage: Module DEC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Decode expanded *)
(* kitfix4 alias stage: Module GLU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtW5AGlueAX expanded *)
Module DXJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagIoJH.
(* kitfix4 alias stage: Module FXJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDinitAXJK expanded *) Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.map_cbv_get ::= let g := lazymatch goal with |- ?g => g end in let g' := eval cbv beta iota delta [LinuxProcessSemantics.Riscv.Prelude.tget OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Frame.mkR] in g in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.set_concl g'. Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.map_cbv_set ::= let g := lazymatch goal with |- ?g => g end in let g' := eval cbv beta iota delta [LinuxProcessSemantics.Riscv.Prelude.tset OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Frame.mkR] in g in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.set_concl g'. Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.solve_load ::= first [ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.solve_load_base | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.solve_load_image ]. Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.mem_after_store ::= lazymatch goal with | |- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Exec.evt ?segs ?Q (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.MState.MS ?R ?F ?pc ?fc ?rv (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem ?m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.wa (?A + Stdlib.ZArith.BinInt.Z.of_nat ?kn)) ?bs) ?ro) => let c' := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.cell_of_bytes bs in let n := eval cbv in (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.csize c') in lazymatch goal with | H : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells segs m A ?cs0 |- _ => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.zh_gc; OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.split_for_access H segs m A cs0 kn n; let cs := lazymatch type of H with OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells _ _ _ ?cs => cs end in let c := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.eval_cell_at cs kn in lazymatch c with Corelib.Init.Datatypes.Some ?c0 => let HB := fresh "HB" in let kz := eval cbv in (Stdlib.ZArith.BinInt.Z.of_nat kn) in first [ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.zh_worthy cs; OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.zh_get OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.zh_szC A cs H ltac:(fun L S s => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.zh_bound OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells_bound segs m OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells A cs L H ltac:(fun B sn => pose proof (B : (0 <= A /\ A + Stdlib.ZArith.BinInt.Z.of_nat sn <= 2 ^ 64)%Z) as HB; change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells segs m A L) in H; try lazymatch goal with | HI : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.mem_inv segs m |- _ => apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.mem_inv_store_cbytes segs m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat kn)) c') in HI; [ | exact Corelib.Init.Logic.I | apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells_store_ok segs m A L kn c0 _ H); [ exact (@Corelib.Init.Logic.eq_refl (Corelib.Init.Datatypes.option OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cell) (Corelib.Init.Datatypes.Some c0)) | reflexivity ] ] end; change bs with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c'); let H' := fresh "CH" in pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells_write segs m A L kn c0 c' H (@Corelib.Init.Logic.eq_refl (Corelib.Init.Datatypes.option OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cell) (Corelib.Init.Datatypes.Some c0)) (@Corelib.Init.Logic.eq_refl Corelib.Init.Datatypes.nat n) Corelib.Init.Logic.I) as H'; clear H; let cs' := eval cbv beta iota zeta delta [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cell_upd OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.csize Stdlib.Arith.PeanoNat.Nat.eqb Stdlib.Arith.PeanoNat.Nat.sub] in (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cell_upd cs kn c') in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.zh_succ A L constr:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cell_upd L kn c') s H' ltac:(fun L' S' => change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells segs (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat kn)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c')) A cs') in H'; let T := fresh "zhT" in pose proof (Corelib.Init.Logic.I : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.ztgt A s kz) as T; OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.store_ctx_pose Corelib.Init.Datatypes.true (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c') ltac:(fun _ _ _ => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.transport_chunks segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c'); OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.footprint_after_store segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c')) ltac:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.transport_chunks segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c'); OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.footprint_after_store segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c')); clear T; let m' := fresh "m" in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.gen_mem (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat kn)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c')) m'; clear HB; try clear m; try rename H' into H))) | pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells_bound segs m A cs H) as HB; cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.csize Stdlib.Arith.PeanoNat.Nat.add] in HB; try lazymatch goal with | HI : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.mem_inv segs m |- _ => apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.mem_inv_store_cbytes segs m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat kn)) c') in HI; [ | exact Corelib.Init.Logic.I | apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells_store_ok segs m A cs kn c0 _ H); [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.cells_cbv; reflexivity | reflexivity] ] end; change bs with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c'); let H' := fresh "CH" in pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells_write segs m A cs kn c0 c' H ltac:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.cells_cbv; reflexivity) ltac:(reflexivity) Corelib.Init.Logic.I) as H'; clear H; cbv beta iota zeta delta [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cell_upd OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.csize Stdlib.Arith.PeanoNat.Nat.eqb Stdlib.Arith.PeanoNat.Nat.sub] in H'; OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.store_ctx_pose Corelib.Init.Datatypes.true (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c') ltac:(fun _ _ _ => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.transport_chunks segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c'); OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.footprint_after_store segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c')) ltac:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.transport_chunks segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c'); OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.footprint_after_store segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c')); let m' := fresh "m" in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.gen_mem (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat kn)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c')) m'; clear HB; try clear m; try rename H' into H ] end end end. Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.mem_after_store_opt ::= lazymatch goal with | |- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Exec.evt ?segs _ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.MState.MS _ _ _ _ _ (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem ?m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.wa (?A + Stdlib.ZArith.BinInt.Z.of_nat _)) _) _) => match goal with | H : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells segs m A _ |- _ => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.mem_after_store | _ => idtac end | _ => idtac end.
(* kitfix4 alias stage: Module CLX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCloseAXJK expanded *) Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.map_cbv_get ::= let g := lazymatch goal with |- ?g => g end in let g' := eval cbv beta iota delta [LinuxProcessSemantics.Riscv.Prelude.tget OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Frame.mkR] in g in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.set_concl g'. Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.map_cbv_set ::= let g := lazymatch goal with |- ?g => g end in let g' := eval cbv beta iota delta [LinuxProcessSemantics.Riscv.Prelude.tset OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Frame.mkR] in g in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.set_concl g'. Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.solve_load ::= first [ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.solve_load_base | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.solve_load_image ]. Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.mem_after_store ::= lazymatch goal with | |- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Exec.evt ?segs ?Q (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.MState.MS ?R ?F ?pc ?fc ?rv (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem ?m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.wa (?A + Stdlib.ZArith.BinInt.Z.of_nat ?kn)) ?bs) ?ro) => let c' := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.cell_of_bytes bs in let n := eval cbv in (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.csize c') in lazymatch goal with | H : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells segs m A ?cs0 |- _ => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.zh_gc; OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.split_for_access H segs m A cs0 kn n; let cs := lazymatch type of H with OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells _ _ _ ?cs => cs end in let c := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.eval_cell_at cs kn in lazymatch c with Corelib.Init.Datatypes.Some ?c0 => let HB := fresh "HB" in let kz := eval cbv in (Stdlib.ZArith.BinInt.Z.of_nat kn) in first [ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.zh_worthy cs; OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.zh_get OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.zh_szC A cs H ltac:(fun L S s => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.zh_bound OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells_bound segs m OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells A cs L H ltac:(fun B sn => pose proof (B : (0 <= A /\ A + Stdlib.ZArith.BinInt.Z.of_nat sn <= 2 ^ 64)%Z) as HB; change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells segs m A L) in H; try lazymatch goal with | HI : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.mem_inv segs m |- _ => apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.mem_inv_store_cbytes segs m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat kn)) c') in HI; [ | exact Corelib.Init.Logic.I | apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells_store_ok segs m A L kn c0 _ H); [ exact (@Corelib.Init.Logic.eq_refl (Corelib.Init.Datatypes.option OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cell) (Corelib.Init.Datatypes.Some c0)) | reflexivity ] ] end; change bs with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c'); let H' := fresh "CH" in pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells_write segs m A L kn c0 c' H (@Corelib.Init.Logic.eq_refl (Corelib.Init.Datatypes.option OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cell) (Corelib.Init.Datatypes.Some c0)) (@Corelib.Init.Logic.eq_refl Corelib.Init.Datatypes.nat n) Corelib.Init.Logic.I) as H'; clear H; let cs' := eval cbv beta iota zeta delta [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cell_upd OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.csize Stdlib.Arith.PeanoNat.Nat.eqb Stdlib.Arith.PeanoNat.Nat.sub] in (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cell_upd cs kn c') in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.zh_succ A L constr:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cell_upd L kn c') s H' ltac:(fun L' S' => change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells segs (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat kn)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c')) A cs') in H'; let T := fresh "zhT" in pose proof (Corelib.Init.Logic.I : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.ztgt A s kz) as T; OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.store_ctx_pose Corelib.Init.Datatypes.true (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c') ltac:(fun _ _ _ => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.transport_chunks segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c'); OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.footprint_after_store segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c')) ltac:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.transport_chunks segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c'); OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.footprint_after_store segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c')); clear T; let m' := fresh "m" in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.gen_mem (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat kn)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c')) m'; clear HB; try clear m; try rename H' into H))) | pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells_bound segs m A cs H) as HB; cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.csize Stdlib.Arith.PeanoNat.Nat.add] in HB; try lazymatch goal with | HI : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.mem_inv segs m |- _ => apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.mem_inv_store_cbytes segs m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat kn)) c') in HI; [ | exact Corelib.Init.Logic.I | apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells_store_ok segs m A cs kn c0 _ H); [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.cells_cbv; reflexivity | reflexivity] ] end; change bs with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c'); let H' := fresh "CH" in pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells_write segs m A cs kn c0 c' H ltac:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.cells_cbv; reflexivity) ltac:(reflexivity) Corelib.Init.Logic.I) as H'; clear H; cbv beta iota zeta delta [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cell_upd OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.csize Stdlib.Arith.PeanoNat.Nat.eqb Stdlib.Arith.PeanoNat.Nat.sub] in H'; OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.store_ctx_pose Corelib.Init.Datatypes.true (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c') ltac:(fun _ _ _ => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.transport_chunks segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c'); OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.footprint_after_store segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c')) ltac:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.transport_chunks segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c'); OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.footprint_after_store segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c')); let m' := fresh "m" in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.gen_mem (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat kn)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c')) m'; clear HB; try clear m; try rename H' into H ] end end end. Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.mem_after_store_opt ::= lazymatch goal with | |- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Exec.evt ?segs _ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.MState.MS _ _ _ _ _ (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem ?m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.wa (?A + Stdlib.ZArith.BinInt.Z.of_nat _)) _) _) => match goal with | H : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells segs m A _ |- _ => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.mem_after_store | _ => idtac end | _ => idtac end.
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageA.rta_psegs.

(** RtM2Defs.zbytes undoes map bv_unsigned (ZL2W/RtCalleeBr's lemma, restated here) *)
Lemma zbytes_unsignedR : forall bs : list byte, RtM2Defs.zbytes (map (fun b => bv_unsigned b) bs) = bs.
Proof.
  induction bs as [|b bs IH]; cbn; [reflexivity|]. f_equal; [| exact IH].
  apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range.
Qed.

(** two members of a duplicate-free append are on different sides *)
Lemma nodup_app_disjR : forall {A : Type} (l1 l2 : list A) x, List.NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  intros A l1. induction l1 as [|y l1 IH]; cbn; intros l2 x ND H1 H2; [exact H1|].
  inversion ND as [|y' l' NI ND' E]; subst.
  destruct H1 as [<- | H1]; [apply NI; apply in_or_app; right; exact H2| exact (IH l2 x ND' H1 H2)].
Qed.

Section ReadAXJK.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sig.
Local Notation rts := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rts RT).
Variable rt_slot5 : rts -> Z -> Prop.
Variable rt_cstatic : Z -> Prop.
Variable rt_flag5 : rts -> Z -> Z.
Variable rt_allowB : rts -> Prop.
Variable fstk : rt_fcallee -> Z.
Variable cost_read : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z) -> list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z) -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr -> Z -> Z -> Z -> Z.

(** my J impl of read into a client buffer (DrvJRtbaH.READJH_RTBA at RTBA) *)
Hypothesis READJH : @DXJ.read_implJH step nexit silent MR RT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState.
Hypothesis AF : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.art_facts RT.
Hypothesis K5 : forall (Σ Σ' : rts) (m m' : mem),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT Σ m -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT Σ' m' -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT Σ' = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT Σ -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sp0 RT Σ' = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sp0 RT Σ ->
  (forall f, rt_slot5 Σ f -> rt_slot5 Σ' f) /\ (forall f, rt_flag5 Σ' f = rt_flag5 Σ f) /\ (rt_allowB Σ -> rt_allowB Σ').
Hypothesis KSH : forall (Σ : rts) (m : mem), OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT Σ m -> sha_consts m.
(** RtEnvAXLawsJK2's ART_flag_place and ART_live_ff_apart, word for word at this instance *)
Hypothesis ART_flag_place : forall Σ m f, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT Σ m -> rt_slot5 Σ f ->
  RTA_SEGTOP <= rt_flag5 Σ f /\ rt_flag5 Σ f + 1 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sp0 RT Σ - STACK_WIN_X
  /\ apart_shA (rt_flag5 Σ f, rt_flag5 Σ f + 1)
  /\ (forall p n, In (p, n) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT Σ) -> rt_flag5 Σ f + 1 <= p \/ p + n <= rt_flag5 Σ f)
  /\ (forall g, rt_slot5 Σ g -> rt_flag5 Σ f + 1 <= g \/ g + rta_ff_cls <= rt_flag5 Σ f).
Hypothesis ART_live_ff_apart : forall Σ m p n f, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT Σ m -> In (p, n) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT Σ) ->
  rt_slot5 Σ f -> p + n <= f \/ f + rta_ff_cls <= p.
(** the instance's client statics exclude libc's errno cell (pending, as in RtCloseAXJK) *)
Hypothesis ERRNS : forall a, rt_cstatic a -> ~ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.ERRNO_A <= a < OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.ERRNO_A + 4).
(** the call's stack covers call_ok's RT_STACK; the cost table is nonnegative *)
Hypothesis FSTK : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.RT_STACK <= fstk RFRead.
Hypothesis COSTC : forall O1 O2 b k fd want, 0 <= cost_read O1 O2 b k fd want.

Local Notation envX := (envAX (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr rts (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sp0 RT)
                        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_ceil RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation glk2X := (RtEnvAXLawsJK2.glk2 (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) RT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT)
                          (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sp0 RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_ceil RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB).

Theorem rta_read_AXJK :
  RtM2FileDefsJK.rta_read_specJK step nexit silent MR RT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.reffA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr envX (frameAX (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState)) fstk
    glk2X cost_read.
Proof using CE__ AR__ step nexit silent MR RT rt_slot5 rt_cstatic rt_flag5 rt_allowB fstk cost_read READJH AF K5 KSH ART_flag_place ART_live_ff_apart ERRNS FSTK COSTC.
  unfold RtM2FileDefsJK.rta_read_specJK, GzCallJ.call_contractJ2.
  intros kcr rrm O1 O2 b k fd want COST WANT.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ.
  intros _ GL PRE LOS SPA FRM0.
  cbv beta in PRE. destruct PRE as (A0 & A1 & A2 & (FD & WMX) & B0 & BK & WRB & ACB).
  destruct GL as ((GLX & KC1 & RM1) & CE1).
  pose proof GLX as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  set (O := O1 ++ (b, k) :: O2) in *.
  set (B := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr b) in *.
  assert (TPE : tp = Z_to_bv 64 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.TP_A) by (rewrite ETP; reflexivity).
  assert (ERRC : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.errno_cell tp = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.ERRNO_A) by (rewrite TPE; reflexivity).
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP.
  set (usp := bv_unsigned sp) in *.
  assert (SW : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.STACK_WIN = STACK_WIN_X) by reflexivity.
  assert (RSV : RTA_SEGTOP = 0x5fc000) by reflexivity.
  assert (ERV : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.ERRNO_A = 0x5fa4ac) by reflexivity.
  assert (SGA : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.SEGTOP_A = 0x5fc000) by reflexivity.
  assert (SH0 : shad 0 = 2147450880) by reflexivity.
  assert (RTS : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.RT_STACK = 0x10000) by reflexivity.
  assert (UST : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.USTACK_TOP = 2 ^ 47) by reflexivity.
  assert (SHTB : RTA_SEGTOP <= SHTOP) by (unfold SHTOP, shad, UTOP, SHB, RTA_SEGTOP; Z.div_mod_to_equations; lia).
  assert (FFSEG : RTA_SEGTOP <= rcX_ff c) by (destruct FFR as [(F1 & _)| F2]; lia).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.af_sp0_range RT AF Σ m ART0) as SP0R.
  (* the destination block is live; its place *)
  assert (HLB : In (B, k) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT Σ)).
  { apply INCL. apply in_or_app. left. unfold O. rewrite map_app. apply in_or_app. right. left. reflexivity. }
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.af_live_range RT AF Σ m B k ART0 HLB) as (PB0 & PBN & PBR).
  assert (APB : apart_shA (B, B + k)).
  { rewrite Forall_forall in APO. apply APO. unfold fp_of, O. rewrite map_app. apply in_or_app. right. left. reflexivity. }
  unfold apart_shA in APB. cbn [fst snd] in APB.
  (* read at the J level, then the model's return *)
  change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMProg.e_read OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.reffA fd b want) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.s_read fd b want). unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.s_read.
  pose proof (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs.JM_bind step nexit silent MR RT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) as JB. unfold JM_bind_stmt in JB.
  eapply JB.
  { refine (READJH Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F
              (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Fcsr0.mkFc fc FRM0) m s fd B want lo A0 A1 A2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) _
              ltac:(rewrite ERRC; exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvErrnoA.errno_any m)) TPE ART0 MI0 _).
    - split; [intros _; split|split].
      + apply (acc_sub psegs m B k B want ACB); lia.
      + left. exists B, k. split; [exact HLB| lia].
      + intros i Hi. right; right; left. exists B, k. split; [exact HLB| lia].
      + destruct WRB as (W1 & W2 & W3). split; [lia|]. split; [lia|]. intros i Hi. apply W3. lia.
    - split; [exact STK0|]. split; [rewrite SW; lia|]. split; [lia|]. split; [lia| exact SPA]. }
  intros u s' Σ' ms' POST. cbv beta in POST. destruct POST as (-> & -> & m' & ART' & MI' & WM & STK' & BR).
  apply (@JM_ret step nexit silent MR RT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState _ _ s _ Σ ms').
  (* the bytes frameAX keeps, the other owned blocks and the libc cells, off the stack bytes, errno and the block *)
  assert (KEPT : forall a, 0 <= a < 2 ^ 64 -> keptAX c usp a ->
            (a < usp - 2304 \/ usp <= a) /\ ~ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.ERRNO_A <= a < OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.ERRNO_A + 4) /\ ~ (B <= a < B + k)).
  { intros a Ha K.
    destruct K as [CB | [(x & CBx & Hx & ->) | [ST | CELL]]].
    - destruct CB as [Hs | [(p & n & Hin & Hp) | Sl]].
      + lia.
      + rewrite Forall_forall in LIVLO. pose proof (LIVLO _ Hin) as (LP0 & LPN). cbn [fst snd] in LP0, LPN.
        assert (HL : In (p, n) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT Σ)) by (apply INCL; apply in_or_app; right; exact Hin).
        pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.af_live_range RT AF Σ m p n ART0 HL) as (_ & _ & PR).
        assert (NE : (p, n) <> (B, k)).
        { intros E. apply (nodup_app_disjR _ _ (B, k) ND).
          - unfold O. rewrite map_app. apply in_or_app. right. left. reflexivity.
          - rewrite <- E. exact Hin. }
        destruct (in_split _ _ HLB) as (l1 & l2 & EL).
        assert (HL' : In (p, n) (l1 ++ l2)).
        { rewrite EL in HL. apply in_app_or in HL. destruct HL as [H|[H|H]]; [apply in_or_app; left; exact H| congruence|
            apply in_or_app; right; exact H]. }
        pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.af_live_disj RT AF Σ m B k p n l1 l2 ART0 EL HL') as DJ.
        split; [lia|]. split; lia.
      + pose proof (ART_live_ff_apart Σ m B k (rcX_ff c) ART0 HLB SLOT) as AP. unfold rta_ff_cls, rta_ff_size in *. lia.
    - pose proof (shad_lt_top x Hx) as (S1 & S2). lia.
    - destruct ST as (p & n & Hin & Hp). rewrite Forall_forall in STAT. destruct (STAT _ Hin) as (P1 & P2 & HS).
      cbn [fst snd] in P1, P2, HS. pose proof (ERRNS a (HS a Hp)) as NE. lia.
    - destruct CELL as (iv & Hiv & Hr). unfold ffcellsAX in Hiv. destruct Hiv as [<- | [<- | []]]; cbn [fst snd] in Hr.
      + pose proof (ART_live_ff_apart Σ m B k (rcX_ff c) ART0 HLB SLOT) as AP. unfold rta_ff_cls in *. lia.
      + pose proof (ART_flag_place Σ m (rcX_ff c) ART0 SLOT) as (FL1 & FL2 & _ & FL4 & _). rewrite <- EFL in FL1, FL2, FL4.
        pose proof (FL4 B k HLB) as FB. lia. }
  assert (SHG : forall a, 0 <= a -> a + 8 <= UTOP ->
            (shad a < usp - 2304 \/ usp <= shad a) /\ ~ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.ERRNO_A <= shad a < OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.ERRNO_A + 4) /\ ~ (B <= shad a < B + k)).
  { intros a H0 Hut. pose proof (shad_lt_top a ltac:(lia)) as (S1 & S2). lia. }
  assert (OWN : forall x, ~ outside (fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (O1 ++ O2)) x ->
            (x < usp - 2304 \/ usp <= x) /\ ~ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.ERRNO_A <= x < OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.ERRNO_A + 4) /\ ~ (B <= x < B + k)).
  { intros x Hx. destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDinitAXJK.fp_in_A OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (O1 ++ O2) x Hx) as (q & Hq & Hr).
    assert (HLq : In (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr q) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT Σ)).
    { apply INCL. apply in_or_app. left. unfold O. rewrite map_app. apply in_or_app.
      apply in_app_or in Hq. destruct Hq as [H|H]; [left; apply in_map; exact H| right; right; apply in_map; exact H]. }
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.af_live_range RT AF Σ m _ _ ART0 HLq) as (_ & PN & PR). unfold oblk in PN, PR, HLq. cbn [fst snd] in PN, PR, HLq.
    assert (NE : (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (fst q), snd q) <> (B, k)).
    { intros E. unfold O in ND. rewrite map_app in ND. cbn [map] in ND.
      apply in_app_or in Hq. rewrite <- app_assoc in ND.
      destruct Hq as [H|H].
      - apply (nodup_app_disjR (map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr) O1) _ (B, k) ND).
        + rewrite <- E. apply (in_map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr)) in H. exact H.
        + left. reflexivity.
      - apply NoDup_remove_2 in ND. apply ND.
        replace (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (b, k)) with (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr q) by (unfold oblk; rewrite E; reflexivity).
        apply in_or_app. right. apply in_or_app. left. apply in_map. exact H. }
    destruct (in_split _ _ HLB) as (l1 & l2 & EL).
    assert (HL' : In (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (fst q), snd q) (l1 ++ l2)).
    { pose proof HLq as HL. rewrite EL in HL. apply in_app_or in HL. destruct HL as [H|[H|H]];
        [apply in_or_app; left; exact H| congruence| apply in_or_app; right; exact H]. }
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.af_live_disj RT AF Σ m B k _ _ l1 l2 ART0 EL HL') as DJ.
    rewrite SW in *. lia. }
  assert (LIBO : forall x, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.in_ranges OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_libiface.LIB_FP x ->
            (x < usp - 2304 \/ usp <= x) /\ ~ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.ERRNO_A <= x < OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.ERRNO_A + 4) /\ ~ (B <= x < B + k)).
  { intros x Hx. pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCloseAXJK.LIB_FP_lo x Hx). lia. }
  (* the post from a munch over the stack bytes and one interval inside errno or the block *)
  assert (GEN : forall w1 w2, (forall a, w1 <= a < w2 -> (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.ERRNO_A <= a < OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.ERRNO_A + 4) \/ (B <= a < B + k)) ->
            munch [(usp - 2304, usp); (w1, w2)] m m' ->
            frameAX (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) c s s m m' sp [] /\ keeps psegs (fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (O1 ++ O2)) m m'
            /\ envAXS (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr rts (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sp0 RT)
                 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_ceil RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB Σ c s m' O sp tp lo).
  { intros w1 w2 WIN MU.
    assert (OUTW : forall x : word, (bv_unsigned x < usp - 2304 \/ usp <= bv_unsigned x) ->
                     ~ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.ERRNO_A <= bv_unsigned x < OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.ERRNO_A + 4) -> ~ (B <= bv_unsigned x < B + k) -> m' x = m x).
    { intros x H1 H2 H3. apply MU. cbn [outside]. split; [lia| split; [| exact I]].
      intros Hin. destruct (WIN _ Hin); [apply H2| apply H3]; lia. }
    split; [split|split].
    - intros a Ha K _. split; [| exact (WM (wa a))].
      destruct (KEPT a Ha K) as (K1 & K2 & K3). apply OUTW; rewrite wa_unsigned by exact Ha; assumption.
    - intros a H0 Hlo Hsp Hut H8 _ Z0. apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtW5AGlueAX.zshR1_transfer m m' a Z0).
      pose proof (shad_range a ltac:(lia)) as SR. destruct (SHG a H0 Hut) as (G1 & G2 & G3).
      apply OUTW; rewrite wa_unsigned by exact SR; assumption.
    - intros xw Hx. destruct (OWN _ Hx) as (O1' & O2' & O3'). split; [apply OUTW; assumption| exact (WM xw)].
    - apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtW5AGlueAX.envAXS_w5a OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr RT rt_slot5 rt_cstatic rt_flag5 rt_allowB K5 KSH c s s m m' O O sp tp lo Σ Σ GLX
               ART' MI' STK' eq_refl eq_refl eq_refl INCL ND APO).
      apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.L_libA.LIB_A_loc m m' LIBm). intros a Ha. destruct (LIBO _ Ha) as (L1 & L2 & L3). apply OUTW; assumption. }
  destruct u as [e|bs].
  - (* an error: errno written; the model answers None *)
    destruct BR as (RET & MU). rewrite ERRC in MU.
    destruct (GEN OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.ERRNO_A (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.ERRNO_A + 4) ltac:(intros; left; lia) MU) as (FRAME & KEEP & ENVS').
    destruct RET as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & EMS). subst ms'.
    unfold GzCallJ.gz_postJ2, gz_post. cbn [ms_mem].
    split.
    + exists u0, u1, u2, (Z_to_bv 64 (-1)), b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F', fc, m'.
      split; [reflexivity|]. split; [exact FRM0|]. split; [exists Σ; exact ENVS'|]. split; [exact FRAME|].
      split; [exact KEEP|]. split; [exact (wr_at_transport psegs m m' _ _ WRB WM)| reflexivity].
    + split; [split; [exact ENVS'| split; [pose proof (COSTC O1 O2 b k fd want); lia| exact RM1]]| exact CE1].
  - (* r bytes read into the block *)
    destruct BR as (RET & LEN & MU & BS').
    destruct (GEN B (B + Z.of_nat (length bs)) ltac:(intros; right; lia) MU) as (FRAME & KEEP & ENVS').
    destruct RET as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & EMS). subst ms'.
    unfold GzCallJ.gz_postJ2, gz_post. cbn [ms_mem].
    split.
    + exists u0, u1, u2, (Z_to_bv 64 (Z.of_nat (length bs))), b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F', fc, m'.
      split; [reflexivity|]. split; [exact FRM0|]. split; [exists Σ; exact ENVS'|]. split; [exact FRAME|].
      split; [exact KEEP|]. split; [exact (wr_at_transport psegs m m' _ _ WRB WM)|].
      unfold rlen. rewrite length_map.
      split; [reflexivity|]. split; [lia|].
      split; [rewrite zbytes_unsignedR; exact BS'|].
      apply Forall_forall. intros x Hx. apply in_map_iff in Hx. destruct Hx as (y & <- & _).
      pose proof (bv_unsigned_in_range 8 y) as R8. unfold bv_modulus in R8. cbn in R8. lia.
    + split; [split; [exact ENVS'| split; [pose proof (COSTC O1 O2 b k fd want); lia| exact RM1]]| exact CE1].
Qed.
End ReadAXJK.
