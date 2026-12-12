(*            (          , group JK2, v6): rta_open_AXJK meets RtM2FileDefsJK         's rta_open_specJK (a1 = wz
   RT_O_FLAGS).  The Section hypothesis OPNJ is now the harness's stream open at J (NEW ZL2W/DiagIoIfaceJF.open_implJF:
   a1 = RT_O_FLAGS, the node NOpen, as RtMSpec.s_open), not DiagIoIfaceJ.open_implJ (the driver main's NOpenR at flags
   0 since         's CALL C).  The proof text is unchanged. *)
(** * ZL2W.RtOpenAXJK — the open callee's K spec at AX (mmap-port,           ;           FUZZJ (A2),        "census
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
    every open call"; g-residue's r-cf6 shapes, kspec6 RtM2FileDefsJK 701197a6: the no-slash conjunct, errno by the
    instance (option (ii'), no nerr)).  NEW.
    [rta_open_AXJK]: RtM2FileDefsJK.rta_open_specJK at the AX instance (e := RtMSpecA.reffA, env := envAX, frame :=
    frameAX, the link RtEnvAXLawsJK2.glk2), from unit-d's J impl [open_implJ]
    (ZL2W/DiagIoIfaceJ; OPNJ_RTBA in ZL2W/DrvJRtba at RTBA) by JM_bind, JM_reach and JM_ret over RtMSpec.s_open.
    - the descriptor's range 3..4096: unit-d's route (      ), as W5D/DrvMainA3 l.1541-1589: JM_reach adds the leaf,
      [msys_leafR] (DrvMainA3's msys_leaf at any state type) gives dec_open's answer, Lib/Decode.dec_plain_Some its
      bounds;
    - the path: the owned block (p, k) holds the name and its NUL (cstr), no NUL inside it (cstr's byte range), no '/'
      (the pre), and lies below lo (a live block);
    - the stack guard's cells: the GOT word from AF's af_got_lib, the guard's own word in any memory ([ssp_anyR]);
    - the post: musl's open writes at most the 128 bytes below sp and (on an error) the errno cell, so frame / keeps /
      env are read off the munch, as in ZL2W/RtCloseAXJK.
    Named hypotheses: [OPNJ], [AF], [K5] [KSH], RtEnvAXLawsJK2's [ART_flag_place] word for word, [ERRNS] (the
    instance's client statics miss the errno cell: (ii'), as RtCloseAXJK r1), [FSTK] (128 bytes), [COSTC]. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require DiagIoIfaceJ RtCloseAXJK.
(*            (v6): the harness's stream open at J *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require DiagIoIfaceJF.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_libiface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.L_libA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvErrnoA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMProg.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Fcsr0 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Decode.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Lib.ITreeLeaf.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_dkitG.slia_W5R_P_Z_dkitG. (* slia pin (        applier): winner W5R/P/Z_dkitG.v *)
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* kitfix4 alias stage: Module RI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface expanded *)
(* kitfix4 alias stage: Module DIF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_iface expanded *)
(* kitfix4 alias stage: Module DDF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs expanded *)
(* kitfix4 alias stage: Module DLI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_libiface expanded *)
(* kitfix4 alias stage: Module LLA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.L_libA expanded *)
(* kitfix4 alias stage: Module RTF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RetF expanded *)
(* kitfix4 alias stage: Module DEA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvErrnoA expanded *)
(* kitfix4 alias stage: Module IJP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs expanded *)
(* kitfix4 alias stage: Module RMSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec expanded *)
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)
(* kitfix4 alias stage: Module RMP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMProg expanded *)
(* kitfix4 alias stage: Module PRG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog expanded *)
(* kitfix4 alias stage: Module SM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad expanded *)
(* kitfix4 alias stage: Module FC0 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Fcsr0 expanded *)
(* kitfix4 alias stage: Module DEC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Decode expanded *)
(* kitfix4 alias stage: Module ITL := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.ITreeLeaf expanded *)
(* kitfix4 alias stage: Module GLU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtW5AGlueAX expanded *)
(* kitfix4 alias stage: Module FXJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDinitAXJK expanded *) Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.map_cbv_get ::= let g := lazymatch goal with |- ?g => g end in let g' := eval cbv beta iota delta [LinuxProcessSemantics.Riscv.Prelude.tget OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Frame.mkR] in g in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.set_concl g'. Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.map_cbv_set ::= let g := lazymatch goal with |- ?g => g end in let g' := eval cbv beta iota delta [LinuxProcessSemantics.Riscv.Prelude.tset OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Frame.mkR] in g in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.set_concl g'. Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.solve_load ::= first [ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.solve_load_base | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.solve_load_image ]. Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.mem_after_store ::= lazymatch goal with | |- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Exec.evt ?segs ?Q (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.MState.MS ?R ?F ?pc ?fc ?rv (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem ?m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.wa (?A + Stdlib.ZArith.BinInt.Z.of_nat ?kn)) ?bs) ?ro) => let c' := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.cell_of_bytes bs in let n := eval cbv in (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.csize c') in lazymatch goal with | H : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells segs m A ?cs0 |- _ => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.zh_gc; OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.split_for_access H segs m A cs0 kn n; let cs := lazymatch type of H with OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells _ _ _ ?cs => cs end in let c := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.eval_cell_at cs kn in lazymatch c with Corelib.Init.Datatypes.Some ?c0 => let HB := fresh "HB" in let kz := eval cbv in (Stdlib.ZArith.BinInt.Z.of_nat kn) in first [ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.zh_worthy cs; OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.zh_get OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.zh_szC A cs H ltac:(fun L S s => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.zh_bound OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells_bound segs m OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells A cs L H ltac:(fun B sn => pose proof (B : (0 <= A /\ A + Stdlib.ZArith.BinInt.Z.of_nat sn <= 2 ^ 64)%Z) as HB; change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells segs m A L) in H; try lazymatch goal with | HI : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.mem_inv segs m |- _ => apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.mem_inv_store_cbytes segs m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat kn)) c') in HI; [ | exact Corelib.Init.Logic.I | apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells_store_ok segs m A L kn c0 _ H); [ exact (@Corelib.Init.Logic.eq_refl (Corelib.Init.Datatypes.option OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cell) (Corelib.Init.Datatypes.Some c0)) | reflexivity ] ] end; change bs with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c'); let H' := fresh "CH" in pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells_write segs m A L kn c0 c' H (@Corelib.Init.Logic.eq_refl (Corelib.Init.Datatypes.option OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cell) (Corelib.Init.Datatypes.Some c0)) (@Corelib.Init.Logic.eq_refl Corelib.Init.Datatypes.nat n) Corelib.Init.Logic.I) as H'; clear H; let cs' := eval cbv beta iota zeta delta [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cell_upd OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.csize Stdlib.Arith.PeanoNat.Nat.eqb Stdlib.Arith.PeanoNat.Nat.sub] in (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cell_upd cs kn c') in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.zh_succ A L constr:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cell_upd L kn c') s H' ltac:(fun L' S' => change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells segs (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat kn)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c')) A cs') in H'; let T := fresh "zhT" in pose proof (Corelib.Init.Logic.I : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.ztgt A s kz) as T; OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.store_ctx_pose Corelib.Init.Datatypes.true (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c') ltac:(fun _ _ _ => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.transport_chunks segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c'); OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.footprint_after_store segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c')) ltac:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.transport_chunks segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c'); OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.footprint_after_store segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c')); clear T; let m' := fresh "m" in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.gen_mem (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat kn)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c')) m'; clear HB; try clear m; try rename H' into H))) | pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells_bound segs m A cs H) as HB; cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.csize Stdlib.Arith.PeanoNat.Nat.add] in HB; try lazymatch goal with | HI : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.mem_inv segs m |- _ => apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.mem_inv_store_cbytes segs m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat kn)) c') in HI; [ | exact Corelib.Init.Logic.I | apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells_store_ok segs m A cs kn c0 _ H); [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.cells_cbv; reflexivity | reflexivity] ] end; change bs with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c'); let H' := fresh "CH" in pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells_write segs m A cs kn c0 c' H ltac:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.cells_cbv; reflexivity) ltac:(reflexivity) Corelib.Init.Logic.I) as H'; clear H; cbv beta iota zeta delta [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cell_upd OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.csize Stdlib.Arith.PeanoNat.Nat.eqb Stdlib.Arith.PeanoNat.Nat.sub] in H'; OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.store_ctx_pose Corelib.Init.Datatypes.true (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c') ltac:(fun _ _ _ => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.transport_chunks segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c'); OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.footprint_after_store segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c')) ltac:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.transport_chunks segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c'); OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.footprint_after_store segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c')); let m' := fresh "m" in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.gen_mem (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat kn)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c')) m'; clear HB; try clear m; try rename H' into H ] end end end. Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.mem_after_store_opt ::= lazymatch goal with | |- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Exec.evt ?segs _ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.MState.MS _ _ _ _ _ (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem ?m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.wa (?A + Stdlib.ZArith.BinInt.Z.of_nat _)) _) _) => match goal with | H : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells segs m A _ |- _ => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.mem_after_store | _ => idtac end | _ => idtac end.
Module DIJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagIoIfaceJ.
(* kitfix4 alias stage: Module CLX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCloseAXJK expanded *) Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.map_cbv_get ::= let g := lazymatch goal with |- ?g => g end in let g' := eval cbv beta iota delta [LinuxProcessSemantics.Riscv.Prelude.tget OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Frame.mkR] in g in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.set_concl g'. Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.map_cbv_set ::= let g := lazymatch goal with |- ?g => g end in let g' := eval cbv beta iota delta [LinuxProcessSemantics.Riscv.Prelude.tset OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Frame.mkR] in g in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.set_concl g'. Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.solve_load ::= first [ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.solve_load_base | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.solve_load_image ]. Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.mem_after_store ::= lazymatch goal with | |- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Exec.evt ?segs ?Q (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.MState.MS ?R ?F ?pc ?fc ?rv (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem ?m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.wa (?A + Stdlib.ZArith.BinInt.Z.of_nat ?kn)) ?bs) ?ro) => let c' := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.cell_of_bytes bs in let n := eval cbv in (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.csize c') in lazymatch goal with | H : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells segs m A ?cs0 |- _ => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.zh_gc; OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.split_for_access H segs m A cs0 kn n; let cs := lazymatch type of H with OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells _ _ _ ?cs => cs end in let c := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.eval_cell_at cs kn in lazymatch c with Corelib.Init.Datatypes.Some ?c0 => let HB := fresh "HB" in let kz := eval cbv in (Stdlib.ZArith.BinInt.Z.of_nat kn) in first [ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.zh_worthy cs; OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.zh_get OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.zh_szC A cs H ltac:(fun L S s => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.zh_bound OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells_bound segs m OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells A cs L H ltac:(fun B sn => pose proof (B : (0 <= A /\ A + Stdlib.ZArith.BinInt.Z.of_nat sn <= 2 ^ 64)%Z) as HB; change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells segs m A L) in H; try lazymatch goal with | HI : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.mem_inv segs m |- _ => apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.mem_inv_store_cbytes segs m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat kn)) c') in HI; [ | exact Corelib.Init.Logic.I | apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells_store_ok segs m A L kn c0 _ H); [ exact (@Corelib.Init.Logic.eq_refl (Corelib.Init.Datatypes.option OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cell) (Corelib.Init.Datatypes.Some c0)) | reflexivity ] ] end; change bs with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c'); let H' := fresh "CH" in pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells_write segs m A L kn c0 c' H (@Corelib.Init.Logic.eq_refl (Corelib.Init.Datatypes.option OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cell) (Corelib.Init.Datatypes.Some c0)) (@Corelib.Init.Logic.eq_refl Corelib.Init.Datatypes.nat n) Corelib.Init.Logic.I) as H'; clear H; let cs' := eval cbv beta iota zeta delta [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cell_upd OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.csize Stdlib.Arith.PeanoNat.Nat.eqb Stdlib.Arith.PeanoNat.Nat.sub] in (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cell_upd cs kn c') in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.zh_succ A L constr:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cell_upd L kn c') s H' ltac:(fun L' S' => change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells segs (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat kn)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c')) A cs') in H'; let T := fresh "zhT" in pose proof (Corelib.Init.Logic.I : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.ztgt A s kz) as T; OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.store_ctx_pose Corelib.Init.Datatypes.true (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c') ltac:(fun _ _ _ => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.transport_chunks segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c'); OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.footprint_after_store segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c')) ltac:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.transport_chunks segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c'); OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.footprint_after_store segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c')); clear T; let m' := fresh "m" in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.gen_mem (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat kn)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c')) m'; clear HB; try clear m; try rename H' into H))) | pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells_bound segs m A cs H) as HB; cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.csize Stdlib.Arith.PeanoNat.Nat.add] in HB; try lazymatch goal with | HI : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.mem_inv segs m |- _ => apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.mem_inv_store_cbytes segs m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat kn)) c') in HI; [ | exact Corelib.Init.Logic.I | apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells_store_ok segs m A cs kn c0 _ H); [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.cells_cbv; reflexivity | reflexivity] ] end; change bs with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c'); let H' := fresh "CH" in pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells_write segs m A cs kn c0 c' H ltac:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.cells_cbv; reflexivity) ltac:(reflexivity) Corelib.Init.Logic.I) as H'; clear H; cbv beta iota zeta delta [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cell_upd OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.csize Stdlib.Arith.PeanoNat.Nat.eqb Stdlib.Arith.PeanoNat.Nat.sub] in H'; OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.store_ctx_pose Corelib.Init.Datatypes.true (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c') ltac:(fun _ _ _ => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.transport_chunks segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c'); OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.footprint_after_store segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c')) ltac:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.transport_chunks segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c'); OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.footprint_after_store segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c')); let m' := fresh "m" in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.gen_mem (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat kn)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c')) m'; clear HB; try clear m; try rename H' into H ] end end end. Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.mem_after_store_opt ::= lazymatch goal with | |- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Exec.evt ?segs _ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.MState.MS _ _ _ _ _ (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem ?m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.wa (?A + Stdlib.ZArith.BinInt.Z.of_nat _)) _) _) => match goal with | H : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells segs m A _ |- _ => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.mem_after_store | _ => idtac end | _ => idtac end.
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageA.rta_psegs.

(** W5D/DrvMainA3's msys_leaf, at any state type: a leaf of [msys n dec] is a decoded answer, the state kept *)
Lemma msys_leafR : forall {St A : Type} (n : node) (dec : resp -> option A) (s : St) a s',
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Lib.ITreeLeaf.tleaf ((OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.msys n dec) s) (Exc.Ok (a, s')) -> exists rsp, dec rsp = Some a /\ s' = s.
Proof.
  intros St A n dec s a s' H. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.msys, enode in H. cbn in H. destruct H as [rsp H]. exists rsp.
  destruct (dec rsp); cbn in H; inversion H; subst; auto.
Qed.

(** eight bytes as a C8 cell (W5D/DrvErrnoA.cells_c4_of' at 8) *)
Lemma cells_c8_ofR : forall SEGS m a bs, length bs = 8%nat -> bytes_at SEGS m a bs -> exists v, cells_at SEGS m a [C8 v].
Proof.
  intros SEGS m a bs Hl Hb. exists (Z_to_bv 64 (bytes_le_to_Z bs)). split; [cbn; tauto|].
  cbn [cells_bytes cbytes]. rewrite app_nil_r. unfold le8, word_to_le_bytes.
  pose proof (bytes_le_to_Z_bound bs) as Bd. rewrite Hl in Bd. change (2 ^ (8 * Z.of_nat 8)) with 18446744073709551616 in Bd.
  pose proof (bytes_le_to_Z_nonneg bs) as Bn.
  rewrite Z_to_bv_unsigned, bv_wrap_small by (unfold bv_modulus; cbn; lia).
  rewrite <- Hl at 1. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvErrnoA.Z_to_le_bytes_to_Z'. exact Hb.
Qed.

Lemma seg_rw_sspR : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvErrnoA.seg_rw_ok psegs OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_iface.SSP_GUARD 8 = true. Proof. vm_compute. reflexivity. Qed.

(** the stack guard's word, in any memory *)
Lemma ssp_anyR : forall m : mem, exists g, ro_cells psegs m OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_iface.SSP_GUARD [C8 g].
Proof.
  intros m. destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvErrnoA.seg_rw_ok_sound _ _ _ seg_rw_sspR m) as [_ Se].
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvErrnoA.stk_bytes' psegs m OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_iface.SSP_GUARD 8 Se) as (bs & Hl & Hb).
  destruct (cells_c8_ofR _ _ _ _ Hl Hb) as [g Hg]. exists g. exact Hg.
Qed.

Section OpenAXJK.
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
Variable cost_open : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z) -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr -> Z -> list Z -> Z.

(** the J impl of the harness's STREAM open (          , v6): DiagIoIfaceJF.open_implJF, open(path, RT_O_FLAGS) at
    the node NOpen (RtMSpec.s_open's).  Was DIJ.open_implJ, which since         's CALL C is the driver main's
    read-only openat (NOpenR, flags 0, DrvJRtba.OPNJ_RTBA at RTBA). *)
Hypothesis OPNJ : @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagIoIfaceJF.open_implJF step nexit silent MR RT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState.
Hypothesis AF : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.art_facts RT.
Hypothesis K5 : forall (Σ Σ' : rts) (m m' : mem),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT Σ m -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT Σ' m' -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT Σ' = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT Σ -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sp0 RT Σ' = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sp0 RT Σ ->
  (forall f, rt_slot5 Σ f -> rt_slot5 Σ' f) /\ (forall f, rt_flag5 Σ' f = rt_flag5 Σ f) /\ (rt_allowB Σ -> rt_allowB Σ').
Hypothesis KSH : forall (Σ : rts) (m : mem), OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT Σ m -> sha_consts m.
(** RtEnvAXLawsJK2's ART_flag_place, word for word at this instance *)
Hypothesis ART_flag_place : forall Σ m f, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT Σ m -> rt_slot5 Σ f ->
  RTA_SEGTOP <= rt_flag5 Σ f /\ rt_flag5 Σ f + 1 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sp0 RT Σ - STACK_WIN_X
  /\ apart_shA (rt_flag5 Σ f, rt_flag5 Σ f + 1)
  /\ (forall p n, In (p, n) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT Σ) -> rt_flag5 Σ f + 1 <= p \/ p + n <= rt_flag5 Σ f)
  /\ (forall g, rt_slot5 Σ g -> rt_flag5 Σ f + 1 <= g \/ g + rta_ff_cls <= rt_flag5 Σ f).
(** the instance's client statics exclude libc's errno cell ((ii'), as RtCloseAXJK r1) *)
Hypothesis ERRNS : forall a, rt_cstatic a -> ~ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.ERRNO_A <= a < OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.ERRNO_A + 4).
(** the stack budget covers musl's 128 bytes below sp; the cost table is nonnegative *)
Hypothesis FSTK : 128 <= fstk RFOpen.
Hypothesis COSTC : forall O p k name, 0 <= cost_open O p k name.

Local Notation envX := (envAX (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr rts (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sp0 RT)
                        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_ceil RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation glk2X := (RtEnvAXLawsJK2.glk2 (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) RT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT)
                          (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sp0 RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_ceil RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB).

Theorem rta_open_AXJK :
  RtM2FileDefsJK.rta_open_specJK step nexit silent MR RT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.reffA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr envX (frameAX (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState)) fstk
    glk2X cost_open.
Proof using CE__ AR__ step nexit silent MR RT rt_slot5 rt_cstatic rt_flag5 rt_allowB fstk cost_open OPNJ AF K5 KSH ART_flag_place ERRNS FSTK COSTC.
  unfold RtM2FileDefsJK.rta_open_specJK, GzCallJ.call_contractJ2.
  intros kcr rrm O p k name COST INO LEN.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ.
  intros _ GL PRE LOS SPA FRM0.
  cbv beta in PRE. destruct PRE as (A0 & A1 & (CSB & CSF) & P0 & NSL & PK & ACP).
  destruct GL as ((GLX & KC1 & RM1) & CE1).
  pose proof GLX as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  set (P := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr p) in *.
  assert (TPE : tp = Z_to_bv 64 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.TP_A) by (rewrite ETP; reflexivity).
  assert (ERRC : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.errno_cell tp = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.ERRNO_A) by (rewrite TPE; reflexivity).
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP.
  set (usp := bv_unsigned sp) in *.
  assert (L128 : lo + 128 <= usp) by lia.
  assert (SW : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.STACK_WIN = STACK_WIN_X) by reflexivity.
  assert (RSV : RTA_SEGTOP = 0x5fc000) by reflexivity.
  assert (ERV : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.ERRNO_A = 0x5fa4ac) by reflexivity.
  assert (SGA : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.SEGTOP_A = 0x5fc000) by reflexivity.
  assert (SH0 : shad 0 = 2147450880) by reflexivity.
  assert (SHTB : RTA_SEGTOP <= SHTOP) by (unfold SHTOP, shad, UTOP, SHB, RTA_SEGTOP; Z.div_mod_to_equations; lia).
  assert (FFSEG : RTA_SEGTOP <= rcX_ff c) by (destruct FFR as [(F1 & _)| F2]; lia).
  (* the path's block is live, below lo *)
  assert (HLP : In (P, k) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT Σ)).
  { apply INCL. apply in_or_app. left. apply (in_map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr)) in INO. exact INO. }
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.af_live_range RT AF Σ m P k ART0 HLP) as (PP0 & PPN & PPR).
  (* the J pre's path facts from cstr *)
  assert (HB : bytes_at psegs m P (map (Z_to_bv 8) name ++ [Z_to_bv 8 0])).
  { unfold gz_bytes in CSB. rewrite map_app in CSB. exact CSB. }
  assert (HNZ : ~ In (Z_to_bv 8 0) (map (Z_to_bv 8) name)).
  { intros Hin. apply in_map_iff in Hin. destruct Hin as (x & Ex & Hx). rewrite Forall_forall in CSF.
    pose proof (CSF x Hx) as Rx. apply (f_equal bv_unsigned) in Ex.
    rewrite !Z_to_bv_unsigned in Ex. unfold bv_wrap, bv_modulus in Ex. cbn in Ex. rewrite Z.mod_small in Ex by lia.
    rewrite Z.mod_0_l in Ex by lia. lia. }
  assert (LENN : Z.of_nat (length (map (Z_to_bv 8) name)) = rlen name) by (unfold rlen; rewrite length_map; reflexivity).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.af_got_lib RT AF Σ m ART0) as (_ & GOT).
  destruct (ssp_anyR m) as (g & SG).
  (* open at the J level with its leaf, then the model's answer *)
  change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMProg.e_open OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.reffA name) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.s_open name). unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.s_open.
  pose proof (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs.JM_bind step nexit silent MR RT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) as JB. unfold JM_bind_stmt in JB.
  eapply JB.
  { apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs.JM_reach step nexit silent MR RT).
    exact (OPNJ Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F
             (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Fcsr0.mkFc fc FRM0) m s P (map (Z_to_bv 8) name) lo A0 ltac:(rewrite A1; reflexivity) HB HNZ NSL STK0 L128
             ltac:(rewrite SW; lia) ltac:(rewrite ERRC; exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvErrnoA.errno_any m)) (ex_intro _ g (conj GOT SG)) ART0 MI0 TPE
             ltac:(left; rewrite LENN; lia)). }
  intros r s' Σ' ms' ((-> & -> & m' & HR) & LEAF).
  destruct (msys_leafR _ _ _ _ _ LEAF) as (rsp & HDEC & _).
  apply (@JM_ret step nexit silent MR RT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState _ _ s _ Σ ms').
  (* the bytes frameAX keeps, the owned blocks and the libc cells, off musl's 128 stack bytes and errno *)
  assert (GEN : munch [(usp - 128, usp); (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.ERRNO_A, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.ERRNO_A + 4)] m m' -> wmono psegs m m' ->
            OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT Σ m' -> mem_inv psegs m' -> stk psegs m' lo usp ->
            frameAX (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) c s s m m' sp [] /\ keeps psegs (fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr O) m m'
            /\ envAXS (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr rts (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sp0 RT)
                 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_ceil RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB Σ c s m' O sp tp lo).
  { intros MU WM ART' MI' STK'.
    assert (OUTW : forall x : word, (bv_unsigned x < usp - 128 \/ usp <= bv_unsigned x) ->
                     (bv_unsigned x < OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.ERRNO_A \/ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.ERRNO_A + 4 <= bv_unsigned x) -> m' x = m x).
    { intros x H1 H2. apply MU. cbn [outside]. split; [lia| split; [lia| exact I]]. }
    assert (OUTH : forall a, 0 <= a < 2 ^ 64 -> (RTA_SEGTOP <= a < usp - 128 \/ usp <= a) -> m' (wa a) = m (wa a)).
    { intros a Ha H. apply OUTW; rewrite wa_unsigned by exact Ha; lia. }
    split; [split|split].
    - intros a Ha K _. split; [| exact (WM (wa a))].
      destruct K as [CB | [(x & CBx & Hx & ->) | [ST | CELL]]].
      + destruct CB as [Hs | [(q & n & Hin & Hp) | Sl]].
        * apply OUTH; [exact Ha| right; exact Hs].
        * rewrite Forall_forall in LIVLO. pose proof (LIVLO _ Hin) as (LP0 & LPN). cbn [fst snd] in LP0, LPN.
          assert (HL : In (q, n) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT Σ)) by (apply INCL; apply in_or_app; right; exact Hin).
          pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.af_live_range RT AF Σ m q n ART0 HL) as (_ & _ & PR).
          apply OUTW; rewrite wa_unsigned by exact Ha; lia.
        * apply OUTH; [exact Ha|]. left. unfold rta_ff_size in *. lia.
      + pose proof (shad_lt_top x Hx) as (S1 & S2). apply OUTH; [exact Ha|]. left. lia.
      + destruct ST as (q & n & Hin & Hp). rewrite Forall_forall in STAT. destruct (STAT _ Hin) as (P1 & P2 & HS).
        cbn [fst snd] in P1, P2, HS. pose proof (ERRNS a (HS a Hp)) as NEa.
        apply OUTW; rewrite wa_unsigned by exact Ha; lia.
      + destruct CELL as (iv & Hiv & Hr). unfold ffcellsAX in Hiv. destruct Hiv as [<- | [<- | []]]; cbn [fst snd] in Hr.
        * apply OUTH; [exact Ha|]. left. unfold rta_ff_cls in FFCLS. lia.
        * pose proof (ART_flag_place Σ m (rcX_ff c) ART0 SLOT) as (FL1 & FL2 & _). rewrite <- EFL in FL1, FL2.
          apply OUTH; [exact Ha|]. left. lia.
    - intros a H0 Hlo Hsp Hut H8 _ Z0. apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtW5AGlueAX.zshR1_transfer m m' a Z0).
      pose proof (shad_lt_top a ltac:(lia)) as (S1 & S2). pose proof (shad_range a ltac:(lia)) as SR.
      apply OUTH; [exact SR|]. left. lia.
    - intros xw Hx. destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDinitAXJK.fp_in_A OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr O (bv_unsigned xw) Hx) as (q & Hq & Hr).
      assert (HL : In (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr q) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT Σ)).
      { apply INCL. apply in_or_app. left. apply in_map. exact Hq. }
      pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.af_live_range RT AF Σ m _ _ ART0 HL) as (_ & PN & PR). unfold oblk in PN, PR. cbn [fst snd] in PN, PR.
      split; [| exact (WM xw)].
      apply OUTW; rewrite SW in *; lia.
    - apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtW5AGlueAX.envAXS_w5a OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr RT rt_slot5 rt_cstatic rt_flag5 rt_allowB K5 KSH c s s m m' O O sp tp lo Σ Σ GLX
               ART' MI' STK' eq_refl eq_refl eq_refl INCL ND APO).
      apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.L_libA.LIB_A_loc m m' LIBm). intros a Ha. pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCloseAXJK.LIB_FP_lo _ Ha) as R. apply OUTW; lia. }
  destruct r as [e|fd]; cbv beta iota.
  - (* open failed: -1, errno written *)
    destruct HR as (RET & (ART' & MI' & WM & STK' & MU) & _). rewrite ERRC in MU.
    destruct (GEN MU WM ART' MI' STK') as (FRAME & KEEP & ENVS').
    destruct RET as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & EMS). subst ms'.
    unfold GzCallJ.gz_postJ2, gz_post. cbn [ms_mem].
    split.
    + exists u0, u1, u2, (Z_to_bv 64 (-1)), b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F', (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Fcsr0.fcv fc'), m'.
      split; [reflexivity|]. split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Fcsr0.fc_ok fc')|]. split; [exists Σ; exact ENVS'|]. split; [exact FRAME|].
      split; [exact KEEP|]. split; [reflexivity| right; reflexivity].
    + split; [split; [exact ENVS'| split; [pose proof (COSTC O p k name); lia| exact RM1]]| exact CE1].
  - (* opened: the descriptor, in 3..4096 by dec_open *)
    destruct HR as (RET & (ART' & MI' & WM & STK' & MU)).
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Decode.dec_plain_Some _ _ _ HDEC) as DP. cbn beta iota in DP. destruct DP as (_ & OK & _).
    apply andb_prop in OK as [OK1 OK2]. apply Z.leb_le in OK1. apply Z.leb_le in OK2.
    assert (MU2 : munch [(usp - 128, usp); (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.ERRNO_A, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.ERRNO_A + 4)] m m').
    { apply (munch_weaken [(usp - 128, usp)] _ m m'); [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. tauto. }
    destruct (GEN MU2 WM ART' MI' STK') as (FRAME & KEEP & ENVS').
    destruct RET as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & EMS). subst ms'.
    unfold GzCallJ.gz_postJ2, gz_post. cbn [ms_mem].
    split.
    + exists u0, u1, u2, (Z_to_bv 64 fd), b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F', (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Fcsr0.fcv fc'), m'.
      split; [reflexivity|]. split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Fcsr0.fc_ok fc')|]. split; [exists Σ; exact ENVS'|]. split; [exact FRAME|].
      split; [exact KEEP|]. split; [reflexivity| left; lia].
    + split; [split; [exact ENVS'| split; [pose proof (COSTC O p k name); lia| exact RM1]]| exact CE1].
Qed.
End OpenAXJK.
