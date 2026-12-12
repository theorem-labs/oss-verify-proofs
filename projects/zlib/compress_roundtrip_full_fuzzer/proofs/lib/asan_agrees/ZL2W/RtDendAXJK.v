(** * ZL2W.RtDendAXJK — the AX end twin's K bridge (g-residue,           ;           "init / end twins").  NEW.
    [rta_dend_AXJK]: RtM2ZDefsJK.rta_dend_specJK at the AX instance (env envAX, link glk2, rep RtM0DRepA's dsrA /
    dsownA, cost ZA_END_COST), from ZL2W/RtDendJ r3's deflateEnd_JA by JM_mono, with the glue RtW5AGlueAX
    (frameAX_w5a at the post's live list, envAXS_w5a) and RtDinitAXJK's env facts (za_env_AX, strm_ok_AX).
    - the stream: dsrA's existential state [sa] and private stream [z] as the walk's ZApiInst stream [mkDZ sa z];
    - the chunks: dsownA's are dchunksAG (RtM0DRepA.dsownA_chunks), distinct and live, so the runtime's live list is a
      permutation of them and a rest [base] ([perm_split_of_incl]), r3's premise;
    - the answer: deflateEnd's [dend_rc sa] is RT's [rt_dend t] (M0J's status face dm0w_status; deflateStateCheck
      passes by DRebaseFaces.dm0w_inv), [dend_rc_AX].
    Named hypotheses: RtDendJ's (AF AXF FREEC MR_mat), the glue's (KCS KS KC K5 KSH,        at RTBA), ART_fr_det and
    and the instance's stack budget [ZSTK]. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs plain_halts.Gz.GzRel plain_halts.Gz.GzContracts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtImageA RtKitA RtM2ShA RtM2FsA RtEnvA0 RtEnvA5 RtEnvAX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtShome RtM2ZDefsA RtM2ZDefs RtM2ZDefsJK GzCallJ RtEnvAXLawsJK2 RtW5AGlueAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtM0DRepA RtM0DRepG RtDendJ RtDinitAXJK.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_clx OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.L_libA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MallocCoreJ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.AsanAcct.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMProg OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.ZApi OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.ZInst.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInst OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.HarnessSmall OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflateRel.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DRebaseStmt OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DRebaseFaces.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Fcsr0.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (        applier): winner W5AR/A/ZG_dioG.v *)
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* kitfix4 alias stage: Module RI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface expanded *)
Module ZI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
(* kitfix4 alias stage: Module ZHK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit expanded *)
(* kitfix4 alias stage: Module ZAK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit expanded *)
(* kitfix4 alias stage: Module DCX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_clx expanded *)
(* kitfix4 alias stage: Module DDF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs expanded *)
(* kitfix4 alias stage: Module LLA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.L_libA expanded *)
(* kitfix4 alias stage: Module ZGG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG expanded *)
(* kitfix4 alias stage: Module MCJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MallocCoreJ expanded *)
(* kitfix4 alias stage: Module AAc := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.AsanAcct expanded *)
(* kitfix4 alias stage: Module RMSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec expanded *)
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)
(* kitfix4 alias stage: Module RMP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMProg expanded *)
(* kitfix4 alias stage: Module DH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt expanded *)
(* kitfix4 alias stage: Module PRG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog expanded *)
(* kitfix4 alias stage: Module SZA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.ZApi expanded *)
(* kitfix4 alias stage: Module ZIn := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.ZInst expanded *) Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
(* kitfix4 alias stage: Module RDf := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel.Deflate expanded *)
Module ZAI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInst.
(* kitfix4 alias stage: Module HSm := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.HarnessSmall expanded *)
(* kitfix4 alias stage: Module ZIf := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface expanded *)
(* kitfix4 alias stage: Module DSt := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState expanded *)
(* kitfix4 alias stage: Module DRel := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflateRel expanded *)
(* kitfix4 alias stage: Module M0W := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DRebaseStmt expanded *)
(* kitfix4 alias stage: Module M0F := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DRebaseFaces expanded *)
(* kitfix4 alias stage: Module RDA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepA expanded *)
(* kitfix4 alias stage: Module RDG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG expanded *)
(* kitfix4 alias stage: Module GLU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtW5AGlueAX expanded *)
(* kitfix4 alias stage: Module DXJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDinitAXJK expanded *) Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.map_cbv_get ::= let g := lazymatch goal with |- ?g => g end in let g' := eval cbv beta iota delta [LinuxProcessSemantics.Riscv.Prelude.tget OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Frame.mkR] in g in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.set_concl g'. Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.map_cbv_set ::= let g := lazymatch goal with |- ?g => g end in let g' := eval cbv beta iota delta [LinuxProcessSemantics.Riscv.Prelude.tset OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Frame.mkR] in g in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.set_concl g'. Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.solve_load ::= first [ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.solve_load_base | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.solve_load_image ]. Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.mem_after_store ::= lazymatch goal with | |- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Exec.evt ?segs ?Q (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.MState.MS ?R ?F ?pc ?fc ?rv (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem ?m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.wa (?A + Stdlib.ZArith.BinInt.Z.of_nat ?kn)) ?bs) ?ro) => let c' := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.cell_of_bytes bs in let n := eval cbv in (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.csize c') in lazymatch goal with | H : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells segs m A ?cs0 |- _ => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.zh_gc; OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.split_for_access H segs m A cs0 kn n; let cs := lazymatch type of H with OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells _ _ _ ?cs => cs end in let c := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.eval_cell_at cs kn in lazymatch c with Corelib.Init.Datatypes.Some ?c0 => let HB := fresh "HB" in let kz := eval cbv in (Stdlib.ZArith.BinInt.Z.of_nat kn) in first [ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.zh_worthy cs; OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.zh_get OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.zh_szC A cs H ltac:(fun L S s => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.zh_bound OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells_bound segs m OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells A cs L H ltac:(fun B sn => pose proof (B : (0 <= A /\ A + Stdlib.ZArith.BinInt.Z.of_nat sn <= 2 ^ 64)%Z) as HB; change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells segs m A L) in H; try lazymatch goal with | HI : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.mem_inv segs m |- _ => apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.mem_inv_store_cbytes segs m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat kn)) c') in HI; [ | exact Corelib.Init.Logic.I | apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells_store_ok segs m A L kn c0 _ H); [ exact (@Corelib.Init.Logic.eq_refl (Corelib.Init.Datatypes.option OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cell) (Corelib.Init.Datatypes.Some c0)) | reflexivity ] ] end; change bs with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c'); let H' := fresh "CH" in pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells_write segs m A L kn c0 c' H (@Corelib.Init.Logic.eq_refl (Corelib.Init.Datatypes.option OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cell) (Corelib.Init.Datatypes.Some c0)) (@Corelib.Init.Logic.eq_refl Corelib.Init.Datatypes.nat n) Corelib.Init.Logic.I) as H'; clear H; let cs' := eval cbv beta iota zeta delta [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cell_upd OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.csize Stdlib.Arith.PeanoNat.Nat.eqb Stdlib.Arith.PeanoNat.Nat.sub] in (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cell_upd cs kn c') in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.zh_succ A L constr:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cell_upd L kn c') s H' ltac:(fun L' S' => change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells segs (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat kn)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c')) A cs') in H'; let T := fresh "zhT" in pose proof (Corelib.Init.Logic.I : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.ztgt A s kz) as T; OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.store_ctx_pose Corelib.Init.Datatypes.true (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c') ltac:(fun _ _ _ => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.transport_chunks segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c'); OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.footprint_after_store segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c')) ltac:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.transport_chunks segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c'); OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.footprint_after_store segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c')); clear T; let m' := fresh "m" in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.gen_mem (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat kn)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c')) m'; clear HB; try clear m; try rename H' into H))) | pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells_bound segs m A cs H) as HB; cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.csize Stdlib.Arith.PeanoNat.Nat.add] in HB; try lazymatch goal with | HI : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.mem_inv segs m |- _ => apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.mem_inv_store_cbytes segs m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat kn)) c') in HI; [ | exact Corelib.Init.Logic.I | apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells_store_ok segs m A cs kn c0 _ H); [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.cells_cbv; reflexivity | reflexivity] ] end; change bs with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c'); let H' := fresh "CH" in pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells_write segs m A cs kn c0 c' H ltac:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.cells_cbv; reflexivity) ltac:(reflexivity) Corelib.Init.Logic.I) as H'; clear H; cbv beta iota zeta delta [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cell_upd OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.csize Stdlib.Arith.PeanoNat.Nat.eqb Stdlib.Arith.PeanoNat.Nat.sub] in H'; OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.store_ctx_pose Corelib.Init.Datatypes.true (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c') ltac:(fun _ _ _ => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.transport_chunks segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c'); OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.footprint_after_store segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c')) ltac:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.transport_chunks segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c'); OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac.footprint_after_store segs m (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c')); let m' := fresh "m" in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.gen_mem (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat kn)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Cells.cbytes c')) m'; clear HB; try clear m; try rename H' into H ] end end end. Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.mem_after_store_opt ::= lazymatch goal with | |- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Exec.evt ?segs _ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.MState.MS _ _ _ _ _ (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem ?m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.wa (?A + Stdlib.ZArith.BinInt.Z.of_nat _)) _) _) => match goal with | H : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.rw_cells segs m A _ |- _ => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.mem_after_store | _ => idtac end | _ => idtac end.
(* kitfix4 alias stage: Module LFc := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Fcsr0 expanded *)
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageA.rta_psegs.
#[local] Transparent OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.ZInst.the_zapi.

(** ** list facts *)
Lemma nodup_app_r : forall {A : Type} (l1 l2 : list A), List.NoDup (l1 ++ l2) -> List.NoDup l2.
Proof.
  intros A l1 l2. induction l1 as [|x l1 IH]; intros H; [exact H|].
  cbn [app] in H. apply List.NoDup_cons_iff in H. exact (IH (proj2 H)).
Qed.

Lemma nodup_app_disj : forall {A : Type} (l1 l2 : list A) x, List.NoDup (l1 ++ l2) -> In x l1 -> ~ In x l2.
Proof.
  intros A l1 l2 x. induction l1 as [|y l1 IH]; intros H Hx; [destruct Hx|].
  cbn [app] in H. apply List.NoDup_cons_iff in H. destruct H as (Ny & H).
  destruct Hx as [<-|Hx]; [intros Hin; apply Ny; apply in_or_app; right; exact Hin| exact (IH H Hx)].
Qed.

Lemma perm_mid_front : forall {A : Type} (P D Q : list A), Permutation ((P ++ D) ++ Q) (D ++ (P ++ Q)).
Proof.
  intros A P D Q. rewrite app_assoc. apply Permutation_app_tail. apply Permutation_app_comm.
Qed.

Lemma nodup_drop_mid : forall {A : Type} (P D Q : list A), List.NoDup ((P ++ D) ++ Q) -> List.NoDup (P ++ Q).
Proof.
  intros A P D Q H. apply (nodup_app_r D). exact (Stdlib.Sorting.Permutation.Permutation_NoDup (perm_mid_front P D Q) H).
Qed.

Lemma nodup_mid : forall {A : Type} (P D Q : list A), List.NoDup ((P ++ D) ++ Q) -> List.NoDup D.
Proof.
  intros A P D Q H. pose proof (Stdlib.Sorting.Permutation.Permutation_NoDup (perm_mid_front P D Q) H) as H'.
  clear H. induction D as [|x D IH]; [constructor|]. cbn [app] in H'. apply List.NoDup_cons_iff in H'.
  destruct H' as (Nx & H'). constructor; [| exact (IH H')]. intros Hx. apply Nx. apply in_or_app. left. exact Hx.
Qed.

Lemma nodup_mid_disj : forall {A : Type} (P D Q : list A) x, List.NoDup ((P ++ D) ++ Q) -> In x D -> ~ In x (P ++ Q).
Proof.
  intros A P D Q x H Hx. exact (nodup_app_disj D (P ++ Q) x (Stdlib.Sorting.Permutation.Permutation_NoDup (perm_mid_front P D Q) H) Hx).
Qed.

(** distinct chunks, all live in a distinct list: the list is a permutation of them and a rest *)
Lemma perm_split_of_incl : forall {A : Type} (ch l : list A), List.NoDup ch -> List.NoDup l -> incl ch l ->
  exists base, Permutation l (ch ++ base).
Proof.
  intros A ch. induction ch as [|x ch IH]; intros l N1 N2 I.
  - exists l. reflexivity.
  - assert (Hx : In x l) by (apply I; left; reflexivity).
    destruct (in_split _ _ Hx) as (l1 & l2 & E). subst l.
    apply List.NoDup_cons_iff in N1. destruct N1 as (Nx & N1).
    destruct (IH (l1 ++ l2) N1 (List.NoDup_remove_1 l1 l2 x N2)) as (base & P).
    + intros y Hy. assert (Hy' : In y (l1 ++ x :: l2)) by (apply I; right; exact Hy).
      apply in_app_iff in Hy'. apply in_app_iff. destruct Hy' as [H|[H|H]]; [left; exact H| | right; exact H].
      exfalso. apply Nx. rewrite H. exact Hy.
    + exists base. apply Permutation_sym. eapply perm_trans; [| apply Permutation_middle].
      cbn [app]. apply perm_skip. apply Permutation_sym. exact P.
Qed.

(** ** deflateEnd's answer is RT's: the status agrees (dm0w_status) and passes deflateStateCheck (dm0w_inv) *)
Lemma dend_rc_AX : forall (sa : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.deflate_state) (z : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zstrm) (t : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.DSt), OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DRebaseStmt.dm0w sa t ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.ZApi.d_end OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.ZInst.the_zapi (ZAI.mkDZ sa z) <> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.Z_STREAM_ERROR
  /\ ZI.wint (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.ZApi.d_end OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.ZInst.the_zapi (ZAI.mkDZ sa z)) = RtM2ZDefs.rwint (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt.rt_dend t).
Proof.
  intros sa z t H.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DRebaseFaces.dm0w_inv sa t H) as ((DDs & _) & _). destruct DDs as (DW & _).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflateRel.df_status _ DW) as CHK.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DRebaseStmt.dm0w_status sa t H) as EST.
  cbv [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.ZApi.d_end OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.ZInst.the_zapi ZAI.zinst]. cbn [ZAI.dz_s]. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.HarnessSmall.dend_rc, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt.rt_dend. rewrite CHK, <- EST.
  split.
  - destruct (Z.eqb _ _); discriminate.
  - unfold ZI.wint, RtM2ZDefs.rwint. reflexivity.
Qed.

Lemma rt_dend_rangeA : forall t, - 2 ^ 31 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt.rt_dend t < 2 ^ 31.
Proof.
  intros t. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt.rt_dend. destruct (Z.eqb _ _).
  - cbv. split; [discriminate| reflexivity].
  - cbv. split; [discriminate| reflexivity].
Qed.

Definition dend_costAX (Ob : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z)) (ds : option OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.dblk * OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.DSt) (S : Z) : Z := ZI.ZA_END_COST.

Section DendAXJK.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sig.
(** ZL2W/RtDendJ's hypotheses *)
Hypothesis AF : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.art_facts RT.
Hypothesis AXF : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.art_xfacts RT.
Hypothesis FREEC : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MallocCoreJ.free_coreJ step nexit silent MR RT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_free_k.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.AsanAcct.same_but_materialized mo mo' -> MR mm mo'.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation rts := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rts RT).
Variable rt_slot5 : rts -> Z -> Prop.
Variable rt_cstatic : Z -> Prop.
Variable rt_flag5 : rts -> Z -> Z.
Variable rt_allowB : rts -> Prop.

(** RtW5AGlueAX's instance facts (       confirms each at RTBA) *)
Hypothesis KCS : forall a, rt_cstatic a -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.client_static a.
Hypothesis KS : forall (Σ Σ' : rts) (m m' : mem) x,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT Σ m -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT Σ' m' -> mem_inv psegs m -> mem_inv psegs m' ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT Σ' = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT Σ -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sp0 RT Σ' = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sp0 RT Σ -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_vsh RT Σ' = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_vsh RT Σ ->
  ((OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sp0 RT Σ - OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.STACK_WIN <= x < OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.USTACK_TOP)
   \/ (exists p n, In (p, n) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT Σ) /\ In (p, n) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT Σ') /\ p <= x < p + n)) ->
  m' (wa (shad x)) = m (wa (shad x)) /\ (wview psegs m (wa (shad x)) <> None -> wview psegs m' (wa (shad x)) <> None).
Hypothesis KC : forall (Σ Σ' : rts) (m m' : mem) f a,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT Σ m -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT Σ' m' -> mem_inv psegs m -> mem_inv psegs m' ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT Σ = [(f, 5%nat)] -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT Σ' = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT Σ ->
  (f + 2040 <= a < f + 2048 \/ a = rt_flag5 Σ f) ->
  m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
Hypothesis K5 : forall (Σ Σ' : rts) (m m' : mem),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT Σ m -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT Σ' m' -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT Σ' = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT Σ -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sp0 RT Σ' = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sp0 RT Σ ->
  (forall f, rt_slot5 Σ f -> rt_slot5 Σ' f) /\ (forall f, rt_flag5 Σ' f = rt_flag5 Σ f) /\ (rt_allowB Σ -> rt_allowB Σ').
Hypothesis KSH : forall (Σ : rts) (m : mem), OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT Σ m -> sha_consts m.
(** RtEnvAXFs's frames fact and RtEnvAXLawsJK's slot placement *)
Hypothesis ART_fr_det : forall (Σ Σ' : rts) (m : mem), OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT Σ m -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT Σ' m -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT Σ = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT Σ'.
(** live blocks lie apart from the held frame: AF's af_frames_range at the K entry's one frame (          ,
                   witness table option (a): one runtime premise fewer, and it holds at RTC as well) *)
Lemma live_ff_apart_AF : forall Σ m p n f, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT Σ m -> In (p, n) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT Σ) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT Σ = [(f, 5%nat)] -> p + n <= f \/ f + rta_ff_cls <= p.
Proof.
  intros Σ m p n f AR Hp FR.
  assert (Hf : In (f, 5%nat) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT Σ)) by (rewrite FR; left; reflexivity).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.af_frames_range RT AF Σ m f 5%nat AR Hf) as (_ & _ & _ & FL).
  pose proof (FL p n Hp) as H. change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.fs_size 5) with 2048 in H. unfold rta_ff_cls. lia.
Qed.
(** the instance's stack budget for deflateEnd *)
Variable zstk : RtM2ZDefs.rt_zcallee -> Z.
Hypothesis ZSTK : ZI.ZA_STACK <= zstk RtM2ZDefs.ZDEnd.

Local Notation envX := (envAX (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr rts (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sp0 RT)
                        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_ceil RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation glXP := (envAXS (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr rts (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sp0 RT)
                        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_ceil RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation glk2X := (RtEnvAXLawsJK2.glk2 (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) RT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT)
                          (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sp0 RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_ceil RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation ffheldX := (ffheldAX (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) rts (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT) rt_flag5).

Theorem rta_dend_AXJK :
  @RtM2ZDefsJK.rta_dend_specJK step nexit silent MR RT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr rcX (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.rzc_specA cu u2win) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr
    envX (frameAX (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState)) (clientAX (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState)) zstk (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepA.dsrA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepA.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr) glk2X dend_costAX (ffrAX (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState)) ffheldX.
Proof.
  unfold RtM2ZDefsJK.rta_dend_specJK, GzCallJ.call_contractJ2.
  intros kcr rrm Ob ds S COST.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ.
  intros _ GL PRE LOS SPA FRM0.
  destruct GL as ((GLX & KC1 & RM1) & CE1).
  destruct PRE as (-> & DSR & (ni & ai & ti & no & ao & to & p1 & p2 & PUB) & S0 & (CLI & S8) & HOME & ACC).
  destruct ds as [ob tD].
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepA.dsrA_elim OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr ob tD m S DSR) as (b & L & sa & z & -> & HB & ES & DRQ & ZR & DM0).
  pose proof GLX as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  pose proof HOME as (FF & (EFF & _) & _ & HS1 & HS2). subst FF.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDinitAXJK.held_frames_AX RT rt_flag5 ART_fr_det Σ c s m S 112 ART0 HOME) as FR1.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDinitAXJK.za_env_AX OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr RT AF rt_slot5 rt_cstatic rt_flag5 rt_allowB Σ c s m _ sp tp lo GLX CE1
                ltac:(lia) SPA FR1) as ZAE.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDinitAXJK.strm_ok_AX RT rt_flag5 ART_fr_det Σ c s m S ART0 HOME S8 ACC) as STR.
  assert (TPE : tp = Z_to_bv 64 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.TP_A) by (rewrite ETP; reflexivity).
  (* the stream's chunks, distinct and live *)
  set (ch := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG.dchunksAG L (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gWS tD) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gHS tD) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gLB tD)).
  assert (CH : map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepA.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr (Some b, tD)) = ch)
    by exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepA.dsownA_chunks OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr b L tD HB).
  rewrite map_app, CH in ND, INCL.
  rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDinitAXJK.fp_of_app in APO. apply Forall_app in APO. destruct APO as (APO & _).
  assert (NDL : List.NoDup (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT Σ)).
  { apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDinitAXJK.nodup_of_fst. intros l1 p n l2 E. exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.xf_live_nodup RT AXF Σ m l1 p n l2 ART0 E). }
  assert (ICH : incl ch (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT Σ)).
  { intros x Hx. apply INCL. apply in_or_app. left. apply in_or_app. right. exact Hx. }
  destruct (perm_split_of_incl ch (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT Σ) (nodup_mid _ _ _ ND) NDL ICH) as (base & LVP).
  assert (INB : forall x, In x (map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr) Ob ++ rcX_live c) -> In x base).
  { intros x Hx. assert (Hl : In x (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT Σ)).
    { apply INCL. apply in_app_iff in Hx. apply in_app_iff. destruct Hx as [H|H]; [left; apply in_or_app; left; exact H| right; exact H]. }
    pose proof (Permutation_in _ LVP Hl) as H. apply in_app_iff in H. destruct H as [H|H]; [| exact H].
    exfalso. exact (nodup_mid_disj _ _ _ x ND H Hx). }
  assert (IBS : forall x, In x base -> In x (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT Σ)).
  { intros x Hx. apply (Permutation_in _ (Permutation_sym LVP)). apply in_or_app. right. exact Hx. }
  assert (LIVE5 : length (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepA.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr (Some b, tD)) = 5%nat).
  { rewrite <- (length_map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr)), CH. reflexivity. }
  (* deflateEnd's answer *)
  destruct (dend_rc_AX sa z tD DM0) as (DE & ERC).
  assert (CRED : ZI.ZA_END_COST <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_credit RT Σ) by (unfold dend_costAX in COST; lia).
  pose proof (RtDendJ.deflateEnd_JA RT AF AXF step nexit silent MR FREEC MR_mat cu u2win) as JA.
  unfold RtDendJ.dendJ_JMstmt in JA.
  specialize (JA Σ ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F
                 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Fcsr0.mkFc fc FRM0) m S ch base (ZAI.mkDZ sa z) ni ai ti no ao to p1 p2 lo L sa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gWS tD) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gHS tD)
                 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gLB tD) b tD s eq_refl TPE PUB eq_refl ES DRQ eq_refl HB LVP DE STR ZAE CRED).
  eapply JM_mono; [exact JA|].
  intros r s' Σ' ms' POST.
  unfold RtDendJ.dendJ_post in POST.
  destruct POST as (ER & (m' & RET & AFT & PRES & CB112) & LVP' & EFR & ESP & EVS & ECR & ESO). subst r.
  destruct RET as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & EMS). subst ms'.
  destruct AFT as (ART' & MI' & STK').
  assert (IBS' : forall x, In x base -> In x (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT Σ')).
  { intros x Hx. exact (Permutation_in _ (Permutation_sym LVP') Hx). }
  assert (SL : RTA_SEGTOP <= S) by (pose proof OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDinitAXJK.seg_le_shtop as Q; destruct FFR as [(F1 & _)| F2]; lia).
  assert (LIB' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.L_libA.LIB_A m').
  { apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.L_libA.LIB_A_loc m m' LIBm). intros a Ha. apply (PRES a).
    - right; left. exact (proj1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_clx.LIB_img _ Ha)).
    - pose proof (LIB_FP_mid _ Ha) as R. cbn [outside]. split; [| exact I]. lia. }
  assert (ENVS' : glXP Σ' c s' m' Ob sp tp lo).
  { apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtW5AGlueAX.envAXS_w5a OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr RT rt_slot5 rt_cstatic rt_flag5 rt_allowB K5 KSH c s s' m m'
             (Ob ++ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepA.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr (Some b, tD)) Ob sp tp lo Σ Σ' GLX ART' MI' STK' EFR ESP EVS).
    - intros x Hx. apply IBS'. apply INB. exact Hx.
    - exact (nodup_drop_mid _ _ _ ND).
    - exact APO.
    - exact LIB'. }
  assert (FRAME : frameAX (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) c s s' m m' sp [(S, S + 112)]).
  { apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtW5AGlueAX.frameAX_w5a OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr RT rt_slot5 rt_cstatic rt_flag5 rt_allowB KCS KS KC c s s' m m'
             (Ob ++ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepA.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr (Some b, tD)) sp tp lo Σ Σ' [(S, S + 112)] base GLX ART' MI' EFR ESP EVS FR1).
    - intros x Hx. apply INB. apply in_or_app. right. exact Hx.
    - exact IBS.
    - exact IBS'.
    - intros a HC Ho. exact (PRES a HC Ho).
    - intros a HC Ho W. unfold wview in *. rewrite (PRES a HC Ho). exact W. }
  assert (KEEP : keeps psegs (fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr Ob) m m').
  { intros xw Hx. destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDinitAXJK.fp_in_A OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr Ob (bv_unsigned xw) Hx) as (q & Hq & Hr).
    assert (Hl : In (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr q) base) by (apply INB; apply in_or_app; left; apply in_map; exact Hq).
    pose proof (live_ff_apart_AF Σ m _ _ (rcX_ff c) ART0 (IBS _ Hl) FR1) as AP.
    assert (EQ : m' xw = m xw).
    { apply (PRES xw).
      - right; right; left. exists (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (fst q)), (snd q). split; [exact Hl| lia].
      - cbn [outside]. split; [| exact I]. unfold ZI.ZS_SIZEOF, rta_ff_cls, rta_ff_size in *. lia. }
    split; [exact EQ|]. intros W. unfold wview in *. rewrite EQ. exact W. }
  unfold GzCallJ.gz_postJ2, gz_post. cbn [ms_mem].
  split.
  - do 18 eexists. split; [reflexivity|].
    split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Fcsr0.fc_ok fc')|].
    split; [exists Σ'; exact ENVS'|].
    split; [exact FRAME|].
    split; [exact KEEP|].
    split; [exact ERC|]. split; [exact (rt_dend_rangeA tD)|]. exact CB112.
  - split; [split; [exact ENVS'| split]|].
    + unfold dend_costAX. lia.
    + rewrite (Permutation_length LVP'). pose proof (Permutation_length LVP) as LL. rewrite length_app in LL.
      rewrite length_app, LIVE5 in RM1. unfold ch, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG.dchunksAG in LL. cbn [length] in LL. lia.
    + rewrite <- CE1. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_ceil. rewrite EVS. reflexivity.
Qed.
End DendAXJK.
