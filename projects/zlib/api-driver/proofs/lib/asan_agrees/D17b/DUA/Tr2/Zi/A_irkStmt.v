(* reloc14 2a21dbac5332d337cb270c2ecc40dbad *)
(*                          (            ,        row 33): r2 port of         D17b/DUA/Zi/A_irkStmt.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irkStmt. *)
(* pc-inflate (ASan inflate API ring,           item 2): inflateResetKeep on the set-16 dsl ASan image ([a1115], 241
   instructions) as one machine piece in evtF, in inflateInit_'s cut (A_iinitStmt: concrete cells, the shadow checks,
   __asan_memset taken by mmap-port's footprint contract CalleeF6a.asan_memset_run6aF). The body (asanB/A-inflateResetKeep.s):
   - inflateStateCheck (strm, zalloc, zfree, state non-NULL; state->strm = strm; HEAD <= mode <= SYNC), each 8-byte
     field read through its shadow byte, the mode through the 4-byte check (lb; its slow path);
   - total_in := 0, state->total := 0, then one __asan_memset of 16 bytes (total_out and msg);
   - if wrap: adler := wrap & 1;
   - mode HEAD, last 0, havedict 0, flags -1, dmax 32768, head NULL, hold 0, bits 0, lencode / distcode / next := codes,
     sane 1, back -1; return Z_OK.
   The piece takes the stream as a live one (every check passes); a failing check returns Z_STREAM_ERROR, which no caller
   on a represented stream reaches (srep_infA gives the facts).
   zlib 1.4 (                 , read off the 1.4 ASan image,                                  [a1115] .. [a1115]):
   - the struct's 1.4 layout (J6S/ISLayout): wrap 16, havedict 24, flags 28, dmax 32, total 48, head 56, hold 96,
     bits 104, lencode 120, distcode 128, next 160, codes 1384, sane 7160, back 7164;
   - one more store: strm->data_type := 0 ([a1115] .. [a1115]: the 4-byte check on strm + 88, then sw zero), as the
     model's inflateResetKeep has it (spec/zmodel/Inflate.v, zs_set_data_type 0);
   - `jal __asan_memset` at + 0x12c (1.3.1: + 0x114). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK.

(*               r2 (            ; as       's D17b/DP/Tr2/Sp/ZiStmtDP): inflateResetKeep is not linked in the r2 ASan
   pin (no AddrA name;          removed the undocumented call; inflateReset keeps it inlined, A_irStmt). Its entry pcs
   A_IRK / A_IRK_RA_MS, its placement / footprint airkA_geo / airkA_fp and its piece airkA are dropped. The two state
   groups below stay unchanged: A_irStmt (inflateReset's inlined copy of the body) states its cells with them. *)

(** the state fields inflateResetKeep reads or writes, as it finds them and as it leaves them *)
Definition airk_state0 (m : mem) (pv S mode last wrap hd fl dm tot head hold bits lc dc nx sane back : Z) : Prop :=
  rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode); C4 (Z_to_bv 64 last); C4 (Z_to_bv 64 wrap)]
  /\ rw_cells psegs m (S + 24) [C4 (Z_to_bv 64 hd); C4 (Z_to_bv 64 fl); C4 (Z_to_bv 64 dm)]
  /\ rw_cells psegs m (S + 48) [C8 (Z_to_bv 64 tot); C8 (Z_to_bv 64 head)]
  /\ rw_cells psegs m (S + 96) [C8 (Z_to_bv 64 hold); C4 (Z_to_bv 64 bits)]
  /\ rw_cells psegs m (S + 120) [C8 (Z_to_bv 64 lc); C8 (Z_to_bv 64 dc)]
  /\ rw_cells psegs m (S + 160) [C8 (Z_to_bv 64 nx)]
  /\ rw_cells psegs m (S + 7160) [C4 (Z_to_bv 64 sane); C4 (Z_to_bv 64 back)].
Definition airk_state1 (m : mem) (pv S wrap : Z) : Prop :=
  airk_state0 m pv S 16180 0 wrap 0 (-1) 32768 0 0 0 0 (S + 1384) (S + 1384) (S + 1384) 1 (-1).

