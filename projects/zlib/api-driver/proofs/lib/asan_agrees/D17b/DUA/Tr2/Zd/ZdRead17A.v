(*                      (claim                   ,             ;           ; api r2         , ASan pin         , lps         ): the r2
   port of         D17b/DUA/Zd/ZdRead17A.v (md5                                 , replay-free by grep -c) at D17b/DUA/Tr2 (       path rule):            tools/
                 (no literal to map) +              (the imports at their r2 paths); no other change. *)
(*         (ASan arm 13, patch 17x's read; r0 STATEMENT           , for the proof over ZdRepA.srep_defA beside
          's ZdReadA.SREP_DEF_P13A): the ASan twin of U's A13.SREP_DEF_P17 (       's ask,                        ).
   dsl_step's OP_DEF_RESET with full = 0 (A13_segA.a13A_g1 .. a13A_g3) reads z_stream.state, then two fields of the
   state, each behind ASan's inline shadow check. The law gives those three cells, the three shadow bytes the checks
   read (zero: the z_stream and the struct are unpoisoned, ZdRepA.dsk_shA), the struct's block in L, and the two
   fields' C ranges.
   THE NEW GUARD (candidate c4, decided                  ; board        /       ;       ): the two fields are
   lookahead (4 bytes at state + 180) and lit_bufsize (4 bytes at state + 5896); they were level (state + 196) and
   matches (state + 5928). The name, the head, the shape and the order stand; lit_bufsize's range is strict
   (`0 < ds_lit_bufsize ds`: board       ; it is 2 ^ (hash_bits - 1), ZdRepA.dsizesA).
   Statement only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.
#[local] Abbreviation SREPA := (mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop).

Definition SREP_DEF_P17A (srep : SREPA) : Prop :=
  forall (m : mem) L HA pv z ds, srep m L HA pv z ds ->
    exists S (blk : ablk3), 0 < S /\ S mod 8 = 0
      (* the struct's block: S and its 5968 bytes inside it *)
      /\ L (ds_self_blk ds) = Some blk /\ snd (fst blk) <= S /\ S + ZdRepA.DS_SIZE_A <= snd (fst blk) + snd blk
      (* the three reads *)
      /\ ro_cells psegs m (pv + AddrA.o_z_stream__state) [C8 (Z_to_bv 64 S)]
      /\ ro_cells psegs m (S + AddrA.o_deflate_state__lookahead) [C4 (Z_to_bv 64 (ds_lookahead ds))]
      /\ ro_cells psegs m (S + AddrA.o_deflate_state__lit_bufsize) [C4 (Z_to_bv 64 (ds_lit_bufsize ds))]
      (* the shadow bytes ASan's checks read before them *)
      /\ u8ro psegs m (shadow_of (pv + AddrA.o_z_stream__state)) [Z_to_bv 8 0]
      /\ u8ro psegs m (shadow_of (S + AddrA.o_deflate_state__lookahead)) [Z_to_bv 8 0]
      /\ u8ro psegs m (shadow_of (S + AddrA.o_deflate_state__lit_bufsize)) [Z_to_bv 8 0]
      /\ 0 <= ds_lookahead ds < 2^31 /\ 0 < ds_lit_bufsize ds < 2^31.
