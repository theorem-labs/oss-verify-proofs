(*                      (claim                 ,             ;           ; api r2         , ASan pin         , lps         ): the r2
   port of         D17b/DUA/Zd/ZdReadA.v (md5                                 , replay-free by grep -c) at D17b/DUA/Tr2 (       path rule):            tools/
                 (no literal to map) +              (the imports at their r2 paths); no other change. *)
(*         (ASan arm 7, patch 13x's read; r0 STATEMENT           , for             's proof over ZdRepA.srep_defA): the
   ASan twin of U's ZdReadU.SREP_DEF_P13. dsl_step's OP_DEF_GETDICT (A7_segA.gdA_s2b) and dsl_serialize's K_DEF window
   check read z_stream.state, then strstart, lookahead and high_water, each behind ASan's inline shadow check. The law
   gives those four cells, the four shadow bytes the checks read (zero: the z_stream and the struct are unpoisoned,
   ZdRepA.dsk_shA), and the struct's block in L, whose footprint the arm takes from the heap (AI_block).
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

Definition SREP_DEF_P13A (srep : SREPA) : Prop :=
  forall (m : mem) L HA pv z ds, srep m L HA pv z ds ->
    exists S (blk : ablk3), 0 < S /\ S mod 8 = 0
      (* the struct's block: S and its 5968 bytes inside it *)
      /\ L (ds_self_blk ds) = Some blk /\ snd (fst blk) <= S /\ S + ZdRepA.DS_SIZE_A <= snd (fst blk) + snd blk
      (* the four reads *)
      /\ ro_cells psegs m (pv + AddrA.o_z_stream__state) [C8 (Z_to_bv 64 S)]
      /\ ro_cells psegs m (S + AddrA.o_deflate_state__strstart) [C4 (Z_to_bv 64 (ds_strstart ds))]
      /\ ro_cells psegs m (S + AddrA.o_deflate_state__lookahead) [C4 (Z_to_bv 64 (ds_lookahead ds))]
      /\ ro_cells psegs m (S + AddrA.o_deflate_state__high_water) [C8 (Z_to_bv 64 (ds_high_water ds))]
      (* the shadow bytes ASan's checks read before them *)
      /\ u8ro psegs m (shadow_of (pv + AddrA.o_z_stream__state)) [Z_to_bv 8 0]
      /\ u8ro psegs m (shadow_of (S + AddrA.o_deflate_state__strstart)) [Z_to_bv 8 0]
      /\ u8ro psegs m (shadow_of (S + AddrA.o_deflate_state__lookahead)) [Z_to_bv 8 0]
      /\ u8ro psegs m (shadow_of (S + AddrA.o_deflate_state__high_water)) [Z_to_bv 8 0]
      /\ 0 <= ds_strstart ds < 2^32 /\ 0 <= ds_lookahead ds < 2^32 /\ 0 <= ds_high_water ds < 2^64.
