(*                      (                   ,            's YES       ; api r2          ASAN+UBSAN, pin                     ,
   lps         ): the AU port of the 11-15 ZtWinA by                  (TOOLS           port_r4 +            , retarget_r5:
   no change). RETARGET: no image value; the one image bound is AddrAU.img_hi (by path). Users: AU_A24 (the three laws are its
   Section hypotheses at the instance ZtRepA.trepA / tfpA). *)
(*            (shared C5               , rules                ):                       ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*        (ASan arm 24's window, r0 STATEMENT           ;           RE-FIT         "a NEW statement file, the ZtSyncA
   way"): unit-d's DU/ZtLawsU TREP_WIN_GET / TREP_WIN_SET / TREP_WIN_TFP at the ASan tables, stated over the section's
   trepA / tfpA as LibRepA's TREP_FRAME_A is, so an arm takes them as Section hypotheses and DUA/ZtWinPfA proves them at
   ZtRepA (from ZtLawsPfA's win_repA_frame / win_repA_proj).
   - the window is sc_win's payload: the 4th arena block from the end, of size 16 + 32768 (scratch_okA's block shape);
     GET gives its bytes as one CB in the form inflateBack_stmtA (ZiBackStmtA) reads;
     r1 (             ): GET no longer concludes the window's length and byte range (trepA's cells only hold the bytes
     mod 256, so ZtRepA cannot prove them); the arm reads both from the library's ZtInvU.WIN_BYTES (librepAx's ztinv);
   - SET: a new window written there, the rest of the tables' footprint kept (keepsA, as TREP_FRAME_A), is the tables at
     zt_set_win; r1: the block lies above the image (img_hi <= A4: a heap block), so ihdr's cells (an image global)
     are apart from the window (U's TREP_WIN_SET takes ihdr_apart for the same reason);
   - TFP: the footprint does not read the window's bytes (trep_rangesA reads sc_win_blkA LA only).
   Statement only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Stdio.   (* to_bytes *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiBackStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.

Section ZtWinA.
  Context {rc : runConstT}.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.

  Definition TREP_WIN_GET_A : Prop :=
    forall m t LA HA LA0 (p4 : aptrA) A4 (b3 b2 b1 : ablk3),
      trepA m t LA HA -> LA = LA0 ++ [(p4, A4, 32784); b3; b2; b1] ->
      rw_cells psegs m (A4 + 16)
        [CB (Z.to_nat ZiBackStmtA.WIN_A) (to_bytes (arr_slice (zt_win t) 0 ZiBackStmtA.WIN_A))].

  Definition TREP_WIN_SET_A : Prop :=
    forall (m m' : mem) t LA HA LA0 (p4 : aptrA) A4 (b3 b2 b1 : ablk3) (w : arr),
      trepA m t LA HA -> LA = LA0 ++ [(p4, A4, 32784); b3; b2; b1] -> AddrAU.img_hi <= A4 ->
      arr_len w = ZiBackStmtA.WIN_A -> (forall j, 0 <= arr_get w j < 256) ->
      rw_cells psegs m' (A4 + 16) [CB (Z.to_nat ZiBackStmtA.WIN_A) (to_bytes (arr_slice w 0 ZiBackStmtA.WIN_A))] ->
      LibRepA.keepsA m m' (fun a => tfpA t LA HA a /\ ~ (A4 + 16 <= a < A4 + 16 + ZiBackStmtA.WIN_A)) ->
      trepA m' (zt_set_win t w) LA HA.

  Definition TREP_WIN_TFP_A : Prop :=
    forall t (w : arr) LA HA a, tfpA (zt_set_win t w) LA HA a <-> tfpA t LA HA a.
End ZtWinA.
