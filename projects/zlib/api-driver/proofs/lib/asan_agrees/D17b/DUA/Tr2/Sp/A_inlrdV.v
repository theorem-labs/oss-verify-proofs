(*                     (claim               ,                 ): THE r2 PORT, D17b/DUA/Tr2/Sp/A_inlrdV.v, from           's
   relabel/e6 text (        ). ONE change: the operand model comes from D17b/DUA/Tr2/Sp/H_flagP (the image-free part of the
   11-15 U_u8 / H_flag,           's           word) in place of the image-bound 11-15 D17b/DU/Sp U_u8 and H_flag. *)
(*        (                ),            (G2, the ASan ORIGINAL image; the kit): Orig/DUA/Sp/A_inlrdV.v r0: THE VM
   RECORDS OF AN INLINED dsl_flag's TWO HALVES: ONE DEFINITION OF EACH (            's word of          ). The two
   are       's `fill21` / `take21` (its A21_segA r2), word for word, under the names the inline readers' statements
   (Orig/DUA/Sp/A_inlrdS) use. IMAGE-FREE and small on purpose: it Requires nothing of the arm contract, so the
   machine segment texts and their kit can Require it. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import H_flagP.   (* r2: the image-free operand model (u8_*, set_bits users); 11-15: D17b/DU/Sp U_u8 H_flag *)
Open Scope Z_scope.

(** V's record after the FILL of an inlined dsl_flag: when the reservoir is empty, one program byte becomes the
    reservoir (8 bits) and the cursor moves; else nothing moves *)
Definition flag_fill_vmc (v : vmc) (P : list byte) : vmc :=
  if mv_nbits v =? 0 then set_bits (set_pc v (u8_pc v)) (u8_val v P) 8 else v.

(** V's record after the TAKE: the low bit leaves the reservoir *)
Definition flag_take_vmc (w : vmc) : vmc := set_bits w (Z.shiftr (mv_bits w) 1) (mv_nbits w - 1).
