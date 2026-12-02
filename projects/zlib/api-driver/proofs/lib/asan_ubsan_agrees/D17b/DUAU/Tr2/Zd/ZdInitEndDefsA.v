(*            (shared C5               , rules                ):                                  ,                 11-15 text                                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*        (                ), seat of              (lent by             ),             a NEW text of the both layer
   (no ASan text of this name;             's        YES of           on my ask                                   
   what-frees-2242): the FOUR DEFINITIONS that the deflateInit2_ compositions share with the deflateEnd-on-failure
   texts, RE-HOMED so that ZdInitLibA (and what stands on it) does not Require ZdInitEndA1 / A2, which stand on
   deflateEnd's compositions. The bodies are BYTE FOR BYTE the ASan templates' (rule 4c):
   - `oids`, `oval`, `oslot`: DUA/Zd/ZdInitEndA1.v (md5                                 ) l.56-60, with its comment;
   - `ofrees`: DUA/Zd/ZdInitEndA2.v (md5                                 ) l.55-56, with its comment.
   The names they stand on: HOOK_HDR_A (Both/DUA/Zi/A_hookStmt), ab3_addr (Both/DslSpec/ArmStmtA), bmapA
   (Both/DUA/Sp/LibRepA). Both/DUA/Zd/ZdInitEndA1 and ZdInitEndA2 `Require Export` this text and hold no copy; every
   G2 text names the four by this text's whole path. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

(** a buffer slot: its block's id and heap block, or NULL *)
Definition oids (o : option (N * ablk3)) : list N := match o with Some (i, _) => [i] | None => [] end.
Definition oval (o : option (N * ablk3)) : Z := match o with Some (_, k) => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr k + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.HOOK_HDR_A | None => 0 end.
Definition oslot (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (o : option (N * ablk3)) : Prop :=
  match o with Some (i, k) => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA bl LBL i = Some k | None => True end.


(** the ids deflateEnd frees, in its order *)
Definition ofrees (oP oH oR oW : option (N * ablk3)) (iS : N) : list N := oids oP ++ oids oH ++ oids oR ++ oids oW ++ [iS].


(* the end of the four Definitions *)
