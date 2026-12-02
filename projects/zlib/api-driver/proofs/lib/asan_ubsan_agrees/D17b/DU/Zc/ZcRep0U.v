(*              (Part D, C1,           ;             's C1              ): compress2's stream representation for DEF:
   the zc hooks and a Z_NULL gzhead. DEF := ZdStmt2DU.deflate_stmtU srep_def_zc0 (fun _ _ _ _ => True): at gzhead <> 0
   deflate reads the header record through HA, which the trivial trep says nothing about, and compress2 never sets a
   header. NEW. *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRepU.
Local Open Scope Z_scope.

Definition srep_def_zc0 (m : word -> option byte) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm)
    (ds : deflate_state) : Prop :=
  ZdRepU.srep_def_h ZRepU.HK_ZC m L HA pv z ds /\ ds_gzhead ds = 0.
