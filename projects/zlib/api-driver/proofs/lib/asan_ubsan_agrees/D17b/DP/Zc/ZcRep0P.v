(*              (Part D, C1p,           ;             's C1              ): the P twin of                compress2's
   and compress's stream representation for DEF on P, the zc hooks and a Z_NULL gzhead. NEW. *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP.
Local Open Scope Z_scope.

Definition srep_def_zc0P (m : word -> option byte) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm)
    (ds : deflate_state) : Prop :=
  ZdRepP.srep_def_h ZRepP.HK_ZC m L HA pv z ds /\ ds_gzhead ds = 0.
