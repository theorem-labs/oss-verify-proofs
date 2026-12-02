(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ser_fd_raw_SU.
Import ListNotations. Open Scope Z_scope.
Lemma mask64 x : Z.land x 18446744073709551615 = x mod 2^64.
Proof. change 18446744073709551615 with (Z.ones 64). apply Z.land_ones. lia. Qed.
Lemma narrow n : bv_swrap 32 (n mod 2^64+0) = ZSerS.zsers_i32 n.
Proof. rewrite <-mask64; apply ser_fd_raw_SU.swrap32_i32. Qed.
Definition prefix n born := ([70] ++ DslState.ser_u32 (ZSerS.zsers_i32 n)) ++ [born].
Lemma absent t n : SysState.sysm_fd_info (DslZlibS.zt_sys t) (ZSerS.zsers_i32 n)=(-1,None) ->
  prefix n 0 = ZSerS.ser_fdS t n.
Proof. intros C. exact (ser_fd_raw_SU.fd_stream_none [] t n C). Qed.
Lemma present t n off flags cx :
  SysState.sysm_fd_info (DslZlibS.zt_sys t) (ZSerS.zsers_i32 n)=(0,Some (off,flags,cx)) ->
  (((prefix n 1 ++ DslState.ser_u32 (bv_swrap 32 (off mod 2^64+0)))
     ++ DslState.ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 off)) 32))
     ++ DslState.ser_u32 (bv_swrap 32 (bv_unsigned (Z_to_bv 64 flags))))
     ++ [bv_unsigned (Z_to_bv 8 cx)] = ZSerS.ser_fdS t n.
Proof.
  intro C. pose proof (ser_fd_raw_SU.fd_stream_open [] t n off flags cx C) as E.
  rewrite (mask64 off),ser_fd_raw_SU.zx8_byte in E.
  change (bv_unsigned (Z_to_bv 8 cx)) with (cx mod 256).
  exact E.
Qed.
