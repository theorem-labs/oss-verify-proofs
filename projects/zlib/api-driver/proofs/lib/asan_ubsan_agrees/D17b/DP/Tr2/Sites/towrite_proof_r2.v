(*                           SITE towrite_proof_r2 (RULING R3), from 11-15 D17b/DP/Pf/F_vfprintf.v l.57 (towrite_proof :
   towrite_stmt), carried to r2. towrite_stmt is defined in D17b/DP/Pf/F_printf_iface.v (BUILT in w2 for r2, so it is used here
   as is,    ): musl __towrite at AddrP.f___towrite of the r2 table. The w2 text of F_vfprintf.v (symbol + offset only) compiles
   as the r2 walk on          over the r2 image (       round l1a).
   Every 11-15 user of fwrite / note / report carries it as Section Hypothesis TW : towrite_stmt; the composition discharges it
   with this site. Use as a Section Hypothesis named towrite_proof_r2 : towrite_proof_r2_stmt. Proof: sites/towrite_proof_r2_proof.v. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface.

Definition towrite_proof_r2_stmt : Prop := towrite_stmt.
