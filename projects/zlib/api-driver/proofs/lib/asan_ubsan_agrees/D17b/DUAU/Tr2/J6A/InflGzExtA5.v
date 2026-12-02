From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflArmT6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflGzExtA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflGzExlA8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflGzOsA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflGzTmA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflGzFlA4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflArmN6a.   (* HNE-2 A7 *)

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Theorem arm_EXLEN_simAT_N : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmN6a.arm_stmtA0TN OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.EXLEN.   (* HNE-2 A7: the N-form *)
Proof. exact (InflGzExlA8.arm_EXLEN_simAT_of InflGzExtA4.arm_EXTRA_coreAT_ok). Qed.
(* NPA is pinvc's own bound here *)
Theorem arm_EXLEN_simAT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmT6a.arm_stmtA0T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.EXLEN.
Proof. exact (InflArmN6a.arm_stmtA0T_of_N EXLEN arm_EXLEN_simAT_N). Qed.

Theorem arm_OS_simAT_N : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmN6a.arm_stmtA0TN OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.OS.   (* HNE-2 A7: the N-form *)
Proof. exact (InflGzOsA4.arm_OS_simAT_of InflGzExtA4.arm_EXTRA_coreAT_ok). Qed.
(* NPA is pinvc's own bound here *)
Theorem arm_OS_simAT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmT6a.arm_stmtA0T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.OS.
Proof. exact (InflArmN6a.arm_stmtA0T_of_N OS arm_OS_simAT_N). Qed.

Theorem arm_TIME_simAT_N : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmN6a.arm_stmtA0TN OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TIME.   (* HNE-2 A7: the N-form *)
Proof. exact (InflGzTmA4.arm_TIME_simAT_of InflGzExtA4.arm_EXTRA_coreAT_ok). Qed.
(* NPA is pinvc's own bound here *)
Theorem arm_TIME_simAT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmT6a.arm_stmtA0T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TIME.
Proof. exact (InflArmN6a.arm_stmtA0T_of_N TIME arm_TIME_simAT_N). Qed.

Theorem arm_FLAGS_simAT_N : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmN6a.arm_stmtA0TN OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.FLAGS.   (* HNE-2 A7: the N-form *)
Proof. exact (InflGzFlA4.arm_FLAGS_simAT_of InflGzExtA4.arm_EXTRA_coreAT_ok). Qed.
(* NPA is pinvc's own bound here *)
Theorem arm_FLAGS_simAT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmT6a.arm_stmtA0T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.FLAGS.
Proof. exact (InflArmN6a.arm_stmtA0T_of_N FLAGS arm_FLAGS_simAT_N). Qed.
End FXG.
