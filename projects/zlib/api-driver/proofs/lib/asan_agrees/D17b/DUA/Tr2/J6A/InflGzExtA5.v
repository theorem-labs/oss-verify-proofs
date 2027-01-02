(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver world, the N-forms back: 0 `proj1 NPw` (the driver's NPA is the bound itself); 4 theorem(s) renamed _N with the lead's statements given back: arm_EXLEN_simAT, arm_OS_simAT, arm_TIME_simAT, arm_FLAGS_simAT *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzExtA5.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*         (H3, inflate() on ASan,           ): the no-record header arms that                proved over EXTRA's
   core (InflGzExlA5.arm_EXTRA_coreAT as a hypothesis), with that core discharged by InflGzExtA4.arm_EXTRA_coreAT_ok:
   EXLEN (InflGzExlA8), OS (InflGzOsA4), TIME (InflGzTmA4) and FLAGS (InflGzFlA4), each as InflArmT6a.arm_stmtA0T. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflArmT6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflGzExtA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflGzExlA8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflGzOsA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflGzTmA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflGzFlA4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmN6a.   (* HNE-2 A7 *)

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Theorem arm_EXLEN_simAT_N : InflArmN6a.arm_stmtA0TN EXLEN.   (* HNE-2 A7: the N-form *)
Proof. exact (InflGzExlA8.arm_EXLEN_simAT_of InflGzExtA4.arm_EXTRA_coreAT_ok). Qed.
(*                  , driver world: the     's statement back (NPA is pinvc's own bound here) *)
Theorem arm_EXLEN_simAT : InflArmT6a.arm_stmtA0T EXLEN.
Proof. exact (InflArmN6a.arm_stmtA0T_of_N EXLEN arm_EXLEN_simAT_N). Qed.

Theorem arm_OS_simAT_N : InflArmN6a.arm_stmtA0TN OS.   (* HNE-2 A7: the N-form *)
Proof. exact (InflGzOsA4.arm_OS_simAT_of InflGzExtA4.arm_EXTRA_coreAT_ok). Qed.
(*                  , driver world: the     's statement back (NPA is pinvc's own bound here) *)
Theorem arm_OS_simAT : InflArmT6a.arm_stmtA0T OS.
Proof. exact (InflArmN6a.arm_stmtA0T_of_N OS arm_OS_simAT_N). Qed.

Theorem arm_TIME_simAT_N : InflArmN6a.arm_stmtA0TN TIME.   (* HNE-2 A7: the N-form *)
Proof. exact (InflGzTmA4.arm_TIME_simAT_of InflGzExtA4.arm_EXTRA_coreAT_ok). Qed.
(*                  , driver world: the     's statement back (NPA is pinvc's own bound here) *)
Theorem arm_TIME_simAT : InflArmT6a.arm_stmtA0T TIME.
Proof. exact (InflArmN6a.arm_stmtA0T_of_N TIME arm_TIME_simAT_N). Qed.

Theorem arm_FLAGS_simAT_N : InflArmN6a.arm_stmtA0TN FLAGS.   (* HNE-2 A7: the N-form *)
Proof. exact (InflGzFlA4.arm_FLAGS_simAT_of InflGzExtA4.arm_EXTRA_coreAT_ok). Qed.
(*                  , driver world: the     's statement back (NPA is pinvc's own bound here) *)
Theorem arm_FLAGS_simAT : InflArmT6a.arm_stmtA0T FLAGS.
Proof. exact (InflArmN6a.arm_stmtA0T_of_N FLAGS arm_FLAGS_simAT_N). Qed.
End FXG.
