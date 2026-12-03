(*                        (                 , STEP 0; the     's order          ,           's text          , word for
   word): THE FROZEN HAND-OFF STATEMENT of the r2 A instance layer. A_TopSpine_stmt RESV is SpineStmtA.dtarget_run_stmtA
   (target_run's contract, the spine's form) at THE instance: the model's step z_stepD_all and kills zkillD_def /
   zkillD_inf over the ASan allocator model (amallocD RESV / afreeD), the one serializer model ZArmsModel.ZSD / ZSI, the
   allocator interface ASpMachI.AI_I, the globals' shadow GlobShzTopA.glob_shzTopA and the exit cells ASpMachI3.EKA.
             's I3 (Sp/AsanTopI.v, j1_spine) proves it; C4 (the        team lead) applies exactly it. Never edit this
   file after           's freeze without           's word. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZArmsModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpMachI ASpMachI3 GlobShzTopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require SpineStmtA.

Definition A_TopSpine_stmt `{rc : runConstT} (RESV : list (Z * Z)) : Prop :=
  SpineStmtA.dtarget_run_stmtA RESV (z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa)
    (zkillD_def (amallocD RESV) afreeD) (zkillD_inf (amallocD RESV) afreeD)
    ZArmsModel.ZSD ZArmsModel.ZSI (@ASpMachI.AI_I rc) GlobShzTopA.glob_shzTopA ASpMachI3.EKA.
