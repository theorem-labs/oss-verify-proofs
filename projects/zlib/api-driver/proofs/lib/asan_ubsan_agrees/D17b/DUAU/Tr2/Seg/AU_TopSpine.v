(*                        (AU_C_COMPOSE C-TOP; the     's order           "the same hand-off statement to the AU C4";
             's frozen twin                              , word for word with DUA -> DUAU): THE HAND-OFF STATEMENT of
   the r2 AU instance layer (ASan+UBSan, pin 82286177). AU_TopSpine_stmt RESV is the AU SpineStmtA.dtarget_run_stmtA
   (target_run's contract, the spine's form) at THE instance: the model's step z_stepD_all and kills zkillD_def /
   zkillD_inf over the allocator model (amallocD RESV / afreeD), the one serializer model ZArmsModel.ZSD / ZSI
   (= ZSerPub.ser_def_pub / ser_inf_pub,                 l.438), the AU allocator interface ASpMachI.AI_I, the globals'
   shadow GlobShzTopA.glob_shzTopA and the exit cells ASpMachI3.EKA (= ExitA.exit_kitA UnregA.UPRE_A), all under
   D17b/DUAU/Tr2. Module D17b/DUAU/Tr2/Seg/AU_TopSpine.                's I3 (Sp/AsanTopI.v, j1_spine) proves it; the
   AU C4 applies exactly it. Never edit this file after            's freeze without            's word.
   COMPILE: AU Sp/ASpMachI (AI_I, over AU AsanW/AInstanceF) and Sp/ASpMachI3 (EKA) are not written yet; the first build
   of this text is                's, over     copies of them.             type-checked the same term with AI_I / EKA
   written out (private      , see the freeze line in                   ). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZArmsModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpMachI ASpMachI3 GlobShzTopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require SpineStmtA.

Definition AU_TopSpine_stmt `{rc : runConstT} (RESV : list (Z * Z)) : Prop :=
  SpineStmtA.dtarget_run_stmtA RESV (z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa)
    (zkillD_def (amallocD RESV) afreeD) (zkillD_inf (amallocD RESV) afreeD)
    ZArmsModel.ZSD ZArmsModel.ZSI (@ASpMachI.AI_I rc) GlobShzTopA.glob_shzTopA ASpMachI3.EKA.
