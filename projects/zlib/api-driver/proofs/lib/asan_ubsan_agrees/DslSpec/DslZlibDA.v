(*           (ASan statement layer, arms,           ): the ASan instance of the dsl's zlib driver model. DslSpec/DslZlibD
   gives runD_zlib / zlib_targetD generic in the program state, the pointer type, the allocator and the stdout lens, with
   Part D's instance over Spec/PState and mallocng's raw_malloc / raw_free (runD_zlibP / zlib_targetDP). Side 2 of the
   ASan row is the same driver text over the ASan allocator model (DUA/ModelA: PStateA, amallocD, afreeD), whose large
   path takes the reserved ranges RESV (AMalloc_iface.aresv_ok) as a parameter. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.

Section ZA. Context {rc : runConstT}.
Variable RESV : list (BinNums.Z * BinNums.Z).
Definition runD_zlibA :=
  @runD_zlib PStateA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr (amallocD RESV) afreeD psa_so set_so_psa.
Definition zlib_targetDA :=
  @zlib_targetD PStateA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr (amallocD RESV) psa_so set_so_psa.
End ZA.
