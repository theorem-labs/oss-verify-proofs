From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AUC4Frz Require FrzAU_C4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanTopC.
Definition kc_agrees := 
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanTopC.zc_dsl_asan_closed
     : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AUC4Frz.FrzAU_C4.AU_C4_agrees).
Definition kc_srz := 
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanTopC.zc_dsl_asan_srz_closed
     : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AUC4Frz.FrzAU_C4.AU_C4_srz).
Fail Definition kc_neg := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanTopC.zc_dsl_asan_closed : nat).
Check OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanTopC.zc_dsl_asan_closed.
Check OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanTopC.zc_dsl_asan_srz_closed.
