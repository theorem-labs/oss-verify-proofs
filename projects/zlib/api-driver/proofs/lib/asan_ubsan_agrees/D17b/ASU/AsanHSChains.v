                                  
                                                                                                                                                                                                                                                                               
                                                                                                                
                                         
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanHoleStates.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupHSAsanNf. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupHSAsanNf2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupHSAsanNt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupHSAsanNt2.
Import ListNotations. Import AX2. Import AP. Import AHS.

Module AHC.
Definition HSA (r : bool) : nat -> option acs := hs_get (if r then HSA_t else HSA_f).
Definition HSB (r : bool) : nat -> option acs := hs_get (if r then HSB_t else HSB_f).
Definition HSC (r : bool) : nat -> option acs := hs_get (if r then HSC_t else HSC_f).
Definition HSD (r : bool) : nat -> option acs := hs_get (if r then HSD_t else HSD_f).
Definition HS2 (r : bool) : nat -> option acs := hs_get (if r then HS2_t else HS2_f).
                                                           
Definition stB (r : bool) : acs := get0 (if r then HSA_t else HSA_f) 10.
Definition stC (r : bool) : acs := get0 (if r then HSB_t else HSB_f) 11.
Definition stD (r : bool) : acs := get0 (if r then HSC_t else HSC_f) 12.
Definition st2 (r : bool) : acs := get0 (if r then HSD_t else HSD_f) 0.
End AHC.
