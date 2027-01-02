(*                                AU SITE                     (        R3,    ,     ,    ;            's word       ,        
                             ; module                                        ). 11-15 source (the ASan+UBSan build, replay-free copy):
                                                                    l.32-56 (Lemma                 ). Carried to the r2
   ASan+UBSan pin 82286177: the image D17b/DUAU/DAUImg (     ; PAEF_BLOCK = AddrAU.d_tramp_armed, paef_count_entry =
   AddrAU.f_tramp_alloc_count: the r2 name of                , equal-renamed by BYTECMP); the 11-15 image range by name
   (AddrAU.img_lo, img_hi - img_lo). r2 AU tramp_alloc_count+0x0 .. +0x8 = auipc a0 ; lw a0,(PAEF_BLOCK + 8) ; ret, as 11-15.
   Nothing stronger. Callers: AU_S02_R (target_run+0x598), the VM rows' allocs check (AU_V1_HEAD, AU_V6_SUB6). Proof:
                                        (           ). Use as a Section Hypothesis named                     :
                             *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

(** 11-15                          (l.32) over the AU image *)
Definition A_aef_count_spec_r2_stmt : Prop :=
  forall (RNG : footprint)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (bits : word) (n : Z),
  rw_cells psegs m (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 n)] ->
  0 <= n < 2^31 ->
  rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
  evtF psegs RNG
    (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 n) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (ret_pc ra) fc None m (seg_rom psegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 paef_count_entry) fc None m (seg_rom psegs)).
