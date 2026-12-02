(*                         (                                   ,            's YES       ;                     ): PROOF of
   the AU site                      (                                        , placed) by the AU twin                              
              's placed ASan                                         relabelled to the AU image (             , 0 REVIEW lines),
   over the AU relabels D6A/AsanCalleeIR6a (         's ASan text) and AsanW/I_memcpy (the __interceptor_memcpy walk;
   ___interceptor_memcpy, __interceptor_trampoline_memcpy, __asan_memcpy, __asan_region_is_poisoned and
   __sanitizer_internal_memcpy byte-equal AU vs ASan by            's normalised sha). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_allocinjXF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import A_allocinj_extend_spec_r2.   (* LAST *)
Open Scope Z_scope.

(* rc is A_aefXF's unused Section context; the closed site statement is proved at the instance RunConst ATOP_MIN 0 0 ..
   (built by RunConst's own constructor; `About` / `Check @` in au/chk/Chk_AU_aefX_rc.v show that                  's
   statement does not mention rc). *)
Theorem A_aef_extend_spec_r2_proof : A_aef_extend_spec_r2_stmt.
Proof.
  unfold A_aef_extend_spec_r2_stmt. intros.
  eapply (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_allocinjXF.A_aef_extend_spec
            (RunConst ATOP_MIN 0 (Z_to_bv 64 0) ltac:(unfold ATOP_MIN; lia) ltac:(unfold ATOP_MIN; lia)
               ltac:(unfold ATOP_MIN; reflexivity) ltac:(lia))); eassumption.
Qed.
