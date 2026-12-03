(* Machine-generated data computed from the task's compiled program image. *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m YP09 YP0l YM05 YK14 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LoopX.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvUDefs DrvJCDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LoopCov.
Import ListNotations. Open Scope Z_scope.


From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Zero12vData Require Import CertificateLists.
Definition SM_LATER : certC :=
  CCJoin
         {|
           ss_pc := 514852;
           ss_regs :=
             shared_list_143;
           ss_fregs :=
             shared_list_157;
           ss_mem :=
             shared_list_501;
           ss_resv := None;
           ss_facts :=
             {|
               f_atoms :=
                 shared_list_162;
               f_conds :=
                 [{| ac_c := BC_NE; ac_a := SOff 307 0; ac_b := SLit 18446744073151228606 |};
                  {| ac_c := BC_LTU; ac_a := SMd M_MUL (SAlu ALU_ADD (SLit 0) (SLit 128)) (SAlu ALU_ADD (SLit 0) (SLit 128)); ac_b := SLit 268435456 |};
                  {| ac_c := BC_EQ; ac_a := SAlu ALU_ADD (SOff 10 0) (SOff 11 0); ac_b := SOff 60 0 |}];
               f_alias := [(SAlu ALU_ADD (SOff 10 0) (SOff 11 0), SOff 60 0)]
             |}
         |} 313 []
         (CCBranch (CCGoto 0 shared_list_18)
            (CCBranch (CCGoto 0 shared_list_13)
               (CCGoto 0
                  shared_list_51)))
         (CCPm
            (CCMemset
               (CCMemset
                  (CCFreeNull
                     (CCFreeNull
                        (CCFreeNull
                           (CCPm
                              (CCMemset
                                 (CCMemset
                                    (CCFreeNull
                                       (CCFreeNull
                                          (CCFreeNull
                                             (CCFreeNull
                                                (CCPm
                                                   (CCMemset
                                                      (CCPm
                                                         (CCMemset
                                                            (CCPm
                                                               (CCMemset
                                                                  (CCFreeNull
                                                                     (CCFreeNull
                                                                        (CCPm
                                                                           (CCMemset
                                                                              (CCPm
                                                                                 (CCMemset
                                                                                    (CCPm
                                                                                       (CCMemset
                                                                                          (CCPm
                                                                                             (CCMemset
                                                                                                (CCFreeNull
                                                                                                   (CCFreeNull
                                                                                                      (CCMemset
                                                                                                         (CCPm
                                                                                                            (CCMemset
                                                                                                               (CCFreeNull
                                                                                                                  (CCFreeNull
                                                                                                                     (CCMemset
                                                                                                                        (CCPm
                                                                                                                           (CCMemset
                                                                                                                              (CCFreeNull
                                                                                                                                 (CCFreeNull
                                                                                                                                    (CCMemset
                                                                                                                                       (CCFreeNull
                                                                                                                                          (CCFreeNull
                                                                                                                                             (CCMemset
                                                                                                                                                (CCMemcpy
                                                                                                                                                   (CCPm
                                                                                                                                                      (CCMemset
                                                                                                                                                      (CCPm
                                                                                                                                                      (CCMemset
                                                                                                                                                      (CCPm
                                                                                                                                                      (CCMemset
                                                                                                                                                      (CCBranch
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCMemset
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCMemset
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCMemset
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCMemset
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCMemset
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCMemset
                                                                                                                                                      (CCFree
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCMemset
                                                                                                                                                      (CCFree
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCMemset
                                                                                                                                                      (CCFree
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCMemset
                                                                                                                                                      (CCFree
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCMemset
                                                                                                                                                      (CCFree
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCMemset
                                                                                                                                                      (CCFree
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCMemset
                                                                                                                                                      (CCFree
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCMemset
                                                                                                                                                      (CCFree
                                                                                                                                                      (CCFree
                                                                                                                                                      (CCFree
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFree
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCFree
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCMemset
                                                                                                                                                      (CCFree
                                                                                                                                                      (CCFreeNull
                                                                                                                                                      (CCMemset
                                                                                                                                                      (CCFree (CCFreeNull CCLeaf))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                                                                                                                                                      (CCGoto 0
                                                                                                                                                      shared_list_538)))))))))))))))))))))))))))))))))))))))))))))))))))))).
