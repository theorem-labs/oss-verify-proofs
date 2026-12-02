(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_element/proofs/lib/AS/StartupPlanAsan.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 33 of its 2609 lines of code are new or changed and 529 lines of the source are left out. *)


From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.AS Require Import AxSymExec3 AsanPlanCore AsanPlan.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.AS Require Import StartupJSAsan.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition startup_plan_wsplit1 : plan :=
  PRun []
  (
   PMprotect
   (
    PSpin   )
   (
    PRun []
    (
     PMmap
     (
      PSpin   )
     (
      PShDisj (escale 4096 (EVar 85)) (ELit 0x1000) e_band e_bandlen
      (
       PShDisj (escale 4096 (EVar 85)) (ELit 0x1000) (ELit 0x10000) (ELit 0x609000)
       (
        PRun []
        (
         PX XIMemset []
         (
          PRun []
          (
           PX XIMemset []
           (
            PBump 182
            (
             PFog 1 8192
             (
              PShDisj (escale 4096 (EVar 59)) (ELit 0xb09000) (eaddz (escale 4096 (EVar 84)) 4096) (ELit 4096)
              (
               PUnvis (eaddz (escale 4096 (EVar 84)) 4096) (ELit 4096)
               (
                PGhost (escale 4096 (EVar 5)) (ELit 8192)
                (
                 PHavocBrk 0x619000 0x8061b000
                 (
                  PHavoc [1; 5; 6; 7; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%nat
                  (
                   PMerge 0   ))))))))))))))))).

Definition startup_plan_viafail2 : plan :=
  PRun []
  (
   PBump 84
   (
    PMmap
    (
     PSpin   )
    (
     PShDisj (escale 4096 (EVar 84)) (ELit 0x2000) e_band e_bandlen
     (
      PShDisj (escale 4096 (EVar 84)) (ELit 0x2000) (ELit 0x10000) (ELit 0x609000)
      (
       PCaseDisj (ELit 0x7fff7000) (escale 4096 (EVar 84))
       (
        startup_plan_wsplit1)
       (
        startup_plan_wsplit1)))))).

Definition startup_plan_tail3 : plan :=
  PRun [0x42cb4]
  (
   PJoin (eadd (escale 32768 (EVar 0)) (escale 16 (EVar 6))) (-2280) 8
   (
    PRun []
    (
     PMmap
     (
      PSpin   )
     (
      PShDisj (escale 4096 (EVar 42)) (ELit 0x100000) e_band e_bandlen
      (
       PShDisj (escale 4096 (EVar 42)) (ELit 0x100000) (ELit 0x10000) (ELit 0x609000)
       (
        PRun []
        (
         PMmap
         (
          PSpin   )
         (
          PShDisj (escale 4096 (EVar 43)) (ELit 0x800000) e_band e_bandlen
          (
           PShDisj (escale 4096 (EVar 43)) (ELit 0x800000) (ELit 0x10000) (ELit 0x609000)
           (
            PRun []
            (
             PX XIMemcpy []
             (
              PRun []
              (
               PMmap
               (
                PSpin   )
               (
                PShDisj (escale 4096 (EVar 60)) (ELit 0x1000) e_band e_bandlen
                (
                 PShDisj (escale 4096 (EVar 60)) (ELit 0x1000) (ELit 0x10000) (ELit 0x609000)
                 (
                  PRun []
                  (
                   PX XIMemcpy []
                   (
                    PRun []
                    (
                     PX XIMemcpy []
                     (
                      PRun []
                      (
                       PX XMemset []
                       (
                        PRun []
                        (
                         PX XMemset []
                         (
                          PRun []
                          (
                           PX XMemset []
                           (
                            PRun []
                            (
                             PX XMemset []
                             (
                              PRun []
                              (
                               PX XMemset []
                               (
                                PRun []
                                (
                                 PX XMemset []
                                 (
                                  PRun []
                                  (
                                   PX XMemset []
                                   (
                                    PRun []
                                    (
                                     PX XMemset []
                                     (
                                      PRun []
                                      (
                                       PX XMemset []
                                       (
                                        PRun []
                                        (
                                         PX XMemset []
                                         (
                                          PRun []
                                          (
                                           PX XMemset []
                                           (
                                            PRun []
                                            (
                                             PX XMemset []
                                             (
                                              PRun []
                                              (
                                               PX XMemset []
                                               (
                                                PRun []
                                                (
                                                 PX XMemset []
                                                 (
                                                  PRun []
                                                  (
                                                   PX XMemset []
                                                   (
                                                    PRun []
                                                    (
                                                     PX XMemset []
                                                     (
                                                      PRun []
                                                      (
                                                       PX XMemset []
                                                       (
                                                        PRun []
                                                        (
                                                         PX XMemset []
                                                         (
                                                          PRun []
                                                          (
                                                           PX XMemset []
                                                           (
                                                            PRun []
                                                            (
                                                             PX XMemset []
                                                             (
                                                              PRun []
                                                              (
                                                               PX XMemset []
                                                               (
                                                                PRun []
                                                                (
                                                                 PMmap
                                                                 (
                                                                  PSpin   )
                                                                 (
                                                                  PShDisj (escale 4096 (EVar 429)) (ELit 0x1000) e_band e_bandlen
                                                                  (
                                                                   PShDisj (escale 4096 (EVar 429)) (ELit 0x1000) (ELit 0x10000) (ELit 0x609000)
                                                                   (
                                                                    PRun []
                                                                    (
                                                                     PX XMemset []
                                                                     (
                                                                      PRun []
                                                                      (
                                                                       PX XMemset []
                                                                       (
                                                                        PRun []
                                                                        (
                                                                         PX XMemset []
                                                                         (
                                                                          PRun []
                                                                          (
                                                                           PX XMemset []
                                                                           (
                                                                            PRun []
                                                                            (
                                                                             PX XMemset []
                                                                             (
                                                                              PRun []
                                                                              (
                                                                               PX XMemset []
                                                                               (
                                                                                PRun []
                                                                                (
                                                                                 PX XMemset []
                                                                                 (
                                                                                  PRun []
                                                                                  (
                                                                                   PX XMemset []
                                                                                   (
                                                                                    PRun []
                                                                                    (
                                                                                     PX XMemset []
                                                                                     (
                                                                                      PRun []
                                                                                      (
                                                                                       PX XMemset []
                                                                                       (
                                                                                        PRun []
                                                                                        (
                                                                                         PX XMemset []
                                                                                         (
                                                                                          PRun []
                                                                                          (
                                                                                           PX XMemset []
                                                                                           (
                                                                                            PRun []
                                                                                            (
                                                                                             PX XMemset []
                                                                                             (
                                                                                              PRun []
                                                                                              (
                                                                                               PX XMemset []
                                                                                               (
                                                                                                PRun []
                                                                                                (
                                                                                                 PX XMemset []
                                                                                                 (
                                                                                                  PRun []
                                                                                                  (
                                                                                                   PX XMemset []
                                                                                                   (
                                                                                                    PRun []
                                                                                                    (
                                                                                                     PX XMemset []
                                                                                                     (
                                                                                                      PRun []
                                                                                                      (
                                                                                                       PX XMemset []
                                                                                                       (
                                                                                                        PRun []
                                                                                                        (
                                                                                                         PX XMemset []
                                                                                                         (
                                                                                                          PRun []
                                                                                                          (
                                                                                                           PX XMemset []
                                                                                                           (
                                                                                                            PRun []
                                                                                                            (
                                                                                                             PX XMemset []
                                                                                                             (
                                                                                                              PRun []
                                                                                                              (
                                                                                                               PX XMemset []
                                                                                                               (
                                                                                                                PRun []
                                                                                                                (
                                                                                                                 PX XMemset []
                                                                                                                 (
                                                                                                                  PRun []
                                                                                                                  (
                                                                                                                   PX XMemset []
                                                                                                                   (
                                                                                                                    PRun []
                                                                                                                    (
                                                                                                                     PX XMemset []
                                                                                                                     (
                                                                                                                      PRun []
                                                                                                                      (
                                                                                                                       PX XMemset []
                                                                                                                       (
                                                                                                                        PRun []
                                                                                                                        (
                                                                                                                         PX XMemset []
                                                                                                                         (
                                                                                                                          PRun []
                                                                                                                          (
                                                                                                                           PX XMemset []
                                                                                                                           (
                                                                                                                            PRun []
                                                                                                                            (
                                                                                                                             PX XMemset []
                                                                                                                             (
                                                                                                                              PRun []
                                                                                                                              (
                                                                                                                               PX XMemset []
                                                                                                                               (
                                                                                                                                PRun []
                                                                                                                                (
                                                                                                                                 PX XMemset []
                                                                                                                                 (
                                                                                                                                  PRun []
                                                                                                                                  (
                                                                                                                                   PX XMemset []
                                                                                                                                   (
                                                                                                                                    PRun []
                                                                                                                                    (
                                                                                                                                     PX XMemset []
                                                                                                                                     (
                                                                                                                                      PRun []
                                                                                                                                      (
                                                                                                                                       PX XMemset []
                                                                                                                                       (
                                                                                                                                        PRun []
                                                                                                                                        (
                                                                                                                                         PX XMemset []
                                                                                                                                         (
                                                                                                                                          PRun []
                                                                                                                                          (
                                                                                                                                           PX XMemset []
                                                                                                                                           (
                                                                                                                                            PRun []
                                                                                                                                            (
                                                                                                                                             PX XMemset []
                                                                                                                                             (
                                                                                                                                              PRun []
                                                                                                                                              (
                                                                                                                                               PX XMemset []
                                                                                                                                               (
                                                                                                                                                PRun []
                                                                                                                                                (
                                                                                                                                                 PX XMemset []
                                                                                                                                                 (
                                                                                                                                                  PRun []
                                                                                                                                                  (
                                                                                                                                                   PX XMemset []
                                                                                                                                                   (
                                                                                                                                                    PRun []
                                                                                                                                                    (
                                                                                                                                                     PX XMemset []
                                                                                                                                                     (
                                                                                                                                                      PRun []
                                                                                                                                                      (
                                                                                                                                                       PX XMemset []
                                                                                                                                                       (
                                                                                                                                                        PRun []
                                                                                                                                                        (
                                                                                                                                                         PX XMemset []
                                                                                                                                                         (
                                                                                                                                                          PRun []
                                                                                                                                                          (
                                                                                                                                                           PX XMemset []
                                                                                                                                                           (
                                                                                                                                                            PRun []
                                                                                                                                                            (
                                                                                                                                                             PX XMemset []
                                                                                                                                                             (
                                                                                                                                                              PRun []
                                                                                                                                                              (
                                                                                                                                                               PX XMemset []
                                                                                                                                                               (
                                                                                                                                                                PRun [0x846b0]
                                                                                                                                                                (
                                                                                                                                                                 PHandoff 0   ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).

Definition startup_plan_tail4 : plan :=
  PRun [0x42cb4]
  (
   PJoin (eadd (escale 32768 (EVar 0)) (escale 16 (EVar 6))) (-2280) 8
   (
    PRun []
    (
     PMmap
     (
      PSpin   )
     (
      PShDisj (escale 4096 (EVar 42)) (ELit 0x100000) e_band e_bandlen
      (
       PShDisj (escale 4096 (EVar 42)) (ELit 0x100000) (ELit 0x10000) (ELit 0x609000)
       (
        PRun []
        (
         PMmap
         (
          PSpin   )
         (
          PShDisj (escale 4096 (EVar 43)) (ELit 0x800000) e_band e_bandlen
          (
           PShDisj (escale 4096 (EVar 43)) (ELit 0x800000) (ELit 0x10000) (ELit 0x609000)
           (
            PRun []
            (
             PX XIMemcpy []
             (
              PRun []
              (
               PMmap
               (
                PSpin   )
               (
                PShDisj (escale 4096 (EVar 60)) (ELit 0x1000) e_band e_bandlen
                (
                 PShDisj (escale 4096 (EVar 60)) (ELit 0x1000) (ELit 0x10000) (ELit 0x609000)
                 (
                  PRun []
                  (
                   PX XIMemcpy []
                   (
                    PRun []
                    (
                     PX XIMemcpy []
                     (
                      PRun []
                      (
                       PX XMemset []
                       (
                        PRun []
                        (
                         PX XMemset []
                         (
                          PRun []
                          (
                           PX XMemset []
                           (
                            PRun []
                            (
                             PX XMemset []
                             (
                              PRun []
                              (
                               PX XMemset []
                               (
                                PRun []
                                (
                                 PX XMemset []
                                 (
                                  PRun []
                                  (
                                   PX XMemset []
                                   (
                                    PRun []
                                    (
                                     PX XMemset []
                                     (
                                      PRun []
                                      (
                                       PX XMemset []
                                       (
                                        PRun []
                                        (
                                         PX XMemset []
                                         (
                                          PRun []
                                          (
                                           PX XMemset []
                                           (
                                            PRun []
                                            (
                                             PX XMemset []
                                             (
                                              PRun []
                                              (
                                               PX XMemset []
                                               (
                                                PRun []
                                                (
                                                 PX XMemset []
                                                 (
                                                  PRun []
                                                  (
                                                   PX XMemset []
                                                   (
                                                    PRun []
                                                    (
                                                     PX XMemset []
                                                     (
                                                      PRun []
                                                      (
                                                       PX XMemset []
                                                       (
                                                        PRun []
                                                        (
                                                         PX XMemset []
                                                         (
                                                          PRun []
                                                          (
                                                           PX XMemset []
                                                           (
                                                            PRun []
                                                            (
                                                             PX XMemset []
                                                             (
                                                              PRun []
                                                              (
                                                               PX XMemset []
                                                               (
                                                                PRun []
                                                                (
                                                                 PMmap
                                                                 (
                                                                  PSpin   )
                                                                 (
                                                                  PShDisj (escale 4096 (EVar 429)) (ELit 0x1000) e_band e_bandlen
                                                                  (
                                                                   PShDisj (escale 4096 (EVar 429)) (ELit 0x1000) (ELit 0x10000) (ELit 0x609000)
                                                                   (
                                                                    PRun []
                                                                    (
                                                                     PX XMemset []
                                                                     (
                                                                      PRun []
                                                                      (
                                                                       PX XMemset []
                                                                       (
                                                                        PRun []
                                                                        (
                                                                         PX XMemset []
                                                                         (
                                                                          PRun []
                                                                          (
                                                                           PX XMemset []
                                                                           (
                                                                            PRun []
                                                                            (
                                                                             PX XMemset []
                                                                             (
                                                                              PRun []
                                                                              (
                                                                               PX XMemset []
                                                                               (
                                                                                PRun []
                                                                                (
                                                                                 PX XMemset []
                                                                                 (
                                                                                  PRun []
                                                                                  (
                                                                                   PX XMemset []
                                                                                   (
                                                                                    PRun []
                                                                                    (
                                                                                     PX XMemset []
                                                                                     (
                                                                                      PRun []
                                                                                      (
                                                                                       PX XMemset []
                                                                                       (
                                                                                        PRun []
                                                                                        (
                                                                                         PX XMemset []
                                                                                         (
                                                                                          PRun []
                                                                                          (
                                                                                           PX XMemset []
                                                                                           (
                                                                                            PRun []
                                                                                            (
                                                                                             PX XMemset []
                                                                                             (
                                                                                              PRun []
                                                                                              (
                                                                                               PX XMemset []
                                                                                               (
                                                                                                PRun []
                                                                                                (
                                                                                                 PX XMemset []
                                                                                                 (
                                                                                                  PRun []
                                                                                                  (
                                                                                                   PX XMemset []
                                                                                                   (
                                                                                                    PRun []
                                                                                                    (
                                                                                                     PX XMemset []
                                                                                                     (
                                                                                                      PRun []
                                                                                                      (
                                                                                                       PX XMemset []
                                                                                                       (
                                                                                                        PRun []
                                                                                                        (
                                                                                                         PX XMemset []
                                                                                                         (
                                                                                                          PRun []
                                                                                                          (
                                                                                                           PX XMemset []
                                                                                                           (
                                                                                                            PRun []
                                                                                                            (
                                                                                                             PX XMemset []
                                                                                                             (
                                                                                                              PRun []
                                                                                                              (
                                                                                                               PX XMemset []
                                                                                                               (
                                                                                                                PRun []
                                                                                                                (
                                                                                                                 PX XMemset []
                                                                                                                 (
                                                                                                                  PRun []
                                                                                                                  (
                                                                                                                   PX XMemset []
                                                                                                                   (
                                                                                                                    PRun []
                                                                                                                    (
                                                                                                                     PX XMemset []
                                                                                                                     (
                                                                                                                      PRun []
                                                                                                                      (
                                                                                                                       PX XMemset []
                                                                                                                       (
                                                                                                                        PRun []
                                                                                                                        (
                                                                                                                         PX XMemset []
                                                                                                                         (
                                                                                                                          PRun []
                                                                                                                          (
                                                                                                                           PX XMemset []
                                                                                                                           (
                                                                                                                            PRun []
                                                                                                                            (
                                                                                                                             PX XMemset []
                                                                                                                             (
                                                                                                                              PRun []
                                                                                                                              (
                                                                                                                               PX XMemset []
                                                                                                                               (
                                                                                                                                PRun []
                                                                                                                                (
                                                                                                                                 PX XMemset []
                                                                                                                                 (
                                                                                                                                  PRun []
                                                                                                                                  (
                                                                                                                                   PX XMemset []
                                                                                                                                   (
                                                                                                                                    PRun []
                                                                                                                                    (
                                                                                                                                     PX XMemset []
                                                                                                                                     (
                                                                                                                                      PRun []
                                                                                                                                      (
                                                                                                                                       PX XMemset []
                                                                                                                                       (
                                                                                                                                        PRun []
                                                                                                                                        (
                                                                                                                                         PX XMemset []
                                                                                                                                         (
                                                                                                                                          PRun []
                                                                                                                                          (
                                                                                                                                           PX XMemset []
                                                                                                                                           (
                                                                                                                                            PRun []
                                                                                                                                            (
                                                                                                                                             PX XMemset []
                                                                                                                                             (
                                                                                                                                              PRun []
                                                                                                                                              (
                                                                                                                                               PX XMemset []
                                                                                                                                               (
                                                                                                                                                PRun []
                                                                                                                                                (
                                                                                                                                                 PX XMemset []
                                                                                                                                                 (
                                                                                                                                                  PRun []
                                                                                                                                                  (
                                                                                                                                                   PX XMemset []
                                                                                                                                                   (
                                                                                                                                                    PRun []
                                                                                                                                                    (
                                                                                                                                                     PX XMemset []
                                                                                                                                                     (
                                                                                                                                                      PRun []
                                                                                                                                                      (
                                                                                                                                                       PX XMemset []
                                                                                                                                                       (
                                                                                                                                                        PRun []
                                                                                                                                                        (
                                                                                                                                                         PX XMemset []
                                                                                                                                                         (
                                                                                                                                                          PRun []
                                                                                                                                                          (
                                                                                                                                                           PX XMemset []
                                                                                                                                                           (
                                                                                                                                                            PRun []
                                                                                                                                                            (
                                                                                                                                                             PX XMemset []
                                                                                                                                                             (
                                                                                                                                                              PRun []
                                                                                                                                                              (
                                                                                                                                                               PX XMemset []
                                                                                                                                                               (
                                                                                                                                                                PRun [0x846b0]
                                                                                                                                                                (
                                                                                                                                                                 PHandoff 1000   ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).

Definition startup_plan_via_U : plan :=
  PRun []
  (
   PVia 0 js_0 183
   (
    PBrk2S
    (
     startup_plan_viafail2)
    (
     PRun []
     (
      PMmapIn
      (
       PSpin   )
      (
       PRun []
       (
        PBump 84
        (
         PIntroW 4295491576 [KRange (EVar 84) 1 34359736318; KDisj (SA (ELit 2147446784) 0) (ELit 17592186048512) (SA (escale 4096 (EVar 84)) 0) (ELit 8192); KDisj (SA (ELit 65536) 0) (ELit 6328320) (SA (escale 4096 (EVar 84)) 0) (ELit 8192)]
         (
          PGhost (eaddz (escale 4096 (EVar 84)) 4096) (ELit 4096)
          (
           PMmap
           (
            PSpin   )
           (
            PShDisj (escale 4096 (EVar 85)) (ELit 0x1000) e_band e_bandlen
            (
             PShDisj (escale 4096 (EVar 85)) (ELit 0x1000) (ELit 0x10000) (ELit 0x609000)
             (
              PRun []
              (
               PX XIMemset []
               (
                PRun []
                (
                 PX XIMemset []
                 (
                  PBump 182
                  (
                   PFog 1 8192
                   (
                    PShDisj (escale 4096 (EVar 59)) (ELit 0xb09000) (escale 4096 (EVar 5)) (ELit 8192)
                    (
                     PUnvis (escale 4096 (EVar 5)) (ELit 8192)
                     (
                      PHavocBrk 0x619000 0x8061b000
                      (
                       PHavoc [1; 5; 6; 7; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%nat
                       (
                        PMerge 0   ))))))))))))))))))
      (
       PSpin   ))))
   (
    PRename [(26, 22); (59, 23); (84, 24); (85, 25); (182, 26); (183, 27); (184, 28); (185, 29); (186, 30); (187, 31); (188, 32); (189, 33); (190, 34); (191, 35); (192, 36); (193, 37); (194, 38); (195, 39); (196, 40); (197, 41)]%nat
    (
     PCase2 (esub (eaddz (escale 16 (EVar 6)) 36703) (escale 4096 (EVar 22))) 4030
     (
      startup_plan_tail3)
     (
      startup_plan_tail4)))).

Definition startup_plan_wsplit5 : plan :=
  PRun []
  (
   PMprotect
   (
    PSpin   )
   (
    PRun []
    (
     PMmap
     (
      PSpin   )
     (
      PShDisj (escale 4096 (EVar 85)) (ELit 0x1000) e_band e_bandlen
      (
       PShDisj (escale 4096 (EVar 85)) (ELit 0x1000) (ELit 0x10000) (ELit 0x609000)
       (
        PRun []
        (
         PX XIMemset []
         (
          PRun []
          (
           PX XIMemset []
           (
            PBump 182
            (
             PFog 1 8192
             (
              PShDisj (escale 4096 (EVar 59)) (ELit 0xb09000) (eaddz (escale 4096 (EVar 84)) 4096) (ELit 4096)
              (
               PUnvis (eaddz (escale 4096 (EVar 84)) 4096) (ELit 4096)
               (
                PGhost (escale 4096 (EVar 5)) (ELit 8192)
                (
                 PHavocBrk 0x619000 0x8061b000
                 (
                  PHavoc [1; 5; 6; 7; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%nat
                  (
                   PMerge 3   ))))))))))))))))).

Definition startup_plan_viafail6 : plan :=
  PRun []
  (
   PBump 84
   (
    PMmap
    (
     PSpin   )
    (
     PShDisj (escale 4096 (EVar 84)) (ELit 0x2000) e_band e_bandlen
     (
      PShDisj (escale 4096 (EVar 84)) (ELit 0x2000) (ELit 0x10000) (ELit 0x609000)
      (
       PCaseDisj (ELit 0x7fff7000) (escale 4096 (EVar 84))
       (
        startup_plan_wsplit5)
       (
        startup_plan_wsplit5)))))).

Definition startup_plan_tail7 : plan :=
  PRun [0x42cb4]
  (
   PJoin (eadd (escale 32768 (EVar 0)) (escale 16 (EVar 6))) (-2280) 8
   (
    PRun []
    (
     PMmap
     (
      PSpin   )
     (
      PShDisj (escale 4096 (EVar 42)) (ELit 0x100000) e_band e_bandlen
      (
       PShDisj (escale 4096 (EVar 42)) (ELit 0x100000) (ELit 0x10000) (ELit 0x609000)
       (
        PRun []
        (
         PMmap
         (
          PSpin   )
         (
          PShDisj (escale 4096 (EVar 43)) (ELit 0x800000) e_band e_bandlen
          (
           PShDisj (escale 4096 (EVar 43)) (ELit 0x800000) (ELit 0x10000) (ELit 0x609000)
           (
            PRun []
            (
             PX XIMemcpy []
             (
              PRun []
              (
               PMmap
               (
                PSpin   )
               (
                PShDisj (escale 4096 (EVar 60)) (ELit 0x1000) e_band e_bandlen
                (
                 PShDisj (escale 4096 (EVar 60)) (ELit 0x1000) (ELit 0x10000) (ELit 0x609000)
                 (
                  PRun []
                  (
                   PX XIMemcpy []
                   (
                    PRun []
                    (
                     PX XIMemcpy []
                     (
                      PRun []
                      (
                       PX XMemset []
                       (
                        PRun []
                        (
                         PX XMemset []
                         (
                          PRun []
                          (
                           PX XMemset []
                           (
                            PRun []
                            (
                             PX XMemset []
                             (
                              PRun []
                              (
                               PX XMemset []
                               (
                                PRun []
                                (
                                 PX XMemset []
                                 (
                                  PRun []
                                  (
                                   PX XMemset []
                                   (
                                    PRun []
                                    (
                                     PX XMemset []
                                     (
                                      PRun []
                                      (
                                       PX XMemset []
                                       (
                                        PRun []
                                        (
                                         PX XMemset []
                                         (
                                          PRun []
                                          (
                                           PX XMemset []
                                           (
                                            PRun []
                                            (
                                             PX XMemset []
                                             (
                                              PRun []
                                              (
                                               PX XMemset []
                                               (
                                                PRun []
                                                (
                                                 PX XMemset []
                                                 (
                                                  PRun []
                                                  (
                                                   PX XMemset []
                                                   (
                                                    PRun []
                                                    (
                                                     PX XMemset []
                                                     (
                                                      PRun []
                                                      (
                                                       PX XMemset []
                                                       (
                                                        PRun []
                                                        (
                                                         PX XMemset []
                                                         (
                                                          PRun []
                                                          (
                                                           PX XMemset []
                                                           (
                                                            PRun []
                                                            (
                                                             PX XMemset []
                                                             (
                                                              PRun []
                                                              (
                                                               PX XMemset []
                                                               (
                                                                PRun []
                                                                (
                                                                 PMmap
                                                                 (
                                                                  PSpin   )
                                                                 (
                                                                  PShDisj (escale 4096 (EVar 429)) (ELit 0x1000) e_band e_bandlen
                                                                  (
                                                                   PShDisj (escale 4096 (EVar 429)) (ELit 0x1000) (ELit 0x10000) (ELit 0x609000)
                                                                   (
                                                                    PRun []
                                                                    (
                                                                     PX XMemset []
                                                                     (
                                                                      PRun []
                                                                      (
                                                                       PX XMemset []
                                                                       (
                                                                        PRun []
                                                                        (
                                                                         PX XMemset []
                                                                         (
                                                                          PRun []
                                                                          (
                                                                           PX XMemset []
                                                                           (
                                                                            PRun []
                                                                            (
                                                                             PX XMemset []
                                                                             (
                                                                              PRun []
                                                                              (
                                                                               PX XMemset []
                                                                               (
                                                                                PRun []
                                                                                (
                                                                                 PX XMemset []
                                                                                 (
                                                                                  PRun []
                                                                                  (
                                                                                   PX XMemset []
                                                                                   (
                                                                                    PRun []
                                                                                    (
                                                                                     PX XMemset []
                                                                                     (
                                                                                      PRun []
                                                                                      (
                                                                                       PX XMemset []
                                                                                       (
                                                                                        PRun []
                                                                                        (
                                                                                         PX XMemset []
                                                                                         (
                                                                                          PRun []
                                                                                          (
                                                                                           PX XMemset []
                                                                                           (
                                                                                            PRun []
                                                                                            (
                                                                                             PX XMemset []
                                                                                             (
                                                                                              PRun []
                                                                                              (
                                                                                               PX XMemset []
                                                                                               (
                                                                                                PRun []
                                                                                                (
                                                                                                 PX XMemset []
                                                                                                 (
                                                                                                  PRun []
                                                                                                  (
                                                                                                   PX XMemset []
                                                                                                   (
                                                                                                    PRun []
                                                                                                    (
                                                                                                     PX XMemset []
                                                                                                     (
                                                                                                      PRun []
                                                                                                      (
                                                                                                       PX XMemset []
                                                                                                       (
                                                                                                        PRun []
                                                                                                        (
                                                                                                         PX XMemset []
                                                                                                         (
                                                                                                          PRun []
                                                                                                          (
                                                                                                           PX XMemset []
                                                                                                           (
                                                                                                            PRun []
                                                                                                            (
                                                                                                             PX XMemset []
                                                                                                             (
                                                                                                              PRun []
                                                                                                              (
                                                                                                               PX XMemset []
                                                                                                               (
                                                                                                                PRun []
                                                                                                                (
                                                                                                                 PX XMemset []
                                                                                                                 (
                                                                                                                  PRun []
                                                                                                                  (
                                                                                                                   PX XMemset []
                                                                                                                   (
                                                                                                                    PRun []
                                                                                                                    (
                                                                                                                     PX XMemset []
                                                                                                                     (
                                                                                                                      PRun []
                                                                                                                      (
                                                                                                                       PX XMemset []
                                                                                                                       (
                                                                                                                        PRun []
                                                                                                                        (
                                                                                                                         PX XMemset []
                                                                                                                         (
                                                                                                                          PRun []
                                                                                                                          (
                                                                                                                           PX XMemset []
                                                                                                                           (
                                                                                                                            PRun []
                                                                                                                            (
                                                                                                                             PX XMemset []
                                                                                                                             (
                                                                                                                              PRun []
                                                                                                                              (
                                                                                                                               PX XMemset []
                                                                                                                               (
                                                                                                                                PRun []
                                                                                                                                (
                                                                                                                                 PX XMemset []
                                                                                                                                 (
                                                                                                                                  PRun []
                                                                                                                                  (
                                                                                                                                   PX XMemset []
                                                                                                                                   (
                                                                                                                                    PRun []
                                                                                                                                    (
                                                                                                                                     PX XMemset []
                                                                                                                                     (
                                                                                                                                      PRun []
                                                                                                                                      (
                                                                                                                                       PX XMemset []
                                                                                                                                       (
                                                                                                                                        PRun []
                                                                                                                                        (
                                                                                                                                         PX XMemset []
                                                                                                                                         (
                                                                                                                                          PRun []
                                                                                                                                          (
                                                                                                                                           PX XMemset []
                                                                                                                                           (
                                                                                                                                            PRun []
                                                                                                                                            (
                                                                                                                                             PX XMemset []
                                                                                                                                             (
                                                                                                                                              PRun []
                                                                                                                                              (
                                                                                                                                               PX XMemset []
                                                                                                                                               (
                                                                                                                                                PRun []
                                                                                                                                                (
                                                                                                                                                 PX XMemset []
                                                                                                                                                 (
                                                                                                                                                  PRun []
                                                                                                                                                  (
                                                                                                                                                   PX XMemset []
                                                                                                                                                   (
                                                                                                                                                    PRun []
                                                                                                                                                    (
                                                                                                                                                     PX XMemset []
                                                                                                                                                     (
                                                                                                                                                      PRun []
                                                                                                                                                      (
                                                                                                                                                       PX XMemset []
                                                                                                                                                       (
                                                                                                                                                        PRun []
                                                                                                                                                        (
                                                                                                                                                         PX XMemset []
                                                                                                                                                         (
                                                                                                                                                          PRun []
                                                                                                                                                          (
                                                                                                                                                           PX XMemset []
                                                                                                                                                           (
                                                                                                                                                            PRun []
                                                                                                                                                            (
                                                                                                                                                             PX XMemset []
                                                                                                                                                             (
                                                                                                                                                              PRun []
                                                                                                                                                              (
                                                                                                                                                               PX XMemset []
                                                                                                                                                               (
                                                                                                                                                                PRun [0x846b0]
                                                                                                                                                                (
                                                                                                                                                                 PHandoff 2000   ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).

Definition startup_plan_tail8 : plan :=
  PRun [0x42cb4]
  (
   PJoin (eadd (escale 32768 (EVar 0)) (escale 16 (EVar 6))) (-2280) 8
   (
    PRun []
    (
     PMmap
     (
      PSpin   )
     (
      PShDisj (escale 4096 (EVar 42)) (ELit 0x100000) e_band e_bandlen
      (
       PShDisj (escale 4096 (EVar 42)) (ELit 0x100000) (ELit 0x10000) (ELit 0x609000)
       (
        PRun []
        (
         PMmap
         (
          PSpin   )
         (
          PShDisj (escale 4096 (EVar 43)) (ELit 0x800000) e_band e_bandlen
          (
           PShDisj (escale 4096 (EVar 43)) (ELit 0x800000) (ELit 0x10000) (ELit 0x609000)
           (
            PRun []
            (
             PX XIMemcpy []
             (
              PRun []
              (
               PMmap
               (
                PSpin   )
               (
                PShDisj (escale 4096 (EVar 60)) (ELit 0x1000) e_band e_bandlen
                (
                 PShDisj (escale 4096 (EVar 60)) (ELit 0x1000) (ELit 0x10000) (ELit 0x609000)
                 (
                  PRun []
                  (
                   PX XIMemcpy []
                   (
                    PRun []
                    (
                     PX XIMemcpy []
                     (
                      PRun []
                      (
                       PX XMemset []
                       (
                        PRun []
                        (
                         PX XMemset []
                         (
                          PRun []
                          (
                           PX XMemset []
                           (
                            PRun []
                            (
                             PX XMemset []
                             (
                              PRun []
                              (
                               PX XMemset []
                               (
                                PRun []
                                (
                                 PX XMemset []
                                 (
                                  PRun []
                                  (
                                   PX XMemset []
                                   (
                                    PRun []
                                    (
                                     PX XMemset []
                                     (
                                      PRun []
                                      (
                                       PX XMemset []
                                       (
                                        PRun []
                                        (
                                         PX XMemset []
                                         (
                                          PRun []
                                          (
                                           PX XMemset []
                                           (
                                            PRun []
                                            (
                                             PX XMemset []
                                             (
                                              PRun []
                                              (
                                               PX XMemset []
                                               (
                                                PRun []
                                                (
                                                 PX XMemset []
                                                 (
                                                  PRun []
                                                  (
                                                   PX XMemset []
                                                   (
                                                    PRun []
                                                    (
                                                     PX XMemset []
                                                     (
                                                      PRun []
                                                      (
                                                       PX XMemset []
                                                       (
                                                        PRun []
                                                        (
                                                         PX XMemset []
                                                         (
                                                          PRun []
                                                          (
                                                           PX XMemset []
                                                           (
                                                            PRun []
                                                            (
                                                             PX XMemset []
                                                             (
                                                              PRun []
                                                              (
                                                               PX XMemset []
                                                               (
                                                                PRun []
                                                                (
                                                                 PMmap
                                                                 (
                                                                  PSpin   )
                                                                 (
                                                                  PShDisj (escale 4096 (EVar 429)) (ELit 0x1000) e_band e_bandlen
                                                                  (
                                                                   PShDisj (escale 4096 (EVar 429)) (ELit 0x1000) (ELit 0x10000) (ELit 0x609000)
                                                                   (
                                                                    PRun []
                                                                    (
                                                                     PX XMemset []
                                                                     (
                                                                      PRun []
                                                                      (
                                                                       PX XMemset []
                                                                       (
                                                                        PRun []
                                                                        (
                                                                         PX XMemset []
                                                                         (
                                                                          PRun []
                                                                          (
                                                                           PX XMemset []
                                                                           (
                                                                            PRun []
                                                                            (
                                                                             PX XMemset []
                                                                             (
                                                                              PRun []
                                                                              (
                                                                               PX XMemset []
                                                                               (
                                                                                PRun []
                                                                                (
                                                                                 PX XMemset []
                                                                                 (
                                                                                  PRun []
                                                                                  (
                                                                                   PX XMemset []
                                                                                   (
                                                                                    PRun []
                                                                                    (
                                                                                     PX XMemset []
                                                                                     (
                                                                                      PRun []
                                                                                      (
                                                                                       PX XMemset []
                                                                                       (
                                                                                        PRun []
                                                                                        (
                                                                                         PX XMemset []
                                                                                         (
                                                                                          PRun []
                                                                                          (
                                                                                           PX XMemset []
                                                                                           (
                                                                                            PRun []
                                                                                            (
                                                                                             PX XMemset []
                                                                                             (
                                                                                              PRun []
                                                                                              (
                                                                                               PX XMemset []
                                                                                               (
                                                                                                PRun []
                                                                                                (
                                                                                                 PX XMemset []
                                                                                                 (
                                                                                                  PRun []
                                                                                                  (
                                                                                                   PX XMemset []
                                                                                                   (
                                                                                                    PRun []
                                                                                                    (
                                                                                                     PX XMemset []
                                                                                                     (
                                                                                                      PRun []
                                                                                                      (
                                                                                                       PX XMemset []
                                                                                                       (
                                                                                                        PRun []
                                                                                                        (
                                                                                                         PX XMemset []
                                                                                                         (
                                                                                                          PRun []
                                                                                                          (
                                                                                                           PX XMemset []
                                                                                                           (
                                                                                                            PRun []
                                                                                                            (
                                                                                                             PX XMemset []
                                                                                                             (
                                                                                                              PRun []
                                                                                                              (
                                                                                                               PX XMemset []
                                                                                                               (
                                                                                                                PRun []
                                                                                                                (
                                                                                                                 PX XMemset []
                                                                                                                 (
                                                                                                                  PRun []
                                                                                                                  (
                                                                                                                   PX XMemset []
                                                                                                                   (
                                                                                                                    PRun []
                                                                                                                    (
                                                                                                                     PX XMemset []
                                                                                                                     (
                                                                                                                      PRun []
                                                                                                                      (
                                                                                                                       PX XMemset []
                                                                                                                       (
                                                                                                                        PRun []
                                                                                                                        (
                                                                                                                         PX XMemset []
                                                                                                                         (
                                                                                                                          PRun []
                                                                                                                          (
                                                                                                                           PX XMemset []
                                                                                                                           (
                                                                                                                            PRun []
                                                                                                                            (
                                                                                                                             PX XMemset []
                                                                                                                             (
                                                                                                                              PRun []
                                                                                                                              (
                                                                                                                               PX XMemset []
                                                                                                                               (
                                                                                                                                PRun []
                                                                                                                                (
                                                                                                                                 PX XMemset []
                                                                                                                                 (
                                                                                                                                  PRun []
                                                                                                                                  (
                                                                                                                                   PX XMemset []
                                                                                                                                   (
                                                                                                                                    PRun []
                                                                                                                                    (
                                                                                                                                     PX XMemset []
                                                                                                                                     (
                                                                                                                                      PRun []
                                                                                                                                      (
                                                                                                                                       PX XMemset []
                                                                                                                                       (
                                                                                                                                        PRun []
                                                                                                                                        (
                                                                                                                                         PX XMemset []
                                                                                                                                         (
                                                                                                                                          PRun []
                                                                                                                                          (
                                                                                                                                           PX XMemset []
                                                                                                                                           (
                                                                                                                                            PRun []
                                                                                                                                            (
                                                                                                                                             PX XMemset []
                                                                                                                                             (
                                                                                                                                              PRun []
                                                                                                                                              (
                                                                                                                                               PX XMemset []
                                                                                                                                               (
                                                                                                                                                PRun []
                                                                                                                                                (
                                                                                                                                                 PX XMemset []
                                                                                                                                                 (
                                                                                                                                                  PRun []
                                                                                                                                                  (
                                                                                                                                                   PX XMemset []
                                                                                                                                                   (
                                                                                                                                                    PRun []
                                                                                                                                                    (
                                                                                                                                                     PX XMemset []
                                                                                                                                                     (
                                                                                                                                                      PRun []
                                                                                                                                                      (
                                                                                                                                                       PX XMemset []
                                                                                                                                                       (
                                                                                                                                                        PRun []
                                                                                                                                                        (
                                                                                                                                                         PX XMemset []
                                                                                                                                                         (
                                                                                                                                                          PRun []
                                                                                                                                                          (
                                                                                                                                                           PX XMemset []
                                                                                                                                                           (
                                                                                                                                                            PRun []
                                                                                                                                                            (
                                                                                                                                                             PX XMemset []
                                                                                                                                                             (
                                                                                                                                                              PRun []
                                                                                                                                                              (
                                                                                                                                                               PX XMemset []
                                                                                                                                                               (
                                                                                                                                                                PRun [0x846b0]
                                                                                                                                                                (
                                                                                                                                                                 PHandoff 3000   ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).

Definition startup_plan_via_U_slice : plan :=
  PRun []
  (
   PVia 3 js_3 183
   (
    PBrk2S
    (
     startup_plan_viafail6)
    (
     PRun []
     (
      PMmapIn
      (
       PSpin   )
      (
       PRun []
       (
        PBump 84
        (
         PIntroW 4295491576 [KRange (EVar 84) 1 34359736318; KDisj (SA (ELit 2147446784) 0) (ELit 17592186048512) (SA (escale 4096 (EVar 84)) 0) (ELit 8192); KDisj (SA (ELit 65536) 0) (ELit 6328320) (SA (escale 4096 (EVar 84)) 0) (ELit 8192)]
         (
          PGhost (eaddz (escale 4096 (EVar 84)) 4096) (ELit 4096)
          (
           PMmap
           (
            PSpin   )
           (
            PShDisj (escale 4096 (EVar 85)) (ELit 0x1000) e_band e_bandlen
            (
             PShDisj (escale 4096 (EVar 85)) (ELit 0x1000) (ELit 0x10000) (ELit 0x609000)
             (
              PRun []
              (
               PX XIMemset []
               (
                PRun []
                (
                 PX XIMemset []
                 (
                  PBump 182
                  (
                   PFog 1 8192
                   (
                    PShDisj (escale 4096 (EVar 59)) (ELit 0xb09000) (escale 4096 (EVar 5)) (ELit 8192)
                    (
                     PUnvis (escale 4096 (EVar 5)) (ELit 8192)
                     (
                      PHavocBrk 0x619000 0x8061b000
                      (
                       PHavoc [1; 5; 6; 7; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%nat
                       (
                        PMerge 3   ))))))))))))))))))
      (
       PSpin   ))))
   (
    PRename [(26, 22); (59, 23); (84, 24); (85, 25); (182, 26); (183, 27); (184, 28); (185, 29); (186, 30); (187, 31); (188, 32); (189, 33); (190, 34); (191, 35); (192, 36); (193, 37); (194, 38); (195, 39); (196, 40); (197, 41)]%nat
    (
     PCase2 (esub (eaddz (escale 16 (EVar 6)) 36703) (escale 4096 (EVar 22))) 4030
     (
      startup_plan_tail7)
     (
      startup_plan_tail8)))).

Definition startup_plan_hmset9 : plan :=
  PX XMemset []
  (
   PRun []
   (
    PX XMemset []
    (
     PRun []
     (
      PMmap
      (
       PSpin   )
      (
       PShDisj (escale 4096 (EVar 59)) (ELit 0xb09000) e_band e_bandlen
       (
        PShDisj (escale 4096 (EVar 59)) (ELit 0xb09000) (ELit 0x10000) (ELit 0x609000)
        (
         PRun []
         (
          PX XMemcpy []
          (
           PRun []
           (
            PSys YBrk
            (
             startup_plan_via_U))))))))))).

Definition startup_plan_hmset10 : plan :=
  PX XMemset []
  (
   PDropRange (eaddz (eadd (escale 4096 (EVar 0)) (escale 512 (EVar 26))) 2146398208) (eaddz (esub (escale 2 (EVar 6)) (escale 512 (EVar 26))) 4096)
   (
    PRun []
    (
     PX XMemset []
     (
      PRun []
      (
       PMmap
       (
        PSpin   )
       (
        PShDisj (escale 4096 (EVar 59)) (ELit 0xb09000) e_band e_bandlen
        (
         PShDisj (escale 4096 (EVar 59)) (ELit 0xb09000) (ELit 0x10000) (ELit 0x609000)
         (
          PRun []
          (
           PX XMemcpy []
           (
            PRun []
            (
             PSys YBrk
             (
              startup_plan_via_U_slice)))))))))))).

Definition startup_plan_s2U11 : plan :=
  PRun [0x709cc]
  (
   PFresh 10 12 (Some (eaddz (escale 32768 (EVar 0)) (-32768)))
   (
    PRun []
    (
     PCase2 (esub (eaddz (escale 2 (EVar 6)) 11776) (escale 512 (EVar 26))) 7679
     (
      startup_plan_hmset9)
     (
      PVisSlice (eadd (escale 32768 (EVar 0)) (eaddz (escale 4096 (EVar 26)) (-8421376))) (esub e_band (eadd (escale 32768 (EVar 0)) (eaddz (escale 4096 (EVar 26)) (-8421376))))
      (
       startup_plan_hmset10))))).

Definition startup_plan : plan :=
  PRun []
  (
   PX XIMemset []
   (
    PRun []
    (
     PX XEnvScan []
     (
      PRun []
      (
       PX XPnScan []
       (
        PRun []
        (
         PX XIMemcpy []
         (
          PRun []
          (
           PSys YSetTid
           (
            PRun []
            (
             PRun [0xaa8b4]
             (
              PHavocCell (ELit 0x617318) 8
              (
               PRun [0x69670]
               (
                PX XSniff []
                (
                 PRun []
                 (
                  PMmap
                  (
                   PSpin   )
                  (
                   PRun []
                   (
                    PMmap
                    (
                     PSpin   )
                    (
                     PRun []
                     (
                      PMmap
                      (
                       PSpin   )
                      (
                       PRun [0x68454]
                       (
                        PX XIStrncpy []
                        (
                         PRun [0x68454]
                         (
                          PX XIStrncpy []
                          (
                           PRun []
                           (
                            PMmap
                            (
                             PSpin   )
                            (
                             PShDisj (escale 4096 (EVar 77)) (ELit 0x10000) e_band e_bandlen
                             (
                              PShDisj (escale 4096 (EVar 77)) (ELit 0x10000) (ELit 0x10000) (ELit 0x609000)
                              (
                               PRun []
                               (
                                PX XIMemset []
                                (
                                 PRun []
                                 (
                                  PX XIMemcpy []
                                  (
                                   PRun []
                                   (
                                    PX XIMemcpy []
                                    (
                                     PRun [0x67c6c]
                                     (
                                      PRun [0x67c6c]
                                      (
                                       PRun [0x67c6c]
                                       (
                                        PRun [0x67c6c]
                                        (
                                         PRun [0x67c6c]
                                         (
                                          PRun [0x67c6c]
                                          (
                                           PRun [0x67c6c]
                                           (
                                            PRun [0x67c6c]
                                            (
                                             PRun [0x67c6c]
                                             (
                                              PRun [0x67c6c]
                                              (
                                               PGcKeep [(escale 4096 (EVar 77), ELit 1536); (eaddz (escale 4096 (EVar 77)) 5808, ELit 16)]
                                               (
                                                PRun [0x67c6c]
                                                (
                                                 PRun [0x67c6c]
                                                 (
                                                  PRun [0x67c6c]
                                                  (
                                                   PRun [0x67c6c]
                                                   (
                                                    PRun [0x67c6c]
                                                    (
                                                     PRun [0x67c6c]
                                                     (
                                                      PRun [0x67c6c]
                                                      (
                                                       PRun [0x67c6c]
                                                       (
                                                        PRun [0x67c6c]
                                                        (
                                                         PRun [0x67c6c]
                                                         (
                                                          PGcKeep [(escale 4096 (EVar 77), ELit 1536); (eaddz (escale 4096 (EVar 77)) 5808, ELit 16)]
                                                          (
                                                           PRun [0x67c6c]
                                                           (
                                                            PRun [0x67c6c]
                                                            (
                                                             PRun [0x67c6c]
                                                             (
                                                              PRun [0x67c6c]
                                                              (
                                                               PRun [0x67c6c]
                                                               (
                                                                PRun [0x67c6c]
                                                                (
                                                                 PRun [0x67c6c]
                                                                 (
                                                                  PRun [0x67c6c]
                                                                  (
                                                                   PRun [0x67c6c]
                                                                   (
                                                                    PRun [0x67c6c]
                                                                    (
                                                                     PGcKeep [(escale 4096 (EVar 77), ELit 1536); (eaddz (escale 4096 (EVar 77)) 5808, ELit 16)]
                                                                     (
                                                                      PRun [0x67c6c]
                                                                      (
                                                                       PRun [0x67c6c]
                                                                       (
                                                                        PRun [0x67c6c]
                                                                        (
                                                                         PRun [0x67c6c]
                                                                         (
                                                                          PRun [0x67c6c]
                                                                          (
                                                                           PRun [0x67c6c]
                                                                           (
                                                                            PRun [0x67c6c]
                                                                            (
                                                                             PRun [0x67c6c]
                                                                             (
                                                                              PRun [0x67c6c]
                                                                              (
                                                                               PRun [0x67c6c]
                                                                               (
                                                                                PGcKeep [(escale 4096 (EVar 77), ELit 1536); (eaddz (escale 4096 (EVar 77)) 5808, ELit 16)]
                                                                                (
                                                                                 PRun [0x67c6c]
                                                                                 (
                                                                                  PRun [0x67c6c]
                                                                                  (
                                                                                   PRun [0x67c6c]
                                                                                   (
                                                                                    PRun [0x67c6c]
                                                                                    (
                                                                                     PRun [0x67c6c]
                                                                                     (
                                                                                      PRun [0x67c6c]
                                                                                      (
                                                                                       PRun [0x67c6c]
                                                                                       (
                                                                                        PRun [0x67c6c]
                                                                                        (
                                                                                         PRun [0x67c6c]
                                                                                         (
                                                                                          PRun [0x67c6c]
                                                                                          (
                                                                                           PGcKeep [(escale 4096 (EVar 77), ELit 1536); (eaddz (escale 4096 (EVar 77)) 5808, ELit 16)]
                                                                                           (
                                                                                            PRun [0x67c6c]
                                                                                            (
                                                                                             PRun [0x67c6c]
                                                                                             (
                                                                                              PRun [0x67c6c]
                                                                                              (
                                                                                               PRun [0x67c6c]
                                                                                               (
                                                                                                PRun [0x67c6c]
                                                                                                (
                                                                                                 PRun [0x67c6c]
                                                                                                 (
                                                                                                  PRun [0x67c6c]
                                                                                                  (
                                                                                                   PRun [0x67c6c]
                                                                                                   (
                                                                                                    PRun [0x67c6c]
                                                                                                    (
                                                                                                     PRun [0x67c6c]
                                                                                                     (
                                                                                                      PGcKeep [(escale 4096 (EVar 77), ELit 1536); (eaddz (escale 4096 (EVar 77)) 5808, ELit 16)]
                                                                                                      (
                                                                                                       PRun [0x67c6c]
                                                                                                       (
                                                                                                        PRun [0x67c6c]
                                                                                                        (
                                                                                                         PRun [0x67c6c]
                                                                                                         (
                                                                                                          PRun [0x67c6c]
                                                                                                          (
                                                                                                           PRun [0x67c6c]
                                                                                                           (
                                                                                                            PRun [0x67c6c]
                                                                                                            (
                                                                                                             PRun [0x67c6c]
                                                                                                             (
                                                                                                              PRun [0x67c6c]
                                                                                                              (
                                                                                                               PRun [0x67c6c]
                                                                                                               (
                                                                                                                PRun [0x67c6c]
                                                                                                                (
                                                                                                                 PGcKeep [(escale 4096 (EVar 77), ELit 1536); (eaddz (escale 4096 (EVar 77)) 5808, ELit 16)]
                                                                                                                 (
                                                                                                                  PRun [0x67c6c]
                                                                                                                  (
                                                                                                                   PRun [0x67c6c]
                                                                                                                   (
                                                                                                                    PRun [0x67c6c]
                                                                                                                    (
                                                                                                                     PRun [0x67c6c]
                                                                                                                     (
                                                                                                                      PRun [0x67c6c]
                                                                                                                      (
                                                                                                                       PRun [0x67c6c]
                                                                                                                       (
                                                                                                                        PRun [0x67c6c]
                                                                                                                        (
                                                                                                                         PRun [0x67c6c]
                                                                                                                         (
                                                                                                                          PRun [0x67c6c]
                                                                                                                          (
                                                                                                                           PRun [0x67c6c]
                                                                                                                           (
                                                                                                                            PGcKeep [(escale 4096 (EVar 77), ELit 1536); (eaddz (escale 4096 (EVar 77)) 5808, ELit 16)]
                                                                                                                            (
                                                                                                                             PRun [0x67c6c]
                                                                                                                             (
                                                                                                                              PRun [0x67c6c]
                                                                                                                              (
                                                                                                                               PRun [0x67c6c]
                                                                                                                               (
                                                                                                                                PRun [0x67c6c]
                                                                                                                                (
                                                                                                                                 PRun [0x67c6c]
                                                                                                                                 (
                                                                                                                                  PRun [0x67c6c]
                                                                                                                                  (
                                                                                                                                   PRun [0x67c6c]
                                                                                                                                   (
                                                                                                                                    PRun [0x67c6c]
                                                                                                                                    (
                                                                                                                                     PRun [0x67c6c]
                                                                                                                                     (
                                                                                                                                      PRun [0x67c6c]
                                                                                                                                      (
                                                                                                                                       PGcKeep [(escale 4096 (EVar 77), ELit 1536); (eaddz (escale 4096 (EVar 77)) 5808, ELit 16)]
                                                                                                                                       (
                                                                                                                                        PRun [0x67c6c]
                                                                                                                                        (
                                                                                                                                         PRun [0x67c6c]
                                                                                                                                         (
                                                                                                                                          PRun [0x67c6c]
                                                                                                                                          (
                                                                                                                                           PRun [0x67c6c]
                                                                                                                                           (
                                                                                                                                            PRun [0x67c6c]
                                                                                                                                            (
                                                                                                                                             PRun [0x67c6c]
                                                                                                                                             (
                                                                                                                                              PRun [0x67c6c]
                                                                                                                                              (
                                                                                                                                               PRun [0x67c6c]
                                                                                                                                               (
                                                                                                                                                PRun [0x67c6c]
                                                                                                                                                (
                                                                                                                                                 PRun [0x67c6c]
                                                                                                                                                 (
                                                                                                                                                  PGcKeep [(escale 4096 (EVar 77), ELit 1536); (eaddz (escale 4096 (EVar 77)) 5808, ELit 16)]
                                                                                                                                                  (
                                                                                                                                                   PRun [0x67c6c]
                                                                                                                                                   (
                                                                                                                                                    PRun [0x67c6c]
                                                                                                                                                    (
                                                                                                                                                     PRun [0x67c6c]
                                                                                                                                                     (
                                                                                                                                                      PRun [0x67c6c]
                                                                                                                                                      (
                                                                                                                                                       PRun [0x67c6c]
                                                                                                                                                       (
                                                                                                                                                        PRun [0x67c6c]
                                                                                                                                                        (
                                                                                                                                                         PRun [0x67c6c]
                                                                                                                                                         (
                                                                                                                                                          PRun [0x67c6c]
                                                                                                                                                          (
                                                                                                                                                           PRun [0x67c6c]
                                                                                                                                                           (
                                                                                                                                                            PRun [0x67c6c]
                                                                                                                                                            (
                                                                                                                                                             PGcKeep [(escale 4096 (EVar 77), ELit 1536); (eaddz (escale 4096 (EVar 77)) 5808, ELit 16)]
                                                                                                                                                             (
                                                                                                                                                              PRun [0x67c6c]
                                                                                                                                                              (
                                                                                                                                                               PRun [0x67c6c]
                                                                                                                                                               (
                                                                                                                                                                PRun [0x67c6c]
                                                                                                                                                                (
                                                                                                                                                                 PRun [0x67c6c]
                                                                                                                                                                 (
                                                                                                                                                                  PRun [0x67c6c]
                                                                                                                                                                  (
                                                                                                                                                                   PRun [0x67c6c]
                                                                                                                                                                   (
                                                                                                                                                                    PRun [0x67c6c]
                                                                                                                                                                    (
                                                                                                                                                                     PRun [0x67c6c]
                                                                                                                                                                     (
                                                                                                                                                                      PRun [0x67c6c]
                                                                                                                                                                      (
                                                                                                                                                                       PRun [0x67c6c]
                                                                                                                                                                       (
                                                                                                                                                                        PGcKeep [(escale 4096 (EVar 77), ELit 1536); (eaddz (escale 4096 (EVar 77)) 5808, ELit 16)]
                                                                                                                                                                        (
                                                                                                                                                                         PRun [0x67c6c]
                                                                                                                                                                         (
                                                                                                                                                                          PRun [0x67c6c]
                                                                                                                                                                          (
                                                                                                                                                                           PRun [0x67c6c]
                                                                                                                                                                           (
                                                                                                                                                                            PRun [0x67c6c]
                                                                                                                                                                            (
                                                                                                                                                                             PRun [0x67c6c]
                                                                                                                                                                             (
                                                                                                                                                                              PRun [0x67c6c]
                                                                                                                                                                              (
                                                                                                                                                                               PRun [0x67c6c]
                                                                                                                                                                               (
                                                                                                                                                                                PRun [0x67c6c]
                                                                                                                                                                                (
                                                                                                                                                                                 PRun [0x67c6c]
                                                                                                                                                                                 (
                                                                                                                                                                                  PRun [0x67c6c]
                                                                                                                                                                                  (
                                                                                                                                                                                   PGcKeep [(escale 4096 (EVar 77), ELit 1536); (eaddz (escale 4096 (EVar 77)) 5808, ELit 16)]
                                                                                                                                                                                   (
                                                                                                                                                                                    PRun [0x67c6c]
                                                                                                                                                                                    (
                                                                                                                                                                                     PRun [0x67c6c]
                                                                                                                                                                                     (
                                                                                                                                                                                      PRun [0x67c6c]
                                                                                                                                                                                      (
                                                                                                                                                                                       PRun [0x67c6c]
                                                                                                                                                                                       (
                                                                                                                                                                                        PRun [0x67c6c]
                                                                                                                                                                                        (
                                                                                                                                                                                         PRun [0x67c6c]
                                                                                                                                                                                         (
                                                                                                                                                                                          PRun [0x67c6c]
                                                                                                                                                                                          (
                                                                                                                                                                                           PRun [0x67c6c]
                                                                                                                                                                                           (
                                                                                                                                                                                            PRun [0x67c6c]
                                                                                                                                                                                            (
                                                                                                                                                                                             PRun [0x67c6c]
                                                                                                                                                                                             (
                                                                                                                                                                                              PGcKeep [(escale 4096 (EVar 77), ELit 1536); (eaddz (escale 4096 (EVar 77)) 5808, ELit 16)]
                                                                                                                                                                                              (
                                                                                                                                                                                               PRun [0x67c6c]
                                                                                                                                                                                               (
                                                                                                                                                                                                PRun [0x67c6c]
                                                                                                                                                                                                (
                                                                                                                                                                                                 PRun [0x67c6c]
                                                                                                                                                                                                 (
                                                                                                                                                                                                  PRun [0x67c6c]
                                                                                                                                                                                                  (
                                                                                                                                                                                                   PRun [0x67c6c]
                                                                                                                                                                                                   (
                                                                                                                                                                                                    PRun [0x67c6c]
                                                                                                                                                                                                    (
                                                                                                                                                                                                     PRun [0x67c6c]
                                                                                                                                                                                                     (
                                                                                                                                                                                                      PRun [0x67c6c]
                                                                                                                                                                                                      (
                                                                                                                                                                                                       PRun [0x67c6c]
                                                                                                                                                                                                       (
                                                                                                                                                                                                        PRun [0x67c6c]
                                                                                                                                                                                                        (
                                                                                                                                                                                                         PGcKeep [(escale 4096 (EVar 77), ELit 1536); (eaddz (escale 4096 (EVar 77)) 5808, ELit 16)]
                                                                                                                                                                                                         (
                                                                                                                                                                                                          PRun [0x67c6c]
                                                                                                                                                                                                          (
                                                                                                                                                                                                           PRun [0x67c6c]
                                                                                                                                                                                                           (
                                                                                                                                                                                                            PRun [0x67c6c]
                                                                                                                                                                                                            (
                                                                                                                                                                                                             PRun [0x67c6c]
                                                                                                                                                                                                             (
                                                                                                                                                                                                              PRun [0x67c6c]
                                                                                                                                                                                                              (
                                                                                                                                                                                                               PRun [0x67c6c]
                                                                                                                                                                                                               (
                                                                                                                                                                                                                PRun [0x67c6c]
                                                                                                                                                                                                                (
                                                                                                                                                                                                                 PRun [0x67c6c]
                                                                                                                                                                                                                 (
                                                                                                                                                                                                                  PRun [0x67c6c]
                                                                                                                                                                                                                  (
                                                                                                                                                                                                                   PRun [0x67c6c]
                                                                                                                                                                                                                   (
                                                                                                                                                                                                                    PGcKeep [(escale 4096 (EVar 77), ELit 1536); (eaddz (escale 4096 (EVar 77)) 5808, ELit 16)]
                                                                                                                                                                                                                    (
                                                                                                                                                                                                                     PRun [0x67c6c]
                                                                                                                                                                                                                     (
                                                                                                                                                                                                                      PRun [0x67c6c]
                                                                                                                                                                                                                      (
                                                                                                                                                                                                                       PRun [0x67c6c]
                                                                                                                                                                                                                       (
                                                                                                                                                                                                                        PRun [0x67c6c]
                                                                                                                                                                                                                        (
                                                                                                                                                                                                                         PRun [0x67c6c]
                                                                                                                                                                                                                         (
                                                                                                                                                                                                                          PRun [0x67c6c]
                                                                                                                                                                                                                          (
                                                                                                                                                                                                                           PRun [0x67c6c]
                                                                                                                                                                                                                           (
                                                                                                                                                                                                                            PRun [0x67c6c]
                                                                                                                                                                                                                            (
                                                                                                                                                                                                                             PRun [0x67c6c]
                                                                                                                                                                                                                             (
                                                                                                                                                                                                                              PRun [0x67c6c]
                                                                                                                                                                                                                              (
                                                                                                                                                                                                                               PGcKeep [(escale 4096 (EVar 77), ELit 1536); (eaddz (escale 4096 (EVar 77)) 5808, ELit 16)]
                                                                                                                                                                                                                               (
                                                                                                                                                                                                                                PRun [0x67c6c]
                                                                                                                                                                                                                                (
                                                                                                                                                                                                                                 PRun [0x67c6c]
                                                                                                                                                                                                                                 (
                                                                                                                                                                                                                                  PRun [0x67c6c]
                                                                                                                                                                                                                                  (
                                                                                                                                                                                                                                   PRun [0x67c6c]
                                                                                                                                                                                                                                   (
                                                                                                                                                                                                                                    PRun [0x67c6c]
                                                                                                                                                                                                                                    (
                                                                                                                                                                                                                                     PRun [0x67c6c]
                                                                                                                                                                                                                                     (
                                                                                                                                                                                                                                      PRun [0x67c6c]
                                                                                                                                                                                                                                      (
                                                                                                                                                                                                                                       PRun [0x67c6c]
                                                                                                                                                                                                                                       (
                                                                                                                                                                                                                                        PRun [0x67c6c]
                                                                                                                                                                                                                                        (
                                                                                                                                                                                                                                         PRun [0x67c6c]
                                                                                                                                                                                                                                         (
                                                                                                                                                                                                                                          PGcKeep [(escale 4096 (EVar 77), ELit 1536); (eaddz (escale 4096 (EVar 77)) 5808, ELit 16)]
                                                                                                                                                                                                                                          (
                                                                                                                                                                                                                                           PRun [0x67c6c]
                                                                                                                                                                                                                                           (
                                                                                                                                                                                                                                            PRun [0x67c6c]
                                                                                                                                                                                                                                            (
                                                                                                                                                                                                                                             PRun [0x67c6c]
                                                                                                                                                                                                                                             (
                                                                                                                                                                                                                                              PRun [0x67c6c]
                                                                                                                                                                                                                                              (
                                                                                                                                                                                                                                               PRun [0x67c6c]
                                                                                                                                                                                                                                               (
                                                                                                                                                                                                                                                PRun [0x67c6c]
                                                                                                                                                                                                                                                (
                                                                                                                                                                                                                                                 PRun [0x67c6c]
                                                                                                                                                                                                                                                 (
                                                                                                                                                                                                                                                  PRun [0x67c6c]
                                                                                                                                                                                                                                                  (
                                                                                                                                                                                                                                                   PRun [0x67c6c]
                                                                                                                                                                                                                                                   (
                                                                                                                                                                                                                                                    PRun [0x67c6c]
                                                                                                                                                                                                                                                    (
                                                                                                                                                                                                                                                     PGcKeep [(escale 4096 (EVar 77), ELit 1536); (eaddz (escale 4096 (EVar 77)) 5808, ELit 16)]
                                                                                                                                                                                                                                                     (
                                                                                                                                                                                                                                                      PRun [0x67c6c]
                                                                                                                                                                                                                                                      (
                                                                                                                                                                                                                                                       PRun [0x67c6c]
                                                                                                                                                                                                                                                       (
                                                                                                                                                                                                                                                        PRun [0x67c6c]
                                                                                                                                                                                                                                                        (
                                                                                                                                                                                                                                                         PRun [0x67c6c]
                                                                                                                                                                                                                                                         (
                                                                                                                                                                                                                                                          PRun [0x67c6c]
                                                                                                                                                                                                                                                          (
                                                                                                                                                                                                                                                           PRun [0x67c6c]
                                                                                                                                                                                                                                                           (
                                                                                                                                                                                                                                                            PRun [0x67c6c]
                                                                                                                                                                                                                                                            (
                                                                                                                                                                                                                                                             PRun [0x67c6c]
                                                                                                                                                                                                                                                             (
                                                                                                                                                                                                                                                              PRun [0x67c6c]
                                                                                                                                                                                                                                                              (
                                                                                                                                                                                                                                                               PRun [0x67c6c]
                                                                                                                                                                                                                                                               (
                                                                                                                                                                                                                                                                PGcKeep [(escale 4096 (EVar 77), ELit 1536); (eaddz (escale 4096 (EVar 77)) 5808, ELit 16)]
                                                                                                                                                                                                                                                                (
                                                                                                                                                                                                                                                                 PRun [0x67c6c]
                                                                                                                                                                                                                                                                 (
                                                                                                                                                                                                                                                                  PRun [0x67c6c]
                                                                                                                                                                                                                                                                  (
                                                                                                                                                                                                                                                                   PRun [0x67c6c]
                                                                                                                                                                                                                                                                   (
                                                                                                                                                                                                                                                                    PRun [0x67c6c]
                                                                                                                                                                                                                                                                    (
                                                                                                                                                                                                                                                                     PRun [0x67c6c]
                                                                                                                                                                                                                                                                     (
                                                                                                                                                                                                                                                                      PRun [0x67c6c]
                                                                                                                                                                                                                                                                      (
                                                                                                                                                                                                                                                                       PRun [0x67c6c]
                                                                                                                                                                                                                                                                       (
                                                                                                                                                                                                                                                                        PRun [0x67c6c]
                                                                                                                                                                                                                                                                        (
                                                                                                                                                                                                                                                                         PRun [0x67c6c]
                                                                                                                                                                                                                                                                         (
                                                                                                                                                                                                                                                                          PRun [0x67c6c]
                                                                                                                                                                                                                                                                          (
                                                                                                                                                                                                                                                                           PGcKeep [(escale 4096 (EVar 77), ELit 1536); (eaddz (escale 4096 (EVar 77)) 5808, ELit 16)]
                                                                                                                                                                                                                                                                           (
                                                                                                                                                                                                                                                                            PRun [0x67c6c]
                                                                                                                                                                                                                                                                            (
                                                                                                                                                                                                                                                                             PRun [0x67c6c]
                                                                                                                                                                                                                                                                             (
                                                                                                                                                                                                                                                                              PRun [0x67c6c]
                                                                                                                                                                                                                                                                              (
                                                                                                                                                                                                                                                                               PRun [0x67c6c]
                                                                                                                                                                                                                                                                               (
                                                                                                                                                                                                                                                                                PRun [0x67c6c]
                                                                                                                                                                                                                                                                                (
                                                                                                                                                                                                                                                                                 PRun [0x67c6c]
                                                                                                                                                                                                                                                                                 (
                                                                                                                                                                                                                                                                                  PRun [0x67c6c]
                                                                                                                                                                                                                                                                                  (
                                                                                                                                                                                                                                                                                   PRun [0x67c6c]
                                                                                                                                                                                                                                                                                   (
                                                                                                                                                                                                                                                                                    PRun [0x67c6c]
                                                                                                                                                                                                                                                                                    (
                                                                                                                                                                                                                                                                                     PRun [0x67c6c]
                                                                                                                                                                                                                                                                                     (
                                                                                                                                                                                                                                                                                      PGcKeep [(escale 4096 (EVar 77), ELit 1536); (eaddz (escale 4096 (EVar 77)) 5808, ELit 16)]
                                                                                                                                                                                                                                                                                      (
                                                                                                                                                                                                                                                                                       PRun [0x67c6c]
                                                                                                                                                                                                                                                                                       (
                                                                                                                                                                                                                                                                                        PRun [0x67c6c]
                                                                                                                                                                                                                                                                                        (
                                                                                                                                                                                                                                                                                         PRun [0x67c6c]
                                                                                                                                                                                                                                                                                         (
                                                                                                                                                                                                                                                                                          PRun [0x67c6c]
                                                                                                                                                                                                                                                                                          (
                                                                                                                                                                                                                                                                                           PRun [0x67c6c]
                                                                                                                                                                                                                                                                                           (
                                                                                                                                                                                                                                                                                            PRun [0x67c6c]
                                                                                                                                                                                                                                                                                            (
                                                                                                                                                                                                                                                                                             PRun [0x67c6c]
                                                                                                                                                                                                                                                                                             (
                                                                                                                                                                                                                                                                                              PRun [0x67c6c]
                                                                                                                                                                                                                                                                                              (
                                                                                                                                                                                                                                                                                               PRun [0x67c6c]
                                                                                                                                                                                                                                                                                               (
                                                                                                                                                                                                                                                                                                PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                (
                                                                                                                                                                                                                                                                                                 PGcKeep [(escale 4096 (EVar 77), ELit 1536); (eaddz (escale 4096 (EVar 77)) 5808, ELit 16)]
                                                                                                                                                                                                                                                                                                 (
                                                                                                                                                                                                                                                                                                  PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                  (
                                                                                                                                                                                                                                                                                                   PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                   (
                                                                                                                                                                                                                                                                                                    PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                    (
                                                                                                                                                                                                                                                                                                     PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                     (
                                                                                                                                                                                                                                                                                                      PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                      (
                                                                                                                                                                                                                                                                                                       PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                       (
                                                                                                                                                                                                                                                                                                        PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                        (
                                                                                                                                                                                                                                                                                                         PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                         (
                                                                                                                                                                                                                                                                                                          PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                          (
                                                                                                                                                                                                                                                                                                           PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                           (
                                                                                                                                                                                                                                                                                                            PGcKeep [(escale 4096 (EVar 77), ELit 1536); (eaddz (escale 4096 (EVar 77)) 5808, ELit 16)]
                                                                                                                                                                                                                                                                                                            (
                                                                                                                                                                                                                                                                                                             PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                             (
                                                                                                                                                                                                                                                                                                              PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                              (
                                                                                                                                                                                                                                                                                                               PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                               (
                                                                                                                                                                                                                                                                                                                PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                (
                                                                                                                                                                                                                                                                                                                 PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                 (
                                                                                                                                                                                                                                                                                                                  PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                  (
                                                                                                                                                                                                                                                                                                                   PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                   (
                                                                                                                                                                                                                                                                                                                    PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                    (
                                                                                                                                                                                                                                                                                                                     PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                     (
                                                                                                                                                                                                                                                                                                                      PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                      (
                                                                                                                                                                                                                                                                                                                       PGcKeep [(escale 4096 (EVar 77), ELit 1536); (eaddz (escale 4096 (EVar 77)) 5808, ELit 16)]
                                                                                                                                                                                                                                                                                                                       (
                                                                                                                                                                                                                                                                                                                        PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                        (
                                                                                                                                                                                                                                                                                                                         PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                         (
                                                                                                                                                                                                                                                                                                                          PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                          (
                                                                                                                                                                                                                                                                                                                           PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                           (
                                                                                                                                                                                                                                                                                                                            PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                            (
                                                                                                                                                                                                                                                                                                                             PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                             (
                                                                                                                                                                                                                                                                                                                              PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                              (
                                                                                                                                                                                                                                                                                                                               PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                               (
                                                                                                                                                                                                                                                                                                                                PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                (
                                                                                                                                                                                                                                                                                                                                 PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                 (
                                                                                                                                                                                                                                                                                                                                  PGcKeep [(escale 4096 (EVar 77), ELit 1536); (eaddz (escale 4096 (EVar 77)) 5808, ELit 16)]
                                                                                                                                                                                                                                                                                                                                  (
                                                                                                                                                                                                                                                                                                                                   PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                   (
                                                                                                                                                                                                                                                                                                                                    PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                    (
                                                                                                                                                                                                                                                                                                                                     PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                     (
                                                                                                                                                                                                                                                                                                                                      PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                      (
                                                                                                                                                                                                                                                                                                                                       PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                       (
                                                                                                                                                                                                                                                                                                                                        PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                        (
                                                                                                                                                                                                                                                                                                                                         PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                         (
                                                                                                                                                                                                                                                                                                                                          PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                          (
                                                                                                                                                                                                                                                                                                                                           PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                           (
                                                                                                                                                                                                                                                                                                                                            PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                            (
                                                                                                                                                                                                                                                                                                                                             PGcKeep [(escale 4096 (EVar 77), ELit 1536); (eaddz (escale 4096 (EVar 77)) 5808, ELit 16)]
                                                                                                                                                                                                                                                                                                                                             (
                                                                                                                                                                                                                                                                                                                                              PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                              (
                                                                                                                                                                                                                                                                                                                                               PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                               (
                                                                                                                                                                                                                                                                                                                                                PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                (
                                                                                                                                                                                                                                                                                                                                                 PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                 (
                                                                                                                                                                                                                                                                                                                                                  PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                  (
                                                                                                                                                                                                                                                                                                                                                   PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                   (
                                                                                                                                                                                                                                                                                                                                                    PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                    (
                                                                                                                                                                                                                                                                                                                                                     PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                     (
                                                                                                                                                                                                                                                                                                                                                      PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                      (
                                                                                                                                                                                                                                                                                                                                                       PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                       (
                                                                                                                                                                                                                                                                                                                                                        PGcKeep [(escale 4096 (EVar 77), ELit 1536); (eaddz (escale 4096 (EVar 77)) 5808, ELit 16)]
                                                                                                                                                                                                                                                                                                                                                        (
                                                                                                                                                                                                                                                                                                                                                         PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                         (
                                                                                                                                                                                                                                                                                                                                                          PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                          (
                                                                                                                                                                                                                                                                                                                                                           PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                           (
                                                                                                                                                                                                                                                                                                                                                            PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                            (
                                                                                                                                                                                                                                                                                                                                                             PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                             (
                                                                                                                                                                                                                                                                                                                                                              PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                              (
                                                                                                                                                                                                                                                                                                                                                               PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                               (
                                                                                                                                                                                                                                                                                                                                                                PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                (
                                                                                                                                                                                                                                                                                                                                                                 PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                 (
                                                                                                                                                                                                                                                                                                                                                                  PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                  (
                                                                                                                                                                                                                                                                                                                                                                   PGcKeep [(escale 4096 (EVar 77), ELit 1536); (eaddz (escale 4096 (EVar 77)) 5808, ELit 16)]
                                                                                                                                                                                                                                                                                                                                                                   (
                                                                                                                                                                                                                                                                                                                                                                    PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                    (
                                                                                                                                                                                                                                                                                                                                                                     PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                     (
                                                                                                                                                                                                                                                                                                                                                                      PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                      (
                                                                                                                                                                                                                                                                                                                                                                       PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                       (
                                                                                                                                                                                                                                                                                                                                                                        PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                        (
                                                                                                                                                                                                                                                                                                                                                                         PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                         (
                                                                                                                                                                                                                                                                                                                                                                          PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                          (
                                                                                                                                                                                                                                                                                                                                                                           PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                           (
                                                                                                                                                                                                                                                                                                                                                                            PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                            (
                                                                                                                                                                                                                                                                                                                                                                             PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                             (
                                                                                                                                                                                                                                                                                                                                                                              PGcKeep [(escale 4096 (EVar 77), ELit 1536); (eaddz (escale 4096 (EVar 77)) 5808, ELit 16)]
                                                                                                                                                                                                                                                                                                                                                                              (
                                                                                                                                                                                                                                                                                                                                                                               PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                               (
                                                                                                                                                                                                                                                                                                                                                                                PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                                (
                                                                                                                                                                                                                                                                                                                                                                                 PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                                 (
                                                                                                                                                                                                                                                                                                                                                                                  PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                                  (
                                                                                                                                                                                                                                                                                                                                                                                   PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                                   (
                                                                                                                                                                                                                                                                                                                                                                                    PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                                    (
                                                                                                                                                                                                                                                                                                                                                                                     PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                                     (
                                                                                                                                                                                                                                                                                                                                                                                      PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                                      (
                                                                                                                                                                                                                                                                                                                                                                                       PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                                       (
                                                                                                                                                                                                                                                                                                                                                                                        PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                                        (
                                                                                                                                                                                                                                                                                                                                                                                         PGcKeep [(escale 4096 (EVar 77), ELit 1536); (eaddz (escale 4096 (EVar 77)) 5808, ELit 16)]
                                                                                                                                                                                                                                                                                                                                                                                         (
                                                                                                                                                                                                                                                                                                                                                                                          PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                                          (
                                                                                                                                                                                                                                                                                                                                                                                           PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                                           (
                                                                                                                                                                                                                                                                                                                                                                                            PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                                            (
                                                                                                                                                                                                                                                                                                                                                                                             PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                                             (
                                                                                                                                                                                                                                                                                                                                                                                              PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                                              (
                                                                                                                                                                                                                                                                                                                                                                                               PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                                               (
                                                                                                                                                                                                                                                                                                                                                                                                PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                                                (
                                                                                                                                                                                                                                                                                                                                                                                                 PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                                                 (
                                                                                                                                                                                                                                                                                                                                                                                                  PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                                                  (
                                                                                                                                                                                                                                                                                                                                                                                                   PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                                                   (
                                                                                                                                                                                                                                                                                                                                                                                                    PGcKeep [(escale 4096 (EVar 77), ELit 1536); (eaddz (escale 4096 (EVar 77)) 5808, ELit 16)]
                                                                                                                                                                                                                                                                                                                                                                                                    (
                                                                                                                                                                                                                                                                                                                                                                                                     PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                                                     (
                                                                                                                                                                                                                                                                                                                                                                                                      PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                                                      (
                                                                                                                                                                                                                                                                                                                                                                                                       PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                                                       (
                                                                                                                                                                                                                                                                                                                                                                                                        PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                                                        (
                                                                                                                                                                                                                                                                                                                                                                                                         PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                                                         (
                                                                                                                                                                                                                                                                                                                                                                                                          PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                                                          (
                                                                                                                                                                                                                                                                                                                                                                                                           PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                                                           (
                                                                                                                                                                                                                                                                                                                                                                                                            PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                                                            (
                                                                                                                                                                                                                                                                                                                                                                                                             PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                                                             (
                                                                                                                                                                                                                                                                                                                                                                                                              PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                                                              (
                                                                                                                                                                                                                                                                                                                                                                                                               PGcKeep [(escale 4096 (EVar 77), ELit 1536); (eaddz (escale 4096 (EVar 77)) 5808, ELit 16)]
                                                                                                                                                                                                                                                                                                                                                                                                               (
                                                                                                                                                                                                                                                                                                                                                                                                                PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                                                                (
                                                                                                                                                                                                                                                                                                                                                                                                                 PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                                                                 (
                                                                                                                                                                                                                                                                                                                                                                                                                  PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                                                                  (
                                                                                                                                                                                                                                                                                                                                                                                                                   PRun [0x67c6c]
                                                                                                                                                                                                                                                                                                                                                                                                                   (
                                                                                                                                                                                                                                                                                                                                                                                                                    PRun []
                                                                                                                                                                                                                                                                                                                                                                                                                    (
                                                                                                                                                                                                                                                                                                                                                                                                                     PX XIMemcpy []
                                                                                                                                                                                                                                                                                                                                                                                                                     (
                                                                                                                                                                                                                                                                                                                                                                                                                      PRun []
                                                                                                                                                                                                                                                                                                                                                                                                                      (
                                                                                                                                                                                                                                                                                                                                                                                                                       PX XIMemcpy []
                                                                                                                                                                                                                                                                                                                                                                                                                       (
                                                                                                                                                                                                                                                                                                                                                                                                                        PRun []
                                                                                                                                                                                                                                                                                                                                                                                                                        (
                                                                                                                                                                                                                                                                                                                                                                                                                         PX XIMemset []
                                                                                                                                                                                                                                                                                                                                                                                                                         (
                                                                                                                                                                                                                                                                                                                                                                                                                          PRun []
                                                                                                                                                                                                                                                                                                                                                                                                                          (
                                                                                                                                                                                                                                                                                                                                                                                                                           PX XIMemcpy []
                                                                                                                                                                                                                                                                                                                                                                                                                           (
                                                                                                                                                                                                                                                                                                                                                                                                                            PRun []
                                                                                                                                                                                                                                                                                                                                                                                                                            (
                                                                                                                                                                                                                                                                                                                                                                                                                             PX XIMemcpy []
                                                                                                                                                                                                                                                                                                                                                                                                                             (
                                                                                                                                                                                                                                                                                                                                                                                                                              PRun [0x5d97c]
                                                                                                                                                                                                                                                                                                                                                                                                                              (
                                                                                                                                                                                                                                                                                                                                                                                                                               PDropRange (escale 4096 (EVar 77)) (ELit 0x10000)
                                                                                                                                                                                                                                                                                                                                                                                                                               (
                                                                                                                                                                                                                                                                                                                                                                                                                                PRun [0x69670]
                                                                                                                                                                                                                                                                                                                                                                                                                                (
                                                                                                                                                                                                                                                                                                                                                                                                                                 PX XSniff []
                                                                                                                                                                                                                                                                                                                                                                                                                                 (
                                                                                                                                                                                                                                                                                                                                                                                                                                  PRun []
                                                                                                                                                                                                                                                                                                                                                                                                                                  (
                                                                                                                                                                                                                                                                                                                                                                                                                                   PMmap
                                                                                                                                                                                                                                                                                                                                                                                                                                   (
                                                                                                                                                                                                                                                                                                                                                                                                                                    PSpin   )
                                                                                                                                                                                                                                                                                                                                                                                                                                   (
                                                                                                                                                                                                                                                                                                                                                                                                                                    PShDisj (escale 4096 (EVar 206)) (ELit 0x38e000) e_band e_bandlen
                                                                                                                                                                                                                                                                                                                                                                                                                                    (
                                                                                                                                                                                                                                                                                                                                                                                                                                     PShDisj (escale 4096 (EVar 206)) (ELit 0x38e000) (ELit 0x10000) (ELit 0x609000)
                                                                                                                                                                                                                                                                                                                                                                                                                                     (
                                                                                                                                                                                                                                                                                                                                                                                                                                      PRun [0x55598]
                                                                                                                                                                                                                                                                                                                                                                                                                                      (
                                                                                                                                                                                                                                                                                                                                                                                                                                       PX XHeapSort []
                                                                                                                                                                                                                                                                                                                                                                                                                                       (
                                                                                                                                                                                                                                                                                                                                                                                                                                        PRun []
                                                                                                                                                                                                                                                                                                                                                                                                                                        (
                                                                                                                                                                                                                                                                                                                                                                                                                                         PMmap
                                                                                                                                                                                                                                                                                                                                                                                                                                         (
                                                                                                                                                                                                                                                                                                                                                                                                                                          PSpin   )
                                                                                                                                                                                                                                                                                                                                                                                                                                         (
                                                                                                                                                                                                                                                                                                                                                                                                                                          PShDisj (escale 4096 (EVar 223)) (ELit 0x2000011000) e_band e_bandlen
                                                                                                                                                                                                                                                                                                                                                                                                                                          (
                                                                                                                                                                                                                                                                                                                                                                                                                                           PShDisj (escale 4096 (EVar 223)) (ELit 0x2000011000) (ELit 0x10000) (ELit 0x609000)
                                                                                                                                                                                                                                                                                                                                                                                                                                           (
                                                                                                                                                                                                                                                                                                                                                                                                                                            PDropRange (ELit 0xc1bf8) (ELit 0x12b0)
                                                                                                                                                                                                                                                                                                                                                                                                                                            (
                                                                                                                                                                                                                                                                                                                                                                                                                                             PRun [0x70498]
                                                                                                                                                                                                                                                                                                                                                                                                                                             (
                                                                                                                                                                                                                                                                                                                                                                                                                                              PFresh 9 12 None
                                                                                                                                                                                                                                                                                                                                                                                                                                              (
                                                                                                                                                                                                                                                                                                                                                                                                                                               PRun []
                                                                                                                                                                                                                                                                                                                                                                                                                                               (
                                                                                                                                                                                                                                                                                                                                                                                                                                                PMmapIn
                                                                                                                                                                                                                                                                                                                                                                                                                                                (
                                                                                                                                                                                                                                                                                                                                                                                                                                                 PSpin   )
                                                                                                                                                                                                                                                                                                                                                                                                                                                (
                                                                                                                                                                                                                                                                                                                                                                                                                                                 PRun []
                                                                                                                                                                                                                                                                                                                                                                                                                                                 (
                                                                                                                                                                                                                                                                                                                                                                                                                                                  PX XMemset []
                                                                                                                                                                                                                                                                                                                                                                                                                                                  (
                                                                                                                                                                                                                                                                                                                                                                                                                                                   PRun []
                                                                                                                                                                                                                                                                                                                                                                                                                                                   (
                                                                                                                                                                                                                                                                                                                                                                                                                                                    PMmap
                                                                                                                                                                                                                                                                                                                                                                                                                                                    (
                                                                                                                                                                                                                                                                                                                                                                                                                                                     PSpin   )
                                                                                                                                                                                                                                                                                                                                                                                                                                                    (
                                                                                                                                                                                                                                                                                                                                                                                                                                                     PShDisj (escale 4096 (EVar 241)) (ELit 0x800000) e_band e_bandlen
                                                                                                                                                                                                                                                                                                                                                                                                                                                     (
                                                                                                                                                                                                                                                                                                                                                                                                                                                      PShDisj (escale 4096 (EVar 241)) (ELit 0x800000) (ELit 0x10000) (ELit 0x609000)
                                                                                                                                                                                                                                                                                                                                                                                                                                                      (
                                                                                                                                                                                                                                                                                                                                                                                                                                                       PRun []
                                                                                                                                                                                                                                                                                                                                                                                                                                                       (
                                                                                                                                                                                                                                                                                                                                                                                                                                                        PMmap
                                                                                                                                                                                                                                                                                                                                                                                                                                                        (
                                                                                                                                                                                                                                                                                                                                                                                                                                                         PSpin   )
                                                                                                                                                                                                                                                                                                                                                                                                                                                        (
                                                                                                                                                                                                                                                                                                                                                                                                                                                         PShDisj (escale 4096 (EVar 242)) (ELit 0x1000) e_band e_bandlen
                                                                                                                                                                                                                                                                                                                                                                                                                                                         (
                                                                                                                                                                                                                                                                                                                                                                                                                                                          PShDisj (escale 4096 (EVar 242)) (ELit 0x1000) (ELit 0x10000) (ELit 0x609000)
                                                                                                                                                                                                                                                                                                                                                                                                                                                          (
                                                                                                                                                                                                                                                                                                                                                                                                                                                           PRun []
                                                                                                                                                                                                                                                                                                                                                                                                                                                           (
                                                                                                                                                                                                                                                                                                                                                                                                                                                            PMmap
                                                                                                                                                                                                                                                                                                                                                                                                                                                            (
                                                                                                                                                                                                                                                                                                                                                                                                                                                             PSpin   )
                                                                                                                                                                                                                                                                                                                                                                                                                                                            (
                                                                                                                                                                                                                                                                                                                                                                                                                                                             PShDisj (escale 4096 (EVar 243)) (ELit 0x10000) e_band e_bandlen
                                                                                                                                                                                                                                                                                                                                                                                                                                                             (
                                                                                                                                                                                                                                                                                                                                                                                                                                                              PShDisj (escale 4096 (EVar 243)) (ELit 0x10000) (ELit 0x10000) (ELit 0x609000)
                                                                                                                                                                                                                                                                                                                                                                                                                                                              (
                                                                                                                                                                                                                                                                                                                                                                                                                                                               PCaseDisjJ (ELit 0x7fff7000) (escale 4096 (EVar 243)) 0x57db0 []
                                                                                                                                                                                                                                                                                                                                                                                                                                                               (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                PBump 276
                                                                                                                                                                                                                                                                                                                                                                                                                                                                (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                 PRun []
                                                                                                                                                                                                                                                                                                                                                                                                                                                                 (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                  PX XMemset []
                                                                                                                                                                                                                                                                                                                                                                                                                                                                  (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                   PRun []
                                                                                                                                                                                                                                                                                                                                                                                                                                                                   (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                    PMmap
                                                                                                                                                                                                                                                                                                                                                                                                                                                                    (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                     PSpin   )
                                                                                                                                                                                                                                                                                                                                                                                                                                                                    (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                     PShDisj (escale 4096 (EVar 292)) (ELit 0x1000) e_band e_bandlen
                                                                                                                                                                                                                                                                                                                                                                                                                                                                     (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                      PShDisj (escale 4096 (EVar 292)) (ELit 0x1000) (ELit 0x10000) (ELit 0x609000)
                                                                                                                                                                                                                                                                                                                                                                                                                                                                      (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                       PRun []
                                                                                                                                                                                                                                                                                                                                                                                                                                                                       (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                        PX XIMemcpy []
                                                                                                                                                                                                                                                                                                                                                                                                                                                                        (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                         PRun []
                                                                                                                                                                                                                                                                                                                                                                                                                                                                         (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                          PX XIMemcpy []
                                                                                                                                                                                                                                                                                                                                                                                                                                                                          (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                           PRun []
                                                                                                                                                                                                                                                                                                                                                                                                                                                                           (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                            PX XMemIsZero []
                                                                                                                                                                                                                                                                                                                                                                                                                                                                            (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                             PRun []
                                                                                                                                                                                                                                                                                                                                                                                                                                                                             (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                              PX XMemset []
                                                                                                                                                                                                                                                                                                                                                                                                                                                                              (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                               PRun []
                                                                                                                                                                                                                                                                                                                                                                                                                                                                               (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                PMmap
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 PSpin   )
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 PShDisj (escale 4096 (EVar 357)) (ELit 0x1000) e_band e_bandlen
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  PShDisj (escale 4096 (EVar 357)) (ELit 0x1000) (ELit 0x10000) (ELit 0x609000)
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   PRun []
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    PMmap
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     PSpin   )
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     PShDisj (escale 4096 (EVar 358)) (ELit 0x1000) e_band e_bandlen
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      PShDisj (escale 4096 (EVar 358)) (ELit 0x1000) (ELit 0x10000) (ELit 0x609000)
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       PRun []
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        PX XIMemcpy []
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         PRun []
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                          PX XIMemcpy []
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                          (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           PRun []
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            PSys YMunmap
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             PRename [(43, 10); (44, 11); (77, 12); (206, 13); (223, 14); (224, 15); (241, 16); (242, 17); (243, 18); (292, 19); (357, 20); (358, 21); (387, 22); (388, 23); (389, 24); (390, 25)]%nat
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             (
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              startup_plan_s2U11))))))))))))))))))))))))))))))))))))))))))))))
                                                                                                                                                                                                                                                                                                                                                                                                                                                (
                                                                                                                                                                                                                                                                                                                                                                                                                                                 PSpin   ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).

Definition startup_plan_ranges : list (Z * nat) := [(0x34750, 384%nat); (0x36a50, 576%nat); (0x37d50, 192%nat); (0x3b350, 192%nat); (0x3b950, 192%nat); (0x40550, 192%nat); (0x40d50, 128%nat); (0x41350, 1088%nat); (0x42a50, 896%nat); (0x43e50, 192%nat); (0x44650, 960%nat); (0x45e50, 192%nat); (0x4a850, 192%nat); (0x4b950, 192%nat); (0x4c850, 6720%nat); (0x55450, 256%nat); (0x55d50, 384%nat); (0x56650, 320%nat); (0x56f50, 128%nat); (0x57a50, 448%nat); (0x58350, 256%nat); (0x58b50, 256%nat); (0x5cb50, 128%nat); (0x5d350, 128%nat); (0x5d850, 640%nat); (0x5e350, 512%nat); (0x5f450, 128%nat); (0x5f750, 192%nat); (0x5fd50, 1216%nat); (0x61e50, 320%nat); (0x62750, 256%nat); (0x63f50, 128%nat); (0x64650, 128%nat); (0x64950, 128%nat); (0x64d50, 128%nat); (0x65050, 256%nat); (0x65850, 256%nat); (0x65d50, 1344%nat); (0x67450, 1344%nat); (0x68a50, 128%nat); (0x69550, 192%nat); (0x69950, 256%nat); (0x69e50, 256%nat); (0x6a350, 256%nat); (0x6ab50, 960%nat); (0x6ce50, 448%nat); (0x6da50, 832%nat); (0x6ee50, 384%nat); (0x6fa50, 256%nat); (0x70350, 192%nat); (0x70750, 704%nat); (0x71450, 384%nat); (0x71c50, 320%nat); (0x72550, 320%nat); (0x74050, 128%nat); (0x74450, 256%nat); (0x74f50, 192%nat); (0x76750, 512%nat); (0x77250, 320%nat); (0x77a50, 192%nat); (0x7e550, 384%nat); (0x7ec50, 128%nat); (0x81350, 128%nat); (0x84350, 256%nat); (0x85350, 704%nat); (0xa9f50, 896%nat); (0xaae44, 256%nat); (0xab744, 128%nat); (0xabe44, 1152%nat); (0xaf244, 256%nat); (0xb4344, 448%nat); (0xb4c44, 384%nat); (0xb6044, 128%nat); (0xb6344, 192%nat); (0xb6744, 256%nat); (0xb7044, 128%nat)]%Z.

