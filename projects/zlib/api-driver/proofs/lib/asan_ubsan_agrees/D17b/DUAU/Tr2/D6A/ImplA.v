(*                        (api r2         , ASAN+UBSAN pin                     , lps         ):                          ,                
   11-15 ASan+UBSan text D17b/Both/D6A/ImplA.v (            unreplayed edition, md5                                 ) by                    e1: module paths
   only (D17b/Both -> D17b/DUAU/Tr2, AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USpFrame, USpInv -> DU/Tr2/PSpFrame, PSpInv). Image values: see
   the RETARGET notes below this header (none yet = the 11-15 values). *)
(*           (ASan statement layer, r0 DRAFT,           ,                   /          /         ): the footprint form
   of a side-2 program action, for DslSpec/ArmStmtA r6. [implMDA RNG c s Q ms]: the machine at [ms] implements the
   PStateA action [c] from [s] under AsanW/AProto's footprint discipline (implS: every access in the current footprint,
   the kernel's answers the footprint-sane ones), and every normal end satisfies [Q] at the end's footprint, as the u2
   harness's AsanW/AUri_kit.implMA does over its own program state. The heap calls (AMalloc_iface.amalloc_stmt /
   afree_stmt) and the syscall-making callees are stated in this form, so the arms are too. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
Local Open Scope Z_scope.

Section ImplA. Context {rc : runConstT}.

Definition implMDA {A : Type} (RNG : footprint) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M PStateA A)
    (s : PStateA) (Q : A -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state) : Prop :=
  implS psegs RNG (c s) (epostF (fun p RNG' => Q (fst p) (snd p) RNG')) ms.

End ImplA.
