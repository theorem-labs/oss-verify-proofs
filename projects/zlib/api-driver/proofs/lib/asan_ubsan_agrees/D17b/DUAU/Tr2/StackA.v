(*                        (api r2         , ASAN+UBSAN pin                     , lps         ):                       ,                
   11-15 ASan+UBSan text D17b/Both/DUA/StackA.v (            unreplayed edition, md5                                 ) by                    e1: module paths
   only (D17b/Both -> D17b/DUAU/Tr2, AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USpFrame, USpInv -> DU/Tr2/PSpFrame, PSpInv). Image values: see
   the RETARGET notes below this header (none yet = the 11-15 values). *)
(*           (ASan line, statement layer part 1b r2,           ): the REAL-stack frame form of the ASan walks.
   r2: the use-after-return flag is 1 after start-up, not 0 (mmap-port       ; the ported heap rep already says so:
   AsanW/ABase's runtime cells, rw_cells         [C4 1]). So the fake stack is ON: every function that reads the flag
   gets its frame from __asan_stack_malloc_N under the heap representation (its ABFake blocks, AsanW/AFake_iface), and
   falls back to the real stack only when that returns 0. The fake-frame form comes with the heap side of the layer.
   This file keeps what holds for real-stack frames: ASan keeps the shadow of the stack below sp all zero at every
   call boundary (a prologue poisons only its own frame's redzones, its epilogue sets them back to 0), so a callee
   that may use [sp - STK, sp) takes [stk_shz0] at the call and gives it back at the return, and its memory effect is
   confined to [stk_out]: the frame bytes and their shadow bytes. *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Mem Cells Arr Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* __asan_option_detect_stack_use_after_return (4 bytes) *)
Definition A_UAR : Z := AddrAU.d___asan_option_detect_stack_use_after_return.

(* the ranges a callee using [sp - STK, sp) may change: the frame bytes and the shadow bytes that cover them *)
Definition stk_out (sp STK : Z) : list (Z * Z) :=
  [(sp - STK, STK); (shadow_of (sp - STK), Z.of_nat (nshz (sp - STK) STK))].

Section WithSegs.
Variable segs : list Segment.

(* the fake stack is on: a prologue that reads the flag calls __asan_stack_malloc_N *)
Definition uar_on (m : word -> option byte) : Prop :=
  rw_cells segs m A_UAR [C4 (Z_to_bv 64 1)].

(* the stack a callee may use has all-zero shadow (at the call, and again at the return) *)
Definition stk_shz0 (m : word -> option byte) (sp STK : Z) : Prop :=
  shz0 segs m (sp - STK) STK.

End WithSegs.
