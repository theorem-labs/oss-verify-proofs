(*                      (                       , helper of owner          ;                                   ):
   D17b/DUAU/Tr2/AsanW/F_aalloc_s.v =               of                           (TOOLS 2646537a; its output is byte-identical
   to r10's, r12's and r13's) of the DUA r2 text
   D17b/DUA/Tr2/AsanW/F_aalloc_s.v md5                                  (replay 0); names and statements kept; AU r2 pin 82286177.
   - REVIEW-GOT: each AddrAU.a_<fn>_<N> read on both ELFs (                     ): the same .got slot holding the
     same word on ASan and AU: kept. Symbol + offset only. THE ASan r2 HEADER FOLLOWS. *)
(*                        (                    ,                C3; api r2         , ASan pin         , lps         ):
   D17b/DUA/Tr2/AsanW/F_aalloc_s.v =           's relabel_a1 + repath_a1 of the 11-15         D17b/AsanW/F_aalloc_s.v (0 replay
   lines), with two names the relabel left as 11-15 literals: ALSAN_TLSOFF = the r2 .got slot of __lsan::DisabledInThisThread
   (AddrAU.a__ZN6__lsan20DisabledInThisThreadEv_1, datum 0x10 as in 11-15), and ALSAN_CNT = the thread's disable counter at
   ATP + 0x10 (the code adds tp to that datum). Other code addresses are AddrA function/datum names. Same lemma names. *)
(* reloc14 ee2bed8bbad799dcf96aaed8352ab9a5 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (dslasan) *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg AProto ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
Definition rz2log_post (res : Z) (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists a1 a2 a3 a4 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 res) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp).

Lemma rz2log16_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (lo : Z),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 16 ->
  mem_inv asegs m ->
  a0 = Z_to_bv 64 16 ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF asegs RNG (rz2log_post 0 ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrAU.f__ZN6__asanL10RZSize2LogEj) fc None m (seg_rom asegs)).
Proof.
  intros until lo. intros ST CEIL LO MI -> RIMG RSTK. atop_facts.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
  word_range sp SPR.
  carve_frame 16%nat ST.
  do 2 step.                                   (* [comment removed for export] *)
  zstep. step. zstep. step. if_lit.           (* [comment removed for export] *)
  step. zstep. step. if_lit.                  (* [comment removed for export] *)
  zstep. zstep. step. if_lit.                 (* [comment removed for export] *)
  zstep. step. step. step. zstep. zstep. zstep. zstep. zstep.   (* [comment removed for export] *)
  lstep. zstep. step. step. if_lit.           (* [comment removed for export] *)
  step. zstep. step. if_lit.                  (* [comment removed for export] *)
  do 4 step.                                  (* [comment removed for export] *)
  release_frame FR ST (bv_unsigned sp). finish.
Qed.

Lemma rz2log2048_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (lo : Z),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 16 ->
  mem_inv asegs m ->
  a0 = Z_to_bv 64 2048 ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF asegs RNG (rz2log_post 7 ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrAU.f__ZN6__asanL10RZSize2LogEj) fc None m (seg_rom asegs)).
Proof.
  intros until lo. intros ST CEIL LO MI -> RIMG RSTK. atop_facts.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
  word_range sp SPR.
  carve_frame 16%nat ST.
  do 2 step.                                   (* [comment removed for export] *)
  zstep. step. zstep. step. if_lit.           (* [comment removed for export] *)
  step. zstep. step. if_lit.                  (* [comment removed for export] *)
  zstep. zstep. step. if_lit.                 (* [comment removed for export] *)
  zstep. step. step. step. zstep. zstep. zstep. zstep. zstep.   (* [comment removed for export] *)
  lstep. zstep. step. step. if_lit.           (* [comment removed for export] *)
  step. zstep. step. if_lit.                  (* [comment removed for export] *)
  do 4 step.                                  (* [comment removed for export] *)
  release_frame FR ST (bv_unsigned sp). finish.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition ARSSLIM : Z := AddrAU.d__ZN11__sanitizerL18rss_limit_exceededE.
Lemma rss_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem),
  rw_cells asegs m ARSSLIM [C1 (Z_to_bv 8 0)] ->
  rng_aimg RNG ->
  evtF asegs RNG (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                      F (ret_pc ra) fc None m (seg_rom asegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrAU.f__ZN11__sanitizer18IsRssLimitExceededEv) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros C RIMG. unfold ARSSLIM in *.
  step. lstep. zstep. step. apply evtF_done. reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma can_poison_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem),
  rw_cells asegs m ACANPOISON [C1 (Z_to_bv 8 1)] ->
  rng_aimg RNG ->
  evtF asegs RNG (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 1) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                      F (ret_pc ra) fc None m (seg_rom asegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrAU.f__ZN6__asan15CanPoisonMemoryEv) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros C RIMG. unfold ACANPOISON in *.
  step. lstep. step. zstep. step. apply evtF_done. reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition ALSAN_TLSOFF : Z := AddrAU.a__ZN6__lsan20DisabledInThisThreadEv_1.   (* .got slot: TLS offset 0x10 of the counter *)
Definition ALSAN_CNT : Z := addr! (ATP + 0x10).       (* the thread's lsan disable counter (tp + that offset) *)
Lemma lsan_disabled_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem),
  tp = Z_to_bv 64 ATP ->
  rw_cells asegs m ALSAN_TLSOFF [C8 (Z_to_bv 64 0x10)] ->                       (* [comment removed for export] *)
  rw_cells asegs m ALSAN_CNT [C4 (Z_to_bv 64 0)] ->
  rng_aimg RNG ->
  evtF asegs RNG (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                      F (ret_pc ra) fc None m (seg_rom asegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrAU.f__ZN6__lsan20DisabledInThisThreadEv) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros -> C1 C2 RIMG. unfold ALSAN_TLSOFF, ALSAN_CNT, ATP in *.
  step. step. zstep. lstep. zstep. step. apply evtF_done. reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition AMHOOKS : Z := AddrAU.d__ZN11__sanitizerL7MFHooksE.
Lemma run_malloc_hooks_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (lo : Z),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 32 ->
  mem_inv asegs m ->
  rw_cells asegs m AMHOOKS [C8 (Z_to_bv 64 0)] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF asegs RNG (fun ms' => exists a0' a2' m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1 a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom asegs)
      /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ stk asegs m' lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrAU.f__ZN11__sanitizer14RunMallocHooksEPvm) fc None m (seg_rom asegs)).
Proof.
  intros until lo. intros ST CEIL LO MI HK RIMG RSTK. unfold AMHOOKS in *.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
  word_range sp SPR.
  carve_frame 32%nat ST.
  do 5 step.                                   (* [comment removed for export] *)
  do 2 step.                                   (* [comment removed for export] *)
  step. step.                                  (* [comment removed for export] *)
  step. zstep. step. step. if_lit.            (* [comment removed for export] *)
  do 6 step.                                   (* [comment removed for export] *)
  release_frame FR ST (bv_unsigned sp). finish.
Qed.
End CANSEC1.
(* [comment removed for export] *)
