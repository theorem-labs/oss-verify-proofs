(*                             AU relabel (claim                 , helper of owner          ;                                               )
   of the placed DUA r2 text                                md5                                 
   by                                         (          6fb43bf41f4e17fd2b14198202cb63e1): module paths D17b.DUA.Tr2 -> D17b.DUAU.Tr2,
   AddrA -> AddrAU by name; no statement change beyond paths / names. REVIEW decisions: none (              printed no REVIEW line).
   The DUA text's own header follows. *)
(*                        (                   ,                C3; api r2         , ASan pin         , lps         ):
   D17b/DUA/Tr2/AsanW/F_afree_s.v =           's relabel_a1 + repath_a1 of the 11-15         D17b/AsanW/F_afree_s.v (0 replay
   lines): its one literal is AddrAU.f__ZN11__sanitizer12RunFreeHooksEPv; ONE proof change: the hook cell's address AQConst.AFHOOK
   (r2: MFHooks + 0x8, a sum where 11-15 had one literal) is evaluated by vm_compute before the walk, so the load tactic matches
   it. Same names, same statement. *)
(* reloc14 0f259d794614309487683c1310361207 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (dslasan) *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg AProto ABase AQConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKit AKit2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
Lemma run_free_hooks_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (lo : Z),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 32 ->
  mem_inv asegs m ->
  rw_cells asegs m AFHOOK [C8 (Z_to_bv 64 0)] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF asegs RNG (fun ms' => exists m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom asegs)
      /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ stk asegs m' lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrAU.f__ZN11__sanitizer12RunFreeHooksEPv) fc None m (seg_rom asegs)).
Proof.
  intros until lo. intros ST CEIL LO MI HK RIMG RSTK.
  (*             r2: AQConst.AFHOOK is now MFHooks + 0x8 (a sum), not one literal: evaluate it so the hook load finds HK's cell *)
  let v := eval vm_compute in AFHOOK in change AFHOOK with v in HK.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
  word_range sp SPR.
  carve_frame 32%nat ST.
  do 4 step.                                   (* [comment removed for export] *)
  step.                                        (* [comment removed for export] *)
  step. step. step.                            (* [comment removed for export] *)
  step. if_lit.                                (* [comment removed for export] *)
  step. step. step.                            (* [comment removed for export] *)
  step. zstep. step. step. if_lit.            (* [comment removed for export] *)
  step.                                        (* [comment removed for export] *)
  do 5 step.                                   (* [comment removed for export] *)
  release_frame FR ST (bv_unsigned sp). finish.
Qed.
End CANSEC1.
