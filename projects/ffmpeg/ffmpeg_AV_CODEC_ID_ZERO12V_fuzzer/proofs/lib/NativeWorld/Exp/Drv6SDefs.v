From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CallK.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S2.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Mset1.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteB.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation free_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check native_image_ctx) (only parsing).
Local Notation free_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_hints native_image_ctx) (only parsing).
Local Notation mc6_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.mc6_check native_image_ctx) (only parsing).
Local Notation ms6_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.ms6_check native_image_ctx) (only parsing).
Local Notation pm6_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.pm6_check native_image_ctx) (only parsing).
Local Notation pm6_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.pm6_hints native_image_ctx) (only parsing).
Local Notation rn6_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.rn6_check native_image_ctx) (only parsing).
Local Notation rn6_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.rn6_hints native_image_ctx) (only parsing).
Local Notation run_stopsP := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.run_stopsP native_image_ctx) (only parsing).
Local Notation wpost := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpost native_image_ctx) (only parsing).
Local Notation wr_checkb := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_checkb native_image_ctx) (only parsing).
(* The driver with symbolic allocation sizes (cert6 / drive6_ok): drive5_ok over Drv6's site handling.  The ghost
   heap gs keeps each block's size as a term; the checks get gbL, its lower bounds.  New cases:
   - C6Split0 z nz at a memcpy stop: split on a2 = 0;
   - C6Memcpy0 at a memcpy stop whose a2 is 0 (by rng6): the call writes nothing (Drv6S2.src0_memcpy0_site). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YK14 YO0i YO0f YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d FStep YN3v YL0c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX CallF.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import CallK AvSite PmPre AlPre PmSiteB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import AlgnB FoldBytes.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ResB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Drv2Defs DrvRDefs Mset1 Drv5Defs Drv6Defs Drv6S2.
Import ListNotations.
Open Scope Z_scope.

Inductive cert6 :=
| C6Leaf
| C6Branch (t f : cert6)
| C6Pm (some : cert6)
| C6Free (rest : cert6)
| C6FreeNull (rest : cert6)
| C6ReallocNull (some : cert6)
| C6Memset (rest : cert6)
| C6Memcpy (rest : cert6)
| C6Split0 (z nz : cert6)
| C6Memcpy0 (rest : cert6).

Definition is_zero_rng (r : option (Z * Z)) : bool := match r with Some (l, h) => (l =? 0) && (h =? 0) | None => false end.
Definition mc0_state (ss : sstate) (ra : Z) (k : nat) : sstate :=
mkSST ra (sr_sets (ss_regs ss) (junk_upd k memcpy_clob)) (ss_fregs ss) (ss_mem ss) None (ss_facts ss).
Definition a2_zero (ss : sstate) (c : branch_cond) : sstate := add_cond ss (mkAC c (sr_get (ss_regs ss) 12) (SLit 0)).

Section d. Context {fx : FPState}.
Variable leaf_chk : nat -> list (nat * sv) -> sstate -> bool.
Variable thr : Z.
Variable N : Z.
Fixpoint drive6_ok (c : cert6) (ss0 : sstate) (k : nat) (gs : list (nat * sv)) : bool :=
let ss := coalesce_ss ss0 in
let '(s1, st) := run_stopsP FUEL (stop5 thr) ss in
let gb1 := gbL (ss_facts s1) gs in
wr_checkb (ss_facts ss) DKEEP (gbL (ss_facts ss) gs) (ss_mem ss) && anch_eqb (ss_facts ss) (ss_facts s1) &&
forallb (fun p => sv_atoms_lt k (snd p)) gs &&
match st, c with
| RS_stopped (SR_branch bc a b), C6Branch t f =>
  drive6_ok t (add_cond s1 (mkAC bc a b)) k gs && drive6_ok f (add_cond s1 (mkAC (neg_bc bc) a b)) k gs
| RS_running, C6Leaf => leaf_chk k gs s1
| RS_running, C6Pm cs =>
  match pm6_hints s1 k with
  | Some (pi, v, hi) => pm6_check N s1 pi v hi k gb1 &&
    drive6_ok cs (pm_some_state s1 pi k) (k + KSTEP) (((k + 17)%nat, v) :: gs)
  | None => false
  end
| RS_running, C6Free c' =>
  match free_hints s1 k with
  | Some fi => free_check s1 fi k gb1 && drive6_ok c' (free_state s1 fi k) (k + KSTEP) (drop_gs (fi_kb fi) gs)
  | None => false
  end
| RS_running, C6FreeNull c' => fnull_check s1 && drive6_ok c' (fnull_state s1) k gs
| RS_running, C6ReallocNull cs =>
  match rn6_hints s1 k with
  | Some (ri, v, hi) => rn6_check N s1 ri hi k gb1 &&
    drive6_ok cs (rn_state s1 ri k) (k + KSTEP) (((k + 4)%nat, v) :: gs)
  | None => false
  end
| RS_running, C6Memset c' =>
  match ms6_hints s1 gs with
  | Some m => let mi := ms6_mi s1 gs m in ms6_check s1 gs m k &&
    drive6_ok c' (wpost s1 (m_ra m) k memset_clob gb1 (mi_nq mi) (mi_qsz mi) (ms_chunks s1 mi)) (k + KSTEP) gs
  | None => false
  end
| RS_running, C6Memcpy c' =>
  match mc6_hints s1 gs with
  | Some m => let ci := mc6_ci s1 m in mc6_check s1 gs m k &&
    drive6_ok c' (wpost s1 (c_ra m) k memcpy_clob gb1 (ci_nq ci) (ci_qsz ci) (mc_chunks s1 ci)) (k + KSTEP) gs
  | None => false
  end
| RS_running, C6Split0 z nz =>
  drive6_ok z (a2_zero s1 BC_EQ) k gs && drive6_ok nz (a2_zero s1 BC_NE) k gs
| RS_running, C6Memcpy0 c' =>
  match lit_of (sr_get (ss_regs s1) 1) with
  | Some ra => memcpy0_check s1 ra k && is_zero_rng (rng6 (ss_facts s1) (sr_get (ss_regs s1) 12)) &&
    regs_atoms_lt k (ss_fregs s1) && drive6_ok c' (mc0_state s1 ra k) (k + KSTEP) gs
  | None => false
  end
| _, _ => false
end.
End d.

Fixpoint cert6_allocs (c : cert6) : nat :=
match c with
| C6Leaf => 0
| C6Branch t f | C6Split0 t f => Nat.max (cert6_allocs t) (cert6_allocs f)
| C6Pm s | C6ReallocNull s => S (cert6_allocs s)
| C6Free c' | C6FreeNull c' | C6Memset c' | C6Memcpy c' | C6Memcpy0 c' => cert6_allocs c'
end.

End NativeWorldImage.
