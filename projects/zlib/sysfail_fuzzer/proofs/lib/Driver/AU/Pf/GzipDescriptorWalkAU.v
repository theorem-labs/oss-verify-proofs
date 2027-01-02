(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Port Require Import RehostTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
#[local] Notation mem := (word -> option byte) (only parsing).

Definition GZDOPEN_R : Z := (addr! AddrAUS.f_gzdopen).
Definition PC_GZD_MRET : Z := (addr! (AddrAUS.f_gzdopen + 0x28)).
Definition PC_GZD_SRET : Z := (addr! (AddrAUS.f_gzdopen + 0x44)).
Definition PC_GZD_ORET : Z := (addr! (AddrAUS.f_gzdopen + 0x54)).
Definition PC_GZD_FRET : Z := (addr! (AddrAUS.f_gzdopen + 0x60)).
Definition GZD_FMT : Z := (addr! 0x26200).
Definition GZD_TMALLOC : Z := (addr! AddrAUS.f_tramp_malloc).
Definition GZD_SNPRINTF : Z := (addr! AddrAUS.f___wrap_snprintf).
Definition GZD_GZOPEN : Z := (addr! AddrAUS.f_gz_open).
Definition GZD_FREE : Z := (addr! AddrAUS.f___wrap_free).
Definition PC_GZD_NULL : Z := (addr! (AddrAUS.f_gzdopen + 0x7c)).

 
Definition gzd_frame (m : mem) (sp ra s0 s1 s2 : word) : Prop :=
  rw_cells DAUSImg.psegsAUS m (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra].

Section Dopen.
Variable R : footprint.
Hypothesis image : rng R AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo).
Variable lo : Z.
Hypothesis Hlo : AddrAUS.img_hi <= lo.

 
Lemma gzd_entry_pos : forall
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk DAUSImg.psegsAUS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2^63 ->
  mem_inv DAUSImg.psegsAUS m -> bv_unsigned a0 < 2^63 ->
  rng R (bv_unsigned sp-32) 32 ->
  evtF DAUSImg.psegsAUS R (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
               ms' = MS (mkR (wz PC_GZD_MRET) (wz (bv_unsigned sp + -32)) gp tp t0' t1' t2' a1 a0 (wz 19)
                            a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                        F (wz GZD_TMALLOC) fc None m' (seg_rom DAUSImg.psegsAUS)
               /\ gzd_frame m' sp ra s0 s1 s2 /\ stk DAUSImg.psegsAUS m' lo (bv_unsigned sp + -32)
               /\ Frame.munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m' /\ Frame.wmono DAUSImg.psegsAUS m m'
               /\ mem_inv DAUSImg.psegsAUS m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZDOPEN_R) fc None m (seg_rom DAUSImg.psegsAUS)).
Proof using Hlo image.
  intros until m. intros STK LO1 SP63 MI A0 stack_range.
  pose proof (Frame.munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (Frame.wmono_refl DAUSImg.psegsAUS m) as WM.
  unfold GZDOPEN_R, PC_GZD_MRET, GZD_TMALLOC. carve_frame 32%nat STK.
  do 6 zstep. brF_f B.
  do 4 zstep.
  apply evtF_done. do 15 eexists. split; [reflexivity|].
  split; [unfold gzd_frame; replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) by lia; exact FR|].
  split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

 
Definition gzd_ret (r : word) (W : list (Z * Z)) (m : mem)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 r a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom DAUSImg.psegsAUS)
    /\ Frame.munch W m m' /\ Frame.wmono DAUSImg.psegsAUS m m' /\ mem_inv DAUSImg.psegsAUS m'
    /\ stk DAUSImg.psegsAUS m' lo (bv_unsigned sp).

 
Lemma gzd_null_exit : forall
    (ra' ra sp gp tp t0 t1 t2 s0 s1 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2 s2' s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gzd_frame m sp ra s0 s1 s2 -> stk DAUSImg.psegsAUS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 32 ->
  bv_unsigned sp < 2^63 -> mem_inv DAUSImg.psegsAUS m ->
  rng R (bv_unsigned sp-32) 32 ->
  evtF DAUSImg.psegsAUS R (gzd_ret (wz 0) [] m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc)
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7
             s2' s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GZD_NULL) fc None m (seg_rom DAUSImg.psegsAUS)).
Proof using Hlo image.
  intros until m. intros FR STK LO1 SP63 MI stack_range. unfold gzd_frame in FR.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in FR by lia.
  pose proof (Frame.munch_refl [] m) as MU. pose proof (Frame.wmono_refl DAUSImg.psegsAUS m) as WM.
  unfold PC_GZD_NULL.
  do 6 zstep. release_frame FR STK (bv_unsigned sp). zstep.
  apply evtF_done. unfold gzd_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STK].
Qed.

 
Lemma gzd_entry_neg : forall
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk DAUSImg.psegsAUS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2^63 ->
  mem_inv DAUSImg.psegsAUS m -> 2^63 <= bv_unsigned a0 ->
  rng R (bv_unsigned sp-32) 32 ->
  evtF DAUSImg.psegsAUS R (gzd_ret (wz 0) [(bv_unsigned sp - 32, bv_unsigned sp)] m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
                        s11 F fc)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZDOPEN_R) fc None m (seg_rom DAUSImg.psegsAUS)).
Proof using Hlo image.
  intros until m. intros STK LO1 SP63 MI A0 stack_range.
  pose proof (Frame.munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (Frame.wmono_refl DAUSImg.psegsAUS m) as WM.
  unfold GZDOPEN_R. carve_frame 32%nat STK.
  do 6 zstep. try brF_t B.
  do 6 zstep. release_frame FR STK (bv_unsigned sp). zstep.
  apply evtF_done. unfold gzd_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STK].
Qed.

 
Lemma gzd_mret_null : forall
    (ra' ra sp gp tp t0 t1 t2 s0 s1 s0' s1' a1 a2 a3 a4 a5 a6 a7 s2 s2' s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gzd_frame m sp ra s0 s1 s2 -> stk DAUSImg.psegsAUS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 32 ->
  bv_unsigned sp < 2^63 -> mem_inv DAUSImg.psegsAUS m ->
  rng R (bv_unsigned sp-32) 32 ->
  evtF DAUSImg.psegsAUS R (gzd_ret (wz 0) [] m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc)
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0' s1' (wz 0) a1 a2 a3 a4 a5 a6 a7
             s2' s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GZD_MRET) fc None m (seg_rom DAUSImg.psegsAUS)).
Proof using Hlo image.
  intros until m. intros FR STK LO1 SP63 MI stack_range. pose proof FR as FR0. unfold gzd_frame in FR.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in FR by lia.
  pose proof (Frame.munch_refl [] m) as MU. pose proof (Frame.wmono_refl DAUSImg.psegsAUS m) as WM.
  unfold PC_GZD_MRET.
  zstep. try brF_t B.
  do 6 zstep. release_frame FR STK (bv_unsigned sp). zstep.
  apply evtF_done. unfold gzd_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STK].
Qed.

 
Lemma gzd_mret_ok : forall
    (ra' sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  bv_unsigned a0 <> 0 ->
  evtF DAUSImg.psegsAUS R (fun ms' => exists (t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' : word),
               ms' = MS (mkR (wz PC_GZD_SRET) (wz (bv_unsigned sp + -32)) gp tp t0' t1' t2' s0 s1 a0 (wz 19) (wz GZD_FMT) s1
                            a4' a5' a6' a7' a0 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                        F (wz GZD_SNPRINTF) fc None m (seg_rom DAUSImg.psegsAUS))
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GZD_MRET) fc None m (seg_rom DAUSImg.psegsAUS)).
Proof.
  intros until m. intros A0.
  unfold PC_GZD_MRET, PC_GZD_SRET, GZD_FMT, GZD_SNPRINTF.
  zstep. brF_f B.
  do 6 zstep.
  apply evtF_done. do 11 eexists. reflexivity.
Qed.

 
Lemma gzd_sret : forall
    (ra' sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  evtF DAUSImg.psegsAUS R (fun ms' => exists (t0' t1' t2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
               ms' = MS (mkR (wz PC_GZD_ORET) (wz (bv_unsigned sp + -32)) gp tp t0' t1' t2' s0 s1 s2 s1 s0
                            a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                        F (wz GZD_GZOPEN) fc None m (seg_rom DAUSImg.psegsAUS))
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GZD_SRET) fc None m (seg_rom DAUSImg.psegsAUS)).
Proof.
  intros until m.
  unfold PC_GZD_SRET, PC_GZD_ORET, GZD_GZOPEN.
  do 4 zstep.
  apply evtF_done. do 12 eexists. reflexivity.
Qed.

 
Lemma gzd_oret : forall
    (ra' sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  evtF DAUSImg.psegsAUS R (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
               ms' = MS (mkR (wz PC_GZD_FRET) (wz (bv_unsigned sp + -32)) gp tp t0' t1' t2' a0 s1 s2
                            a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                        F (wz GZD_FREE) fc None m (seg_rom DAUSImg.psegsAUS))
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GZD_ORET) fc None m (seg_rom DAUSImg.psegsAUS)).
Proof.
  intros until m.
  unfold PC_GZD_ORET, PC_GZD_FRET, GZD_FREE.
  do 3 zstep.
  apply evtF_done. do 14 eexists. reflexivity.
Qed.

 
Lemma gzd_fret : forall
    (ra' ra sp gp tp t0 t1 t2 s0 s1 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2 s2' s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  gzd_frame m sp ra s0 s1 s2 -> stk DAUSImg.psegsAUS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 32 ->
  bv_unsigned sp < 2^63 -> mem_inv DAUSImg.psegsAUS m ->
  rng R (bv_unsigned sp-32) 32 ->
  evtF DAUSImg.psegsAUS R (gzd_ret s0' [] m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc)
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7
             s2' s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GZD_FRET) fc None m (seg_rom DAUSImg.psegsAUS)).
Proof using Hlo image.
  intros until m. intros FR STK LO1 SP63 MI stack_range. unfold gzd_frame in FR.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in FR by lia.
  pose proof (Frame.munch_refl [] m) as MU. pose proof (Frame.wmono_refl DAUSImg.psegsAUS m) as WM.
  unfold PC_GZD_FRET.
  do 6 zstep. release_frame FR STK (bv_unsigned sp). zstep.
  apply evtF_done. unfold gzd_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STK].
Qed.
End Dopen.
