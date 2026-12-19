(*         2026-11-02 (HNE-2 plain P5a, gzio; image-free): a ported line walk's run, from a gzio call's entry state, as
   the run gz_post (Gz/GzContracts) asks for. The line states its run with CatSim.msteps between PropExec.mkst states
   and gives the end register file by its reads; gzio wants Lib.Exec.msteps to `MS (mkR ra sp gp tp ..) ..` with the
   caller's ra / sp / gp / tp / s0-s11 back in place. From an mkR entry file the end file is mkR of its own reads
   (RegsFull.msteps_full), so the end state is that MS term, the kept registers read as the caller's. Also the return
   address: ret_pc ra is ra & -2. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require PropExec CatSim.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import MState Frame Exec.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzIL Require Import LnRun RegsFull.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Lemma ret_pc_land : forall w : word, ret_pc w = Z_to_bv 64 (Z.land (bv_unsigned w) (-2)).
Proof.
  intros w. unfold ret_pc. apply bv_eq. rewrite bv_and_unsigned, bv_not_unsigned, !Z_to_bv_unsigned.
  pose proof (bv_unsigned_in_range _ w) as Hw. unfold bv_modulus in Hw.
  change (bv_wrap 64 (Z.lnot (bv_wrap 64 1))) with (Z.ones 64 - 1)%Z.
  unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64)%Z with (2 ^ 64)%Z.
  apply Z.bits_inj'. intros i Hi.
  destruct (Z.ltb_spec0 i 64).
  - rewrite Z.mod_pow2_bits_low by lia. rewrite !Z.land_spec. f_equal. destruct (Z.eq_dec i 0).
    + subst i. reflexivity.
    + change (Z.ones 64 - 1)%Z with (Z.shiftl (Z.ones 63) 1). rewrite Z.shiftl_spec by lia.
      rewrite Z.ones_spec_low by lia. change (-2)%Z with (Z.lnot 1). rewrite Z.lnot_spec by lia.
      rewrite Z.bits_above_log2 by (cbn; lia). reflexivity.
  - rewrite Z.mod_pow2_bits_high by lia. rewrite Z.land_spec.
    rewrite (Z.bits_above_log2 (bv_unsigned w) i); [reflexivity | lia |].
    destruct (Z.eq_dec (bv_unsigned w) 0) as [E|E]; [rewrite E; cbn; lia|].
    apply Z.lt_le_trans with 64%Z; [|lia]. apply Z.log2_lt_pow2; lia.
Qed.

Section Run.
Variable segs : list Segment.

Lemma line_run_gz : forall (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pc pc' : word) (m m' rom : word -> option byte) (R' : bvmap 5 word),
  CatSim.msteps segs
    (@PropExec.mkst (PropExec.mkFP F fc)
       (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) pc m rom)
    (@PropExec.mkst (PropExec.mkFP F fc) R' pc' m' rom) ->
  reg_get R' 1 = ra -> reg_get R' 2 = sp -> reg_get R' 3 = gp -> reg_get R' 4 = tp ->
  reg_get R' 8 = s0 -> reg_get R' 9 = s1 ->
  reg_get R' 18 = s2 -> reg_get R' 19 = s3 -> reg_get R' 20 = s4 -> reg_get R' 21 = s5 -> reg_get R' 22 = s6 ->
  reg_get R' 23 = s7 -> reg_get R' 24 = s8 -> reg_get R' 25 = s9 -> reg_get R' 26 = s10 -> reg_get R' 27 = s11 ->
  Exec.msteps segs
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F pc fc None m rom)
    (MS (mkR ra sp gp tp (reg_get R' 5) (reg_get R' 6) (reg_get R' 7) s0 s1 (reg_get R' 10) (reg_get R' 11)
             (reg_get R' 12) (reg_get R' 13) (reg_get R' 14) (reg_get R' 15) (reg_get R' 16) (reg_get R' 17)
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (reg_get R' 28) (reg_get R' 29) (reg_get R' 30) (reg_get R' 31))
        F pc' fc None m' rom).
Proof.
  intros until R'. intros H E1 E2 E3 E4 E8 E9 E18 E19 E20 E21 E22 E23 E24 E25 E26 E27.
  pose proof (msteps_line_gz segs _ _ H) as H'. rewrite !mkst_MS in H'.
  pose proof (msteps_full segs _ _ H' (rfull_mkR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) as HF.
  cbn [ms_regs MS] in HF. unfold rfull, canon in HF. rewrite HF in H'.
  rewrite E1, E2, E3, E4, E8, E9, E18, E19, E20, E21, E22, E23, E24, E25, E26, E27 in H'. exact H'.
Qed.

End Run.
