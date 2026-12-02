(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Pf Require AU_A20_walk2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation pc off := (wz (addr! (AddrAS.f_dsl_step+off))).
Definition native_return := pc 0x46b0.
Definition note_return := pc 0x4710.
Section Walk.
Context {rc:runConstT} (R:footprint) (Q:machine_state->Prop).
Variables (m:mem) (fr:bvmap 5 word) (fc:bv 32).
Variables sp vm pv sh_in sh_out wbbyte size count code flush used left : Z.
Variables (gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4_other s8_other s9_other s10_other s11_other
           t3 t4 t5 t6 : word).
Let machine link arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 s4 s5 s8 s9 s10 s11 :=
  mkR link (wz sp) gp tp t0 t1 t2 s0 (wz sp) arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7
      s2 s3 s4 s5 (wz pv) (wz (pv+32)) s8 s9 s10 s11 t3 t4 t5 t6.
Definition at_note mx :=
  MS (machine note_return (wz vm) (wz AddrAS.d___str__63) (wz (wbbyte-64))
    (wz flush) (wz size) (wz count) (wz code) (wz left) (wz vm) (wz count) (wz flush) (wz used) (wz code) s11_other)
    fr (wz AddrAS.f_dsl_note) fc None mx (seg_rom psegsAS).
Definition at_return :=
  MS (machine native_return (wz code) a1 a2 a3 a4 a5 a6 a7 (wz vm) (wz count) (wz flush) (wz sh_in) (wz sh_out) s11_other)
    fr native_return fc None m (seg_rom psegsAS).
Definition writes : list (Z*Z) := [(sp+32,sp+40);(sp+48,sp+56)].
Lemma to_note :
  0<=wbbyte<256 -> 0<=left<=8196 -> 0<=used<=count -> count<=16384 ->
  0<=sp -> sp+120<=2^64 -> 0<=pv -> pv+112<=sp ->
  0<=sh_in<sp -> 0<=sh_out<sp ->
  forall (old_out old_in:word), rw_cells psegsAS m (sp+32) [C8 old_out] -> rw_cells psegsAS m (sp+48) [C8 old_in] ->
  mem_inv psegsAS m -> rng R sp 120 -> rng R pv 112 -> rng R sh_in 1 -> rng R sh_out 1 ->
  rw_cells psegsAS m (pv+8) [C4 (wz left)] -> rw_cells psegsAS m (pv+32) [C4 (wz (count-used))] ->
  rw_cells psegsAS m (sp+112) [C1 (Z_to_bv 8 wbbyte)] ->
  rw_cells psegsAS m (sp+24) [C8 (wz size)] ->
  rw_cells psegsAS m sh_in [C1 (Z_to_bv 8 0)] -> rw_cells psegsAS m sh_out [C1 (Z_to_bv 8 0)] ->
  (forall mx, munch writes m mx -> wmono psegsAS m mx -> mem_inv psegsAS mx ->
     rw_cells psegsAS mx (sp+32) [C8 (wz sh_out)] -> rw_cells psegsAS mx (sp+48) [C8 (wz sh_in)] -> evtFA psegsAS R Q (at_note mx)) ->
  evtFA psegsAS R Q at_return.
Proof.
  intros byte_range left_range used_range capacity stack_lo stack_hi stream_lo stream_hi in_bound out_bound
    old_out old_in raw_out raw_in inv stack_range stream_range in_range out_range input_cell output_cell handle length in_shadow out_shadow next.
  pose proof (munch_refl writes m) as changed. pose proof (wmono_refl psegsAS m) as writable.
  unfold at_return,at_note,native_return,note_return,machine,writes in *.
  do 4 zstep. try brF_t cond. do 5 zstep. try brF_t cond2. do 13 zstep.
  change 18446744073709551615 with (Z.ones 64). change 4294967295 with (Z.ones 32).
  rewrite !Z.land_ones by lia.
  rewrite ?(AU_A20_walk2.zx32_small20 left), ?(AU_A20_walk2.produced20 count (count-used)),
    ?(swrap32_id (count-(count-used))), ?(Z.mod_small (count-(count-used)) (2^64)),
    ?(AU_A20_walk2.u8_unsigned20 wbbyte) by lia.
  replace (count-(count-used)) with used by lia. eapply next; eassumption.
Qed.
End Walk.
