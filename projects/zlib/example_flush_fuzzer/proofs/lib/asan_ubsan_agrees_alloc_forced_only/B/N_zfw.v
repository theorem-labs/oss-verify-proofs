(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA SysStep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_small R_m2s R_thread I_consts I_qck X_atexit D_kit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.

(* the byte loop 0x48098: lbu a4,0(a1); add a1,a1,1; or a3,a4,a3; bne a1,a2,0x48098 *)
Lemma zfw_loop : forall (k : nat) (c e : Z) (ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  e - c = Z.of_nat (S k) -> 0 <= c -> e < 2^64 ->
  (forall x, c <= x < e -> exists b, bytes_at bsegs m x [b]) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (a3' a4' : word),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 e) (Z_to_bv 64 e) a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 0x4827c) fc None m (seg_rom bsegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 c) (Z_to_bv 64 e) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x4826c) fc None m (seg_rom bsegs)).
Proof.
  induction k as [|k IH]; intros c e ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    Hk Hc He HB MI.
  - destruct (HB c ltac:(lia)) as (b & Hb). pose proof (ro_C1_of_bytes m c b Hb) as CB0.
    pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
    assert (EUc : bv_unsigned (Z_to_bv 64 c) = c) by (apply unsigned_lit; lia).
    assert (EUe : bv_unsigned (Z_to_bv 64 e) = e) by (apply unsigned_lit; lia).
    assert (EUc1 : bv_unsigned (Z_to_bv 64 (c + 1)) = c + 1) by (apply unsigned_lit; lia).
    do 3 lstep. lstep. if_false.
    apply evt_done. do 2 eexists. replace e with (c + 1) by lia. reflexivity.
  - destruct (HB c ltac:(lia)) as (b & Hb). pose proof (ro_C1_of_bytes m c b Hb) as CB0.
    pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
    assert (EUc : bv_unsigned (Z_to_bv 64 c) = c) by (apply unsigned_lit; lia).
    assert (EUe : bv_unsigned (Z_to_bv 64 e) = e) by (apply unsigned_lit; lia).
    assert (EUc1 : bv_unsigned (Z_to_bv 64 (c + 1)) = c + 1) by (apply unsigned_lit; lia).
    do 3 lstep. lstep. if_true.
    apply (IH (c + 1) e); [lia| lia| lia| intros x Hx; apply HB; lia| assumption].
Qed.

(* the epilogue 0x47fd4: add sp,sp,96; restore ra, s0 .. s5; add sp,sp,2032; ret *)
Lemma zfw_epi : forall (sp : Z) (ra gp tp t0 t1 t2 c0 c1 a0 a1 a2 a3 a4 a5 a6 a7 c2 c3 c4 c5 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 : word)
    F fc (m : mem) (lo : Z) junk,
  stk bsegs m lo (sp + -2128) -> 0x7fff7f800000 <= lo -> lo + 2304 <= sp -> sp < 2^47 ->
  rw_cells bsegs m (sp + -2128) [CB 2072 junk] ->
  rw_cells bsegs m (sp + -56) [C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  mem_inv bsegs m ->
  evt bsegs (fun ms' => (exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
                 ms' = MS (mkR ra (Z_to_bv 64 sp) gp tp t0' t1' t2' s0 s1 a0 a1' a2' a3' a4' a5' a6' a7'
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F (ret_pc ra) fc None m (seg_rom bsegs))
                 /\ stk bsegs m lo sp)
    (MS (mkR ra0 (Z_to_bv 64 (sp + -2128)) gp tp t0 t1 t2 c0 c1 a0 a1 a2 a3 a4 a5 a6 a7 c2 c3 c4 c5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x481a8) fc None m (seg_rom bsegs)).
Proof.
  intros until junk. intros ST LO0 LO UT FRb FRt MI.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  release_frame FRb ST (sp + -56).
  do 10 step.
  release_frame FRt ST sp.
  apply evt_done. split; [| exact ST]. do 14 eexists. reflexivity.
Qed.

Section WithRIP.
Hypothesis RIP : rip_stmt.

Definition zfw_post (ra gp tp s0 s1 a0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (sp lo : Z) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists (m' : mem),
    (exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       ms' = MS (mkR ra (Z_to_bv 64 sp) gp tp t0' t1' t2' s0 s1 a0 a1' a2' a3' a4' a5' a6' a7'
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F (ret_pc ra) fc None m' (seg_rom bsegs))
    /\ munch [(sp - 2208, sp - 2128)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo sp.

Lemma zfw_post_epi : forall (sp : Z) (ra gp tp t0 t1 t2 c0 c1 a0 a1 a2 a3 a4 a5 a6 a7 c2 c3 c4 c5 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 : word)
    F fc (m0 m : mem) (lo : Z) junk,
  stk bsegs m lo (sp + -2128) -> 0x7fff7f800000 <= lo -> lo + 2304 <= sp -> sp < 2^47 ->
  rw_cells bsegs m (sp + -2128) [CB 2072 junk] ->
  rw_cells bsegs m (sp + -56) [C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  mem_inv bsegs m -> munch [(sp - 2208, sp - 2128)] m0 m -> wmono bsegs m0 m ->
  evt bsegs (zfw_post ra gp tp s0 s1 a0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc sp lo m0)
    (MS (mkR ra0 (Z_to_bv 64 (sp + -2128)) gp tp t0 t1 t2 c0 c1 a0 a1 a2 a3 a4 a5 a6 a7 c2 c3 c4 c5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x481a8) fc None m (seg_rom bsegs)).
Proof.
  intros until junk. intros ST LO0 LO UT FRb FRt MI MU WM.
  eapply evt_mono; [exact (zfw_epi sp ra gp tp t0 t1 t2 c0 c1 a0 a1 a2 a3 a4 a5 a6 a7 c2 c3 c4 c5 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 ra0 F fc m lo junk ST LO0 LO UT FRb FRt MI)|].
  intros ms' (RS & ST'). exists m. split; [exact RS|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact ST'].
Qed.

(* 0x480b0: mv s5,a0; mv a0,s2; mv a1,s1; jal __asan_region_is_poisoned; beqz a0,0x48180; 0x48180: mv a0,s5; j 0x47fd4 *)
Lemma zfw_rip : forall (sp sa len : Z) (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s0 s1 s2 s3 s4 s5 c3 c4 c5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 : word)
    F fc (m : mem) (lo : Z) junk,
  stk bsegs m lo (sp + -2128) -> 0x7fff7f800000 <= lo -> lo + 2304 <= sp -> sp < 2^47 ->
  0 <= sa -> 1 <= len -> sa + len < 2^63 ->
  acc bsegs m sa len -> rng_ok sa len -> m2s_cells m ->
  rw_cells bsegs m (sp + -2128) [CB 2072 junk] ->
  rw_cells bsegs m (sp + -56) [C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  mem_inv bsegs m ->
  evt bsegs (zfw_post ra gp tp s0 s1 a0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc sp lo m)
    (MS (mkR ra0 (Z_to_bv 64 (sp + -2128)) gp tp t0 t1 t2 (Z_to_bv 64 sp) (Z_to_bv 64 len) a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 sa) c3 c4 c5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x48284) fc None m (seg_rom bsegs)).
Proof using RIP.
  intros until junk. intros ST LO0 LO UT SA0 LEN1 SAH AC RO M2S FRb FRt MI.
  pose proof (munch_refl [(sp - 2208, sp - 2128)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EUsp : bv_unsigned (Z_to_bv 64 (sp + -2128)) = sp + -2128) by (apply unsigned_lit; lia).
  destruct (RO ltac:(lia)) as (RIM & N40).
  do 4 lstep.
  pose proof RIP as RIPs. unfold rip_stmt in RIPs.
  call RIPs; [reflexivity| reflexivity| exact AC| lia| exact RIM| exact M2S| rewrite EUsp; exact ST| lia
             | unfold kHighShadowEnd in *; lia| assumption|].
  lazymatch goal with H : stk bsegs _ lo (bv_unsigned (Z_to_bv 64 _)) |- _ => rewrite EUsp in H; rename H into ST1 end.
  lstep. if_true. lstep. lstep.
  eapply zfw_post_epi; [exact ST1| exact LO0| exact LO| exact UT| eassumption| eassumption| assumption| eassumption| eassumption].
Qed.

(* from the return of the real fwrite (0x47f70; s5 = the TryAsanInitFromRtl result 1, a0 = the count fwrite returned) *)
Lemma fwrite_walkC : forall (sp sa len errp : Z) (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (lo : Z) junk,
  stk bsegs m lo (sp + -2128) -> 0x7fff7f800000 <= lo -> lo + 2304 <= sp -> sp < 2^47 ->
  0 <= sa -> sa + len < 2^47 -> 1 <= len <= 64 -> 0 <= errp < 2^64 ->
  chk_ok m sa len -> m2s_cells m ->
  rw_cells bsegs m (sp + -2128) [CB 2072 junk] ->
  rw_cells bsegs m (sp + -56) [C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  mem_inv bsegs m ->
  evt bsegs (zfw_post ra gp tp s0 s1 (Z_to_bv 64 1) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc sp lo m)
    (MS (mkR (Z_to_bv 64 0x48144) (Z_to_bv 64 (sp + -2128)) gp tp t0 t1 t2 (Z_to_bv 64 sp) (Z_to_bv 64 len)
             (Z_to_bv 64 1) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 sa) (Z_to_bv 64 errp) (Z_to_bv 64 1) (Z_to_bv 64 1) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x48144) fc None m (seg_rom bsegs)).
Proof using RIP.
  intros until junk. intros ST LO0 LO UT SA0 SAH Hlen Herr (AC & QW & RO) M2S FRb FRt MI.
  pose proof M2S as (GOT & SHC & HM).
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(sp - 2208, sp - 2128)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EUl : bv_unsigned (Z_to_bv 64 len) = len) by (apply unsigned_lit; lia).
  assert (EUs : bv_unsigned (Z_to_bv 64 sa) = sa) by (apply unsigned_lit; lia).
  lstep. if_false.
  lstep. if_false.
  lstep. rewrite Z.mul_1_l.
  lstep. rewrite (lxor_ones64 sa) by lia.
  assert (EUns : bv_unsigned (Z_to_bv 64 (18446744073709551615 - sa)) = 18446744073709551615 - sa) by (apply unsigned_lit; lia).
  lstep. lstep. lstep. if_false.
  lstep. lstep. lstep.
  assert (C2 : bv_ltu (Z_to_bv 64 (-65)) (Z_to_bv 64 (len + -65)) = true)
    by (unfold bv_ltu; rewrite !unsigned_lit_wrap; apply Z.ltb_lt; Z.div_mod_to_equations; lia).
  rewrite C2; cbv iota beta delta [negb].
  destruct (QW ltac:(lia)) as (w1 & w2 & W1 & W2).
  do 11 lstep.
  unfold al8, shad, SHB in W1, W2.
  assert (E1 : Z.land ((SHB + sa ≫ 3) mod 18446744073709551616) 18446744073709551608 = 8 * ((sa / 8 + 2147450880) / 8)).
  { unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. rewrite Z.mod_small by (Z.div_mod_to_equations; lia).
    rewrite land_m8' by (Z.div_mod_to_equations; lia). f_equal. f_equal. lia. }
  assert (E2 : Z.land ((SHB + (sa + len + -1) ≫ 3) mod 18446744073709551616) 18446744073709551608
               = 8 * (((sa + len - 1) / 8 + 2147450880) / 8)).
  { unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. rewrite Z.mod_small by (Z.div_mod_to_equations; lia).
    rewrite land_m8' by (Z.div_mod_to_equations; lia). f_equal. f_equal. replace (sa + len - 1) with (sa + len + -1) by lia. lia. }
  rewrite E1, E2. clear E1 E2.
  lstep. lstep. lstep. lstep.
  if_cases K.
  - (* 0x4807c: the byte check over the shadow bytes *)
    rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold SHB.
    replace (2147450880 + sa / 8) with (sa / 8 + 2147450880) by lia.
    replace (2147450880 + (sa + len + -1) / 8) with ((sa + len - 1) / 8 + 2147450880)
      by (replace (sa + len - 1) with (sa + len + -1) by lia; lia).
    pose proof (acc_shadow_bytes m sa len AC ltac:(lia) SA0) as SB. unfold shad, SHB in SB.
    destruct (SB ((sa + len - 1) / 8 + 2147450880)) as (bl & BL); [Z.div_mod_to_equations; lia|].
    pose proof (ro_C1_of_bytes _ _ _ BL) as CL.
    do 6 lstep. lstep.
    if_cases K2.
    + lstep. lstep. if_cases K3.
      * eapply zfw_post_epi; [exact ST| exact LO0| exact LO| exact UT| eassumption| eassumption| assumption| exact MU| exact WM].
      * apply (zfw_rip sp sa len) with (junk := junk); try assumption; lia.
    + zify_cond K2.
      eapply evt_cut.
      { eapply (zfw_loop (Z.to_nat ((sa + len - 1) / 8 + 2147450880 - (sa / 8 + 2147450880) - 1))).
        - rewrite Nat2Z.inj_succ, Z2Nat.id by (Z.div_mod_to_equations; lia). lia.
        - Z.div_mod_to_equations; lia.
        - Z.div_mod_to_equations; lia.
        - intros x Hx. apply SB. Z.div_mod_to_equations; lia.
        - assumption. }
      intros ms' (a3' & a4' & ->).
      lstep. lstep. if_cases K3.
      * eapply zfw_post_epi; [exact ST| exact LO0| exact LO| exact UT| eassumption| eassumption| assumption| exact MU| exact WM].
      * apply (zfw_rip sp sa len) with (junk := junk); try assumption; lia.
  - (* 0x47fd4: both quick-check words zero *)
    eapply zfw_post_epi; [exact ST| exact LO0| exact LO| exact UT| eassumption| eassumption| assumption| exact MU| exact WM].
Qed.

End WithRIP.
