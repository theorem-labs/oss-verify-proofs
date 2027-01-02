(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): W5B/GzA/I_readHw2.v from W5A/GzA/I_readHw2.v, stage md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* w5a-carry (            ): GzA/I_readHw2.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta d14bac600f0785d3eab46789df1fddac *)
(* gzio_fuzzer's ASan image: __interceptor_read after a read of r >= 1 bytes into a buffer anywhere in client
   memory: the WRITE_RANGE check over [buf, buf + r) and the return (              ,           ;        P2b).
   The check is walked in full, as A/I_strlenw walks strlen's: for r <= 64 the quick check over two shadow words,
   then on a nonzero word the byte-exact check, then __asan_region_is_poisoned (rip_stmt) on a nonzero result;
   for r > 64 __asan_region_is_poisoned at once. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Nodes Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim Asan.Spec.Canon
  ubsan_halts.Spec.Stdio ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_small.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_thread.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_consts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_qck.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.

(* the byte-exact check's loop over the shadow bytes [c, e): OR-ing each into a3 *)
Lemma read_loop_h : forall (k : nat) (c e : Z) (ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  e - c = Z.of_nat (S k) -> 0 <= c -> e < 2^64 ->
  (forall x, c <= x < e -> exists b, bytes_at asegs m x [b]) -> mem_inv asegs m ->
  evt asegs (fun ms' => exists (a3' a4' : word),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 e) (Z_to_bv 64 e) a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 (symaddr (Symbols.AsanUbsan.s____interceptor_read + 0x224))) fc None m (seg_rom asegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 c) (Z_to_bv 64 e) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (symaddr (Symbols.AsanUbsan.s____interceptor_read + 0x214))) fc None m (seg_rom asegs)).
Proof.
  induction k as [|k IH]; intros c e ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    Hk Hc He HB MI.
  - destruct (HB c ltac:(lia)) as (b & Hb). pose proof (ro_C1_of_bytes m c b Hb) as CB0.
    pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
    assert (EUc : bv_unsigned (Z_to_bv 64 c) = c) by (apply unsigned_lit; lia).
    assert (EUe : bv_unsigned (Z_to_bv 64 e) = e) by (apply unsigned_lit; lia).
    assert (EUc1 : bv_unsigned (Z_to_bv 64 (c + 1)) = c + 1) by (apply unsigned_lit; lia).
    do 3 step. step. if_false.
    apply evt_done. do 2 eexists. replace e with (c + 1) by lia. reflexivity.
  - destruct (HB c ltac:(lia)) as (b & Hb). pose proof (ro_C1_of_bytes m c b Hb) as CB0.
    pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
    assert (EUc : bv_unsigned (Z_to_bv 64 c) = c) by (apply unsigned_lit; lia).
    assert (EUe : bv_unsigned (Z_to_bv 64 e) = e) by (apply unsigned_lit; lia).
    assert (EUc1 : bv_unsigned (Z_to_bv 64 (c + 1)) = c + 1) by (apply unsigned_lit; lia).
    do 3 step. step. if_true.
    apply (IH (c + 1) e); [lia| lia| lia| intros x Hx; apply HB; lia| assumption].
Qed.

Section ReadB.
Hypothesis RIP : rip_stmt.

Definition read_ret_post (sp r lo : Z) (ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (m : mem) : machine_state -> Prop :=
  fun ms' => exists (m' : mem),
    (exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       ms' = MS (mkR ra (Z_to_bv 64 sp) gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 r) a1' a2' a3' a4' a5' a6' a7'
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F (ret_pc ra) fc None m' (seg_rom asegs))
    /\ munch [(sp + -2208, sp)] m m' /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo sp.

(* __asan_region_is_poisoned over [buf, buf + r), from the interceptor's slow path at        , then the return *)
Lemma read_rip_h : forall (sp buf r : Z) (ra' gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                              ra s0 s1 s2 s3 s4 : word)
    F fc (m : mem) (lo : Z) junk,
  stk asegs m lo (sp + -2128) -> 0x7fff7f800000 <= lo -> lo + 2304 <= sp -> sp < 2^47 ->
  0 < buf -> 1 <= r <= 2^40 -> buf + r <= 2^47 ->
  acc asegs m buf r -> region_in_mem buf r -> m2s_cells m ->
  rw_cells asegs m (sp + -2128) [CB 2080 junk] ->
  rw_cells asegs m (sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  mem_inv asegs m ->
  evt asegs (read_ret_post sp r lo ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (Z_to_bv 64 (sp + -2128)) gp tp t0 t1 t2 (Z_to_bv 64 sp) (Z_to_bv 64 buf) (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7
             s2' s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (symaddr (Symbols.AsanUbsan.s____interceptor_read + 0x14c))) fc None m (seg_rom asegs)).
Proof using RIP.
  intros until junk. intros ST LO0 LO UT Hb0 Hr Hbr AC RIM M2S FRb FRt MI.
  unfold read_ret_post. pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(sp + -2208, sp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EUs : bv_unsigned (Z_to_bv 64 (sp + -2128)) = sp + -2128) by (apply unsigned_lit; lia).
  do 4 step.
  call RIP.
  - reflexivity.
  - reflexivity.
  - exact AC.
  - lia.
  - exact RIM.
  - exact M2S.
  - rewrite EUs. exact ST.
  - rewrite EUs. lia.
  - unfold kHighShadowEnd. lia.
  - exact MI.
  - rewrite EUs in POST. rename POST into ST1.
    do 3 step. if_true.
    release_frame FRb ST1 (sp + -48).
    do 9 step.
    release_frame FRt ST1 sp.
    apply evt_done. eexists. split; [do 14 eexists; reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. exact ST1.
Qed.

Lemma read_walkB_pos_h : forall (sp fd buf count r : Z) (ra gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (lo : Z) junk junk1,
  stk asegs m lo (sp + -2144) -> 0x7fff7f800000 <= lo -> lo + 2304 <= sp -> sp < 2^47 -> 0 <= fd < 2^32 -> 0 <= count < 2^47 ->
  0 < buf -> 1 <= r <= 2^40 -> buf + r <= 2^47 ->
  chk_ok m buf r -> m2s_cells m ->
  rw_cells asegs m (sp + -2144) [CB 8 junk1; C8 (Z_to_bv 64 0x48654)] ->
  rw_cells asegs m (sp + -2128) [CB 2080 junk] ->
  rw_cells asegs m (sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  mem_inv asegs m ->
  evt asegs (read_ret_post sp r lo ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (Z_to_bv 64 0xbfa70) (Z_to_bv 64 (sp + -2144)) gp tp t0 t1 t2 (Z_to_bv 64 sp) (Z_to_bv 64 buf)
             (Z_to_bv 64 r) (Z_to_bv 64 buf) (Z_to_bv 64 count) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0)
             (Z_to_bv 64 0) (Z_to_bv 64 63) (Z_to_bv 64 count) (Z_to_bv 64 fd) (Z_to_bv 64 1) s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (Z_to_bv 64 0xbae30) fc None m (seg_rom asegs)).
Proof using RIP.
  intros until junk1. intros ST LO0 LO UT Hfd Hcnt Hb0 Hr Hbr (AC & QW & RO) M2S FRr FRb FRt MI.
  pose proof ST as (STa & STb & _).
  assert (EUr : bv_unsigned (Z_to_bv 64 r) = r) by (apply unsigned_lit; lia).
  assert (ESr : bv_signed (Z_to_bv 64 r) = r).
  { unfold bv_signed. rewrite EUr. apply bv_swrap_small. change (bv_half_modulus 64) with (2^63). lia. }
  assert (EUb : bv_unsigned (Z_to_bv 64 buf) = buf) by (apply unsigned_lit; lia).
  destruct (RO ltac:(lia)) as (RIM & R40).
  pose proof M2S as M2S'.
  do 4 step.
  do 3 step. if_true.
  step.
  step. if_false.
  step. if_false.
  step. rewrite ?EUb. rewrite (lxor_ones64 buf) by lia.
  assert (EUnb : bv_unsigned (Z_to_bv 64 (18446744073709551615 - buf)) = 18446744073709551615 - buf) by (apply unsigned_lit; lia).
  step. step. step. if_false.
  do 3 step.
  release_frame FRr ST (sp + -2128).
  destruct (Z_le_gt_dec r 64) as [SMALL|BIG].
  - (* r <= 64: the quick check *)
    assert (C2 : bv_ltu (Z_to_bv 64 (r + -65)) (Z_to_bv 64 (-64)) = false).
    { unfold bv_ltu. rewrite !unsigned_lit_wrap. apply Z.ltb_ge. Z.div_mod_to_equations. lia. }
    rewrite C2; cbv iota.
    destruct (QW ltac:(lia)) as (w1 & w2 & W1 & W2).
    destruct M2S as (GOT & SHC & HM).
    pose proof (munch_refl [(sp + -2208, sp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
    do 11 step.
    assert (EUe : bv_unsigned (Z_to_bv 64 (buf + r + -1)) = buf + r + -1) by (apply unsigned_lit; lia).
    rewrite ?EUb, ?EUe.
    assert (E1 : Z.land (bv_unsigned (Z_to_bv 64 (SHB + buf ≫ 3))) 18446744073709551608 = al8 (shad buf)).
    { rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold al8, shad, SHB.
      rewrite unsigned_lit by (Z.div_mod_to_equations; lia).
      rewrite land_m8' by (Z.div_mod_to_equations; lia). f_equal. f_equal. lia. }
    assert (E2 : Z.land (bv_unsigned (Z_to_bv 64 (SHB + (buf + r + -1) ≫ 3))) 18446744073709551608
                 = al8 (shad (buf + r - 1))).
    { rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold al8, shad, SHB.
      rewrite unsigned_lit by (Z.div_mod_to_equations; lia).
      rewrite land_m8' by (Z.div_mod_to_equations; lia). f_equal. f_equal. replace (buf + r - 1) with (buf + r + -1) by lia. lia. }
    rewrite E1, E2. clear E1 E2.
    step. step. step. step.
    if_cases K.
    + (* a shadow word is nonzero: the byte-exact check *)
      assert (EA1 : SHB + buf ≫ 3 = shad buf) by (rewrite Z.shiftr_div_pow2 by lia; unfold shad; lia).
      assert (EA2 : SHB + (buf + r + -1) ≫ 3 = shad (buf + r - 1)).
      { rewrite Z.shiftr_div_pow2 by lia. unfold shad. replace (buf + r - 1) with (buf + r + -1) by lia. change (2^3) with 8. lia. }
      rewrite ?EA1, ?EA2.
      pose proof (acc_shadow_bytes m buf r AC ltac:(lia) ltac:(lia)) as SB.
      destruct (SB (shad (buf + r - 1))) as (bl & BL); [unfold shad; Z.div_mod_to_equations; lia|].
      pose proof (ro_C1_of_bytes _ _ _ BL) as CL.
      assert (EUs1 : bv_unsigned (Z_to_bv 64 (shad buf)) = shad buf) by (apply unsigned_lit; unfold shad, SHB; Z.div_mod_to_equations; lia).
      assert (EUs2 : bv_unsigned (Z_to_bv 64 (shad (buf + r - 1))) = shad (buf + r - 1))
        by (apply unsigned_lit; unfold shad, SHB; Z.div_mod_to_equations; lia).
      do 6 step. step.
      if_cases K2.
      * (* no shadow byte before the last one *)
        step. step. if_cases K3.
        -- release_frame FRb ST (sp + -48).
           do 9 step.
           release_frame FRt ST sp.
           apply evt_done. unfold read_ret_post. eexists. split; [do 14 eexists; reflexivity|].
           split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
        -- step.
           eapply (read_rip_h sp buf r); try eassumption; lia.
      * zify_cond K2.
        rewrite ?EUs1, ?EUs2 in K2.
        rewrite !Z.mod_small in K2 by (unfold shad, SHB; Z.div_mod_to_equations; lia).
        eapply evt_cut.
        { eapply (read_loop_h (Z.to_nat (shad (buf + r - 1) - shad buf - 1))).
          - rewrite Nat2Z.inj_succ, Z2Nat.id by lia. lia.
          - unfold shad, SHB; Z.div_mod_to_equations; lia.
          - unfold shad, SHB; Z.div_mod_to_equations; lia.
          - intros x Hx. apply SB. lia.
          - assumption. }
        intros ms' (a3' & a4' & ->).
        step. step. if_cases K3.
        -- release_frame FRb ST (sp + -48).
           do 9 step.
           release_frame FRt ST sp.
           apply evt_done. unfold read_ret_post. eexists. split; [do 14 eexists; reflexivity|].
           split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
        -- step.
           eapply (read_rip_h sp buf r); try eassumption; lia.
    + (* both shadow words zero: return *)
      release_frame FRb ST (sp + -48).
      do 9 step.
      release_frame FRt ST sp.
      apply evt_done. unfold read_ret_post. eexists. split; [do 14 eexists; reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
  - (* r > 64: __asan_region_is_poisoned at once *)
    assert (C2 : bv_ltu (Z_to_bv 64 (r + -65)) (Z_to_bv 64 (-64)) = true).
    { unfold bv_ltu. rewrite !unsigned_lit_wrap. apply Z.ltb_lt. Z.div_mod_to_equations. lia. }
    rewrite C2; cbv iota.
    eapply (read_rip_h sp buf r); try eassumption; lia.
Qed.

End ReadB.
