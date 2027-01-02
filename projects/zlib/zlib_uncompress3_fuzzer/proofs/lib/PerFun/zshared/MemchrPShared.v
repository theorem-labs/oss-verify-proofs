(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: memchr_spec of F_memchr.v restated for any image and code address (1 function
   stepped by the shared step from code hypotheses; 2 per-build addresses as section variables with range facts), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_memchr.v (lines 16-333: its
   definitions, tactics and lemmas, memchr_spec among them), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; no address
   written out (the image's address range as section variables img_lo and img_hi, with the fact ZIMG that the image lies
   below ASan's low shadow); lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after
   its Requires); tlia likewise; Proof using lines that clear unused section variables on 22 section lemmas; closing
   theorem memchr_c_w (the contract over the family's symbol record). *)
(* Modified by Theorem Labs, 2026-12: 14 Local redefinitions of tactics from Stdlib's Zify and PreOmega and from
   asan_agrees_alloc_forced_only's Lib/Step.v and LibA/StepF.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is reworded; 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/zshared/MemchrPShared.v,
   SHA-256 a17a107afd8d639612e69154bd81a756b5037db0ed0a21d304aa66d34159bec8; the end of the image is a variable or a
   field, not a number; without its lists of instruction words, which have a file of their own; names of files that are
   joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: one item that nothing uses left out. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/MemchrPShared.v, SHA-256
   441ed23364d25b0454566e5d1c50c1592742c2e0c97893bcf171befb4c762f13; with the module paths of this target. *)
(* MemchrPShared.v (shared walk): the proofs hold for any image [segs] and base address [za] where the code hypothesis
   holds; zstep is the shared step. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ImgTop.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Bytes_data.
Import Bytes_data.Bytes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  StrFun.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More SymStepAndSymAcc
  SharedWalkSteps SymAmoAddAnd5More SymPlainAnd3More.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt SymStepAndSymAcc.SymStep
  SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymAmoAddAnd5More.SymPort SymPlainAnd3More.SymData SymStepAndSymAcc.SymAcc SymAmoAddAnd5More.SymStore.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require Import AsanS.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require memchr_c.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require C78_general MemchrPShared_general.
Local Ltac is_concrete_map R ::= is_concrete_map_of_tac R.
Local Ltac map_cbv_get ::= map_cbv_get_of_tac.
Local Ltac map_cbv_set ::= map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= mem_after_store_opt_of_tac.
Local Ltac solve_load ::= solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::= step_core_of_stepfast segs R F pc fc rv
  m ro.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= zstep_of_stepf.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require P9CodeAnd13More.
Export P9CodeAnd13More.MemchrPSharedCode.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac acc_hint ::= acc_zrg.
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact H | lia] end ].
Local Ltac StepFAndExecF.StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepFAndExecF.StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.
Import MemchrPShared_general.MemchrPShared.
Section ZPORT.
Variable segs : list Segment.
Variables img_lo img_hi : Z.
Variable za : Z.
Variable d_88 : Z.
Variable d_96 : Z.
Hypothesis ZCA : code_at segs za (fill za (memchr_items d_88 d_96)).
Hypothesis ZOK : items_okb za 0 (memchr_items d_88 d_96) = true.
Hypothesis ZRO_d_88 : ro_bytes_b segs d_88 (cbytes (C8 (Z_to_bv 64 0x101010101010100%Z))) = true.
Hypothesis ZRG_d_88 : (img_lo <= d_88 /\ d_88 + 0x1000 <= img_hi)%Z.
Hypothesis ZRO_d_96 : ro_bytes_b segs d_96 (cbytes (C8 (Z_to_bv 64 0x8080808080808080%Z))) = true.
Hypothesis ZRG_d_96 : (img_lo <= d_96 /\ d_96 + 0x1000 <= img_hi)%Z.
Hypothesis ZIMG : (0 <= img_lo /\ img_lo + (img_hi - img_lo) <= 0x7fff8000)%Z.
Local Ltac zport_use := let ZU := fresh "ZU" in pose proof (segs, za, d_88, d_96, ZCA, ZOK, ZRO_d_88, ZRG_d_88,
  ZRO_d_96, ZRG_d_96, ZIMG) as ZU; clear ZU.
Local Ltac zstep ::= pcnorm; sym_ro d_88 0x101010101010100%Z ZRO_d_88; sym_ro d_96 0x8080808080808080%Z ZRO_d_96; sstep8 ZCA ZOK.
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments memchr_items : simpl never.

Section CANSEC1. Context {rc : runConstT}.
Local Abbreviation le_val_xor_bcast := (MemchrPShared_general.MemchrPShared.le_val_xor_bcast img_lo img_hi d_88 d_96
  ZRG_d_88 ZRG_d_96 ZIMG).


Definition memchr_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a0 a1 a2 : word) (buf : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1
                 (Z_to_bv 64 (memchr_res (bv_unsigned a0) (bv_unsigned a1 mod 256) (bv_unsigned a2) buf))
                 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [] m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ bytes_at segs m' (bv_unsigned a0) buf.

Section Proofs.
  Variables (RNG : footprint) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (buf : list byte).
  Hypothesis MI : mem_inv segs m.
  Hypothesis BUF : bytes_at segs m (bv_unsigned a0) buf.
  Hypothesis OK : memchr_ok (bv_unsigned a0) (bv_unsigned a1 mod 256) (bv_unsigned a2) buf.
  Hypothesis RB : rng RNG (bv_unsigned a0) (Z.of_nat (length buf)).
  Hypothesis RIMG : rng RNG img_lo (img_hi - img_lo).
  Let MU : munch [] m m := munch_refl [] m.
  Let WM : wmono segs m m := wmono_refl segs m.

  Notation A := (bv_unsigned a0).
  Notation n := (bv_unsigned a2).
  Notation c := ((bv_unsigned a1) mod 256)%Z.
  Notation POST := (memchr_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 buf m).
  Notation ST pc x5 x10 x12 x13 x14 x15 x16 x17 :=
    (MS (mkR ra sp gp tp x5 t1 t2 s0 s1 x10 (Z_to_bv 64 c) x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None m (seg_rom segs)).
  Notation CMAGIC := 72340172838076672%Z.
  Notation HIGHS := 9259542123273814144%Z.
  Notation ONES := 72340172838076673%Z.

  Local Abbreviation NOB := (C78_general.MemchrPShared_2.NOB a1 buf).

  Local Abbreviation A_bound := (MemchrPShared_general.MemchrPShared_2.A_bound segs a0 a1 a2 m buf BUF).

  Local Abbreviation NOB_0 := (MemchrPShared_general.MemchrPShared_2.NOB_0 a1 buf).

  Local Abbreviation NOB_S := (MemchrPShared_general.MemchrPShared_2.NOB_S a1 buf).


  Local Abbreviation readable := (MemchrPShared_general.MemchrPShared_2.readable a0 a1 a2 buf OK).

  Local Abbreviation readable8 := (MemchrPShared_general.MemchrPShared_2.readable8 a0 a1 a2 buf OK).

  Local Abbreviation res_found := (MemchrPShared_general.MemchrPShared_2.res_found a0 a1 a2 buf).

  Local Abbreviation res_none := (MemchrPShared_general.MemchrPShared_2.res_none a0 a1 a2 buf).

  Lemma memchr_tail : forall (k : nat) (i : Z) (x5 x12 x14 x15 x16 x17 : word),
    Z.to_nat (n - i) = k -> (0 <= i < n)%Z -> NOB i ->
    evtF segs RNG POST (ST (za + 0xa0) x5 (Z_to_bv 64 (A + i)) x12 (Z_to_bv 64 (n - i)) x14 x15 x16 x17).
  Proof using segs img_lo img_hi za d_88 d_96 ZCA ZOK ZRO_d_88 ZRG_d_88 ZRO_d_96 ZRG_d_96 ZIMG RNG ra sp gp tp t1 t2 s0
    s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m buf MI BUF OK RB RIMG. ltac2:(PinC.pin_clear [@segs;
    @img_lo; @img_hi; @za; @d_88; @d_96; @ZCA; @ZOK; @ZRO_d_88; @ZRG_d_88; @ZRO_d_96; @ZRG_d_96; @ZIMG; @RNG; @ra; @sp;
    @gp; @tp; @t1; @t2; @s0; @s1; @a0; @a1; @a2; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @t3; @t4; @t5; @t6;
    @F; @fc; @m; @buf; @MI; @BUF; @OK; @RB; @RIMG]).
    induction k as [|k IH]; intros i x5 x12 x14 x15 x16 x17 Hk Hi HN; pose proof A_bound as AB; [lia|].
    destruct (readable i Hi HN) as [b Hn]. pose proof (nth_error_lt _ _ _ Hn).
    pose proof (u8ro_read segs m A buf i b _ BUF Hn ltac:(lia) eq_refl) as RD.
    zstep. zstep. if_cases K; zify_cond K.
    - zstep. rewrite <- (res_found i b Hi HN Hn K). finish.
    - zstep. zstep. zstep. if_cases K0; zify_cond K0.
      + replace (n - i + -1)%Z with (n - (i + 1))%Z by lia. replace (A + i + 1)%Z with (A + (i + 1))%Z by lia.
        apply (IH (i + 1)%Z); try lia. eapply NOB_S; eauto; lia.
      + zstep. zstep. rewrite <- res_none at 1. { finish. }
        replace n with (i + 1)%Z by lia. eapply NOB_S; eauto; lia.
  Qed.

  Lemma memchr_tail_entry : forall (i : Z) (x5 x13 x14 x15 x16 x17 : word),
    (0 <= i <= n)%Z -> NOB i ->
    evtF segs RNG POST (ST (za + 0x98) x5 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (n - i)) x13 x14 x15 x16 x17).
  Proof using segs img_lo img_hi za d_88 d_96 ZCA ZOK ZRO_d_88 ZRG_d_88 ZRO_d_96 ZRG_d_96 ZIMG RNG ra sp gp tp t1 t2 s0
    s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m buf MI BUF OK RB RIMG. ltac2:(PinC.pin_clear [@segs;
    @img_lo; @img_hi; @za; @d_88; @d_96; @ZCA; @ZOK; @ZRO_d_88; @ZRG_d_88; @ZRO_d_96; @ZRG_d_96; @ZIMG; @RNG; @ra; @sp;
    @gp; @tp; @t1; @t2; @s0; @s1; @a0; @a1; @a2; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @t3; @t4; @t5; @t6;
    @F; @fc; @m; @buf; @MI; @BUF; @OK; @RB; @RIMG]).
    intros i x5 x13 x14 x15 x16 x17 Hi HN; pose proof A_bound as AB.
    zstep. zstep. if_cases K; zify_cond K.
    - zstep. zstep. rewrite <- res_none at 1. { finish. } replace n with i by lia. exact HN.
    - apply (memchr_tail (Z.to_nat (n - i)) i); lia || assumption.
  Qed.

  Lemma memchr_words : forall (k : nat) (i : Z) (x5 x17 : word),
    Z.to_nat (n - i) = k -> (0 <= i)%Z -> (i + 8 <= n)%Z -> ((A + i) mod 8 = 0)%Z -> NOB i ->
    evtF segs RNG POST (ST (za + 0x74) x5 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (n - i)) (Z_to_bv 64 CMAGIC) (Z_to_bv 64 HIGHS)
                       (Z_to_bv 64 (c * ONES)) (Z_to_bv 64 7) x17).
  Proof using segs img_lo img_hi za d_88 d_96 ZCA ZOK ZRO_d_88 ZRG_d_88 ZRO_d_96 ZRG_d_96 ZIMG RNG ra sp gp tp t1 t2 s0
    s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m buf MI BUF OK RB RIMG. ltac2:(PinC.pin_clear [@segs;
    @img_lo; @img_hi; @za; @d_88; @d_96; @ZCA; @ZOK; @ZRO_d_88; @ZRG_d_88; @ZRO_d_96; @ZRG_d_96; @ZIMG; @RNG; @ra; @sp;
    @gp; @tp; @t1; @t2; @s0; @s1; @a0; @a1; @a2; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @t3; @t4; @t5; @t6;
    @F; @fc; @m; @buf; @MI; @BUF; @OK; @RB; @RIMG]).
    induction k as [k IH] using lt_wf_ind; intros i x5 x17 Hk Hi Hi8 Hal HN; pose proof A_bound as AB.
    pose proof (readable8 i Hi Hi8 Hal HN) as HW.
    pose proof (bytes_at_read segs m A buf i 8 BUF ltac:(lia) HW) as RD.
    set (chunk := firstn 8 (skipn (Z.to_nat i) buf)) in RD.
    assert (CL : length chunk = 8%nat). { subst chunk. rewrite firstn_length, skipn_length. lia. }
    pose proof (le_val_range _ (bytes_ok_map chunk)) as WR. rewrite length_map, CL in WR.
    change (256 ^ Z.of_nat 8)%Z with (2^64)%Z in WR.
    pose proof (le_val_range _ (bytes_ok_xor _ c (bytes_ok_map chunk) ltac:(lia))) as XR. rewrite !length_map, CL in XR.
    change (256 ^ Z.of_nat 8)%Z with (2^64)%Z in XR.
    do 6 zstep.
    rewrite (load8_le_val chunk CL).
    replace (Z.lxor (le_val (map bv_unsigned chunk)) (c * ONES)) with (le_val (map (fun b => Z.lxor b c) (map bv_unsigned chunk))).
    2:{ change ONES with ONES64b. rewrite <- ones_8, <- CL, <- (length_map bv_unsigned). symmetry. apply le_val_xor_bcast; [apply bytes_ok_map| lia]. }
    if_cases K; zify_cond K.
    -
      clear K. destruct (readable i ltac:(lia) HN) as [b Hn].
      pose proof (u8ro_read segs m A buf i b _ BUF Hn ltac:(lia) eq_refl) as RD1.
      zstep. zstep. zstep. if_cases Kb; zify_cond Kb.
      + zstep. zstep. zstep. if_cases Kz; zify_cond Kz; [|exfalso; lia].
        replace (n - i + -1)%Z with (n - (i + 1))%Z by lia. replace (A + i + 1)%Z with (A + (i + 1))%Z by lia.
        apply (memchr_tail (Z.to_nat (n - (i + 1))) (i + 1)); try lia. eapply NOB_S; eauto; lia.
      + zstep. zstep. rewrite <- (res_found i b ltac:(lia) HN Hn Kb). finish.
    - apply (haszero64_clang _ (bytes_ok_xor _ c (bytes_ok_map chunk) ltac:(lia)) ltac:(rewrite !length_map; exact CL)) in K.
      rewrite In0_xor in K.
      assert (HN8 : NOB (i + 8)).
      { intros j b Hj Hn. destruct (Nat.lt_ge_cases j (Z.to_nat i)) as [Hlt|Hge]. { exact (HN _ _ Hlt Hn). }
        intros Hb. apply K. rewrite <- Hb. apply in_map. subst chunk.
        apply nth_error_In with (n := (j - Z.to_nat i)%nat).
        rewrite nth_error_firstn. replace (Nat.ltb _ _) with true by (symmetry; apply Nat.ltb_lt; lia).
        rewrite nth_error_skipn, <- Hn. f_equal. lia. }
      zstep. zstep. zstep. if_cases K8; zify_cond K8.
      + replace (A + i + 8)%Z with (A + (i + 8))%Z by lia. replace (n - i + -8)%Z with (n - (i + 8))%Z by lia.
        apply (IH (Z.to_nat (n - (i + 8)))); try lia; try exact HN8. all: Z.div_mod_to_equations; lia.
      + replace (A + i + 8)%Z with (A + (i + 8))%Z by lia. replace (n - i + -8)%Z with (n - (i + 8))%Z by lia.
        apply (memchr_tail_entry (i + 8)); try lia; exact HN8.
  Qed.

  Lemma memchr_mid : forall (i : Z) (x5 x13 x14 x15 x16 x17 : word),
    (0 <= i <= n)%Z -> NOB i -> ((bv_unsigned x14 = 0)%Z <-> i = n) -> (i = n \/ (A + i) mod 8 = 0)%Z ->
    evtF segs RNG POST (ST (za + 0x44) x5 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (n - i)) x13 x14 x15 x16 x17).
  Proof using segs img_lo img_hi za d_88 d_96 ZCA ZOK ZRO_d_88 ZRG_d_88 ZRO_d_96 ZRG_d_96 ZIMG RNG ra sp gp tp t1 t2 s0
    s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m buf MI BUF OK RB RIMG. ltac2:(PinC.pin_clear [@segs;
    @img_lo; @img_hi; @za; @d_88; @d_96; @ZCA; @ZOK; @ZRO_d_88; @ZRG_d_88; @ZRO_d_96; @ZRG_d_96; @ZIMG; @RNG; @ra; @sp;
    @gp; @tp; @t1; @t2; @s0; @s1; @a0; @a1; @a2; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @t3; @t4; @t5; @t6;
    @F; @fc; @m; @buf; @MI; @BUF; @OK; @RB; @RIMG]).
    intros i x5 x13 x14 x15 x16 x17 Hi HN H14 Hal; pose proof A_bound as AB.
    zstep. if_cases K; zify_cond K.
    - apply H14 in K. subst i. zstep. zstep. rewrite <- res_none at 1; [finish| exact HN].
    - assert (Hin : (i < n)%Z). { destruct (Z.eq_dec i n) as [E|]; [|lia]. exfalso. apply K. apply H14. exact E. }
      destruct Hal as [|Hal]; [lia|].
      destruct (readable i ltac:(lia) HN) as [b Hn].
      pose proof (u8ro_read segs m A buf i b _ BUF Hn ltac:(lia) eq_refl) as RD.
      zstep. zstep. if_cases Kb; zify_cond Kb.
      + apply memchr_tail_entry; [lia| exact HN].
      + zstep. zstep. if_cases K8; zify_cond K8.
        * apply memchr_tail_entry; [lia| exact HN].
        * do 7 zstep.
          apply (memchr_words (Z.to_nat (n - i)) i); try lia. exact HN.
  Qed.

  Local Abbreviation b2z_word_zero_iff := (MemchrPShared_general.MemchrPShared_2.b2z_word_zero_iff a1).

  Lemma memchr_head : forall (k : nat) (i : Z) (x5 x13 x14 x17 : word),
    Z.to_nat (n - i) = k -> (0 <= i < n)%Z -> NOB i -> ((A + i) mod 8 <> 0)%Z ->
    evtF segs RNG POST (ST (za + 0x1c) x5 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (n - i)) x13 x14 (Z_to_bv 64 (A + i + 1)) (Z_to_bv 64 1) x17).
  Proof using segs img_lo img_hi za d_88 d_96 ZCA ZOK ZRO_d_88 ZRG_d_88 ZRO_d_96 ZRG_d_96 ZIMG RNG ra sp gp tp t1 t2 s0
    s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m buf MI BUF OK RB RIMG. ltac2:(PinC.pin_clear [@segs;
    @img_lo; @img_hi; @za; @d_88; @d_96; @ZCA; @ZOK; @ZRO_d_88; @ZRG_d_88; @ZRO_d_96; @ZRG_d_96; @ZIMG; @RNG; @ra; @sp;
    @gp; @tp; @t1; @t2; @s0; @s1; @a0; @a1; @a2; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @t3; @t4; @t5; @t6;
    @F; @fc; @m; @buf; @MI; @BUF; @OK; @RB; @RIMG]).
    induction k as [|k IH]; intros i x5 x13 x14 x17 Hk Hi HN Hal; pose proof A_bound as AB; [lia|].
    destruct (readable i Hi HN) as [b Hn]. pose proof (nth_error_lt _ _ _ Hn).
    pose proof (u8ro_read segs m A buf i b _ BUF Hn ltac:(lia) eq_refl) as RD.
    zstep. zstep. zstep. if_cases Kb; zify_cond Kb.
    - apply (memchr_tail (Z.to_nat (n - i)) i); try lia. exact HN.
    - pose proof (NOB_S i b ltac:(lia) HN Hn Kb) as HN1.
      zstep. zstep. zstep. zstep. zstep. if_cases Kal; zify_cond Kal.
      + replace (A + i + 1)%Z with (A + (i + 1))%Z by lia. replace (n - i + -1)%Z with (n - (i + 1))%Z by lia.
        apply (memchr_mid (i + 1)); try lia; try exact HN1.
        * rewrite b2z_word_zero_iff, Z.ltb_ge. lia.
        * right. revert Kal. zb_masks. intros Kal. Z.div_mod_to_equations; lia.
      + zstep. zstep. if_cases K1; zify_cond K1.
        * replace (A + i + 2)%Z with (A + (i + 1) + 1)%Z by lia.
          replace (A + i + 1)%Z with (A + (i + 1))%Z by lia. replace (n - i + -1)%Z with (n - (i + 1))%Z by lia.
          apply (IH (i + 1)%Z); try lia; try exact HN1. revert Kal. zb_masks. intros Kal. Z.div_mod_to_equations; lia.
        * replace (A + i + 1)%Z with (A + (i + 1))%Z by lia. replace (n - i + -1)%Z with (n - (i + 1))%Z by lia.
          apply (memchr_mid (i + 1)); try lia; try exact HN1. rewrite b2z_word_zero_iff, Z.ltb_ge. lia.
  Qed.

  Lemma memchr_body :
    evtF segs RNG POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
  Proof using segs img_lo img_hi za d_88 d_96 ZCA ZOK ZRO_d_88 ZRG_d_88 ZRO_d_96 ZRG_d_96 ZIMG RNG ra sp gp tp t0 t1 t2
    s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m buf MI BUF OK RB RIMG.
    ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi; @za; @d_88; @d_96; @ZCA; @ZOK; @ZRO_d_88; @ZRG_d_88; @ZRO_d_96;
    @ZRG_d_96; @ZIMG; @RNG; @ra; @sp; @gp; @tp; @t0; @t1; @t2; @s0; @s1; @a0; @a1; @a2; @a3; @a4; @a5; @a6; @a7; @s2;
    @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @t3; @t4; @t5; @t6; @F; @fc; @m; @buf; @MI; @BUF; @OK; @RB; @RIMG]).
    pose proof A_bound as AB. pose proof (zr_word a1) as R1. unfold inr64 in R1.
    zstep. replace (Z.land (bv_unsigned a1) 255) with c.
    2:{ change 255%Z with (2^8 - 1)%Z. rewrite zb_land_mask by lia. reflexivity. }
    zstep. zstep. zstep. if_cases Kal; zify_cond Kal.
    -
      eapply evtF_eq.
      2:{ apply (memchr_mid 0 t0 (Z_to_bv 64 (Z.land A 7)) (Z_to_bv 64 (Z.b2z (0 <? n)%Z)) a5 a6 a7); try lia.
          - apply NOB_0. - rewrite b2z_word_zero_iff, Z.ltb_ge. lia.
          - right. revert Kal. zb_masks. intros Kal. rewrite Z.add_0_r. exact Kal. }
      unfold mkR. rewrite Z_to_bv_plus0, Z.sub_0_r, Z_to_bv_bv_unsigned. reflexivity.
    - zstep. if_cases K0; zify_cond K0.
      +
        eapply evtF_eq.
        2:{ apply (memchr_mid 0 t0 (Z_to_bv 64 (Z.land A 7)) (Z_to_bv 64 (Z.b2z (0 <? n)%Z)) a5 a6 a7); try lia.
            - apply NOB_0. - rewrite b2z_word_zero_iff, Z.ltb_ge. lia. }
        unfold mkR. rewrite Z_to_bv_plus0, Z.sub_0_r, Z_to_bv_bv_unsigned. reflexivity.
      + zstep. zstep.
        eapply evtF_eq.
        2:{ apply (memchr_head (Z.to_nat n) 0 t0 (Z_to_bv 64 (Z.land A 7)) (Z_to_bv 64 (Z.b2z (0 <? n)%Z)) a7); try lia.
            - apply NOB_0. - revert Kal. zb_masks. intros Kal. rewrite Z.add_0_r. exact Kal. }
        unfold mkR. rewrite Z_to_bv_plus0, Z.sub_0_r, Z_to_bv_bv_unsigned, Z.add_0_r. reflexivity.
  Qed.
End Proofs.

Lemma memchr_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (buf : list byte),
  bytes_at segs m (bv_unsigned a0) buf ->
  memchr_ok (bv_unsigned a0) (bv_unsigned a1 mod 256) (bv_unsigned a2) buf ->
  mem_inv segs m ->
  rng RNG (bv_unsigned a0) (Z.of_nat (length buf)) ->
  rng RNG img_lo (img_hi - img_lo) ->
  evtF segs RNG (memchr_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 buf m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
Proof using segs img_lo img_hi za d_88 d_96 ZCA ZOK ZRO_d_88 ZRG_d_88 ZRO_d_96 ZRG_d_96 ZIMG. ltac2:(PinC.pin_clear
  [@segs; @img_lo; @img_hi; @za; @d_88; @d_96; @ZCA; @ZOK; @ZRO_d_88; @ZRG_d_88; @ZRO_d_96; @ZRG_d_96; @ZIMG; @buf;
  @BUF; @OK; @MI; @RB; @RIMG; @m]). zport_use. intros until buf. intros BUF OK MI RB RIMG. apply memchr_body;
  assumption. Qed.
End CANSEC1.
End ZPORT.

(** The contract [memchr_c] over the family's symbol record [SY]: the walk at the record's address, the image's
    extent 0x10000 .. img_top (from [IMG]) and the code fact [CODE] there.  [d_88] and [d_96] are the two 8-byte
    constants the code loads (no symbol), with their bytes ([RO_d_88], [RO_d_96]) and range facts. *)
Lemma memchr_zimg {ZT : imgTopT} : (0 <= 0x10000 /\ 0x10000 + (img_top - 0x10000) <= 0x7fff8000)%Z.
Proof. exact img_top_box. Qed.

Theorem memchr_c_w {rc : runConstT} (segs : list Segment) (SY : AsanS.t) (d_88 d_96 : Z)
    (CODE : code_ok segs (AsanS.s_memchr SY) (memchr_items d_88 d_96))
    (RO_d_88 : ro_bytes_b segs d_88 (cbytes (C8 (Z_to_bv 64 0x101010101010100%Z))) = true)
    (RG_d_88 : (0x10000 <= d_88 /\ d_88 + 0x1000 <= (@img_top (AsanS.top SY)))%Z)
    (RO_d_96 : ro_bytes_b segs d_96 (cbytes (C8 (Z_to_bv 64 0x8080808080808080%Z))) = true)
    (RG_d_96 : (0x10000 <= d_96 /\ d_96 + 0x1000 <= (@img_top (AsanS.top SY)))%Z)
    (IMG : (AsanS.img_hi segs - AsanS.img_lo segs =? (@img_top (AsanS.top SY) - 0x10000))%Z = true) :
  memchr_c.memchr.memchr_c segs SY.
Proof.
  pose proof (proj1 (Z.eqb_eq _ _) IMG) as EI.
  unfold memchr_c.memchr.memchr_c. rewrite EI.
  rewrite <- (Z.add_0_r (AsanS.s_memchr SY)).
  exact (memchr_spec segs 0x10000 (@img_top (AsanS.top SY)) (AsanS.s_memchr SY) d_88 d_96 (proj1 CODE) (proj2 CODE)
    RO_d_88 RG_d_88 RO_d_96 RG_d_96 memchr_zimg).
Qed.
