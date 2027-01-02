(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.UA_rt_u16 — G-W unit (ASan 1.3.1 image): rt_u16(c) at        , 67 instructions (          ,
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
                ).  As U_rt_u16 (the value [U_rt_u16.u16_of bs]), with ASan's checks: each access to the cursor's
      two fields against their (zero) shadow granules, and each input byte against its shadow byte by ASan's
      partial-granule test (the byte is addressable when its shadow is 0, or 1..7 and above the byte's offset in its
      granule: [A.Shadow.sh_ok]).  A failed check calls a report function. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_rt_u16 Core.ZL2W.U_rt_piece
  Asan.ZL2W.UA_run_end Core.ZL2W.UU_rt_cur.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkMem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageA.rta_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Ltac solve_load ::=
  first [ solve_load_sh1 psegs | solve_load_shzR psegs | solve_load_shzL psegs | solve_load_base | solve_load_image ].

Ltac bad_br :=
  let K := fresh "K" in
  zstep; if_cases K; zify_cond K;
  [ first [ (exfalso; lia) | (let T := type of K in idtac "BADBR:" T; fail) ] | ].

Ltac fix_lit_store :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?v)) _) =>
      change (Z_to_le_bytes 8 v) with (le8 (wz v)); mem_after_store
  end.
Ltac zsl := zstep; try fix_lit_store.

(** the image's b1 << 8 | b0 *)
Lemma or16_plain : forall x1 x2, 0 <= x1 < 256 -> 0 <= x2 < 256 ->
  Z.lor (Z.shiftl x2 8 mod 18446744073709551616) x1 = x1 + 256 * x2.
Proof.
  intros x1 x2 H1 H2.
  assert (H : forallb (fun k2 => forallb (fun k1 =>
                Z.eqb (Z.lor (Z.shiftl (Z.of_nat k2) 8 mod 18446744073709551616) (Z.of_nat k1))
                      (Z.of_nat k1 + 256 * Z.of_nat k2))
                (seq 0 256)) (seq 0 256) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. specialize (H (Z.to_nat x2)). rewrite in_seq in H.
  assert (H' := H ltac:(lia)). rewrite forallb_forall in H'. specialize (H' (Z.to_nat x1)). rewrite in_seq in H'.
  rewrite !Z2Nat.id in H' by lia. apply Z.eqb_eq. apply H'. lia.
Qed.

Lemma signed_small : forall x, 0 <= x < 2 ^ 63 -> bv_signed (wz x) = x.
Proof.
  intros x Hx. unfold bv_signed. rewrite (unsigned_lit x) by lia.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (18446744073709551616 / 2) with 9223372036854775808.
  rewrite Z.mod_small by lia. lia.
Qed.

(** a shadow byte ASan accepts, as one of eight literals (a symbolic byte stalls the load's sign extension) *)
Lemma sh_ok_lit : forall (b : byte) a, sh_ok b a ->
  b = Z_to_bv 8 0 \/ exists k, 1 <= k <= 7 /\ a mod 8 < k /\ b = Z_to_bv 8 k.
Proof.
  intros b a [H0 | [H1 H2]].
  - left. apply bv_eq. rewrite H0. reflexivity.
  - right. exists (bv_unsigned b). split; [lia|]. split; [lia|]. apply bv_eq. rewrite Z_to_bv_unsigned.
    unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256. rewrite Z.mod_small by lia. reflexivity.
Qed.

(** ASan's test of one input byte at [p] (the first and the second read): from the shadow load to the read,
    whatever the accepted shadow byte; a5 / t0 (first) or a6 / a7 (second) are clobbered. *)
Definition rta_u16_chk1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a3 a4 a5 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (b : byte),
    0 <= p -> p + 1 < 2 ^ 64 -> ro_cells psegs m (Z.shiftr p 3 + SHB) [C1 b] -> sh_ok b p ->
    evt psegs (fun ms' => exists t0' a5' : word,
                 ms' = MS (mkR ra sp gp tp t0' t1 t2 s0 s1 a0 a1 (wz p) a3 a4 a5' (wz SHB) a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz (symaddr (Symbols.Asan.s_rt_u16 + 0x58)%Z)) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (wz p) a3 a4 a5 (wz SHB) a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (symaddr (Symbols.Asan.s_rt_u16 + 0x48)%Z)) fc None m (seg_rom psegs)).

Definition rta_u16_chk2_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (b : byte),
    0 <= p -> p + 1 < 2 ^ 64 -> ro_cells psegs m (Z.shiftr p 3 + SHB) [C1 b] -> sh_ok b p ->
    a6 = wz SHB ->
    evt psegs (fun ms' => exists a6' a7' : word,
                 ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (wz p) a3 a4 a5 a6' a7'
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz (symaddr (Symbols.Asan.s_rt_u16 + 0x94)%Z)) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (wz p) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (symaddr (Symbols.Asan.s_rt_u16 + 0x84)%Z)) fc None m (seg_rom psegs)).

Ltac chk_lits OK SB :=
  let Eb := fresh "Eb" in
  destruct (sh_ok_lit _ _ OK) as [Eb | (k & Hk & Hpk & Eb)]; subst;
  [ | assert (k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7) as KK by lia;
      destruct KK as [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]] ].

Lemma rta_u16_chk1 : rta_u16_chk1_stmt.
Proof.
  unfold rta_u16_chk1_stmt. intros until b. intros Hp Hp2 SB OK.
  assert (ESHB : SHB = 2147450880) by reflexivity.
  assert (ESP : Z.shiftr p 3 = p / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  chk_lits OK SB.
  1:{ zstep. zstep. zstep. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
      apply evt_done. do 2 eexists. reflexivity. }
  all: zstep; zstep; zstep; zstep; if_cases KA; zify_cond KA; [|exfalso; lia];
       zstep; zstep; if_cases KB; zify_cond KB;
       [ | rewrite UU_rt_cur.land7_mod8 in KB by lia;
           rewrite signed_small in KB by (pose proof (Z.mod_pos_bound p 8 ltac:(lia)); lia); exfalso; lia ];
       apply evt_done; do 2 eexists; reflexivity.
Qed.

Lemma rta_u16_chk2 : rta_u16_chk2_stmt.
Proof.
  unfold rta_u16_chk2_stmt. intros until b. intros Hp Hp2 SB OK E6. subst a6.
  assert (ESHB : SHB = 2147450880) by reflexivity.
  assert (ESP : Z.shiftr p 3 = p / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  chk_lits OK SB.
  1:{ zstep. zstep. zstep. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
      apply evt_done. do 2 eexists. reflexivity. }
  all: zstep; zstep; zstep; zstep; if_cases KA; zify_cond KA; [|exfalso; lia];
       zstep; zstep; if_cases KB; zify_cond KB;
       [ | rewrite UU_rt_cur.land7_mod8 in KB by lia;
           rewrite signed_small in KB by (pose proof (Z.mod_pos_bound p 8 ltac:(lia)); lia); exfalso; lia ];
       apply evt_done; do 2 eexists; reflexivity.
Qed.

Definition rta_u16_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo C p n : Z) (bs : list byte),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 16 -> rta_shadow_dyn + 8 <= lo ->
    a0 = wz C -> 0 <= C -> C + 16 <= 2 ^ 64 -> C mod 8 = 0 ->
    rw_cells psegs m C [C8 (wz p); C8 (wz n)] ->
    ro_cells psegs m p (map C1 bs) -> length bs = Z.to_nat (Z.min n 2) ->
    0 <= p -> p + 2 < 2 ^ 64 -> 0 <= n < 2 ^ 64 ->
    UA_run_end.rta_shadow_cells m -> zshR psegs m C 2 -> acc psegs m p (Z.min n 2) ->
    (C + 16 <= p \/ p + 2 <= C) ->
    (bv_unsigned sp <= C \/ C + 16 <= lo) -> (bv_unsigned sp <= p \/ p + 2 <= lo) ->
    (bv_unsigned sp <= shad C \/ shad C + 2 <= lo) -> (bv_unsigned sp <= shad p \/ shad p + 2 <= lo) ->
    (shad C + 2 <= C \/ C + 16 <= shad C) -> (shad p + 2 <= C \/ C + 16 <= shad p) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
                 ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (U_rt_u16.u16_of bs)) a1' a2' a3' a4' a5' a6' a7'
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          F (ret_pc ra) fc None m' (seg_rom psegs)
                 /\ munch [(bv_unsigned sp - 16, bv_unsigned sp); (C, C + 16)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
                 /\ rw_cells psegs m' C [C8 (wz (p + Z.min n 2)); C8 (wz (n - Z.min n 2))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rta_u16_entry) fc None m (seg_rom psegs)).

Theorem rta_u16_proof : rta_u16_stmt.
Proof.
  unfold rta_u16_stmt, rta_u16_entry. intros until bs.
  intros ST LO LOG E0 C0 CH CA CUR DAT LEN Hp Hp2 Hn [G1 G2] ZS AC D1 D2 D3 D4 D5 D6 D7 MI.
  subst a0. unfold rta_got_shadow, rta_shadow_dyn in G1, G2, LOG.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (C, C + 16)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  unfold zshR, shad, SHB in ZS, D4, D5, D6, D7. cbn [repeat] in ZS.
  destruct bs as [|b0 [|b1 [|b2 bs3]]]; cbn [length] in LEN; [| | | lia].
  - (* n = 0 *)
    assert (N0 : n = 0) by lia. subst n.
    carve_frame 16%nat ST.
    do 10 zstep. bad_br.
    zstep. zstep. if_cases KN; zify_cond KN; [|exfalso; lia].
    do 7 zstep.
    replace (p + Z.min 0 2) with p by lia. replace (0 - Z.min 0 2) with 0 by lia.
    release_frame FR ST (bv_unsigned sp). finish.
  - (* n = 1 *)
    assert (N1 : n = 1) by lia. subst n.
    destruct (acc_cell psegs m p (Z.min 1 2) 0 AC ltac:(lia) ltac:(lia)) as (sb0 & SB0 & OK0).
    rewrite Z.add_0_r in SB0, OK0. cbn [map] in DAT.
    assert (ESHB : SHB = 2147450880) by reflexivity.
    assert (ESP : Z.shiftr p 3 = p / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    carve_frame 16%nat ST.
    do 10 zstep. bad_br.
    zstep. zstep. if_cases KN; zify_cond KN; [exfalso; lia|].
    do 3 zstep. bad_br.
    zstep.
    eapply evt_cut; [ eapply rta_u16_chk1; [lia | lia | eassumption | eassumption] | ].
    intros ms' (t0' & a5' & ->).
    do 4 zsl. bad_br.
    zsl. zsl. zstep. if_cases KZ; zify_cond KZ; [|exfalso; lia].
    do 6 zstep.
    rewrite Z.lor_0_l.
    replace (p + Z.min 1 2) with (p + 1) by lia. replace (1 - Z.min 1 2) with 0 by lia.
    release_frame FR ST (bv_unsigned sp). finish.
  - (* n >= 2 *)
    assert (N2 : 2 <= n) by lia.
    destruct (acc_cell psegs m p (Z.min n 2) 0 AC ltac:(lia) ltac:(lia)) as (sb0 & SB0 & OK0).
    destruct (acc_cell psegs m p (Z.min n 2) 1 AC ltac:(lia) ltac:(lia)) as (sb1 & SB1 & OK1).
    rewrite Z.add_0_r in SB0, OK0. cbn [map] in DAT.
    assert (ESHB : SHB = 2147450880) by reflexivity.
    assert (ESP : Z.shiftr p 3 = p / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    assert (ESP1 : Z.shiftr (p + 1) 3 = (p + 1) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    carve_frame 16%nat ST.
    do 10 zstep. bad_br.
    zstep. zstep. if_cases KN; zify_cond KN; [exfalso; lia|].
    do 3 zstep. bad_br.
    zstep.
    eapply evt_cut; [ eapply rta_u16_chk1; [lia | lia | eassumption | eassumption] | ].
    intros ms' (t0' & a5' & ->).
    do 4 zsl. bad_br.
    zsl. zsl. zstep. if_cases KZ; zify_cond KZ; [exfalso; lia|].
    zstep. bad_br.
    zstep.
    eapply evt_cut; [ eapply rta_u16_chk2; [lia | lia | eassumption | eassumption | reflexivity] | ].
    intros ms' (a6' & a7' & ->).
    do 4 zsl. bad_br.
    do 8 zsl.
    pose proof (U_rt_piece.byte_rng b0). pose proof (U_rt_piece.byte_rng b1).
    rewrite (or16_plain (bv_unsigned b0) (bv_unsigned b1)) by lia.
    replace (p + Z.min n 2) with (p + 2) by lia. replace (n - Z.min n 2) with (n + -2) by lia.
    release_frame FR ST (bv_unsigned sp). finish.
Qed.
