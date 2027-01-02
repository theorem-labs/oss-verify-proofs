(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.UB_rt_cur — G-W units (both image): rt_u8 at         (53 instructions) and rt_take at         (55)
      (          ,           ).  As UU_rt_cur (UBSan's NULL / misalignment / wrap traps, [unimp]), with ASan's checks
                                                                                                                   
      byte by the partial-granule test.  Each keeps a 16-byte frame.  Kit: RtKitA / RtKitA2.
                        (the B foundation,           s3): at 1.4.  In the 1.4 combined image both functions are
      the 1.3.1 code moved by +0x5c (rt_u8        , rt_take        ; ASan's report calls         /         /
             ); only the two auipc-relative GOT loads differ, now reaching the cell         (RtImageB).  The shadow
      check's two pcs below move by +0x5c.  The walks are unchanged. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.UU_rt_cur Asan.ZL2W.UA_rt_u16.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageB.rtb_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Ltac solve_load ::=
  first [ solve_load_sh1 psegs | solve_load_shzR psegs | solve_load_shzL psegs | solve_load_base | solve_load_image ].

Ltac fix_lit_store :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?v)) _) =>
      change (Z_to_le_bytes 8 v) with (le8 (wz v)); mem_after_store
  end.
Ltac zsl := zstep; try fix_lit_store.

Ltac bad_br :=
  let K := fresh "K" in
  zstep; if_cases K; zify_cond K;
  [ first [ (exfalso; lia) | (rewrite UU_rt_cur.land7_mod8 in K by lia; exfalso; lia)
          | (rewrite ?unsigned_lit in K by lia; exfalso; lia)
          | (let T := type of K in idtac "BADBR:" T; fail) ] | ].

(** rt_take's pointer-overflow check (p != 0) xor (p + k == 0): its trapping arm *)
Ltac xor_br p :=
  let K := fresh "K" in
  zstep; if_cases K; zify_cond K;
  [ exfalso; replace (0 <? p) with true in K by (symmetry; apply Z.ltb_lt; lia);
    match type of K with context [?X <? 1] => replace (X <? 1) with false in K by (symmetry; apply Z.ltb_ge; lia) end;
    cbn in K; discriminate | ].

(** the shadow offset as this image reads it *)
Definition rtb_shadow_cells (m : mem) : Prop :=
  ro_cells psegs m rtb_got_shadow [C8 (wz rtb_shadow_dyn)] /\ ro_cells psegs m rtb_shadow_dyn [C8 (wz SHB)].

(** ASan's test of rt_u8's input byte: from the shadow load to the next check, whatever the accepted shadow byte;
    a3 / a7 are clobbered. *)
Definition rtb_u8_chk_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (b : byte),
    0 <= p -> p + 1 < 2 ^ 64 -> ro_cells psegs m (Z.shiftr p 3 + SHB) [C1 b] -> sh_ok b p -> a3 = wz SHB ->
    evt psegs (fun ms' => exists a3' a7' : word,
                 ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (wz p) a3' a4 a5 a6 a7'
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz (symaddr (Symbols.AsanUbsan.s_rt_u8 + 0x6c)%Z)) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (wz p) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (symaddr (Symbols.AsanUbsan.s_rt_u8 + 0x5c)%Z)) fc None m (seg_rom psegs)).

Lemma rtb_u8_chk : rtb_u8_chk_stmt.
Proof.
  unfold rtb_u8_chk_stmt. intros until b. intros Hp Hp1 SB OK E3. subst a3.
  assert (ESHB : SHB = 2147450880) by reflexivity.
  assert (ESP : Z.shiftr p 3 = p / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  UA_rt_u16.chk_lits OK SB.
  1:{ zstep. zstep. zstep. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
      apply evt_done. do 2 eexists. reflexivity. }
  all: zstep; zstep; zstep; zstep; if_cases KA; zify_cond KA; [|exfalso; lia];
       zstep; zstep; if_cases KB; zify_cond KB;
       [ | rewrite UU_rt_cur.land7_mod8 in KB by lia;
           rewrite UA_rt_u16.signed_small in KB by (pose proof (Z.mod_pos_bound p 8 ltac:(lia)); lia); exfalso; lia ];
       apply evt_done; do 2 eexists; reflexivity.
Qed.

Definition rtb_u8_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo C p n : Z) (bs : list byte),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 16 -> rtb_shadow_dyn + 8 <= lo ->
    a0 = wz C -> 0 < C -> C mod 8 = 0 -> C + 16 <= 2 ^ 64 -> bv_unsigned sp <= C ->
    rw_cells psegs m C [C8 (wz p); C8 (wz n)] ->
    ro_cells psegs m p (map C1 bs) -> length bs = Z.to_nat (Z.min n 1) ->
    0 <= p -> p + 1 < 2 ^ 64 -> 0 <= n < 2 ^ 64 -> (0 < n -> 0 < p) ->
    rtb_shadow_cells m -> zshR psegs m C 2 -> acc psegs m p (Z.min n 1) ->
    (C + 16 <= p \/ p + 1 <= C) -> (bv_unsigned sp <= p \/ p + 1 <= lo) ->
    shad C + 2 <= lo -> shad p + 1 <= lo ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a1' a2' a3' a4' a5' a6' a7' : word) (m' : mem),
                 ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (UU_rt_cur.u8_of bs)) a1' a2' a3' a4' a5' a6' a7'
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (ret_pc ra) fc None m' (seg_rom psegs)
                 /\ munch [(bv_unsigned sp - 16, bv_unsigned sp); (C, C + 16)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
                 /\ rw_cells psegs m' C [C8 (wz (p + Z.min n 1)); C8 (wz (n - Z.min n 1))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtb_u8_entry) fc None m (seg_rom psegs)).

Theorem rtb_u8_proof : rtb_u8_stmt.
Proof.
  unfold rtb_u8_stmt, rtb_u8_entry. intros until bs.
  intros ST LO LOG E0 C0 CA CH SPC CUR DAT LEN Hp Hp1 Hn HnP [G1 G2] ZS AC D1 D3 SC SP MI.
  subst a0. unfold rtb_got_shadow, rtb_shadow_dyn in G1, G2, LOG.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (C, C + 16)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (ESHB : SHB = 2147450880) by reflexivity.
  unfold zshR, shad, SHB in ZS, SC, SP. cbn [repeat] in ZS.
  destruct bs as [|b0 bs]; cbn [length] in LEN.
  - (* end of input *)
    assert (N0 : n = 0) by lia. subst n.
    carve_frame 16%nat ST.
    zstep. zstep. bad_br.
    zstep. bad_br.
    do 7 zstep. bad_br.
    zstep. zstep. if_cases KN; zify_cond KN; [|exfalso; lia].
    do 5 zstep.
    replace (p + Z.min 0 1) with p by lia. replace (0 - Z.min 0 1) with 0 by lia.
    release_frame FR ST (bv_unsigned sp). finish.
  - destruct bs as [|b1 bs]; [|cbn in LEN; lia].
    assert (N1 : 1 <= n) by lia.
    destruct (acc_cell psegs m p (Z.min n 1) 0 AC ltac:(lia) ltac:(lia)) as (sb0 & SB0 & OK0).
    rewrite Z.add_0_r in SB0, OK0. cbn [map] in DAT.
    assert (ESP : Z.shiftr p 3 = p / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    carve_frame 16%nat ST.
    zstep. zstep. bad_br.
    zstep. bad_br.
    do 7 zstep. bad_br.
    zstep. zstep. if_cases KN; zify_cond KN; [exfalso; lia|].
    do 3 zstep. bad_br.
    zstep. bad_br.
    zstep. bad_br.
    eapply evt_cut; [ eapply rtb_u8_chk; [lia | lia | eassumption | eassumption | reflexivity] | ].
    intros ms' (a3' & a7' & ->).
    zstep. bad_br.
    do 3 zstep.
    zstep. bad_br.
    do 7 zstep.
    replace (p + Z.min n 1) with (p + 1) by lia. replace (n - Z.min n 1) with (n + -1) by lia.
    release_frame FR ST (bv_unsigned sp). finish.
Qed.

Definition rtb_take_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo C p n W O : Z) (x : word),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 16 -> rtb_shadow_dyn + 8 <= lo ->
    a0 = wz C -> a1 = wz W -> a2 = wz O ->
    0 < C -> C mod 8 = 0 -> C + 16 <= 2 ^ 64 -> 0 < O -> O mod 8 = 0 -> O + 8 <= 2 ^ 64 ->
    bv_unsigned sp <= C -> bv_unsigned sp <= O ->
    rw_cells psegs m C [C8 (wz p); C8 (wz n)] -> rw_cells psegs m O [C8 x] ->
    (C + 16 <= O \/ O + 8 <= C) ->
    0 < p -> p + Z.min W n < 2 ^ 64 -> 0 <= n < 2 ^ 64 -> 0 <= W < 2 ^ 64 ->
    rtb_shadow_cells m -> zshR psegs m C 2 -> zshR psegs m O 1 ->
    shad C + 2 <= lo -> shad O + 1 <= lo ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (t0' a1' a2' a3' a4' a5' a6' a7' : word) (m' : mem),
                 ms' = MS (mkR ra sp gp tp t0' t1 t2 s0 s1 (wz (Z.min W n)) a1' a2' a3' a4' a5' a6' a7'
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (ret_pc ra) fc None m' (seg_rom psegs)
                 /\ munch [(bv_unsigned sp - 16, bv_unsigned sp); (C, C + 16); (O, O + 8)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
                 /\ rw_cells psegs m' C [C8 (wz (p + Z.min W n)); C8 (wz (n - Z.min W n))]
                 /\ rw_cells psegs m' O [C8 (wz p)])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtb_take_entry) fc None m (seg_rom psegs)).

Theorem rtb_take_proof : rtb_take_stmt.
Proof.
  unfold rtb_take_stmt, rtb_take_entry. intros until x.
  intros ST LO LOG E0 E1 E2 C0 CA CH O0 OA OH SPC SPO CUR OUT DJ Hp HpK Hn HW [G1 G2] ZC ZO SC SO MI.
  subst a0 a1 a2. unfold rtb_got_shadow, rtb_shadow_dyn in G1, G2, LOG.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (C, C + 16); (O, O + 8)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (ESHB : SHB = 2147450880) by reflexivity.
  unfold zshR, shad, SHB in ZC, ZO, SC, SO. cbn [repeat] in ZC, ZO.
  carve_frame 16%nat ST.
  zstep. zstep. bad_br.
  zstep. bad_br.
  do 7 zstep. bad_br.
  zstep. zstep. if_cases KW; zify_cond KW.
  - (* want < n *)
    bad_br. zstep. bad_br.
    do 3 zstep. bad_br.
    do 3 zstep. bad_br.
    do 3 zsl. bad_br.
    do 3 zstep. xor_br p.
    zstep. bad_br.
    zsl. zstep. bad_br.
    do 6 zsl.
    rewrite (Z.min_l W n) by lia. replace (p + W) with (W + p) by lia.
    release_frame FR ST (bv_unsigned sp). finish.
  - (* n <= want *)
    zstep.
    bad_br. zstep. bad_br.
    do 3 zstep. bad_br.
    do 3 zstep. bad_br.
    do 3 zsl. bad_br.
    do 3 zstep. xor_br p.
    zstep. bad_br.
    zsl. zstep. bad_br.
    do 6 zsl.
    rewrite (Z.min_r W n) by lia. replace (p + n) with (n + p) by lia.
    release_frame FR ST (bv_unsigned sp). finish.
Qed.
