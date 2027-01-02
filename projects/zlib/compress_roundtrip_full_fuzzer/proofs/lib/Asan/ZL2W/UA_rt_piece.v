(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.UA_rt_piece — G-W unit (ASan 1.3.1 image): rt_piece(c, max) at        , 61 instructions
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
      (          ,           ).  As U_rt_piece: 1 + ((b1 | b2 << 8) >> (b0 mod 17)) mod max.  The shift byte is read
      inline with ASan's checks (the cursor's zero granules, the input byte's partial-granule test); the value is
      read by a call to rt_u16 (       , UA_rt_u16c.rta_u16c_spec).  max = 0 calls         then abort.  The frame is
      32 bytes and rt_u16's is 16 more, so the footprint covers sp - 48 .. sp. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_rt_u16 Core.ZL2W.U_rt_piece
  Asan.ZL2W.UA_run_end Core.ZL2W.UU_rt_cur Core.ZL2W.UU_rt_piece Asan.ZL2W.UA_rt_u16 Asan.ZL2W.UA_rt_u16c.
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

Ltac fix_lit_store :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?v)) _) =>
      change (Z_to_le_bytes 8 v) with (le8 (wz v)); mem_after_store
  end.
Ltac zsl := zstep; try fix_lit_store.
Ltac bad_br :=
  let K := fresh "K" in
  zstep; if_cases K; zify_cond K;
  [ first [ (exfalso; lia) | (let T := type of K in idtac "BADBR:" T; fail) ] | ].

(** ASan's test of the shift byte at [p]: from the shadow load to the read, whatever the accepted shadow byte;
    a5 / a6 are clobbered. *)
Definition rta_pc_chk_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (b : byte),
    0 <= p -> p + 1 < 2 ^ 64 -> ro_cells psegs m (Z.shiftr p 3 + SHB) [C1 b] -> sh_ok b p -> a5 = wz SHB ->
    evt psegs (fun ms' => exists a5' a6' : word,
                 ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (wz p) a3 a4 a5' a6' a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz (symaddr (Symbols.Asan.s_rt_piece + 0x64)%Z)) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (wz p) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (symaddr (Symbols.Asan.s_rt_piece + 0x54)%Z)) fc None m (seg_rom psegs)).

Lemma rta_pc_chk : rta_pc_chk_stmt.
Proof.
  unfold rta_pc_chk_stmt. intros until b. intros Hp Hp1 SB OK E5. subst a5.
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

(** two accepted shadow bytes, as cells where the image reads them, give [acc] back *)
Lemma acc_of_cells2 : forall segs (m : mem) a b0 b1, 0 <= a ->
  ro_cells segs m (Z.shiftr a 3 + SHB) [C1 b0] -> sh_ok b0 a ->
  ro_cells segs m (Z.shiftr (a + 1) 3 + SHB) [C1 b1] -> sh_ok b1 (a + 1) ->
  acc segs m a 2.
Proof.
  intros segs m a b0 b1 Ha [_ H0] K0 [_ H1] K1 i Hi.
  rewrite Z.shiftr_div_pow2 in H0, H1 by lia. change (2 ^ 3) with 8 in H0, H1.
  assert (i = 0 \/ i = 1) as [-> | ->] by lia.
  - exists b0. rewrite Z.add_0_r. split; [exact H0 | exact K0].
  - exists b1. split; [exact H1 | exact K1].
Qed.

Lemma acc_of_cell1 : forall segs (m : mem) a b0, 0 <= a ->
  ro_cells segs m (Z.shiftr a 3 + SHB) [C1 b0] -> sh_ok b0 a -> acc segs m a 1.
Proof.
  intros segs m a b0 Ha [_ H0] K0 i Hi.
  rewrite Z.shiftr_div_pow2 in H0 by lia. change (2 ^ 3) with 8 in H0.
  assert (i = 0) as -> by lia. exists b0. rewrite Z.add_0_r. split; [exact H0 | exact K0].
Qed.

Lemma acc_nil0 : forall segs (m : mem) a, acc segs m a 0.
Proof. intros segs m a i Hi. lia. Qed.

(** the value: as U_rt_piece.piece_ev, with the shift amount already below 256 *)
Lemma piece_evA : forall b0 rest mx, 1 <= mx < 2 ^ 64 ->
  bv_unsigned (mul_div M_REMU (wz (Z.shiftr (U_rt_u16.u16_of rest mod 18446744073709551616)
                                           (U_rt_piece.sh17 (bv_unsigned b0) mod 64))) (wz mx)) + 1
  = U_rt_piece.piece_val (b0 :: rest) mx.
Proof.
  intros b0 rest mx Hm. rewrite <- (U_rt_piece.piece_ev b0 rest mx Hm).
  pose proof (U_rt_piece.byte_rng b0) as Hb.
  pose proof (Z.mod_pos_bound (bv_unsigned b0) 17 ltac:(lia)) as H17.
  rewrite (Z.mod_small (U_rt_piece.sh17 (bv_unsigned b0)) 18446744073709551616); [reflexivity|].
  rewrite (U_rt_piece.sh17_ok _ Hb). lia.
Qed.

Definition rta_piece_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo C p n mx : Z) (bs : list byte),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 48 -> rta_shadow_dyn + 8 <= lo ->
    a0 = wz C -> a1 = wz mx -> 1 <= mx < 2 ^ 64 ->
    0 <= C -> C + 16 <= 2 ^ 64 -> C mod 8 = 0 -> bv_unsigned sp <= C ->
    rw_cells psegs m C [C8 (wz p); C8 (wz n)] ->
    ro_cells psegs m p (map C1 bs) -> length bs = Z.to_nat (Z.min n 3) ->
    0 <= p -> p + 3 < 2 ^ 64 -> 0 <= n < 2 ^ 64 ->
    UA_run_end.rta_shadow_cells m -> zshR psegs m C 2 -> acc psegs m p (Z.min n 3) ->
    (C + 16 <= p \/ p + 3 <= C) -> (bv_unsigned sp <= p \/ p + 3 <= lo) ->
    shad C + 2 <= lo -> shad p + 3 <= lo ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
                 ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (U_rt_piece.piece_val bs mx)) a1' a2' a3' a4' a5' a6' a7'
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          F (ret_pc ra) fc None m' (seg_rom psegs)
                 /\ munch [(bv_unsigned sp - 48, bv_unsigned sp); (C, C + 16)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
                 /\ rw_cells psegs m' C [C8 (wz (p + Z.min n 3)); C8 (wz (n - Z.min n 3))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rta_piece_entry) fc None m (seg_rom psegs)).

Theorem rta_piece_proof : rta_piece_stmt.
Proof.
  unfold rta_piece_stmt, rta_piece_entry. intros until bs.
  intros ST LO LOG E0 E1 Rmx C0 CH CA SPC CUR DAT LEN Hp Hp3 Hn [G1 G2] ZS AC D1 D3 SC SP MI.
  subst a0 a1. unfold rta_got_shadow, rta_shadow_dyn in G1, G2, LOG.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (C, C + 16)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (ESHB : SHB = 2147450880) by reflexivity.
  unfold zshR, shad, SHB in ZS, SC, SP. cbn [repeat] in ZS.
  destruct bs as [|b0 [|b1 [|b2 [|b3 bs4]]]]; cbn [length] in LEN; [| | | | lia].
  - (* n = 0: no shift byte; rt_u16 reads nothing *)
    assert (N0 : n = 0) by lia. subst n.
    carve_frame 32%nat ST.
    do 5 zstep. if_cases KA; zify_cond KA; [rewrite ?unsigned_lit in KA by lia; exfalso; lia|].
    do 8 zstep. bad_br.
    zstep. zstep. if_cases KN; zify_cond KN; [|exfalso; lia].
    do 2 zstep.
    call UA_rt_u16c.rta_u16c_spec.
    1:{ lia. } 1:{ eassumption. } 1:{ lia. } 1:{ unfold rta_shadow_dyn; lia. }
    1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ eassumption. }
    1:{ apply UU_rt_piece.ro_nilG; lia. }
    1:{ reflexivity. }
    1:{ lia. } 1:{ lia. } 1:{ lia. }
    1:{ unfold UA_run_end.rta_shadow_cells, rta_got_shadow, rta_shadow_dyn. split; eassumption. }
    1:{ unfold zshR, shad, SHB. exact ZS. }
    1:{ apply acc_nil0. }
    1:{ lia. } 1:{ lia. } 1:{ lia. }
    1:{ unfold shad, SHB. lia. } 1:{ unfold shad, SHB. lia. }
    1:{ unfold shad, SHB. lia. } 1:{ unfold shad, SHB. lia. }
    1:{ assumption. }
    do 8 zstep.
    assert (EV : bv_unsigned (mul_div M_REMU (wz (Z.shiftr (U_rt_u16.u16_of []) 0)) (wz mx)) + 1
                 = U_rt_piece.piece_val [] mx).
    { change (Z.shiftr (U_rt_u16.u16_of []) 0) with 0. rewrite U_rt_piece.remu_val by lia.
      unfold U_rt_piece.piece_val. cbn [U_rt_u16.u16_of tl].
      change (Z.shiftr 0 (0 mod 17)) with 0. rewrite Zmod_0_l. reflexivity. }
    rewrite EV.
    replace (p + Z.min 0 3) with (p + Z.min 0 2) by lia. replace (0 - Z.min 0 3) with (0 - Z.min 0 2) by lia.
    match goal with H : stk psegs _ lo _ |- _ => release_frame FR H (bv_unsigned sp) end. finish.
  - (* n = 1: a shift byte; rt_u16 reads nothing *)
    assert (N1 : n = 1) by lia. subst n.
    destruct (acc_cell psegs m p (Z.min 1 3) 0 AC ltac:(lia) ltac:(lia)) as (sb0 & SB0 & OK0).
    rewrite Z.add_0_r in SB0, OK0.
    assert (ESP : Z.shiftr p 3 = p / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    cbn [map] in DAT.
    carve_frame 32%nat ST.
    do 5 zstep. if_cases KA; zify_cond KA; [rewrite ?unsigned_lit in KA by lia; exfalso; lia|].
    do 8 zstep. bad_br.
    zstep. zstep. if_cases KN; zify_cond KN; [exfalso; lia|].
    do 3 zstep. bad_br.
    zstep.
    eapply evt_cut; [ eapply rta_pc_chk; [lia | lia | eassumption | eassumption | reflexivity] | ].
    intros ms' (a5' & a6' & ->).
    do 4 zsl. bad_br.
    do 2 zsl.
    do 9 zstep.
    call UA_rt_u16c.rta_u16c_spec.
    1:{ lia. } 1:{ eassumption. } 1:{ lia. } 1:{ unfold rta_shadow_dyn; lia. }
    1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ eassumption. }
    1:{ apply UU_rt_piece.ro_nilG; lia. }
    1:{ reflexivity. }
    1:{ lia. } 1:{ lia. } 1:{ lia. }
    1:{ unfold UA_run_end.rta_shadow_cells, rta_got_shadow, rta_shadow_dyn. split; eassumption. }
    1:{ unfold zshR, shad, SHB. exact ZS. }
    1:{ apply acc_nil0. }
    1:{ lia. } 1:{ lia. } 1:{ lia. }
    1:{ unfold shad, SHB. lia. } 1:{ unfold shad, SHB. lia. }
    1:{ unfold shad, SHB. lia. } 1:{ unfold shad, SHB. lia. }
    1:{ assumption. }
    do 8 zstep.
    pose proof (U_rt_piece.byte_rng b0) as RB0.
    fold (U_rt_piece.sh17 (bv_unsigned b0)).
    rewrite (piece_evA b0 [] mx Rmx).
    replace (p + Z.min 1 3) with (p + 1 + Z.min 0 2) by lia. replace (1 - Z.min 1 3) with (0 - Z.min 0 2) by lia.
    match goal with H : stk psegs _ lo _ |- _ => release_frame FR H (bv_unsigned sp) end. finish.
  - (* n = 2: a shift byte; rt_u16 reads one *)
    assert (N2 : n = 2) by lia. subst n.
    destruct (acc_cell psegs m p (Z.min 2 3) 0 AC ltac:(lia) ltac:(lia)) as (sb0 & SB0 & OK0).
    destruct (acc_cell psegs m p (Z.min 2 3) 1 AC ltac:(lia) ltac:(lia)) as (sb1 & SB1 & OK1).
    rewrite Z.add_0_r in SB0, OK0.
    assert (ESP : Z.shiftr p 3 = p / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    assert (ESP1 : Z.shiftr (p + 1) 3 = (p + 1) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    change (ro_cells psegs m p (map C1 [b0; b1])) in DAT.
    apply UU_rt_piece.ro_c1_splitG in DAT. destruct DAT as [DAT0 DAT].
    cbn [map] in DAT0, DAT.
    carve_frame 32%nat ST.
    do 5 zstep. if_cases KA; zify_cond KA; [rewrite ?unsigned_lit in KA by lia; exfalso; lia|].
    do 8 zstep. bad_br.
    zstep. zstep. if_cases KN; zify_cond KN; [exfalso; lia|].
    do 3 zstep. bad_br.
    zstep.
    eapply evt_cut; [ eapply rta_pc_chk; [lia | lia | eassumption | eassumption | reflexivity] | ].
    intros ms' (a5' & a6' & ->).
    do 4 zsl. bad_br.
    do 2 zsl.
    do 9 zstep.
    call UA_rt_u16c.rta_u16c_spec.
    1:{ lia. } 1:{ eassumption. } 1:{ lia. } 1:{ unfold rta_shadow_dyn; lia. }
    1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ eassumption. }
    1:{ match goal with H : ro_cells psegs ?mm (p + 1) _ |- _ =>
          change (ro_cells psegs mm (p + 1) (map C1 [b1])) in H; exact H end. }
    1:{ reflexivity. }
    1:{ lia. } 1:{ lia. } 1:{ lia. }
    1:{ unfold UA_run_end.rta_shadow_cells, rta_got_shadow, rta_shadow_dyn. split; eassumption. }
    1:{ unfold zshR, shad, SHB. exact ZS. }
    1:{ change (Z.min (2 + -1) 2) with 1. apply (acc_of_cell1 psegs m0 (p + 1) sb1); [lia | exact SB1 | exact OK1]. }
    1:{ lia. } 1:{ lia. } 1:{ lia. }
    1:{ unfold shad, SHB. lia. } 1:{ unfold shad, SHB. lia. }
    1:{ unfold shad, SHB. lia. } 1:{ unfold shad, SHB. lia. }
    1:{ assumption. }
    do 8 zstep.
    pose proof (U_rt_piece.byte_rng b0) as RB0.
    fold (U_rt_piece.sh17 (bv_unsigned b0)).
    rewrite (piece_evA b0 [b1] mx Rmx).
    replace (p + Z.min 2 3) with (p + 1 + Z.min (2 + -1) 2) by lia.
    replace (2 - Z.min 2 3) with (2 + -1 - Z.min (2 + -1) 2) by lia.
    match goal with H : stk psegs _ lo _ |- _ => release_frame FR H (bv_unsigned sp) end. finish.
  - (* n >= 3 *)
    assert (N3 : 3 <= n) by lia.
    destruct (acc_cell psegs m p (Z.min n 3) 0 AC ltac:(lia) ltac:(lia)) as (sb0 & SB0 & OK0).
    destruct (acc_cell psegs m p (Z.min n 3) 1 AC ltac:(lia) ltac:(lia)) as (sb1 & SB1 & OK1).
    destruct (acc_cell psegs m p (Z.min n 3) 2 AC ltac:(lia) ltac:(lia)) as (sb2 & SB2 & OK2).
    rewrite Z.add_0_r in SB0, OK0.
    assert (ESP : Z.shiftr p 3 = p / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    assert (ESP1 : Z.shiftr (p + 1) 3 = (p + 1) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    assert (ESP2 : Z.shiftr (p + 2) 3 = (p + 2) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    change (ro_cells psegs m p (map C1 [b0; b1; b2])) in DAT.
    apply UU_rt_piece.ro_c1_splitG in DAT. destruct DAT as [DAT0 DAT].
    cbn [map] in DAT0, DAT.
    carve_frame 32%nat ST.
    do 5 zstep. if_cases KA; zify_cond KA; [rewrite ?unsigned_lit in KA by lia; exfalso; lia|].
    do 8 zstep. bad_br.
    zstep. zstep. if_cases KN; zify_cond KN; [exfalso; lia|].
    do 3 zstep. bad_br.
    zstep.
    eapply evt_cut; [ eapply rta_pc_chk; [lia | lia | eassumption | eassumption | reflexivity] | ].
    intros ms' (a5' & a6' & ->).
    do 4 zsl. bad_br.
    do 2 zsl.
    do 9 zstep.
    call UA_rt_u16c.rta_u16c_spec.
    1:{ lia. } 1:{ eassumption. } 1:{ lia. } 1:{ unfold rta_shadow_dyn; lia. }
    1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ eassumption. }
    1:{ match goal with H : ro_cells psegs ?mm (p + 1) _ |- _ =>
          change (ro_cells psegs mm (p + 1) (map C1 [b1; b2])) in H; exact H end. }
    1:{ rewrite Z.min_r by lia. reflexivity. }
    1:{ lia. } 1:{ lia. } 1:{ lia. }
    1:{ unfold UA_run_end.rta_shadow_cells, rta_got_shadow, rta_shadow_dyn. split; eassumption. }
    1:{ unfold zshR, shad, SHB. exact ZS. }
    1:{ rewrite Z.min_r by lia.
        apply (acc_of_cells2 psegs m0 (p + 1) sb1 sb2); [lia | exact SB1 | exact OK1 | |].
        - replace (p + 1 + 1) with (p + 2) by lia. exact SB2.
        - replace (p + 1 + 1) with (p + 2) by lia. exact OK2. }
    1:{ lia. } 1:{ lia. } 1:{ lia. }
    1:{ unfold shad, SHB. lia. } 1:{ unfold shad, SHB. lia. }
    1:{ unfold shad, SHB. lia. } 1:{ unfold shad, SHB. lia. }
    1:{ assumption. }
    do 8 zstep.
    pose proof (U_rt_piece.byte_rng b0) as RB0.
    fold (U_rt_piece.sh17 (bv_unsigned b0)).
    rewrite (piece_evA b0 [b1; b2] mx Rmx).
    replace (p + Z.min n 3) with (p + 1 + Z.min (n + -1) 2) by lia.
    replace (n - Z.min n 3) with (n + -1 - Z.min (n + -1) 2) by lia.
    match goal with H : stk psegs _ lo _ |- _ => release_frame FR H (bv_unsigned sp) end. finish.
Qed.
