(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.UB_rt_piece — G-W unit (both image): rt_piece(c, max) at        , 37 instructions (          ,
                ).  As UU_rt_piece (three calls to rt_u8, here        , UB_rt_cur.rtb_u8_proof), with ASan's premises
      for the reads; rt_u8 keeps a 16-byte frame, so the footprint is sp - 64 .. sp.  max = 0 calls        , then
      abort, then [unimp]. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_rt_u16 Core.ZL2W.U_rt_piece
  Core.ZL2W.UU_rt_cur Core.ZL2W.UU_rt_piece Asan.ZL2W.UA_rt_piece AsanUbsan.ZL2W.UB_rt_cur.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkMem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageB.rtb_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** rt_u8's walk restated for callers: the cursor C and the stack pointer SP are Zs in a0 / sp *)
Lemma rtb_u8c_spec :
  forall (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP lo C p n : Z) (bs : list byte),
    0 <= SP < 2 ^ 64 ->
    stk psegs m lo SP -> lo <= SP - 16 -> rtb_shadow_dyn + 8 <= lo ->
    0 < C -> C mod 8 = 0 -> C + 16 <= 2 ^ 64 -> SP <= C ->
    rw_cells psegs m C [C8 (wz p); C8 (wz n)] ->
    ro_cells psegs m p (map C1 bs) -> length bs = Z.to_nat (Z.min n 1) ->
    0 <= p -> p + 1 < 2 ^ 64 -> 0 <= n < 2 ^ 64 -> (0 < n -> 0 < p) ->
    UB_rt_cur.rtb_shadow_cells m -> zshR psegs m C 2 -> acc psegs m p (Z.min n 1) ->
    (C + 16 <= p \/ p + 1 <= C) -> (SP <= p \/ p + 1 <= lo) ->
    shad C + 2 <= lo -> shad p + 1 <= lo ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a1' a2' a3' a4' a5' a6' a7' : word) (m' : mem),
                 ms' = MS (mkR ra (wz SP) gp tp t0 t1 t2 s0 s1 (wz (UU_rt_cur.u8_of bs)) a1' a2' a3' a4' a5' a6' a7'
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (ret_pc ra) fc None m' (seg_rom psegs)
                 /\ munch [(SP - 16, SP); (C, C + 16)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo SP
                 /\ rw_cells psegs m' C [C8 (wz (p + Z.min n 1)); C8 (wz (n - Z.min n 1))])
      (MS (mkR ra (wz SP) gp tp t0 t1 t2 s0 s1 (wz C) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtb_u8_entry) fc None m (seg_rom psegs)).
Proof.
  intros until bs. intros HSP. intros.
  pose proof (UB_rt_cur.rtb_u8_proof ra (wz SP) gp tp t0 t1 t2 s0 s1 (wz C) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo C p n bs) as HU.
  rewrite (unsigned_lit SP) in HU by lia.
  apply HU; auto.
Qed.

Ltac dat1 q := match goal with H : ro_cells psegs ?mm q [C1 ?b] |- _ =>
                 change (ro_cells psegs mm q (map C1 [b])) in H; exact H end.
Ltac dat0 := apply UU_rt_piece.ro_nilG; lia.
Ltac b8_rest :=
  first [ lia | (rewrite Z.min_l by lia; reflexivity) | (rewrite Z.min_r by lia; reflexivity) | reflexivity
        | (intros; lia)
        | (unfold UB_rt_cur.rtb_shadow_cells, rtb_got_shadow, rtb_shadow_dyn; split; eassumption)
        | (unfold zshR, shad, SHB; eassumption)
        | apply UA_rt_piece.acc_nil0
        | (rewrite Z.min_l by lia; apply UA_rt_piece.acc_nil0)
        | (eapply UA_rt_piece.acc_of_cell1; [lia | eassumption | eassumption])
        | (rewrite Z.min_r by lia; eapply UA_rt_piece.acc_of_cell1; [lia | eassumption | eassumption])
        | (unfold shad, SHB; lia) | (unfold rtb_shadow_dyn; lia) ].
Ltac b8_side1 q := try solve [ eassumption | dat1 q | b8_rest ].
Ltac b8_side0 := try solve [ eassumption | dat0 | b8_rest ].
Ltac cur_norm := match goal with H : rw_cells psegs ?mm ?CC [C8 (wz (?a + Z.min ?k 1)); C8 (wz (?k - Z.min ?k 1))] |- _ =>
                   first [ rewrite (Z.min_l k 1) in H by lia | rewrite (Z.min_r k 1) in H by lia ] end.
Ltac pv_close bs x0 x1 x2 :=
  match goal with |- context [wz (bv_unsigned (mul_div M_REMU ?X (wz ?mx)) + 1)] =>
    replace (bv_unsigned (mul_div M_REMU X (wz mx)) + 1) with (U_rt_piece.piece_val bs mx)
      by (symmetry; etransitivity;
          [ apply (UU_rt_piece.piece_evu x0 x1 x2 mx); cbn [UU_rt_cur.u8_of]; lia
          | unfold U_rt_piece.piece_val; cbn [tl U_rt_u16.u16_of UU_rt_cur.u8_of];
            first [ reflexivity | (rewrite ?Z.mul_0_r, ?Z.add_0_r; reflexivity) ] ])
  end.

Definition rtb_piece_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo C p n mx : Z) (bs : list byte),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> rtb_shadow_dyn + 8 <= lo ->
    a0 = wz C -> a1 = wz mx -> 1 <= mx < 2 ^ 64 ->
    0 < C -> C mod 8 = 0 -> C + 16 <= 2 ^ 64 -> bv_unsigned sp <= C ->
    rw_cells psegs m C [C8 (wz p); C8 (wz n)] ->
    ro_cells psegs m p (map C1 bs) -> length bs = Z.to_nat (Z.min n 3) ->
    0 < p -> p + 3 < 2 ^ 64 -> 0 <= n < 2 ^ 64 ->
    UB_rt_cur.rtb_shadow_cells m -> zshR psegs m C 2 -> acc psegs m p (Z.min n 3) ->
    (C + 16 <= p \/ p + 3 <= C) -> (bv_unsigned sp <= p \/ p + 3 <= lo) ->
    shad C + 2 <= lo -> shad p + 2 <= lo ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
                 ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (U_rt_piece.piece_val bs mx)) a1' a2' a3' a4' a5' a6' a7'
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          F (ret_pc ra) fc None m' (seg_rom psegs)
                 /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (C, C + 16)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
                 /\ rw_cells psegs m' C [C8 (wz (p + Z.min n 3)); C8 (wz (n - Z.min n 3))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtb_piece_entry) fc None m (seg_rom psegs)).

Theorem rtb_piece_proof : rtb_piece_stmt.
Proof.
  unfold rtb_piece_stmt, rtb_piece_entry. intros until bs.
  intros ST LO LOG E0 E1 Rmx C0 CA CH SPC CUR DAT LEN Hp Hp3 Hn [G1 G2] ZS AC D1 D3 SC SP MI.
  subst a0 a1. unfold rtb_got_shadow, rtb_shadow_dyn in G1, G2, LOG.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (C, C + 16)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (ESHB : SHB = 2147450880) by reflexivity.
  unfold zshR, shad, SHB in ZS, SC, SP. cbn [repeat] in ZS.
  destruct bs as [|b0 [|b1 [|b2 [|b3 bs4]]]]; cbn [length] in LEN; [| | | | lia].
  - (* n = 0 *)
    assert (N0 : n = 0) by lia. subst n.
    assert (ESP : Z.shiftr p 3 = p / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    carve_frame 48%nat ST.
    do 7 zstep. if_cases KA; zify_cond KA; [rewrite ?unsigned_lit in KA by lia; exfalso; lia|].
    zstep. zstep. zstep.
    call rtb_u8c_spec; b8_side0. cur_norm.
    zstep. zstep. zstep.
    call rtb_u8c_spec; b8_side0. cur_norm.
    zstep. zstep. zstep.
    call rtb_u8c_spec; b8_side0. cur_norm.
    do 18 zstep.
    pv_close (@nil byte) (UU_rt_cur.u8_of []) (UU_rt_cur.u8_of []) (UU_rt_cur.u8_of []).
    replace (p + Z.min 0 3) with (p + 0 + 0 + 0) by lia. replace (0 - Z.min 0 3) with (0 - 0 - 0 - 0) by lia.
    match goal with H : stk psegs _ lo _ |- _ => release_frame FR H (bv_unsigned sp) end. finish.
  - (* n = 1 *)
    assert (N1 : n = 1) by lia. subst n.
    destruct (acc_cell psegs m p (Z.min 1 3) 0 AC ltac:(lia) ltac:(lia)) as (sb0 & SB0 & OK0).
    rewrite Z.add_0_r in SB0, OK0.
    assert (ESP : Z.shiftr p 3 = p / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    assert (ESP1 : Z.shiftr (p + 1) 3 = (p + 1) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    change (ro_cells psegs m p (map C1 [b0])) in DAT.
    apply UU_rt_piece.ro_c1_splitG in DAT. destruct DAT as [DAT0 _].
    carve_frame 48%nat ST.
    do 7 zstep. if_cases KA; zify_cond KA; [rewrite ?unsigned_lit in KA by lia; exfalso; lia|].
    zstep. zstep. zstep.
    call rtb_u8c_spec; b8_side1 p. cur_norm.
    zstep. zstep. zstep.
    call rtb_u8c_spec; b8_side0. cur_norm.
    zstep. zstep. zstep.
    call rtb_u8c_spec; b8_side0. cur_norm.
    do 18 zstep.
    pose proof (U_rt_piece.byte_rng b0).
    pv_close [b0] (UU_rt_cur.u8_of [b0]) (UU_rt_cur.u8_of []) (UU_rt_cur.u8_of []).
    replace (p + Z.min 1 3) with (p + 1 + 0 + 0) by lia. replace (1 - Z.min 1 3) with (1 - 1 - 0 - 0) by lia.
    match goal with H : stk psegs _ lo _ |- _ => release_frame FR H (bv_unsigned sp) end. finish.
  - (* n = 2 *)
    assert (N2 : n = 2) by lia. subst n.
    destruct (acc_cell psegs m p (Z.min 2 3) 0 AC ltac:(lia) ltac:(lia)) as (sb0 & SB0 & OK0).
    destruct (acc_cell psegs m p (Z.min 2 3) 1 AC ltac:(lia) ltac:(lia)) as (sb1 & SB1 & OK1).
    rewrite Z.add_0_r in SB0, OK0.
    assert (ESP : Z.shiftr p 3 = p / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    assert (ESP1 : Z.shiftr (p + 1) 3 = (p + 1) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    assert (ESP2 : Z.shiftr (p + 1 + 1) 3 = (p + 1 + 1) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    change (ro_cells psegs m p (map C1 [b0; b1])) in DAT.
    apply UU_rt_piece.ro_c1_splitG in DAT. destruct DAT as [DAT0 DAT].
    apply UU_rt_piece.ro_c1_splitG in DAT. destruct DAT as [DAT1 _].
    carve_frame 48%nat ST.
    do 7 zstep. if_cases KA; zify_cond KA; [rewrite ?unsigned_lit in KA by lia; exfalso; lia|].
    zstep. zstep. zstep.
    call rtb_u8c_spec; b8_side1 p. cur_norm.
    zstep. zstep. zstep.
    call rtb_u8c_spec; b8_side1 (p + 1). cur_norm.
    zstep. zstep. zstep.
    call rtb_u8c_spec; b8_side0. cur_norm.
    do 18 zstep.
    pose proof (U_rt_piece.byte_rng b0). pose proof (U_rt_piece.byte_rng b1).
    pv_close [b0; b1] (UU_rt_cur.u8_of [b0]) (UU_rt_cur.u8_of [b1]) (UU_rt_cur.u8_of []).
    replace (p + Z.min 2 3) with (p + 1 + 1 + 0) by lia. replace (2 - Z.min 2 3) with (2 - 1 - 1 - 0) by lia.
    match goal with H : stk psegs _ lo _ |- _ => release_frame FR H (bv_unsigned sp) end. finish.
  - (* n >= 3 *)
    assert (N3 : 3 <= n) by lia.
    destruct (acc_cell psegs m p (Z.min n 3) 0 AC ltac:(lia) ltac:(lia)) as (sb0 & SB0 & OK0).
    destruct (acc_cell psegs m p (Z.min n 3) 1 AC ltac:(lia) ltac:(lia)) as (sb1 & SB1 & OK1).
    destruct (acc_cell psegs m p (Z.min n 3) 2 AC ltac:(lia) ltac:(lia)) as (sb2 & SB2 & OK2).
    rewrite Z.add_0_r in SB0, OK0. replace (p + 2) with (p + 1 + 1) in SB2, OK2 by lia.
    assert (ESP : Z.shiftr p 3 = p / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    assert (ESP1 : Z.shiftr (p + 1) 3 = (p + 1) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    assert (ESP2 : Z.shiftr (p + 1 + 1) 3 = (p + 1 + 1) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    change (ro_cells psegs m p (map C1 [b0; b1; b2])) in DAT.
    apply UU_rt_piece.ro_c1_splitG in DAT. destruct DAT as [DAT0 DAT].
    apply UU_rt_piece.ro_c1_splitG in DAT. destruct DAT as [DAT1 DAT].
    apply UU_rt_piece.ro_c1_splitG in DAT. destruct DAT as [DAT2 _].
    carve_frame 48%nat ST.
    do 7 zstep. if_cases KA; zify_cond KA; [rewrite ?unsigned_lit in KA by lia; exfalso; lia|].
    zstep. zstep. zstep.
    call rtb_u8c_spec; b8_side1 p. cur_norm.
    zstep. zstep. zstep.
    call rtb_u8c_spec; b8_side1 (p + 1). cur_norm.
    zstep. zstep. zstep.
    call rtb_u8c_spec; b8_side1 (p + 1 + 1). cur_norm.
    do 18 zstep.
    pose proof (U_rt_piece.byte_rng b0). pose proof (U_rt_piece.byte_rng b1). pose proof (U_rt_piece.byte_rng b2).
    pv_close [b0; b1; b2] (UU_rt_cur.u8_of [b0]) (UU_rt_cur.u8_of [b1]) (UU_rt_cur.u8_of [b2]).
    replace (p + Z.min n 3) with (p + 1 + 1 + 1) by lia. replace (n - Z.min n 3) with (n - 1 - 1 - 1) by lia.
    match goal with H : stk psegs _ lo _ |- _ => release_frame FR H (bv_unsigned sp) end. finish.
Qed.
