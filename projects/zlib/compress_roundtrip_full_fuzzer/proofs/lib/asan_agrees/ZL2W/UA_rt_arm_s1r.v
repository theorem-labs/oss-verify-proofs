(** * ZL2W.UA_rt_arm_s1r — DRAFT (g-residue,           ;       's ASan composition): the walk of UA_rt_entry_plan's
      segment 1r: [lfa_arm_s1r_62] is           's [lfa_arm_s1r] with one more premise, [SP0 < 2 ^ 62] (below).
                (          ): PORTED to the v6 asan build with UA_rt_entry_plan (frame 1568, 196 shadow bytes,
      plan at FR + 1072, FR in s11, SHB in s5, the fake-stack answer in s4; addresses as symbol + offset).

    The fake-stack call __asan_stack_malloc_5(1568) answered 0, so the 1568-byte frame is carved on the real stack:
    FR = (S1 - 1568) & -32 = S1 - 1568 (S1 is 32-aligned), one       iteration (sd zero at S1 - 4096), sp = FR.
    Then (shared with the fake arm): the plan and frame pointers at S1 + 56 / S1 + 64, the frame's header
    (0x41b58ab3, the description lfa_desc, the pc lfa_entry_pc), its 196 shadow bytes at shad FR = (FR >> 3) + SHB
    one byte store at a time (lfa_sh_in), the cursor (data, or the empty static when data is NULL; size masked to 0
    then); on to rt_settings_decode(&cur, &plan). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.ZL2W.RtImageA asan_agrees.ZL2W.RtKitA asan_agrees.ZL2W.RtKitA2 asan_agrees.ZL2W.U_rt_u16 asan_agrees.ZL2W.U_rt_u16c asan_agrees.ZL2W.U_rt_piece
  asan_agrees.ZL2W.U_run_init asan_agrees.ZL2W.U_inflate_call plain_halts.ZL2W.U_cells_conv asan_agrees.ZL2W.U_deflate_step asan_agrees.ZL2W.U_rt_entry_plan asan_agrees.ZL2W.UU_rt_cur asan_agrees.ZL2W.UA_rt_u16 asan_agrees.ZL2W.UA_run_end asan_agrees.ZL2W.UA_rt_piece
  asan_agrees.ZL2W.UA_rt_entry_plan.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageA.rta_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac fix_lit_store :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?v)) _) =>
      change (Z_to_le_bytes 8 v) with (le8 (wz v)); mem_after_store
  end.
Local Ltac zsl := zstep; try fix_lit_store.

Lemma s1r_le1_m15 : le1 (wz (-15)) = [Z_to_bv 8 241].
Proof.
  first [ reflexivity | vm_compute; reflexivity
        | unfold le1; cbn; f_equal; apply bv_eq; vm_compute; reflexivity ].
Qed.
Lemma s1r_le1_m14 : le1 (wz (-14)) = [Z_to_bv 8 242].
Proof.
  first [ reflexivity | vm_compute; reflexivity
        | unfold le1; cbn; f_equal; apply bv_eq; vm_compute; reflexivity ].
Qed.
Lemma s1r_le1_m13 : le1 (wz (-13)) = [Z_to_bv 8 243].
Proof.
  first [ reflexivity | vm_compute; reflexivity
        | unfold le1; cbn; f_equal; apply bv_eq; vm_compute; reflexivity ].
Qed.
Lemma s1r_le1_0 : le1 (wz 0) = [z8].
Proof.
  first [ reflexivity | vm_compute; reflexivity
        | unfold le1; cbn; f_equal; apply bv_eq; vm_compute; reflexivity ].
Qed.

(** a one-byte store of one of the poison literals (or zero) *)
Local Ltac fix_bp :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 ?v)) _) =>
      first [ rewrite lfa_le1_m8 | rewrite s1r_le1_m15 | rewrite s1r_le1_m14 | rewrite s1r_le1_m13
            | rewrite s1r_le1_0 | idtac "BP_CHG_FAIL" v ];
      first [ mem_after_store | idtac "BP_MAS_FAIL"; fail 1 ]
  end.

Local Ltac sfp_s1r := let x := fresh "x" in let H := fresh "H" in
  intros x H; cbn [outside] in *; repeat split; try exact I; lia.

Local Ltac show_pc :=
  lazymatch goal with |- evt _ _ (MS _ _ ?pc _ _ _ _) => idtac "PC" pc end.

Lemma s1r_land_fr : forall S1, S1 mod 32 = 0 -> 1568 <= S1 < 2 ^ 64 ->
  Z.land (S1 + -1568) (-32) = S1 + -1568.
Proof.
  intros S1 H32 HB.
  assert (E : Z.land (S1 + -1568) (-32) = S1 + -1568 - Z.land (S1 + -1568) 31).
  { replace (-32) with (Z.lnot 31) by reflexivity. rewrite <- Z.sub_land_same_l. reflexivity. }
  assert (L : Z.land (S1 + -1568) 31 = (S1 + -1568) mod 32).
  { replace 31 with (Z.ones 5) by reflexivity. rewrite Z.land_ones by lia. reflexivity. }
  rewrite E, L. rewrite Zplus_mod, H32. cbn. lia.
Qed.

(** [lfa_arm_s1r] with one more premise, [SP0 < 2 ^ 62].  The       loop's exit test is the SIGNED blt s11, sp
    (LLVMFuzzerTestOneInput + 0x9c): with only [SP0 <= 2 ^ 64], S1 in [2^63 + 1568, 2^63 + 4096) puts FR above 2^63 and the       below it,
    so the loop goes round again and the frozen statement's post (one      , sp = FR) is false there.  Every
    caller has sp < 2^62 (M3's premise, the env laws' law_sp_bound). *)
Definition lfa_arm_s1r_62 : Prop :=
  forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s4 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (lo D SZ S1 SP0 FR : Z) (F : bvmap 5 word) (fc : bv 32) (m : mem) (ra0 s0_0 s1_0 s2_0 s3_0 s4_0 s5_0 s6_0 s7_0 s8_0 s9_0 s10_0 s11_0 xp : word) (jx jsh : list byte),
    stk psegs m lo S1 ->
    S1 = Z.land (SP0 - 192) (-32) ->
    FR = S1 - 1568 ->
    lo <= S1 - 4096 ->
    SP0 <= 2 ^ 64 ->
    SP0 < 2 ^ 62 ->
    0 <= D < 2 ^ 64 ->
    0 <= SZ < 2 ^ 64 ->
    rw_cells psegs m (S1 - 4096) [C8 xp] ->
    rw_cells psegs m S1 (lfa_top_in (SP0 - 192 - S1) jx (lfa_saves ra0 s0_0 s1_0 s2_0 s3_0 s4_0 s5_0 s6_0 s7_0 s8_0 s9_0 s10_0 s11_0)) ->
    rw_cells psegs m (shad FR) [CB 196 jsh] ->
    shad FR + 196 <= lo ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (jf' jA jg : list byte) (m' : mem),
                 ms' = MS (mkR (wz (lfa_ret_sd)) (wz (FR)) gp tp t0 t1 t2 (wz (SP0)) (wz (S1)) (wz (S1 + 72)) (wz (FR + 1072)) (wz (-13)) (wz lfa_entry_pc) (wz (-15)) a5 a6 a7 (wz (SZ)) (wz (shad FR)) (wz 0) (wz SHB) (wz (lfa_p0 D)) s7 s8 s9 s10 (wz (FR)) t3 t4 t5 t6)
                          F (wz rta_settings_decode_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (S1 - 4096) [C8 (wz 0)]
                 /\ rw_cells psegs m' (shad FR) lfa_sh_cells
                 /\ rw_cells psegs m' FR ([C8 (wz 0x41b58ab3); C8 (wz lfa_desc); C8 (wz lfa_entry_pc)] ++ [CB 1544 jf'])
                 /\ rw_cells psegs m' S1 (lfa_top_mid (SP0 - 192 - S1) jA (wz (FR + 1072)) (wz FR) (wz (lfa_p0 D)) (wz (lf_n0 D SZ)) jg (lfa_saves ra0 s0_0 s1_0 s2_0 s3_0 s4_0 s5_0 s6_0 s7_0 s8_0 s9_0 s10_0 s11_0))
                 /\ stk psegs m' lo FR
                 /\ munch [(S1 - 4096, S1 - 4088); (FR, FR + 24); (shad FR, shad FR + 196); (S1 + 56, S1 + 88)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra (wz (S1)) gp tp t0 t1 t2 (wz (SP0)) (wz (S1)) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz (SZ)) s3 s4 (wz SHB) (wz (D)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lfa_ret_fsm) fc None m (seg_rom psegs)).

Theorem lfa_arm_s1r_proof : lfa_arm_s1r_62.
Proof.
  unfold lfa_arm_s1r_62, lfa_ret_fsm, lfa_ret_sd, lfa_desc, lfa_entry_pc. intros until jsh.
  intros ST ES1 EFR LO SPB SP62 DB SZB PRB TOP SH SHL MI.
  pose proof (lfa_land32 (SP0 - 192)) as PB. rewrite <- ES1 in PB.
  assert (S1M : S1 mod 32 = 0).
  { assert (E : Z.land (SP0 - 192) (-32) = SP0 - 192 - Z.land (SP0 - 192) 31).
    { replace (-32) with (Z.lnot 31) by reflexivity. rewrite <- Z.sub_land_same_l. reflexivity. }
    assert (L : Z.land (SP0 - 192) 31 = (SP0 - 192) mod 32).
    { replace 31 with (Z.ones 5) by reflexivity. rewrite Z.land_ones by lia. reflexivity. }
    rewrite ES1, E, L. rewrite Zminus_mod, Z.mod_mod, Z.sub_diag by lia. reflexivity. }
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  subst FR.
  (* the 196 shadow bytes, one cell each, at the address the code computes *)
  destruct (lfa_cb_to_c1 _ _ _ _ _ SH) as [LZ SH1]; clear SH.
  do 196 (destruct jsh as [|? jsh]; [cbn in LZ; discriminate|]).
  destruct jsh; [|cbn in LZ; lia]. clear LZ. cbn [map] in SH1.
  assert (ESH : shad (S1 + -1568) = Z.shiftr (S1 + -1568) 3 + SHB).
  { unfold shad. rewrite Z.shiftr_div_pow2 by lia. reflexivity. }
  (* the frame [S1 - 1568, S1), from the free stack *)
  carve_frame 1568%nat ST.
  pose proof (munch_refl [(S1 + -4096, S1 + -4088); (S1 + -1568, S1 + -1544);
                          (shad (S1 + -1568), shad (S1 + -1568) + 196);
                          (S1 + 56, S1 + 88)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  (* the locals' 32 bytes at S1 + 56, apart from the pad *)
  unfold lfa_top_in in TOP.
  change (CB (Z.to_nat (SP0 - 192 - S1 + 88)) jx
            :: lfa_saves ra0 s0_0 s1_0 s2_0 s3_0 s4_0 s5_0 s6_0 s7_0 s8_0 s9_0 s10_0 s11_0)
    with ([] ++ CB (Z.to_nat (SP0 - 192 - S1 + 88)) jx
            :: lfa_saves ra0 s0_0 s1_0 s2_0 s3_0 s4_0 s5_0 s6_0 s7_0 s8_0 s9_0 s10_0 s11_0) in TOP.
  apply (rw_cells_split_CB psegs m S1 [] _ jx _ [56%nat; 32%nat; Z.to_nat (SP0 - 192 - S1)]) in TOP;
    [| cbn [sum_nat]; lia].
  cbn [mk_CB_cells app] in TOP.
  (* s2 = s7 = a0 = 0; bne s2 not taken *)
  zstep. zstep. zstep. zstep.
  replace (bv_eqb (wz 0) (wz 0)) with true by (vm_compute; reflexivity). cbn [negb].
  (* s7 = (sp - 1568) & -32 = FR *)
  zstep. zstep.
  rewrite (lfa_land_m32 (S1 + -1568)) by lia. rewrite s1r_land_fr by lia.
  (* one       (sd zero at S1 - 4096); blt s7, sp not taken *)
  zstep. zstep. zsl.
  zstep. if_cases KB; zify_cond KB; rewrite ?signed_small in KB by lia; [exfalso; lia| ].
  (* sp = FR; the plan and frame pointers; the header; s3 = shad FR *)
  do 18 zsl.
  rewrite <- ESH.
  (* the 196 shadow bytes *)
  do 197 (zstep; try fix_bp).
  (* a0 = (data == 0); bne data *)
  zstep. zstep.
  if_cases KC; zify_cond KC.
  - (* data non-NULL: the cursor is (data, size) *)
    do 61 (zstep; try fix_bp).
    assert (EA : Z.land ((Z.b2z (D <? 1) + -1) mod 18446744073709551616) SZ = SZ).
    { replace (D <? 1) with false by (symmetry; apply Z.ltb_ge; lia). cbn [Z.b2z].
      change ((0 + -1) mod 18446744073709551616) with (Z.ones 64).
      rewrite Z.land_comm, Z.land_ones by lia. apply Z.mod_small. lia. }
    assert (P0 : lfa_p0 D = D) by (unfold lfa_p0; destruct (Z.eqb_spec D 0); [lia| reflexivity]).
    assert (N0 : lf_n0 D SZ = SZ) by (unfold lf_n0; destruct (Z.eqb_spec D 0); [lia| reflexivity]).
    rewrite EA in TOP. rewrite P0, N0.
    replace (S1 + -496) with (S1 + -1568 + 1072) in * by lia.
    replace (S1 + -1568) with (S1 - 1568) in * by lia.
    apply evt_done. do 4 eexists.
    split; [reflexivity|].
    split; [eassumption|]. split; [eassumption|].
    split; [match goal with H : rw_cells _ ?mm (S1 - 1568) ?cs |- _ => exact H end|].
    split; [eassumption|].
    split; [eassumption|]. split; [eapply munch_weaken; [| eassumption]; sfp_s1r|]. split; eassumption.
  - (* data NULL: the cursor is (the empty static, 0) *)
    subst D.
    zstep. zstep.
    do 61 (zstep; try fix_bp; try fix_lit_store).
    lazymatch type of TOP with
    | context [C8 (wz (Z.land ?x SZ))] => replace (Z.land x SZ) with 0 in TOP by (cbn; symmetry; apply Z.land_0_l)
    | _ => idtac
    end.
    replace (lfa_p0 0) with lfa_empty by reflexivity. unfold lfa_empty. change (lf_n0 0 SZ) with 0.
    replace (S1 + -496) with (S1 + -1568 + 1072) in * by lia.
    replace (S1 + -1568) with (S1 - 1568) in * by lia.
    apply evt_done. do 4 eexists.
    split; [reflexivity|].
    split; [eassumption|]. split; [eassumption|].
    split; [match goal with H : rw_cells _ ?mm (S1 - 1568) ?cs |- _ => exact H end|].
    split; [eassumption|].
    split; [eassumption|]. split; [eapply munch_weaken; [| eassumption]; sfp_s1r|]. split; eassumption.
Qed.
