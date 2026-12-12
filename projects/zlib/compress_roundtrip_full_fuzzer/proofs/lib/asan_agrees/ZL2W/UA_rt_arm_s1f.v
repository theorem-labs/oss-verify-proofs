(** * ZL2W.UA_rt_arm_s1f — DRAFT (g-residue,           ;       's ASan composition, r6's fake arm): the walk of
      UA_rt_entry_plan's segment 1f: [lfa_arm_s1f_b] is           's [lfa_arm_s1f] with two more premises,
      [lo <= S1 - 4096] and [SP0 < 2 ^ 62] (below).
                (          ): PORTED to the v6 asan build with UA_rt_entry_plan (frame 1568, 196 shadow bytes,
      plan at FR + 1072, FR in s11, SHB in s5, the fake-stack answer in s4; addresses as symbol + offset).

    The fake-stack call __asan_stack_malloc_5(1568) answered a fake frame FF <> 0: no      , sp stays S1, s4 = s11 = FF.
    From there the code is segment 1r's: the plan and frame pointers at S1 + 56 / S1 + 64, the frame's header at FF,
    its 196 shadow bytes at shad FF one byte store at a time (lfa_sh_in), the cursor; on to rt_settings_decode. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.ZL2W.RtImageA asan_agrees.ZL2W.RtKitA asan_agrees.ZL2W.RtKitA2 asan_agrees.ZL2W.U_rt_u16 asan_agrees.ZL2W.U_rt_u16c asan_agrees.ZL2W.U_rt_piece
  asan_agrees.ZL2W.U_run_init asan_agrees.ZL2W.U_inflate_call plain_halts.ZL2W.U_cells_conv asan_agrees.ZL2W.U_deflate_step asan_agrees.ZL2W.U_rt_entry_plan asan_agrees.ZL2W.UU_rt_cur asan_agrees.ZL2W.UA_rt_u16 asan_agrees.ZL2W.UA_run_end asan_agrees.ZL2W.UA_rt_piece
  asan_agrees.ZL2W.UA_rt_entry_plan asan_agrees.ZL2W.UA_rt_arm_s1r.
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

Local Ltac fix_bp :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 ?v)) _) =>
      first [ rewrite lfa_le1_m8 | rewrite s1r_le1_m15 | rewrite s1r_le1_m14 | rewrite s1r_le1_m13
            | rewrite s1r_le1_0 | idtac "BP_CHG_FAIL" v ];
      first [ mem_after_store | idtac "BP_MAS_FAIL"; fail 1 ]
  end.

Local Ltac sfp_s1f := let x := fresh "x" in let H := fresh "H" in
  intros x H; cbn [outside] in *; repeat split; try exact I; lia.

(** The S1 cells past the locals (the alignment pad and the saves) are set aside during the walk: their size is not a
    literal, so the store automation cannot show them apart from the fake frame when FF lies above the stack (it then
    drops them).  [s1f_hide] keeps them out of its sight; they are transported once, at the end. *)
Local Definition s1f_hide (P : Prop) : Prop := P.

Local Lemma s1f_rwc_app : forall m A cs1 cs2,
  rw_cells psegs m A (cs1 ++ cs2) <->
  rw_cells psegs m A cs1 /\ rw_cells psegs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros m A cs1 cs2. unfold rw_cells, cells_at.
  rewrite cells_wf_app, cells_bytes_app, cells_size_app, bytes_at_app.
  split.
  - intros [[[W1 W2] [B1 B2]] WR].
    pose proof (cells_bytes_length cs1 W1) as L1. rewrite L1 in B2.
    destruct WR as (HA & HN & HW).
    split; [split; [split; assumption|] | split; [split; assumption|]].
    + split; [lia|]. split; [lia|]. intros i Hi. apply HW. lia.
    + split; [lia|]. split; [lia|]. intros i Hi.
      replace (A + Z.of_nat (cells_size cs1) + i)%Z with (A + (Z.of_nat (cells_size cs1) + i))%Z by lia. apply HW. lia.
  - intros [[[W1 B1] (HA1 & HN1 & HW1)] [[W2 B2] (HA2 & HN2 & HW2)]].
    pose proof (cells_bytes_length cs1 W1) as L1.
    split; [split; [split; assumption|] |].
    + split; [exact B1|]. rewrite L1. exact B2.
    + split; [lia|]. split; [lia|]. intros i Hi. destruct (Z_lt_dec i (Z.of_nat (cells_size cs1))).
      * apply HW1. lia.
      * replace (A + i)%Z with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1)))%Z by lia. apply HW2. lia.
Qed.

Local Lemma s1f_rwc_eq : forall m A B cs, rw_cells psegs m A cs -> A = B -> rw_cells psegs m B cs.
Proof. intros; subst; assumption. Qed.

Local Lemma s1f_top_join : forall m S1 pad jA l56 l64 l72 l80 jg sv,
  rw_cells psegs m S1 [CB 56 jA; C8 l56; C8 l64; C8 l72; C8 l80] ->
  rw_cells psegs m (S1 + 88) (CB (Z.to_nat pad) jg :: sv) ->
  rw_cells psegs m S1 (lfa_top_mid pad jA l56 l64 l72 l80 jg sv).
Proof.
  intros m S1 pad jA l56 l64 l72 l80 jg sv H1 H2. unfold lfa_top_mid.
  change (CB 56 jA :: C8 l56 :: C8 l64 :: C8 l72 :: C8 l80 :: CB (Z.to_nat pad) jg :: sv)
    with ([CB 56 jA; C8 l56; C8 l64; C8 l72; C8 l80] ++ CB (Z.to_nat pad) jg :: sv).
  apply s1f_rwc_app. split; [exact H1|].
  eapply s1f_rwc_eq; [exact H2| cbn [cells_size csize]; lia].
Qed.

(** the set-aside cells, carried across the walk *)
Local Ltac s1f_rest TOPH :=
  eapply rw_cells_transport; [exact TOPH| eassumption| eassumption|];
  unfold lfa_saves; cbn [disjoint_from cells_size csize]; repeat split; lia.

(** [lfa_arm_s1f] with two more premises.  [lo <= S1 - 4096]: the frozen statement separates the fake frame from the
    locals at S1 only by [FF + 1568 <= lo \/ SP0 <= FF], and nothing in it places lo below S1, so the header stores
    could not be shown to miss the locals.  [SP0 < 2 ^ 62]: as segment 1r's (every caller has it). *)
Definition lfa_arm_s1f_b : Prop :=
  forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s4 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (lo D SZ S1 SP0 FF : Z) (F : bvmap 5 word) (fc : bv 32) (m : mem) (ra0 s0_0 s1_0 s2_0 s3_0 s4_0 s5_0 s6_0 s7_0 s8_0 s9_0 s10_0 s11_0 : word) (jx jsh jf : list byte),
    stk psegs m lo S1 ->
    S1 = Z.land (SP0 - 192) (-32) ->
    lo <= S1 - 4096 ->
    SP0 <= 2 ^ 64 ->
    SP0 < 2 ^ 62 ->
    0 <= D < 2 ^ 64 ->
    0 <= SZ < 2 ^ 64 ->
    0 < FF ->
    FF + 1568 <= 2 ^ 64 ->
    FF mod 32 = 0 ->
    (FF + 1568 <= lo \/ SP0 <= FF) ->
    rw_cells psegs m S1 (lfa_top_in (SP0 - 192 - S1) jx (lfa_saves ra0 s0_0 s1_0 s2_0 s3_0 s4_0 s5_0 s6_0 s7_0 s8_0 s9_0 s10_0 s11_0)) ->
    rw_cells psegs m FF [CB 1568 jf] ->
    rw_cells psegs m (shad FF) [CB 196 jsh] ->
    lfa_apart [(shad FF, 196)] [(FF, 1568); (lo, SP0 - lo)] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (jf' jA jg : list byte) (m' : mem),
                 ms' = MS (mkR (wz (lfa_ret_sd)) (wz (S1)) gp tp t0 t1 t2 (wz (SP0)) (wz (S1)) (wz (S1 + 72)) (wz (FF + 1072)) (wz (-13)) (wz lfa_entry_pc) (wz (-15)) a5 a6 a7 (wz (SZ)) (wz (shad FF)) (wz FF) (wz SHB) (wz (lfa_p0 D)) s7 s8 s9 s10 (wz (FF)) t3 t4 t5 t6)
                          F (wz rta_settings_decode_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (shad FF) lfa_sh_cells
                 /\ rw_cells psegs m' FF ([C8 (wz 0x41b58ab3); C8 (wz lfa_desc); C8 (wz lfa_entry_pc)] ++ [CB 1544 jf'])
                 /\ rw_cells psegs m' S1 (lfa_top_mid (SP0 - 192 - S1) jA (wz (FF + 1072)) (wz FF) (wz (lfa_p0 D)) (wz (lf_n0 D SZ)) jg (lfa_saves ra0 s0_0 s1_0 s2_0 s3_0 s4_0 s5_0 s6_0 s7_0 s8_0 s9_0 s10_0 s11_0))
                 /\ stk psegs m' lo S1
                 /\ munch [(FF, FF + 24); (shad FF, shad FF + 196); (S1 + 56, S1 + 88)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra (wz (S1)) gp tp t0 t1 t2 (wz (SP0)) (wz (S1)) (wz (FF)) a1 a2 a3 a4 a5 a6 a7 (wz (SZ)) s3 s4 (wz SHB) (wz (D)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lfa_ret_fsm) fc None m (seg_rom psegs)).

Theorem lfa_arm_s1f_proof : lfa_arm_s1f_b.
Proof.
  unfold lfa_arm_s1f_b, lfa_ret_fsm, lfa_ret_sd, lfa_desc, lfa_entry_pc. intros until jf.
  intros ST ES1 LO SPB SP62 DB SZB FF0 FFB FFM FFP TOP FRB SH AP MI.
  pose proof (AP (shad FF, 196) (FF, 1568) (or_introl eq_refl) (or_introl eq_refl)) as D1.
  pose proof (AP (shad FF, 196) (lo, SP0 - lo) (or_introl eq_refl) (or_intror (or_introl eq_refl))) as D2.
  cbn [fst snd] in D1, D2. clear AP.
  pose proof (lfa_land32 (SP0 - 192)) as PB. rewrite <- ES1 in PB.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  (* the 196 shadow bytes, one cell each *)
  destruct (lfa_cb_to_c1 _ _ _ _ _ SH) as [LZ SH1]; clear SH.
  do 196 (destruct jsh as [|? jsh]; [cbn in LZ; discriminate|]).
  destruct jsh; [|cbn in LZ; lia]. clear LZ. cbn [map] in SH1.
  assert (ESH : shad FF = Z.shiftr FF 3 + SHB).
  { unfold shad. rewrite Z.shiftr_div_pow2 by lia. reflexivity. }
  pose proof (munch_refl [(FF, FF + 24); (shad FF, shad FF + 196); (S1 + 56, S1 + 88)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  unfold lfa_top_in in TOP.
  change (CB (Z.to_nat (SP0 - 192 - S1 + 88)) jx
            :: lfa_saves ra0 s0_0 s1_0 s2_0 s3_0 s4_0 s5_0 s6_0 s7_0 s8_0 s9_0 s10_0 s11_0)
    with ([] ++ CB (Z.to_nat (SP0 - 192 - S1 + 88)) jx
            :: lfa_saves ra0 s0_0 s1_0 s2_0 s3_0 s4_0 s5_0 s6_0 s7_0 s8_0 s9_0 s10_0 s11_0) in TOP.
  apply (rw_cells_split_CB psegs m S1 [] _ jx _ [56%nat; 32%nat; Z.to_nat (SP0 - 192 - S1)]) in TOP;
    [| cbn [sum_nat]; lia].
  cbn [mk_CB_cells app] in TOP.
  (* the locals' 88 bytes stay in sight; the pad and the saves past S1 + 88 are set aside *)
  lazymatch type of TOP with
  | rw_cells _ _ _ (?c1 :: ?c2 :: ?r) => change (c1 :: c2 :: r) with ([c1; c2] ++ r) in TOP
  end.
  apply s1f_rwc_app in TOP. destruct TOP as [TOP TOPR].
  lazymatch type of TOPR with
  | rw_cells ?sg ?mm _ ?cs =>
      assert (TOPH : s1f_hide (rw_cells sg mm (S1 + 88) cs))
        by (unfold s1f_hide; eapply s1f_rwc_eq; [exact TOPR| cbn [cells_size csize]; lia])
  end.
  clear TOPR.
  (* s2 = s7 = a0 = FF; bne s2 taken *)
  zstep. zstep. zstep. zstep.
  if_cases KA; zify_cond KA; [| exfalso; lia].
  (* the plan and frame pointers; the header; s3 = shad FF *)
  do 17 zsl.
  rewrite <- ESH.
  (* the 196 shadow bytes *)
  do 197 (zstep; try fix_bp).
  zstep. zstep.
  if_cases KC; zify_cond KC.
  - do 61 (zstep; try fix_bp).
    assert (EA : Z.land ((Z.b2z (D <? 1) + -1) mod 18446744073709551616) SZ = SZ).
    { replace (D <? 1) with false by (symmetry; apply Z.ltb_ge; lia). cbn [Z.b2z].
      change ((0 + -1) mod 18446744073709551616) with (Z.ones 64).
      rewrite Z.land_comm, Z.land_ones by lia. apply Z.mod_small. lia. }
    assert (P0 : lfa_p0 D = D) by (unfold lfa_p0; destruct (Z.eqb_spec D 0); [lia| reflexivity]).
    assert (N0 : lf_n0 D SZ = SZ) by (unfold lf_n0; destruct (Z.eqb_spec D 0); [lia| reflexivity]).
    rewrite EA in TOP. rewrite P0, N0.
    apply evt_done. do 4 eexists.
    split; [reflexivity|].
    split; [eassumption|].
    split; [match goal with H : rw_cells _ ?mm FF ?cs |- _ => exact H end|].
    split; [eapply s1f_top_join; [eassumption| s1f_rest TOPH]|].
    split; [eassumption|]. split; [eassumption|]. split; eassumption.
  - subst D.
    zstep. zstep.
    do 61 (zstep; try fix_bp; try fix_lit_store).
    lazymatch type of TOP with
    | context [C8 (wz (Z.land ?x SZ))] => replace (Z.land x SZ) with 0 in TOP by (cbn; symmetry; apply Z.land_0_l)
    | _ => idtac
    end.
    replace (lfa_p0 0) with lfa_empty by reflexivity. unfold lfa_empty. change (lf_n0 0 SZ) with 0.
    apply evt_done. do 4 eexists.
    split; [reflexivity|].
    split; [eassumption|].
    split; [match goal with H : rw_cells _ ?mm FF ?cs |- _ => exact H end|].
    split; [eapply s1f_top_join; [eassumption| s1f_rest TOPH]|].
    split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.
