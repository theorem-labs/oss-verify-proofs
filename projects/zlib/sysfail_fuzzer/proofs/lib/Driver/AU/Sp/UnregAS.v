(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require F_memset RtCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ExitAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ExitKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma c8_split1SAU : forall segs m A (w : word),
  rw_cells segs m A [C8 w] -> rw_cells segs m A [CB 1 [Z_to_bv 8 (bv_unsigned w)]; CB 7 (Z_to_le_bytes 7 (Z.shiftr (bv_unsigned w) 8))].
Proof.
  intros segs m A w H. eapply InitMem.rw_cells_recast; [exact H| | |].
  - cbn. repeat split; try reflexivity; try apply length_Z_to_le_bytes.
  - cbn [cells_bytes cbytes app]. unfold le8, word_to_le_bytes. cbn [Z_to_le_bytes]. rewrite app_nil_r. reflexivity.
  - reflexivity.
Qed.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation mem := (word -> option byte).

Local Notation IMGSH_LO := ExitAS.IMGSH_LO (only parsing).
Local Notation IMGSH_HI := ExitAS.IMGSH_HI (only parsing).

Ltac xbr := first [ if_true | if_false
                  | let B := fresh "Br" in brF_t B; clear B
                  | let B := fresh "Br" in brF_f B; clear B ].
Ltac zclosed t := let v := eval vm_compute in t in is_Zlit v; change t with v in *.
Ltac znorm1 :=
  match goal with
  | |- context [bv_swrap 32 ?e] => zclosed (bv_swrap 32 e)
  | H : context [bv_swrap 32 ?e] |- _ => zclosed (bv_swrap 32 e)
  | |- context [Z.land ?a ?b] => zclosed (Z.land a b)
  | |- context [Z.lor ?a ?b] => zclosed (Z.lor a b)
  | |- context [Z.b2z ?a] => zclosed (Z.b2z a)
  end.
Ltac xstep := zstep; repeat znorm1; try xbr.

Ltac land_mod_in K :=
  rewrite ?Z_to_bv_unsigned in K; unfold bv_wrap, bv_modulus in K;
  rewrite ?Z.shiftr_div_pow2 in K by lia;
  repeat match type of K with context [Z.land ?x 7] =>
    replace (Z.land x 7) with (x mod 8) in K
      by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity)
  end.
Ltac xbrl := first [ let B := fresh "Br" in brF_t_by B ltac:(land_mod_in B; Z.div_mod_to_equations; lia); clear B
                   | let B := fresh "Br" in brF_f_by B ltac:(land_mod_in B; Z.div_mod_to_equations; lia); clear B ].
Ltac at_pc p := lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 ?q) _ _ _ _) => constr_eq q p end.
Ltac steps_to p := let p' := eval vm_compute in p in repeat (tryif at_pc p' then fail else xstep).

Notation UMAX := 18446744073709551615%Z (only parsing).

Lemma outside_decU : forall W x, outside W x \/ exists lo hi, In (lo, hi) W /\ lo <= x < hi.
Proof.
  induction W as [|[lo hi] W IH]; intros x; cbn [outside]; [left; exact I|].
  destruct (IH x) as [O|(l & h & IN & R)].
  - destruct (Z.lt_ge_cases x lo); [left; split; [lia| exact O]|].
    destruct (Z.lt_ge_cases x hi); [right; exists lo, hi; split; [left; reflexivity| lia]| left; split; [lia| exact O]].
  - right. exists l, h. split; [right; exact IN| exact R].
Qed.

Lemma mem_inv_munchU : forall W (m m' : mem), mem_inv psegsAUS m -> munch W m m' ->
  (forall x : word, (exists lo hi, In (lo, hi) W /\ lo <= bv_unsigned x < hi) -> ro_addr psegsAUS x = false) ->
  mem_inv psegsAUS m'.
Proof.
  intros W m m' MI MU RW a b E. destruct (outside_decU W (bv_unsigned a)) as [O|IN].
  - rewrite (MU a O) in E. exact (MI a b E).
  - exact (RW a IN).
Qed.

Definition uw_okSAU (W : list (Z * Z)) : Prop :=
  Forall (fun iv => (IMGSH_LO <= fst iv /\ snd iv <= IMGSH_HI) \/ (AddrAUS.d___odr_asan_gen_fa_n <= fst iv /\ snd iv <= AddrAUS.d_tramp_ext)) W.

Lemma uw_rwU : forall W (x : word), uw_okSAU W ->
  (exists lo hi, In (lo, hi) W /\ lo <= bv_unsigned x < hi) -> ro_addr psegsAUS x = false.
Proof.
  intros W x HW (lo & hi & IN & R). rewrite p_ro_addr.
  unfold uw_okSAU in HW. rewrite Forall_forall in HW. specialize (HW (lo, hi) IN). cbn [fst snd] in HW.
  apply Bool.andb_false_iff. right. apply Z.ltb_ge.
  destruct HW as [[H1 H2]|[H1 H2]]; lia.
Qed.

Lemma desc_szr_byteSAU : forall (m : mem) G b s r j o,
  rw_cells psegsAUS m G [C8 b; C8 s; C8 (Z_to_bv 64 r); CB 32 j; C8 o] ->
  rw_cells psegsAUS m (G + 16)
    [CB 1 [Z_to_bv 8 (bv_unsigned (Z_to_bv 64 r))];
     CB 7 (Z_to_le_bytes 7 (Z.shiftr (bv_unsigned (Z_to_bv 64 r)) 8))].
Proof.
  intros m G b s r j o H.
  change [C8 b; C8 s; C8 (Z_to_bv 64 r); CB 32 j; C8 o] with ([C8 b; C8 s] ++ [C8 (Z_to_bv 64 r)] ++ [CB 32 j; C8 o]) in H.
  apply Startup_kit.rw_cells_app in H. destruct H as [_ H].
  apply Startup_kit.rw_cells_app in H. destruct H as [H _].
  cbn [cells_size csize] in H.
  replace (G + Z.of_nat (8 + (8 + 0))) with (G + 16) in H by lia.
  exact (c8_split1SAU psegsAUS m (G + 16) _ H).
Qed.

Fixpoint udescsSAU (m : mem) (G : Z) (gs : list (Z * Z * Z * Z)) : Prop :=
  match gs with
  | [] => True
  | (beg, size, szr, odr) :: gs' =>
      (exists j, rw_cells psegsAUS m G [C8 (Z_to_bv 64 beg); C8 (Z_to_bv 64 size); C8 (Z_to_bv 64 szr); CB 32 j;
                                     C8 (Z_to_bv 64 odr)])
      /\ udescsSAU m (G + 64) gs'
  end.

Definition desc0_okSAU (g : Z * Z * Z * Z) : Prop :=
  let '(beg, size, szr, odr) := g in
  AddrAUS.img_lo <= beg /\ beg + szr <= AddrAUS.img_hi /\ beg mod 8 = 0 /\ szr mod 8 = 0 /\ 0 < szr /\ 0 <= size < 2 ^ 64
  /\ odr = UMAX.
Definition desc0_okb (g : Z * Z * Z * Z) : bool :=
  let '(beg, size, szr, odr) := g in
  (AddrAUS.img_lo <=? beg) && (beg + szr <=? AddrAUS.img_hi) && (beg mod 8 =? 0) && (szr mod 8 =? 0) && (0 <? szr)
  && (0 <=? size) && (size <? 2 ^ 64) && (odr =? UMAX).
Lemma desc0_ok_of_b : forall gs, forallb desc0_okb gs = true -> Forall desc0_okSAU gs.
Proof.
  induction gs as [|[[[beg size] szr] odr] gs IH]; intros H; [constructor|].
  cbn [forallb] in H. apply andb_prop in H as [H1 H2]. constructor; [| exact (IH H2)].
  unfold desc0_okb in H1. unfold desc0_okSAU.
  rewrite !Bool.andb_true_iff, !Z.leb_le, !Z.ltb_lt, !Z.eqb_eq in H1. tauto.
Qed.

Lemma udescsSAU_app : forall l1 l2 (m : mem) G,
  udescsSAU m G (l1 ++ l2) -> udescsSAU m G l1 /\ udescsSAU m (G + 64 * Z.of_nat (length l1)) l2.
Proof.
  induction l1 as [|[[[beg size] szr] odr] l1 IH]; intros l2 m G H.
  - cbn [app length] in *. split; [exact I|]. replace (G + 64 * Z.of_nat 0) with G by lia. exact H.
  - cbn [app udescsSAU] in H. destruct H as [H0 H1]. destruct (IH l2 m (G + 64) H1) as [A B].
    split; [cbn [udescsSAU]; split; [exact H0| exact A]|].
    cbn [length]. replace (G + 64 * Z.of_nat (S (length l1))) with (G + 64 + 64 * Z.of_nat (length l1)) by lia. exact B.
Qed.

Lemma udescsSAU_magree : forall gs P (m m' : mem) G, udescsSAU m G gs -> DrvAgree.magree psegsAUS P m m' ->
  (forall a, G <= a < G + 64 * Z.of_nat (length gs) -> P a) -> udescsSAU m' G gs.
Proof.
  induction gs as [|[[[beg size] szr] odr] gs IH]; intros P m m' G H MA HP; [exact I|].
  cbn [udescsSAU] in H |- *. destruct H as [(j & H0) H1]. cbn [length] in HP.
  split.
  - exists j. eapply DrvAgree.rw_cells_magree; [exact MA| exact H0|].
    intros a Ha. apply HP. cbn [cells_size csize] in Ha. lia.
  - eapply IH; [exact H1| exact MA|]. intros a Ha. apply HP. lia.
Qed.

Lemma udescsSAU_frame : forall gs W (m m' : mem) G, udescsSAU m G gs -> munch W m m' -> wmono psegsAUS m m' ->
  Forall (fun iv => fst iv < snd iv) W ->
  (forall x, G <= x < G + 64 * Z.of_nat (length gs) -> outside W x) -> 0 <= G -> udescsSAU m' G gs.
Proof.
  intros gs W m m' G H MU WM _ HO _.
  exact (udescsSAU_magree gs (fun a => outside W a) m m' G H (DrvAgree.magree_of_munch psegsAUS W m m' MU WM) HO).
Qed.

Definition row_wrSAU (m : mem) (g : Z * Z * Z * Z) : Prop :=
  let '(beg, size, szr, odr) := g in wr_at psegsAUS m (0x7fff8000 + beg / 8) (szr / 8).

Lemma rows_wr_mono : forall gs (m m' : mem), wmono psegsAUS m m' -> Forall (row_wrSAU m) gs -> Forall (row_wrSAU m') gs.
Proof.
  intros gs m m' WM H. eapply Forall_impl; [| exact H].
  intros [[[beg size] szr] odr] Hr. unfold row_wrSAU in *. eapply wr_at_transport; [exact Hr| exact WM].
Qed.

Lemma shr3_8x : forall x, Z.shiftr (8 * x) 3 = x.
Proof.
  intros x. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. rewrite Z.mul_comm. apply Z.div_mul. lia.
Qed.

Lemma wr_at_cellsU : forall (m : mem) a n, wr_at psegsAUS m a n -> AddrAUS.img_hi <= a -> 0 <= n ->
  exists junk, rw_cells psegsAUS m a [CB (Z.to_nat n) junk].
Proof.
  intros m a n (H0 & H1 & H) HI HN.
  assert (ST : stk psegsAUS m a (a + n)).
  { split; [lia|]. split; [lia|]. intros x Hx.
    assert (W : wview psegsAUS m (wa x) <> None) by (replace x with (a + (x - a)) by lia; apply H; lia).
    split; [exact W|].
    rewrite ref_wview_overlay in W by (rewrite wa_unsigned by lia; lia).
    rewrite ref_mrd_overlay by (rewrite wa_unsigned by lia; lia).
    destruct (m (wa x)) as [b|] eqn:E; [exists b; reflexivity| congruence]. }
  destruct (stk_carve psegsAUS m a (a + n) (Z.to_nat n) ST ltac:(lia)) as [_ (junk & C)].
  exists junk. replace (a + n - Z.of_nat (Z.to_nat n)) with a in C by lia. exact C.
Qed.

Section Iter. Context {rc : runConstT}.
  Variables (RNG : footprint) (sp gp tp s3 s5 s6 s8 : word) (F : bvmap 5 word) (fc : bv 32).

  Definition iter_postSAU (W : list (Z * Z)) (G k : Z) (m : mem) : machine_state -> Prop :=
    fun ms' => exists (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (m' : mem),
      ms' = MS (mkR x1 sp gp tp x5 x6 x7 x8 (Z_to_bv 64 AddrAUS.d__ZN11__sanitizer21common_flags_dont_useE) x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 2) s3 (Z_to_bv 64 (G + 64)) s5 s6 (Z_to_bv 64 AddrAUS.d__ZN14__interception11real_memsetE) s8 (Z_to_bv 64 AddrAUS.d__ZN6__asan28asan_flags_dont_use_directlyE)
                    (Z_to_bv 64 AddrAUS.d___asan_shadow_memory_dynamic_address) (Z_to_bv 64 (k - 1)) x28 x29 x30 x31)
               F (Z_to_bv 64 (if k =? 1 then (AddrAUS.f___asan_unregister_globals + 0x3c0) else (AddrAUS.f___asan_unregister_globals + 0x1bc))) fc None m' (seg_rom psegsAUS)
      /\ munch W m m' /\ wmono psegsAUS m m' /\ mem_inv psegsAUS m'.

  Lemma unreg_iter0SAU : forall (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
      (m : mem) (G k beg szr sb ln size : Z) (j : list byte),
    1 <= k < 2 ^ 32 -> AddrAUS.img_lo <= G -> G + 64 <= AddrAUS.img_hi ->
    beg = 8 * (sb - 0x7fff8000) -> szr = 8 * ln ->
    IMGSH_LO <= sb -> sb + ln <= IMGSH_HI -> 0 < ln -> 0 <= size < 2 ^ 64 ->
    rw_cells psegsAUS m G [C8 (Z_to_bv 64 beg); C8 (Z_to_bv 64 size); C8 (Z_to_bv 64 szr);
                        CB 32 j; C8 (Z_to_bv 64 UMAX)] ->
    rw_cells psegsAUS m AddrAUS.d__ZN6__asanL11asan_initedE [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)] -> rw_cells psegsAUS m (AddrAUS.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x18) [C4 (Z_to_bv 64 1)] ->
    rw_cells psegsAUS m AddrAUS.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 0x7fff8000)] -> rw_cells psegsAUS m AddrAUS.d__ZN6__asanL17can_poison_memoryE [C1 (Z_to_bv 8 1)] ->
    rw_cells psegsAUS m (AddrAUS.d__ZN11__sanitizer21common_flags_dont_useE + 0x78) [C8 (Z_to_bv 64 UMAX)] ->
    rw_cells psegsAUS m AddrAUS.d__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64 AddrAUS.f_memcpy); C8 (Z_to_bv 64 AddrAUS.f_memset)] ->
    wr_at psegsAUS m sb ln -> mem_inv psegsAUS m ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG IMGSH_LO (IMGSH_HI - IMGSH_LO) ->
    evtF psegsAUS RNG (iter_postSAU [(sb, sb + ln)] G k m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 AddrAUS.d__ZN11__sanitizer21common_flags_dont_useE) a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 2) s3 (Z_to_bv 64 G) s5 s6 (Z_to_bv 64 AddrAUS.d__ZN14__interception11real_memsetE) s8 (Z_to_bv 64 AddrAUS.d__ZN6__asan28asan_flags_dont_use_directlyE)
               (Z_to_bv 64 AddrAUS.d___asan_shadow_memory_dynamic_address) (Z_to_bv 64 k) t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f___asan_unregister_globals + 0x1bc)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until j. intros K1 GL GH EB ES SBL SBH LN SZ D AI FL SD CP CF RM WR MI RIMG RSH.
    pose proof (desc_szr_byteSAU m G _ _ _ _ _ D) as DB.
    destruct (wr_at_cellsU m sb ln WR ltac:(lia) ltac:(lia)) as (junk & SC).
    pose proof (munch_refl [(sb, sb + ln)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.

    zclosed (AddrAUS.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x18).
    zclosed (AddrAUS.d__ZN11__sanitizer21common_flags_dont_useE + 0x78).

    assert (BL : Z.land beg 7 = 0).
    { change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8. rewrite EB, Z.mul_comm. apply Z.mod_mul. lia. }
    assert (BL2 : Z.land (bv_unsigned (Z_to_bv 8 szr)) 7 = 0).
    { rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change 7 with (Z.ones 3). rewrite Z.land_ones by lia.
      change (2 ^ Z.of_N 8) with 256. change (2 ^ 3) with 8. rewrite ES. Z.div_mod_to_equations. lia. }
    steps_to (AddrAUS.f___asan_unregister_globals + 0x1e0).
    steps_to (AddrAUS.f___asan_unregister_globals + 0x2e0). rewrite BL.
    steps_to (AddrAUS.f___asan_unregister_globals + 0x2ec). rewrite BL2.

    assert (SH1 : Z.shiftr beg 3 = sb - 0x7fff8000) by (rewrite EB; apply shr3_8x).
    assert (SH2 : Z.shiftr (beg + szr + -8) 3 = sb - 0x7fff8000 + ln - 1).
    { replace (beg + szr + -8) with (8 * (sb - 0x7fff8000 + ln - 1)) by (rewrite EB, ES; lia). apply shr3_8x. }
    steps_to (AddrAUS.f___asan_unregister_globals + 0x328). rewrite SH1, SH2.
    steps_to (AddrAUS.f_memset + 0).

    replace (2147450880 + (sb - 2147450880 + ln - 1) + 1 - (2147450880 + (sb - 2147450880))) with ln by lia.
    replace (2147450880 + (sb - 2147450880 + ln - 1) + 1) with (sb + ln) by lia.
    replace (2147450880 + (sb - 2147450880)) with sb by lia.

    assert (U1 : bv_unsigned (Z_to_bv 64 sb) = sb) by (apply unsigned_lit; lia).
    assert (U2 : bv_unsigned (Z_to_bv 64 ln) = ln) by (apply unsigned_lit; lia).
    call (F_memset.memset_spec RNG).
    - rewrite U1, U2. exact SC.
    - exact MI.
    -
      steps_to (AddrAUS.f___asan_unregister_globals + 0x1b8).
      destruct (Z.eq_dec k 1) as [KE|KN].
      + subst k. xstep.
        apply evtF_done. unfold iter_postSAU.
        do 18 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM| exact MI0].
      + xstep.
        apply evtF_done. unfold iter_postSAU.
        replace (k =? 1) with false by (symmetry; apply Z.eqb_neq; exact KN).
        do 18 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM| exact MI0].
  Qed.

  Lemma unreg_iter1SAU : forall (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
      (m : mem) (G k beg szr sb ln size odr : Z) (j : list byte) (ob : byte),
    1 <= k < 2 ^ 32 -> AddrAUS.img_lo <= G -> G + 64 <= AddrAUS.img_hi ->
    beg = 8 * (sb - 0x7fff8000) -> szr = 8 * ln ->
    IMGSH_LO <= sb -> sb + ln <= IMGSH_HI -> 0 < ln -> 0 <= size < 2 ^ 64 ->
    AddrAUS.d___odr_asan_gen_fa_n <= odr < AddrAUS.d_tramp_ext -> rw_cells psegsAUS m odr [C1 ob] ->
    rw_cells psegsAUS m G [C8 (Z_to_bv 64 beg); C8 (Z_to_bv 64 size); C8 (Z_to_bv 64 szr);
                        CB 32 j; C8 (Z_to_bv 64 odr)] ->
    rw_cells psegsAUS m AddrAUS.d__ZN6__asanL11asan_initedE [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)] -> rw_cells psegsAUS m (AddrAUS.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x18) [C4 (Z_to_bv 64 1)] ->
    rw_cells psegsAUS m AddrAUS.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 0x7fff8000)] -> rw_cells psegsAUS m AddrAUS.d__ZN6__asanL17can_poison_memoryE [C1 (Z_to_bv 8 1)] ->
    rw_cells psegsAUS m (AddrAUS.d__ZN11__sanitizer21common_flags_dont_useE + 0x78) [C8 (Z_to_bv 64 UMAX)] ->
    rw_cells psegsAUS m AddrAUS.d__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64 AddrAUS.f_memcpy); C8 (Z_to_bv 64 AddrAUS.f_memset)] ->
    wr_at psegsAUS m sb ln -> mem_inv psegsAUS m ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG IMGSH_LO (IMGSH_HI - IMGSH_LO) ->
    evtF psegsAUS RNG (iter_postSAU [(sb, sb + ln); (odr, odr + 1)] G k m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 AddrAUS.d__ZN11__sanitizer21common_flags_dont_useE) a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 2) s3 (Z_to_bv 64 G) s5 s6 (Z_to_bv 64 AddrAUS.d__ZN14__interception11real_memsetE) s8 (Z_to_bv 64 AddrAUS.d__ZN6__asan28asan_flags_dont_use_directlyE)
               (Z_to_bv 64 AddrAUS.d___asan_shadow_memory_dynamic_address) (Z_to_bv 64 k) t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f___asan_unregister_globals + 0x1bc)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until ob. intros K1 GL GH EB ES SBL SBH LN SZ OR OB D AI FL SD CP CF RM WR MI RIMG RSH.
    pose proof (desc_szr_byteSAU m G _ _ _ _ _ D) as DB.
    destruct (wr_at_cellsU m sb ln WR ltac:(lia) ltac:(lia)) as (junk & SC).
    pose proof (munch_refl [(sb, sb + ln); (odr, odr + 1)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.

    assert (MIo : forall a b, m a = Some b -> ro_addr psegsAUS a = false) by exact MI.
    zclosed (AddrAUS.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x18).
    zclosed (AddrAUS.d__ZN11__sanitizer21common_flags_dont_useE + 0x78).
    assert (BL : Z.land beg 7 = 0).
    { change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8. rewrite EB, Z.mul_comm. apply Z.mod_mul. lia. }
    assert (BL2 : Z.land (bv_unsigned (Z_to_bv 8 szr)) 7 = 0).
    { rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change 7 with (Z.ones 3). rewrite Z.land_ones by lia.
      change (2 ^ Z.of_N 8) with 256. change (2 ^ 3) with 8. rewrite ES. Z.div_mod_to_equations. lia. }
    steps_to (AddrAUS.f___asan_unregister_globals + 0x1e0).
    steps_to (AddrAUS.f___asan_unregister_globals + 0x2e0). rewrite BL.
    steps_to (AddrAUS.f___asan_unregister_globals + 0x2ec). rewrite BL2.
    assert (SH1 : Z.shiftr beg 3 = sb - 0x7fff8000) by (rewrite EB; apply shr3_8x).
    assert (SH2 : Z.shiftr (beg + szr + -8) 3 = sb - 0x7fff8000 + ln - 1).
    { replace (beg + szr + -8) with (8 * (sb - 0x7fff8000 + ln - 1)) by (rewrite EB, ES; lia). apply shr3_8x. }
    steps_to (AddrAUS.f___asan_unregister_globals + 0x328). rewrite SH1, SH2.
    steps_to (AddrAUS.f_memset + 0).
    replace (2147450880 + (sb - 2147450880 + ln - 1) + 1 - (2147450880 + (sb - 2147450880))) with ln by lia.
    replace (2147450880 + (sb - 2147450880 + ln - 1) + 1) with (sb + ln) by lia.
    replace (2147450880 + (sb - 2147450880)) with sb by lia.
    assert (U1 : bv_unsigned (Z_to_bv 64 sb) = sb) by (apply unsigned_lit; lia).
    assert (U2 : bv_unsigned (Z_to_bv 64 ln) = ln) by (apply unsigned_lit; lia).
    call (F_memset.memset_spec RNG).
    - rewrite U1, U2. exact SC.
    - exact MI.
    -
      steps_to (AddrAUS.f___asan_unregister_globals + 0x27c).
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mz _) => rename mz into m2 end.

      assert (MI2 : mem_inv psegsAUS m2).
      { eapply mem_inv_munchU; [exact MIo| exact MU|]. intros xw Hxw. apply (uw_rwU [(sb, sb + ln); (odr, odr + 1)] xw); [| exact Hxw].
        unfold uw_okSAU. constructor; [left; cbn [fst snd]; lia| constructor; [right; cbn [fst snd]; lia| constructor]]. }
      destruct (Z.eq_dec k 1) as [KE|KN].
      + subst k. steps_to (AddrAUS.f___asan_unregister_globals + 0x3c0).
        apply evtF_done. unfold iter_postSAU.
        do 18 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM| exact MI2].
      + xstep.
        apply evtF_done. unfold iter_postSAU.
        replace (k =? 1) with false by (symmetry; apply Z.eqb_neq; exact KN).
        do 18 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM| exact MI2].
  Qed.

  Definition run_postSAU (G k n : Z) (m : mem) : machine_state -> Prop :=
    fun ms' => exists (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (m' : mem),
      ms' = MS (mkR x1 sp gp tp x5 x6 x7 x8 (Z_to_bv 64 AddrAUS.d__ZN11__sanitizer21common_flags_dont_useE) x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 2) s3 (Z_to_bv 64 (G + 64 * n)) s5 s6 (Z_to_bv 64 AddrAUS.d__ZN14__interception11real_memsetE) s8 (Z_to_bv 64 AddrAUS.d__ZN6__asan28asan_flags_dont_use_directlyE)
                    (Z_to_bv 64 AddrAUS.d___asan_shadow_memory_dynamic_address) (Z_to_bv 64 (k - n)) x28 x29 x30 x31)
               F (Z_to_bv 64 (if k - n =? 0 then (AddrAUS.f___asan_unregister_globals + 0x3c0) else (AddrAUS.f___asan_unregister_globals + 0x1bc))) fc None m' (seg_rom psegsAUS)
      /\ munch [(IMGSH_LO, IMGSH_HI)] m m' /\ wmono psegsAUS m m' /\ mem_inv psegsAUS m'.

  Lemma unreg_run0SAU : forall gs (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem) (G k : Z),
    Forall desc0_okSAU gs -> udescsSAU m G gs ->
    Z.of_nat (length gs) <= k < 2 ^ 32 -> 1 <= k ->
    AddrAUS.img_lo <= G -> G + 64 * Z.of_nat (length gs) <= AddrAUS.d___odr_asan_gen_fa_n ->
    rw_cells psegsAUS m AddrAUS.d__ZN6__asanL11asan_initedE [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)] -> rw_cells psegsAUS m (AddrAUS.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x18) [C4 (Z_to_bv 64 1)] ->
    rw_cells psegsAUS m AddrAUS.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 0x7fff8000)] -> rw_cells psegsAUS m AddrAUS.d__ZN6__asanL17can_poison_memoryE [C1 (Z_to_bv 8 1)] ->
    rw_cells psegsAUS m (AddrAUS.d__ZN11__sanitizer21common_flags_dont_useE + 0x78) [C8 (Z_to_bv 64 UMAX)] ->
    rw_cells psegsAUS m AddrAUS.d__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64 AddrAUS.f_memcpy); C8 (Z_to_bv 64 AddrAUS.f_memset)] ->
    Forall (row_wrSAU m) gs -> mem_inv psegsAUS m ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG IMGSH_LO (IMGSH_HI - IMGSH_LO) ->
    evtF psegsAUS RNG (run_postSAU G k (Z.of_nat (length gs)) m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 AddrAUS.d__ZN11__sanitizer21common_flags_dont_useE) a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 2) s3 (Z_to_bv 64 G) s5 s6 (Z_to_bv 64 AddrAUS.d__ZN14__interception11real_memsetE) s8 (Z_to_bv 64 AddrAUS.d__ZN6__asan28asan_flags_dont_use_directlyE)
               (Z_to_bv 64 AddrAUS.d___asan_shadow_memory_dynamic_address) (Z_to_bv 64 k) t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f___asan_unregister_globals + 0x1bc)) fc None m (seg_rom psegsAUS)).
  Proof.
    induction gs as [|[[[beg size] szr] odr] gs IH];
      intros ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m G k OK UD KL K1 GL GE AI FL SD CP CF RM RW MI RIMG RSH.
    -
      apply evtF_done. unfold run_postSAU. cbn [length] in *. change (Z.of_nat 0) with 0 in *.
      exists ra, t0, t1, t2, s0, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m.
      rewrite Z.mul_0_r, Z.add_0_r, Z.sub_0_r.
      replace (k =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      split; [reflexivity|].
      split; [apply munch_refl|]. split; [apply wmono_refl| exact MI].
    - apply Forall_cons_iff in OK as [OK0 OKs]. unfold desc0_okSAU in OK0. destruct OK0 as (B1 & B2 & B3 & B4 & B5 & B6 & B7). subst odr.
      cbn [udescsSAU] in UD. destruct UD as [(j & D) UDs].
      apply Forall_cons_iff in RW as [RW0 RWs]. unfold row_wrSAU in RW0.
      cbn [length] in KL, GE |- *. rewrite Nat2Z.inj_succ in KL, GE |- *.
      remember (0x7fff8000 + beg / 8) as sb eqn:Esb. remember (szr / 8) as ln eqn:Eln.
      assert (BE : beg = 8 * (sb - 0x7fff8000)) by (subst sb; Z.div_mod_to_equations; lia).
      assert (SE : szr = 8 * ln) by (subst ln; Z.div_mod_to_equations; lia).
      assert (SB1 : IMGSH_LO <= sb) by (subst sb; Z.div_mod_to_equations; lia).
      assert (SB2 : sb + ln <= IMGSH_HI) by (subst sb ln; Z.div_mod_to_equations; lia).
      assert (LN0 : 0 < ln) by (subst ln; Z.div_mod_to_equations; lia).
      eapply evtF_cut.
      { exact (unreg_iter0SAU ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m G k beg szr sb ln size j
                 ltac:(lia) GL ltac:(lia) BE SE SB1 SB2 LN0 B6 D AI FL SD CP CF RM RW0 MI RIMG RSH). }
      intros ms' (y1 & y5 & y6 & y7 & y8 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m' & -> & MU & WM & MI').
      assert (MUs : munch [(IMGSH_LO, IMGSH_HI)] m m').
      { eapply munch_weaken; [| exact MU]. unfold sub_fp. cbn [outside]. intros x (Hx & _). split; [lia| exact I]. }
      destruct gs as [|g gs'].
      +
        apply evtF_done. unfold run_postSAU. cbn [length] in *. change (Z.succ (Z.of_nat 0)) with 1 in *.
        exists y1, y5, y6, y7, y8, y10, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, m'.
        replace (G + 64 * 1) with (G + 64) by lia.
        replace (k - 1 =? 0) with (k =? 1) by (destruct (Z.eqb_spec k 1); destruct (Z.eqb_spec (k - 1) 0); lia).
        split; [reflexivity|]. split; [exact MUs|]. split; [exact WM| exact MI'].
      +
        replace (k =? 1) with false by (symmetry; apply Z.eqb_neq; cbn [length] in KL; lia).
        assert (TR : forall A cs, rw_cells psegsAUS m A cs -> 0 <= A -> A + Z.of_nat (cells_size cs) <= AddrAUS.img_hi ->
                     rw_cells psegsAUS m' A cs).
        { intros A cs H HA0 HA. eapply rw_cells_transport; [exact H| exact MU| exact WM|].
          cbn [disjoint_from]. split; [left; lia| exact I]. }
        eapply evtF_mono.
        { eapply (IH y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 m' (G + 64) (k - 1)).
          - exact OKs.
          - eapply udescsSAU_frame; [exact UDs| exact MU| exact WM| repeat constructor; cbn; lia| | lia].
            intros x Hx. cbn [outside]. split; [lia| exact I].
          - lia.
          - cbn [length] in KL. lia.
          - lia.
          - lia.
          - apply TR; [exact AI| lia| cbn [cells_size csize]; lia].
          - apply TR; [exact FL| lia| cbn [cells_size csize]; lia].
          - apply TR; [exact SD| lia| cbn [cells_size csize]; lia].
          - apply TR; [exact CP| lia| cbn [cells_size csize]; lia].
          - apply TR; [exact CF| lia| cbn [cells_size csize]; lia].
          - apply TR; [exact RM| lia| cbn [cells_size csize]; lia].
          - exact (rows_wr_mono _ m m' WM RWs).
          - exact MI'.
          - exact RIMG.
          - exact RSH. }
        intros ms'' (z1 & z5 & z6 & z7 & z8 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m'' & -> & MU2 & WM2 & MI2).
        exists z1, z5, z6, z7, z8, z10, z11, z12, z13, z14, z15, z16, z17, z28, z29, z30, z31, m''.
        replace (G + 64 * Z.succ (Z.of_nat (length (g :: gs')))) with (G + 64 + 64 * Z.of_nat (length (g :: gs'))) by lia.
        replace (k - Z.succ (Z.of_nat (length (g :: gs')))) with (k - 1 - Z.of_nat (length (g :: gs'))) by lia.
        split; [reflexivity|]. split; [eapply munch_trans; [exact MUs| exact MU2]|]. split; [eapply wmono_trans; [exact WM| exact WM2]| exact MI2].
  Qed.
End Iter.

Lemma unreg_gotSAU : forall (m : mem), DeflPremA.relro_noneA m ->
  ro_cells psegsAUS m (addr! (AddrAUS.sec_got_lo + 0x50))
    [C8 (Z_to_bv 64 AddrAUS.d__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv 64 AddrAUS.d__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64 AddrAUS.d___asan_shadow_memory_dynamic_address); C8 (Z_to_bv 64 AddrAUS.d__ZN6__asan10kMidMemBegE);
     C8 (Z_to_bv 64 AddrAUS.d__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64 AddrAUS.d__ZN6__asan11kHighMemEndE); C8 (Z_to_bv 64 AddrAUS.d__ZN14__interception11real_memsetE)].
Proof.
  intros m HR. apply ExitAS.ro_cells_relroSAU; [exact HR| | | |];
    first [vm_compute; reflexivity | vm_compute; exact I | vm_compute; congruence | cbn; repeat constructor].
Qed.

Lemma unreg_got30SAU : forall (m : mem), DeflPremA.relro_noneA m ->
  ro_cells psegsAUS m (addr! (AddrAUS.sec_got_lo + 0x40)) [C8 (Z_to_bv 64 AddrAUS.d__ZN11__sanitizer14PageSizeCachedE)].
Proof.
  intros m HR. apply ExitAS.ro_cells_relroSAU; [exact HR| | | |];
    first [vm_compute; reflexivity | vm_compute; exact I | vm_compute; congruence | cbn; repeat constructor].
Qed.

Definition poison_postSAU (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsAUS)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (addr! (shadow_of AddrAUS.sec_asan_globals_lo), addr! (shadow_of AddrAUS.sec_asan_globals_lo + 2328))] m m'
    /\ wmono psegsAUS m m' /\ mem_inv psegsAUS m' /\ stk psegsAUS m' lo (bv_unsigned sp).

Section Poison. Context {rc : runConstT}.
  Lemma poison_metaSAU : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    stk psegsAUS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> HIGHMEM_LO <= lo -> bv_unsigned sp <= 2 ^ 47 ->
    DeflPremA.relro_noneA m ->
    rw_cells psegsAUS m AddrAUS.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 0x7fff8000)] ->
    rw_cells psegsAUS m AddrAUS.d__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64 AddrAUS.f_memcpy); C8 (Z_to_bv 64 AddrAUS.f_memset)] ->
    rw_cells psegsAUS m (AddrAUS.d__ZN11__sanitizer21common_flags_dont_useE + 0x78) [C8 (Z_to_bv 64 UMAX)] ->
    wr_at psegsAUS m (addr! (shadow_of AddrAUS.sec_asan_globals_lo)) 2328 -> mem_inv psegsAUS m ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    rng RNG IMGSH_LO (IMGSH_HI - IMGSH_LO) ->
    evtF psegsAUS RNG (poison_postSAU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 AddrAUS.sec_asan_globals_lo) (Z_to_bv 64 18624) (Z_to_bv 64 0) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f__ZN6__asan12PoisonShadowEmmh) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until lo. intros ST LO HL SPH HR SD RM CF WR MI FSTK FIMG FSH.
    pose proof (unreg_gotSAU m HR) as GOT.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    unfold HIGHMEM_LO in HL.
    destruct (wr_at_cellsU m _ 2328 WR ltac:(lia) ltac:(lia)) as (junk & SC).
    pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (addr! (shadow_of AddrAUS.sec_asan_globals_lo), addr! (shadow_of AddrAUS.sec_asan_globals_lo + 2328))] m) as MU.
    pose proof (wmono_refl psegsAUS m) as WM.
    zclosed (AddrAUS.d__ZN11__sanitizer21common_flags_dont_useE + 0x78).
    xstep. carve_frame 64%nat ST.
    steps_to (AddrAUS.f__ZN6__asan12PoisonShadowEmmh + 0x230).
    steps_to (AddrAUS.f__ZN6__asan12PoisonShadowEmmh + 0x2ac).
    steps_to (AddrAUS.f__ZN6__asan12PoisonShadowEmmh + 0x398).
    release_frame FR ST (bv_unsigned sp).
    xstep. xstep.

    repeat match goal with |- context [Z_to_bv 64 ?e] => tryif is_Zlit e then fail else zclosed e end.
    assert (U1 : bv_unsigned (Z_to_bv 64 (addr! (shadow_of AddrAUS.sec_asan_globals_lo))) = addr! (shadow_of AddrAUS.sec_asan_globals_lo))
      by (vm_compute; reflexivity).
    assert (U2 : bv_unsigned (Z_to_bv 64 2328) = 2328) by (vm_compute; reflexivity).
    call (F_memset.memset_spec RNG).
    - rewrite U1, U2. exact SC.
    - exact MI.
    - finish.
  Qed.
End Poison.

Definition UDESCS_SAU_R0 : list (Z * Z * Z * Z) :=
  [(AddrAUS.d_dsl____str__1, 85, 128, UMAX); (AddrAUS.d_dsl____str__2, 13, 32, UMAX); (AddrAUS.d_dsl____str__3, 25, 64, UMAX);
   (AddrAUS.d_dsl____str__4, 13, 32, UMAX); (AddrAUS.d_dsl____str__5, 26, 64, UMAX); (AddrAUS.d_dsl____str__6, 43, 96, UMAX);
   (AddrAUS.d_dsl____str__7, 5, 32, UMAX); (AddrAUS.d_dsl____str__8, 5, 32, UMAX); (AddrAUS.d_dsl____str__9, 25, 64, UMAX);
   (AddrAUS.d_dsl____str__10, 34, 96, UMAX); (AddrAUS.d_dsl____str__11, 41, 96, UMAX); (AddrAUS.d_dsl____str__12, 24, 64, UMAX);
   (AddrAUS.d_dsl____str__13, 34, 96, UMAX); (AddrAUS.d_dsl____str__14, 31, 64, UMAX); (AddrAUS.d_dsl____str__15, 24, 64, UMAX);
   (AddrAUS.d_dsl____str__16, 32, 64, UMAX); (AddrAUS.d_dsl____str__17, 39, 96, UMAX); (AddrAUS.d_dsl____str__18, 24, 64, UMAX);
   (AddrAUS.d___str__19, 32, 64, UMAX); (AddrAUS.d___str__20, 39, 96, UMAX); (AddrAUS.d___str__21, 23, 64, UMAX);
   (AddrAUS.d___str__22, 31, 64, UMAX); (AddrAUS.d___str__23, 30, 64, UMAX); (AddrAUS.d___str__24, 50, 96, UMAX);
   (AddrAUS.d___str__25, 45, 96, UMAX); (AddrAUS.d___str__26, 66, 128, UMAX); (AddrAUS.d___str__27, 7, 32, UMAX);
   (AddrAUS.d___str__28, 1, 32, UMAX); (AddrAUS.d___str__29, 25, 64, UMAX); (AddrAUS.d___str__30, 34, 96, UMAX);
   (AddrAUS.d___str__31, 28, 64, UMAX); (AddrAUS.d___str__32, 71, 128, UMAX); (AddrAUS.d___str__33, 28, 64, UMAX);
   (AddrAUS.d___str__34, 40, 96, UMAX); (AddrAUS.d___str__36, 40, 96, UMAX); (AddrAUS.d___str__37, 78, 128, UMAX);
   (AddrAUS.d___str__38, 29, 64, UMAX); (AddrAUS.d___str__39, 10, 32, UMAX); (AddrAUS.d___str__40, 24, 64, UMAX);
   (AddrAUS.d___str__41, 6, 32, UMAX); (AddrAUS.d___str__42, 18, 64, UMAX); (AddrAUS.d___str__43, 41, 96, UMAX);
   (AddrAUS.d___str__44, 4, 32, UMAX); (AddrAUS.d___str__45, 49, 96, UMAX); (AddrAUS.d___str__46, 47, 96, UMAX);
   (AddrAUS.d___str__47, 36, 96, UMAX); (AddrAUS.d___str__48, 37, 96, UMAX); (AddrAUS.d___str__49, 24, 64, UMAX);
   (AddrAUS.d___str__50, 7, 32, UMAX); (AddrAUS.d___str__51, 62, 96, UMAX); (AddrAUS.d___str__52, 49, 96, UMAX);
   (AddrAUS.d_dsl_step__flushes, 28, 64, UMAX); (AddrAUS.d___str__53, 55, 96, UMAX); (AddrAUS.d___str__54, 68, 128, UMAX);
   (AddrAUS.d___str__55, 16, 32, UMAX); (AddrAUS.d___str__56, 29, 64, UMAX); (AddrAUS.d___str__57, 30, 64, UMAX);
   (AddrAUS.d___str__58, 32, 64, UMAX); (AddrAUS.d___str__59, 25, 64, UMAX); (AddrAUS.d___str__60, 24, 64, UMAX);
   (AddrAUS.d___str__61, 48, 96, UMAX); (AddrAUS.d___str__62, 32, 64, UMAX); (AddrAUS.d_dsl_step__flushes__63, 20, 64, UMAX);
   (AddrAUS.d___str__64, 55, 96, UMAX); (AddrAUS.d___str__65, 4, 32, UMAX); (AddrAUS.d___str__66, 20, 64, UMAX);
   (AddrAUS.d___str__67, 40, 96, UMAX); (AddrAUS.d___str__68, 16, 32, UMAX); (AddrAUS.d___str__69, 27, 64, UMAX);
   (AddrAUS.d___str__70, 43, 96, UMAX); (AddrAUS.d___str__71, 43, 96, UMAX); (AddrAUS.d___str__72, 24, 64, UMAX);
   (AddrAUS.d___str__73, 4, 32, UMAX); (AddrAUS.d___str__74, 4, 32, UMAX); (AddrAUS.d___str__75, 55, 96, UMAX);
   (AddrAUS.d___str__76, 46, 96, UMAX); (AddrAUS.d___str__77, 63, 96, UMAX); (AddrAUS.d___str__78, 58, 96, UMAX);
   (AddrAUS.d___str__79, 5, 32, UMAX); (AddrAUS.d___str__80, 4, 32, UMAX); (AddrAUS.d___str__81, 9, 32, UMAX);
   (AddrAUS.d___str__82, 36, 96, UMAX); (AddrAUS.d___str__83, 30, 64, UMAX); (AddrAUS.d___str__84, 8, 32, UMAX);
   (AddrAUS.d___str__85, 26, 64, UMAX); (AddrAUS.d___str__86, 77, 128, UMAX); (AddrAUS.d___str__87, 40, 96, UMAX);
   (AddrAUS.d___str__88, 29, 64, UMAX); (AddrAUS.d___str__89, 39, 96, UMAX); (AddrAUS.d___str__90, 37, 96, UMAX);
   (AddrAUS.d_dsl_step__sizes, 84, 128, UMAX); (AddrAUS.d___str__91, 32, 64, UMAX); (AddrAUS.d___str__92, 40, 96, UMAX);
   (AddrAUS.d___str__93, 36, 96, UMAX); (AddrAUS.d___str__94, 7, 32, UMAX); (AddrAUS.d___str__95, 52, 96, UMAX);
   (AddrAUS.d___str__96, 33, 96, UMAX); (AddrAUS.d___str__97, 29, 64, UMAX); (AddrAUS.d___str__98, 38, 96, UMAX);
   (AddrAUS.d___str__99, 7, 32, UMAX); (AddrAUS.d___str__100, 37, 96, UMAX); (AddrAUS.d___str__101, 46, 96, UMAX);
   (AddrAUS.d___str__102, 27, 64, UMAX); (AddrAUS.d___str__103, 28, 64, UMAX); (AddrAUS.d___str__104, 3, 32, UMAX);
   (AddrAUS.d___str__105, 3, 32, UMAX); (AddrAUS.d___str__106, 3, 32, UMAX); (AddrAUS.d___str__107, 3, 32, UMAX);
   (AddrAUS.d___str__108, 3, 32, UMAX); (AddrAUS.d___str__109, 13, 32, UMAX); (AddrAUS.d___str__110, 5, 32, UMAX);
   (AddrAUS.d___str__111, 5, 32, UMAX); (AddrAUS.d___str__112, 8, 32, UMAX); (AddrAUS.d___str__113, 36, 96, UMAX);
   (AddrAUS.d___str__114, 29, 64, UMAX); (AddrAUS.d___str__115, 43, 96, UMAX); (AddrAUS.d___str__116, 24, 64, UMAX);
   (AddrAUS.d___str__117, 17, 64, UMAX); (AddrAUS.d___str__118, 26, 64, UMAX); (AddrAUS.d___str__119, 14, 32, UMAX);
   (AddrAUS.d___str__120, 24, 64, UMAX); (AddrAUS.d___str__121, 27, 64, UMAX); (AddrAUS.d___str__122, 17, 64, UMAX);
   (AddrAUS.d___str__123, 6, 32, UMAX); (AddrAUS.d___str__124, 38, 96, UMAX); (AddrAUS.d___str__135, 9, 32, UMAX);
   (AddrAUS.d___str__136, 10, 32, UMAX); (AddrAUS.d___str__137, 9, 32, UMAX); (AddrAUS.d___str__138, 10, 32, UMAX);
   (AddrAUS.d___str__139, 8, 32, UMAX); (AddrAUS.d___str__140, 10, 32, UMAX); (AddrAUS.d___str__141, 12, 32, UMAX);
   (AddrAUS.d___str__142, 12, 32, UMAX); (AddrAUS.d___str__143, 11, 32, UMAX); (AddrAUS.d___str__144, 10, 32, UMAX);
   (AddrAUS.d___str__145, 9, 32, UMAX); (AddrAUS.d___str__146, 10, 32, UMAX); (AddrAUS.d___str__147, 9, 32, UMAX);
   (AddrAUS.d___str__148, 9, 32, UMAX); (AddrAUS.d___str__149, 9, 32, UMAX); (AddrAUS.d___str__150, 4, 32, UMAX);
   (AddrAUS.d___str__151, 9, 32, UMAX); (AddrAUS.d___str__152, 7, 32, UMAX); (AddrAUS.d___str__153, 9, 32, UMAX);
   (AddrAUS.d___str__154, 9, 32, UMAX); (AddrAUS.d___str__155, 12, 32, UMAX); (AddrAUS.d___str__156, 9, 32, UMAX);
   (AddrAUS.d___str__157, 8, 32, UMAX); (AddrAUS.d___str__158, 9, 32, UMAX); (AddrAUS.d___str__159, 8, 32, UMAX);
   (AddrAUS.d___str__160, 9, 32, UMAX); (AddrAUS.d___str__161, 10, 32, UMAX); (AddrAUS.d___str__162, 13, 32, UMAX);
   (AddrAUS.d___str__163, 8, 32, UMAX); (AddrAUS.d___str__164, 9, 32, UMAX); (AddrAUS.d___str__165, 8, 32, UMAX);
   (AddrAUS.d___str__166, 10, 32, UMAX); (AddrAUS.d___str__167, 8, 32, UMAX); (AddrAUS.d___str__168, 9, 32, UMAX);
   (AddrAUS.d___str__169, 10, 32, UMAX); (AddrAUS.d___str__170, 8, 32, UMAX); (AddrAUS.d___str__171, 8, 32, UMAX);
   (AddrAUS.d___str__172, 10, 32, UMAX); (AddrAUS.d___str__173, 9, 32, UMAX); (AddrAUS.d___str__174, 8, 32, UMAX);
   (AddrAUS.d___str__175, 10, 32, UMAX); (AddrAUS.d___str__176, 8, 32, UMAX); (AddrAUS.d___str__177, 10, 32, UMAX);
   (AddrAUS.d___str__178, 7, 32, UMAX); (AddrAUS.d___str__179, 10, 32, UMAX); (AddrAUS.d___str__180, 12, 32, UMAX);
   (AddrAUS.d___str__181, 9, 32, UMAX); (AddrAUS.d___str__182, 9, 32, UMAX); (AddrAUS.d___str__183, 2, 32, UMAX);
   (AddrAUS.d___str__184, 26, 64, UMAX); (AddrAUS.d___str__185, 12, 32, UMAX); (AddrAUS.d___str__186, 41, 96, UMAX);
   (AddrAUS.d___str__187, 41, 96, UMAX); (AddrAUS.d___str__188, 22, 64, UMAX); (AddrAUS.d___str__189, 59, 96, UMAX);
   (AddrAUS.d___str__190, 12, 32, UMAX); (AddrAUS.d___str__191, 11, 32, UMAX); (AddrAUS.d___str__192, 11, 32, UMAX);
   (AddrAUS.d_build_mode__base, 5, 32, UMAX); (AddrAUS.d_build_mode__extra, 22, 64, UMAX); (AddrAUS.d_switch__table__dsl_step, 28, 64, UMAX);
   (AddrAUS.d_compress____str, 4, 32, UMAX); (AddrAUS.d_crc_table, 1024, 1280, UMAX); (AddrAUS.d_crc_braid_table, 4096, 5120, UMAX);
   (AddrAUS.d_x2n_table, 128, 160, UMAX); (AddrAUS.d_gzlib____str, 8, 32, UMAX); (AddrAUS.d_gzlib____str__1, 14, 32, UMAX);
   (AddrAUS.d_gzlib____str__2, 1, 32, UMAX); (AddrAUS.d_gzlib____str__3, 7, 32, UMAX); (AddrAUS.d_gzlib____str__4, 3, 32, UMAX);
   (AddrAUS.d_gzlib____str__5, 3, 32, UMAX); (AddrAUS.d_gzread____str, 31, 64, UMAX); (AddrAUS.d_gzread____str__1, 33, 96, UMAX);
   (AddrAUS.d_gzread____str__2, 31, 64, UMAX); (AddrAUS.d_gzread____str__3, 23, 64, UMAX); (AddrAUS.d_gzread____str__4, 39, 96, UMAX);
   (AddrAUS.d_gzread____str__5, 14, 32, UMAX); (AddrAUS.d_gzread____str__6, 22, 64, UMAX); (AddrAUS.d_gzread____str__7, 4, 32, UMAX);
   (AddrAUS.d_gzread____str__8, 14, 32, UMAX); (AddrAUS.d_gzwrite____str, 37, 96, UMAX); (AddrAUS.d_gzwrite____str__1, 33, 96, UMAX);
   (AddrAUS.d_gzwrite____str__2, 34, 96, UMAX); (AddrAUS.d_gzwrite____str__3, 26, 64, UMAX); (AddrAUS.d_gzwrite____str__4, 14, 32, UMAX);
   (AddrAUS.d_gzwrite____str__5, 4, 32, UMAX); (AddrAUS.d_gzwrite____str__6, 39, 96, UMAX); (AddrAUS.d_inflate__order, 38, 96, UMAX);
   (AddrAUS.d_inflate____str__1, 23, 64, UMAX); (AddrAUS.d_inflate____str__2, 27, 64, UMAX); (AddrAUS.d_inflate____str__3, 20, 64, UMAX);
   (AddrAUS.d_inflate____str__4, 25, 64, UMAX); (AddrAUS.d_inflate____str__5, 20, 64, UMAX); (AddrAUS.d_inflate____str__6, 19, 64, UMAX);
   (AddrAUS.d_inflate____str__7, 29, 64, UMAX); (AddrAUS.d_inflate____str__8, 36, 96, UMAX); (AddrAUS.d_inflate____str__9, 25, 64, UMAX);
   (AddrAUS.d_inflate____str__10, 26, 64, UMAX); (AddrAUS.d_inflate____str__11, 37, 96, UMAX); (AddrAUS.d_inflate____str__12, 28, 64, UMAX);
   (AddrAUS.d_inflate____str__13, 22, 64, UMAX); (AddrAUS.d_inflate____str__14, 28, 64, UMAX); (AddrAUS.d_inflate____str__15, 22, 64, UMAX);
   (AddrAUS.d_inflate____str__16, 30, 64, UMAX); (AddrAUS.d_inflate____str__17, 21, 64, UMAX); (AddrAUS.d_inflate____str__18, 23, 64, UMAX);
   (AddrAUS.d_inflateBack__order, 38, 96, UMAX); (AddrAUS.d_infback____str__1, 19, 64, UMAX); (AddrAUS.d_infback____str__2, 29, 64, UMAX);
   (AddrAUS.d_infback____str__3, 36, 96, UMAX); (AddrAUS.d_infback____str__4, 25, 64, UMAX); (AddrAUS.d_infback____str__5, 26, 64, UMAX);
   (AddrAUS.d_infback____str__6, 37, 96, UMAX); (AddrAUS.d_infback____str__7, 28, 64, UMAX); (AddrAUS.d_infback____str__8, 22, 64, UMAX);
   (AddrAUS.d_infback____str__9, 28, 64, UMAX); (AddrAUS.d_infback____str__10, 22, 64, UMAX); (AddrAUS.d_infback____str__11, 30, 64, UMAX);
   (AddrAUS.d_inflate_table__lbase, 62, 96, UMAX); (AddrAUS.d_inflate_table__lext, 62, 96, UMAX); (AddrAUS.d_inflate_table__dbase, 64, 96, UMAX);
   (AddrAUS.d_inflate_table__dext, 64, 96, UMAX); (AddrAUS.d_lenfix, 2048, 2560, UMAX); (AddrAUS.d_distfix, 128, 160, UMAX);
   (AddrAUS.d_inffast____str, 30, 64, UMAX); (AddrAUS.d_inffast____str__1, 22, 64, UMAX); (AddrAUS.d_inffast____str__2, 28, 64, UMAX)].
Definition UDESCS_SAU_O252 : list (Z * Z * Z * Z) :=
  [(AddrAUS.d__dist_code, 512, 640, AddrAUS.d___odr_asan_gen__dist_code)].
Definition UDESCS_SAU_O253 : list (Z * Z * Z * Z) :=
  [(AddrAUS.d__length_code, 256, 320, AddrAUS.d___odr_asan_gen__length_code)].
Definition UDESCS_SAU_R254 : list (Z * Z * Z * Z) :=
  [(AddrAUS.d_static_ltree, 1152, 1440, UMAX); (AddrAUS.d_static_dtree, 120, 160, UMAX); (AddrAUS.d_extra_lbits, 116, 160, UMAX);
   (AddrAUS.d_extra_dbits, 120, 160, UMAX); (AddrAUS.d_extra_blbits, 76, 128, UMAX); (AddrAUS.d_bl_order, 19, 64, UMAX);
   (AddrAUS.d_base_length, 116, 160, UMAX); (AddrAUS.d_base_dist, 120, 160, UMAX); (AddrAUS.d_uncompr____str, 4, 32, UMAX);
   (AddrAUS.d_zutil____str, 16, 32, UMAX); (AddrAUS.d_zutil____str__1, 11, 32, UMAX); (AddrAUS.d_zutil____str__2, 1, 32, UMAX);
   (AddrAUS.d_zutil____str__3, 11, 32, UMAX); (AddrAUS.d_zutil____str__4, 13, 32, UMAX); (AddrAUS.d_zutil____str__5, 11, 32, UMAX);
   (AddrAUS.d_zutil____str__6, 20, 64, UMAX); (AddrAUS.d_zutil____str__7, 13, 32, UMAX); (AddrAUS.d_zutil____str__8, 21, 64, UMAX);
   (AddrAUS.d_zutil____str__9, 4, 32, UMAX); (AddrAUS.d_switch__table__dsl_op_name, 392, 512, UMAX); (AddrAUS.d_configuration_table, 160, 192, UMAX);
   (AddrAUS.d_static_l_desc, 32, 64, UMAX); (AddrAUS.d_static_d_desc, 32, 64, UMAX); (AddrAUS.d_static_bl_desc, 32, 64, UMAX)].
Definition UDESCS_SAU_O278 : list (Z * Z * Z * Z) :=
  [(AddrAUS.d_z_errmsg, 80, 128, AddrAUS.d___odr_asan_gen_z_errmsg)].
Definition UDESCS_SAU_O279 : list (Z * Z * Z * Z) :=
  [(AddrAUS.d_fa_n, 4, 32, AddrAUS.d___odr_asan_gen_fa_n)].
Definition UDESCS_SAU_R280 : list (Z * Z * Z * Z) :=
  [(AddrAUS.d_dsl_alloc_armed, 1, 32, UMAX); (AddrAUS.d_ser_win, 32768, 40960, UMAX); (AddrAUS.d_fa_ready, 1, 32, UMAX);
   (AddrAUS.d_ihdr, 48, 96, UMAX); (AddrAUS.d_sc_in, 8, 32, UMAX); (AddrAUS.d_sc_out, 8, 32, UMAX);
   (AddrAUS.d_sc_dict, 8, 32, UMAX); (AddrAUS.d_sc_win, 8, 32, UMAX); (AddrAUS.d_sc_file, 65536, 81920, UMAX);
   (AddrAUS.d_sc_io, 32769, 40992, UMAX); (AddrAUS.d_sc_astr, 40001, 50016, UMAX)].
Definition UDESCS_SAU : list (Z * Z * Z * Z) :=
  UDESCS_SAU_R0 ++ UDESCS_SAU_O252 ++ UDESCS_SAU_O253 ++ UDESCS_SAU_R254 ++ UDESCS_SAU_O278 ++ UDESCS_SAU_O279 ++ UDESCS_SAU_R280.
Lemma UDESCS_SAU_len : length UDESCS_SAU = 291%nat.
Proof. reflexivity. Qed.
Lemma UD_R0_len : length UDESCS_SAU_R0 = 252%nat.
Proof. reflexivity. Qed.
Lemma UD_R254_len : length UDESCS_SAU_R254 = 24%nat.
Proof. reflexivity. Qed.
Lemma UD_R280_len : length UDESCS_SAU_R280 = 11%nat.
Proof. reflexivity. Qed.

Definition UPRE_SAU (m : mem) : Prop :=
  rw_cells psegsAUS m (AddrAUS.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x18) [C4 (Z_to_bv 64 1)]
  /\ rw_cells psegsAUS m AddrAUS.d__ZN6__asanL14mu_for_globalsE [C8 (Z_to_bv 64 0)]
  /\ udescsSAU m AddrAUS.sec_asan_globals_lo UDESCS_SAU
  /\ (exists o, rw_cells psegsAUS m AddrAUS.d___odr_asan_gen_fa_n [C1 o]) /\ (exists o, rw_cells psegsAUS m AddrAUS.d___odr_asan_gen__dist_code [C1 o])
  /\ (exists o, rw_cells psegsAUS m AddrAUS.d___odr_asan_gen__length_code [C1 o]) /\ (exists o, rw_cells psegsAUS m AddrAUS.d___odr_asan_gen_z_errmsg [C1 o])
  /\ Mem.wr_at psegsAUS m (ShadowA.shadow_of AddrAUS.img_lo) (addr! ((AddrAUS.d_zutil____str__9 + 32 - AddrAUS.img_lo) / 8))
  /\ Mem.wr_at psegsAUS m (ShadowA.shadow_of AddrAUS.d_fa_n) (addr! ((AddrAUS.d_sc_astr + 50016 - AddrAUS.d_fa_n) / 8))
  /\ Mem.wr_at psegsAUS m (ShadowA.shadow_of AddrAUS.sec_asan_globals_lo) 2328.

Definition UADDR_SAU (a : Z) : Prop :=
  ((AddrAUS.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x18) <= a < (AddrAUS.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x1c))
  \/ (AddrAUS.d__ZN6__asanL14mu_for_globalsE <= a < (AddrAUS.d__ZN6__asanL14mu_for_globalsE + 0x8))
  \/ (AddrAUS.sec_asan_globals_lo <= a < AddrAUS.sec_asan_globals_hi) \/ (AddrAUS.d___odr_asan_gen_fa_n <= a < AddrAUS.d_tramp_ext)
  \/ (ShadowA.shadow_of AddrAUS.img_lo <= a < ShadowA.shadow_of AddrAUS.img_lo + (addr! ((AddrAUS.d_zutil____str__9 + 32 - AddrAUS.img_lo) / 8)))
  \/ (ShadowA.shadow_of AddrAUS.d_fa_n <= a < ShadowA.shadow_of AddrAUS.d_fa_n + (addr! ((AddrAUS.d_sc_astr + 50016 - AddrAUS.d_fa_n) / 8)))
  \/ (ShadowA.shadow_of AddrAUS.sec_asan_globals_lo <= a < ShadowA.shadow_of AddrAUS.sec_asan_globals_lo + 2328).

Lemma UADDR_SAU_ok : forall a, UADDR_SAU a ->
  (AddrAUS.img_lo <= a < AddrAUS.img_hi \/ ExitAS.IMGSH_LO <= a < ExitAS.IMGSH_HI)
  /\ ~ (ExitKitSAU.EX_LOCK <= a < ExitKitSAU.EX_LOCK + 4) /\ ~ (ExitKitSAU.EX_ATX <= a < ExitKitSAU.EX_ATX + 24)
  /\ ~ (ExitKitSAU.EX_FIN <= a < ExitKitSAU.EX_FIN + 1).
Proof.
  intros a H. unfold UADDR_SAU in H.
  zclosed (ShadowA.shadow_of AddrAUS.img_lo). zclosed (ShadowA.shadow_of AddrAUS.d_fa_n).
  zclosed (ShadowA.shadow_of AddrAUS.sec_asan_globals_lo).
  lia.
Qed.

Lemma UPRE_SAU_frame : forall (m m' : mem), UPRE_SAU m -> DrvAgree.magree psegsAUS UADDR_SAU m m' -> UPRE_SAU m'.
Proof.
  intros m m' (H1 & H2 & D & (o1 & O1) & (o2 & O2) & (o3 & O3) & (o4 & O4) & W1 & W2 & W3) AG.
  assert (TR : forall A cs, rw_cells psegsAUS m A cs -> (forall a, A <= a < A + Z.of_nat (cells_size cs) -> UADDR_SAU a) ->
                            rw_cells psegsAUS m' A cs)
    by (intros A cs H HA; exact (DrvAgree.rw_cells_magree psegsAUS _ _ _ _ _ AG H HA)).
  assert (TW : forall A n, Mem.wr_at psegsAUS m A n -> (forall a, A <= a < A + n -> UADDR_SAU a) -> Mem.wr_at psegsAUS m' A n)
    by (intros A n H HA; exact (DrvAgree.wr_at_magree psegsAUS _ _ _ _ _ AG H HA)).
  unfold UPRE_SAU.
  split; [apply TR; [exact H1| intros a Ha; cbn [cells_size csize Nat.add] in Ha; unfold UADDR_SAU; lia]|].
  split; [apply TR; [exact H2| intros a Ha; cbn [cells_size csize Nat.add] in Ha; unfold UADDR_SAU; lia]|].
  split; [eapply udescsSAU_magree; [exact D| exact AG|]; rewrite UDESCS_SAU_len; intros a Ha; unfold UADDR_SAU; lia|].
  split; [exists o1; apply TR; [exact O1| intros a Ha; cbn [cells_size csize Nat.add] in Ha; unfold UADDR_SAU; lia]|].
  split; [exists o2; apply TR; [exact O2| intros a Ha; cbn [cells_size csize Nat.add] in Ha; unfold UADDR_SAU; lia]|].
  split; [exists o3; apply TR; [exact O3| intros a Ha; cbn [cells_size csize Nat.add] in Ha; unfold UADDR_SAU; lia]|].
  split; [exists o4; apply TR; [exact O4| intros a Ha; cbn [cells_size csize Nat.add] in Ha; unfold UADDR_SAU; lia]|].
  split; [apply TW; [exact W1| intros a Ha; unfold UADDR_SAU; lia]|].
  split; [apply TW; [exact W2| intros a Ha; unfold UADDR_SAU; lia]|].
  apply TW; [exact W3| intros a Ha; unfold UADDR_SAU; lia].
Qed.

Lemma unreg_rodataSAU : forall (m : mem), mem_inv psegsAUS m ->
  ro_cells psegsAUS m (addr! (AddrAUS.sec_rodata_lo + 248))
    [CB 8 [Z_to_bv 8 0xff; Z_to_bv 8 0xff; Z_to_bv 8 0x0f; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0xff; Z_to_bv 8 0xff; Z_to_bv 8 0xaf]].
Proof.
  intros m MI.
  apply (ro_cells_image psegsAUS m (addr! (AddrAUS.sec_rodata_lo + 248))
           [Z_to_bv 8 0xff; Z_to_bv 8 0xff; Z_to_bv 8 0x0f; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0xff; Z_to_bv 8 0xff; Z_to_bv 8 0xaf] MI);
    [vm_compute; reflexivity| lia| cbn [length Z.of_nat]; lia].
Qed.

Definition row_inb (lo n : Z) (g : Z * Z * Z * Z) : bool :=
  let '(beg, size, szr, odr) := g in (lo <=? 0x7fff8000 + beg / 8) && (0x7fff8000 + beg / 8 + szr / 8 <=? lo + n).
Lemma rows_wr_of_b : forall (m : mem) gs l1 n1 l2 n2 l3 n3,
  wr_at psegsAUS m l1 n1 -> wr_at psegsAUS m l2 n2 -> wr_at psegsAUS m l3 n3 ->
  forallb (fun g => row_inb l1 n1 g || row_inb l2 n2 g || row_inb l3 n3 g) gs = true ->
  Forall (row_wrSAU m) gs.
Proof.
  intros m gs l1 n1 l2 n2 l3 n3 H1 H2 H3 B. rewrite forallb_forall in B. rewrite Forall_forall.
  intros [[[beg size] szr] odr] I. specialize (B _ I). cbn [row_wrSAU]. unfold row_inb in B.
  apply orb_true_iff in B as [B|B]; [apply orb_true_iff in B as [B|B]|];
    apply andb_true_iff in B as [Ba Bb]; apply Z.leb_le in Ba, Bb.
  - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.wr_at_sub psegsAUS m l1 n1); [exact H1| exact Ba| exact Bb].
  - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.wr_at_sub psegsAUS m l2 n2); [exact H2| exact Ba| exact Bb].
  - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.wr_at_sub psegsAUS m l3 n3); [exact H3| exact Ba| exact Bb].
Qed.

Lemma carve176U : forall (m : mem) lo hi, stk psegsAUS m lo hi -> lo <= hi - 176 ->
  stk psegsAUS m lo (hi + -176) /\
  exists b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 : list byte,
    rw_cells psegsAUS m (hi + -176)
      [CB 8 b0; CB 8 b1; CB 8 b2; CB 8 b3; CB 8 b4; CB 8 b5; CB 8 b6; CB 8 b7; CB 8 b8; CB 8 b9; CB 8 b10;
       CB 8 b11; CB 8 b12; CB 8 b13; CB 8 b14; CB 8 b15; CB 8 b16; CB 8 b17; CB 8 b18; CB 8 b19; CB 8 b20; CB 8 b21].
Proof.
  intros m lo hi ST H. destruct (stk_carve psegsAUS m lo hi 176 ST ltac:(lia)) as [ST' [junk FR]].
  replace (hi - Z.of_nat 176) with (hi + -176) in ST', FR by lia.
  split; [exact ST'|].
  pose proof (rw_cells_split_CB psegsAUS m (hi + -176) [] 176 junk [] (repeat 8%nat 22) FR eq_refl) as S.
  cbn [app mk_CB_cells repeat] in S.
  do 22 eexists. exact S.
Qed.

Ltac relro_nowU HR MU := eapply ExitAS.relro_keepSAU; [exact HR| exact MU| intros i Hi;
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_LO,
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_HI in Hi; cbn [outside]; repeat split; try exact I; lia].
Ltac closersU HR MU := try solve [assumption | reflexivity | lia | unfold HIGHMEM_LO; lia
  | lazymatch goal with |- @eq _ _ _ => vm_compute; reflexivity end
  | lazymatch goal with |- DeflPremA.relro_noneA _ => relro_nowU HR MU end].
Ltac at_callU := match goal with |- evtF _ _ _ _ => idtac | |- ?G => fail 100 "UNSOLVED-PREMISE" G end.
Ltac st_againU ST := try clear ST; lazymatch goal with H : stk psegsAUS _ _ _ |- _ => rename H into ST end.

Ltac callw tac :=
  lazymatch goal with
  | |- evtF ?segs _ _ (MS _ _ _ _ _ ?m _) =>
      eapply evtF_cut; [ tac | post_call segs m ];
      try (lazymatch goal with |- rng _ _ _ => solve_rng end)
  end.

Section Top. Context {rc : runConstT}.

  Ltac gnormU H := lazymatch type of H with udescsSAU _ ?g _ => zclosed g end.
  Ltac zlitsU := repeat match goal with |- context [Z_to_bv 64 ?e] => tryif is_Zlit e then fail else zclosed e end.
  Ltac grpU MU WM HR W1 W2 W4 :=
    first [ solve [apply desc0_ok_of_b; vm_compute; reflexivity]
          | solve [eapply udescsSAU_frame; [eassumption| exact MU| exact WM
                   | repeat (apply Forall_cons; [cbn [fst snd]; lia|]); apply Forall_nil
                   | let xq := fresh "xq" in let Hxq := fresh "Hxq" in
                     intros xq Hxq; rewrite ?UDESCS_SAU_len, ?UD_R0_len, ?UD_R254_len, ?UD_R280_len in Hxq; cbn [outside];
                     repeat split; try exact I; lia
                   | lia]]
          | solve [eapply rows_wr_mono; [exact WM| eassumption]]
          | lazymatch goal with |- rw_cells _ _ _ _ => solve [eassumption] end
          | solve [rewrite ?UD_R0_len, ?UD_R254_len, ?UD_R280_len; lia]
          | solve [first [ eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.wr_at_sub psegsAUS _ _ _ _ _ W1); lia
                         | eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.wr_at_sub psegsAUS _ _ _ _ _ W2); lia
                         | eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.wr_at_sub psegsAUS _ _ _ _ _ W4); lia ]]
          | solve [eapply wr_at_transport; [| exact WM];
                   first [ eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.wr_at_sub psegsAUS _ _ _ _ _ W1); lia
                         | eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.wr_at_sub psegsAUS _ _ _ _ _ W2); lia
                         | eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.wr_at_sub psegsAUS _ _ _ _ _ W4); lia ]]
          | solve [eapply wr_at_transport; [eassumption| exact WM]]
          | closersU HR MU ].

  Definition loop_postSAU (sp gp tp s3 s5 s6 s8 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
    fun ms' => exists (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (m' : mem),
      ms' = MS (mkR x1 sp gp tp x5 x6 x7 x8 (Z_to_bv 64 AddrAUS.d__ZN11__sanitizer21common_flags_dont_useE) x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 2) s3 (Z_to_bv 64 AddrAUS.sec_asan_globals_hi) s5 s6 (Z_to_bv 64 AddrAUS.d__ZN14__interception11real_memsetE) s8 (Z_to_bv 64 AddrAUS.d__ZN6__asan28asan_flags_dont_use_directlyE)
                    (Z_to_bv 64 AddrAUS.d___asan_shadow_memory_dynamic_address) (Z_to_bv 64 0) x28 x29 x30 x31)
               F (Z_to_bv 64 (AddrAUS.f___asan_unregister_globals + 0x3c0)) fc None m' (seg_rom psegsAUS)
      /\ munch [(IMGSH_LO, IMGSH_HI); (AddrAUS.d___odr_asan_gen_fa_n, AddrAUS.d_tramp_ext)] m m' /\ wmono psegsAUS m m' /\ mem_inv psegsAUS m'.

  Lemma unreg_loopSAU : forall RNG (sp gp tp s3 s5 s6 s8 : word) (F : bvmap 5 word) (fc : bv 32)
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem) (o1 o2 o3 o4 : byte),
    udescsSAU m AddrAUS.sec_asan_globals_lo UDESCS_SAU ->
    rw_cells psegsAUS m AddrAUS.d___odr_asan_gen_fa_n [C1 o1] -> rw_cells psegsAUS m AddrAUS.d___odr_asan_gen__dist_code [C1 o2] ->
    rw_cells psegsAUS m AddrAUS.d___odr_asan_gen__length_code [C1 o3] -> rw_cells psegsAUS m AddrAUS.d___odr_asan_gen_z_errmsg [C1 o4] ->
    rw_cells psegsAUS m AddrAUS.d__ZN6__asanL11asan_initedE [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)] -> rw_cells psegsAUS m (AddrAUS.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x18) [C4 (Z_to_bv 64 1)] ->
    rw_cells psegsAUS m AddrAUS.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 0x7fff8000)] -> rw_cells psegsAUS m AddrAUS.d__ZN6__asanL17can_poison_memoryE [C1 (Z_to_bv 8 1)] ->
    rw_cells psegsAUS m (AddrAUS.d__ZN11__sanitizer21common_flags_dont_useE + 0x78) [C8 (Z_to_bv 64 UMAX)] ->
    rw_cells psegsAUS m AddrAUS.d__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64 AddrAUS.f_memcpy); C8 (Z_to_bv 64 AddrAUS.f_memset)] ->
    wr_at psegsAUS m (addr! (ShadowA.shadow_of AddrAUS.img_lo)) (addr! ((AddrAUS.d_zutil____str__9 + 32 - AddrAUS.img_lo) / 8)) -> wr_at psegsAUS m (addr! (ShadowA.shadow_of AddrAUS.d_fa_n)) (addr! ((AddrAUS.d_sc_astr + 50016 - AddrAUS.d_fa_n) / 8)) ->
    wr_at psegsAUS m (addr! (ShadowA.shadow_of AddrAUS.seg2_lo)) 1024 -> mem_inv psegsAUS m ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG IMGSH_LO (IMGSH_HI - IMGSH_LO) ->
    evtF psegsAUS RNG (loop_postSAU sp gp tp s3 s5 s6 s8 F fc m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 AddrAUS.d__ZN11__sanitizer21common_flags_dont_useE) a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 2) s3 (Z_to_bv 64 AddrAUS.sec_asan_globals_lo) s5 s6 (Z_to_bv 64 AddrAUS.d__ZN14__interception11real_memsetE) s8 (Z_to_bv 64 AddrAUS.d__ZN6__asan28asan_flags_dont_use_directlyE)
               (Z_to_bv 64 AddrAUS.d___asan_shadow_memory_dynamic_address) (Z_to_bv 64 291) t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f___asan_unregister_globals + 0x1bc)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RNG sp gp tp s3 s5 s6 s8 F fc ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m o1 o2 o3 o4
      UD O1 O2 O3 O4 AI FL SD CP CF78 RMC W1 W2 W4 MI FIMG FSH.

    unfold UDESCS_SAU in UD.
    apply udescsSAU_app in UD as [UR0 UD]. apply udescsSAU_app in UD as [U252 UD]. apply udescsSAU_app in UD as [U253 UD].
    apply udescsSAU_app in UD as [UR254 UD]. apply udescsSAU_app in UD as [U278 UD]. apply udescsSAU_app in UD as [U279 UR280].
    gnormU UR0. gnormU U252. gnormU U253. gnormU UR254. gnormU U278. gnormU U279. gnormU UR280.
    unfold UDESCS_SAU_O252 in U252. unfold UDESCS_SAU_O253 in U253. unfold UDESCS_SAU_O278 in U278. unfold UDESCS_SAU_O279 in U279.
    cbn [udescsSAU] in U252, U253, U278, U279.
    destruct U252 as [(j252 & D136) _]. destruct U253 as [(j253 & D137) _].
    destruct U278 as [(j278 & D161) _]. destruct U279 as [(j279 & D162) _].

    assert (RW0 : Forall (row_wrSAU m) UDESCS_SAU_R0) by (eapply rows_wr_of_b; [exact W1| exact W2| exact W4| vm_compute; reflexivity]).
    assert (RW138 : Forall (row_wrSAU m) UDESCS_SAU_R254) by (eapply rows_wr_of_b; [exact W1| exact W2| exact W4| vm_compute; reflexivity]).
    assert (RW163 : Forall (row_wrSAU m) UDESCS_SAU_R280) by (eapply rows_wr_of_b; [exact W1| exact W2| exact W4| vm_compute; reflexivity]).
    pose proof (munch_refl [(IMGSH_LO, IMGSH_HI); (AddrAUS.d___odr_asan_gen_fa_n, AddrAUS.d_tramp_ext)] m) as MU.
    pose proof (wmono_refl psegsAUS m) as WM.
    zclosed (AddrAUS.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x18).
    zclosed (AddrAUS.d__ZN11__sanitizer21common_flags_dont_useE + 0x78).
    call (unreg_run0SAU _ _ _ _ _ _ _ _ _ _ UDESCS_SAU_R0). all: grpU MU WM MU W1 W2 W4. 1: at_callU. zlitsU.
    callw ltac:(eapply unreg_iter1SAU with (G := addr! (AddrAUS.sec_asan_globals_lo + 64 * 252)) (k := 39)
                  (beg := AddrAUS.d__dist_code) (szr := 640) (sb := addr! (ShadowA.shadow_of AddrAUS.d__dist_code)) (ln := 80)
                  (size := 512) (odr := AddrAUS.d___odr_asan_gen__dist_code) (j := j252) (ob := o2)).
    all: grpU MU WM MU W1 W2 W4. 1: at_callU. zlitsU.
    callw ltac:(eapply unreg_iter1SAU with (G := addr! (AddrAUS.sec_asan_globals_lo + 64 * 253)) (k := 38)
                  (beg := AddrAUS.d__length_code) (szr := 320) (sb := addr! (ShadowA.shadow_of AddrAUS.d__length_code)) (ln := 40)
                  (size := 256) (odr := AddrAUS.d___odr_asan_gen__length_code) (j := j253) (ob := o3)).
    all: grpU MU WM MU W1 W2 W4. 1: at_callU. zlitsU.

    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (UR254c : udescsSAU mc (addr! (AddrAUS.sec_asan_globals_lo + 64 * 254)) UDESCS_SAU_R254) end.
    { eapply udescsSAU_frame. exact UR254. exact MU. exact WM.
      repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil.
      intros xq Hxq. rewrite UD_R254_len in Hxq. cbn [outside]. repeat split; try exact I; lia.
      lia. }
    call (unreg_run0SAU _ _ _ _ _ _ _ _ _ _ UDESCS_SAU_R254). all: grpU MU WM MU W1 W2 W4. 1: at_callU. zlitsU.
    callw ltac:(eapply unreg_iter1SAU with (G := addr! (AddrAUS.sec_asan_globals_lo + 64 * 278)) (k := 13)
                  (beg := AddrAUS.d_z_errmsg) (szr := 128) (sb := addr! (ShadowA.shadow_of AddrAUS.d_z_errmsg)) (ln := 16)
                  (size := 80) (odr := AddrAUS.d___odr_asan_gen_z_errmsg) (j := j278) (ob := o4)).
    all: grpU MU WM MU W1 W2 W4. 1: at_callU. zlitsU.
    callw ltac:(eapply unreg_iter1SAU with (G := addr! (AddrAUS.sec_asan_globals_lo + 64 * 279)) (k := 12)
                  (beg := AddrAUS.d_fa_n) (szr := 32) (sb := addr! (ShadowA.shadow_of AddrAUS.d_fa_n)) (ln := 4)
                  (size := 4) (odr := AddrAUS.d___odr_asan_gen_fa_n) (j := j279) (ob := o1)).
    all: grpU MU WM MU W1 W2 W4. 1: at_callU. zlitsU.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (UR280c : udescsSAU mc (addr! (AddrAUS.sec_asan_globals_lo + 64 * 280)) UDESCS_SAU_R280) end.
    { eapply udescsSAU_frame. exact UR280. exact MU. exact WM.
      repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil.
      intros xq Hxq. rewrite UD_R280_len in Hxq. cbn [outside]. repeat split; try exact I; lia.
      lia. }
    call (unreg_run0SAU _ _ _ _ _ _ _ _ _ _ UDESCS_SAU_R280). all: grpU MU WM MU W1 W2 W4. 1: at_callU. zlitsU.
    finish.
  Qed.

  Lemma unreg_restSAU : forall RNG (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (m m1 : mem) (lo : Z) (j : list byte) (v8 v40 v48 v56 v64 : word) (o1 o2 o3 o4 : byte)
      (t0 t1 t2 y8 a0 a1 a2 a3 a4 a5 a6 a7 y19 y21 t3 t4 t5 t6 : word),
    rw_cells psegsAUS m1 (bv_unsigned sp + -176)
      [CB 8 j; C8 v8; C8 (Z_to_bv 64 AddrAUS.d_allow_after_dynamic_init); C8 (Z_to_bv 64 291); C8 (Z_to_bv 64 AddrAUS.sec_asan_globals_lo);
       C8 v40; C8 v48; C8 v56; C8 v64;
       C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    stk psegsAUS m1 lo (bv_unsigned sp + -176) -> lo <= bv_unsigned sp - ExitAS.UNREG_DEPTH -> HIGHMEM_LO <= lo ->
    bv_unsigned sp <= 2 ^ 47 ->
    rw_cells psegsAUS m1 AddrAUS.d__ZN6__asanL14mu_for_globalsE [C8 (Z_to_bv 64 (2 ^ 60))] ->
    munch ((bv_unsigned sp - ExitAS.UNREG_DEPTH, bv_unsigned sp) :: ExitAS.UW_SAU) m m1 -> wmono psegsAUS m m1 ->
    DeflPremA.relro_noneA m -> udescsSAU m AddrAUS.sec_asan_globals_lo UDESCS_SAU ->
    rw_cells psegsAUS m1 AddrAUS.d___odr_asan_gen_fa_n [C1 o1] -> rw_cells psegsAUS m1 AddrAUS.d___odr_asan_gen__dist_code [C1 o2] ->
    rw_cells psegsAUS m1 AddrAUS.d___odr_asan_gen__length_code [C1 o3] -> rw_cells psegsAUS m1 AddrAUS.d___odr_asan_gen_z_errmsg [C1 o4] ->
    rw_cells psegsAUS m1 AddrAUS.d__ZN6__asanL11asan_initedE [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)] -> rw_cells psegsAUS m1 (AddrAUS.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x18) [C4 (Z_to_bv 64 1)] ->
    rw_cells psegsAUS m1 AddrAUS.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 0x7fff8000)] -> rw_cells psegsAUS m1 AddrAUS.d__ZN6__asanL17can_poison_memoryE [C1 (Z_to_bv 8 1)] ->
    rw_cells psegsAUS m1 (AddrAUS.d__ZN11__sanitizer21common_flags_dont_useE + 0x78) [C8 (Z_to_bv 64 UMAX)] ->
    rw_cells psegsAUS m1 AddrAUS.d__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64 AddrAUS.f_memcpy); C8 (Z_to_bv 64 AddrAUS.f_memset)] ->
    wr_at psegsAUS m1 (addr! (ShadowA.shadow_of AddrAUS.img_lo)) (addr! ((AddrAUS.d_zutil____str__9 + 32 - AddrAUS.img_lo) / 8)) -> wr_at psegsAUS m1 (addr! (ShadowA.shadow_of AddrAUS.d_fa_n)) (addr! ((AddrAUS.d_sc_astr + 50016 - AddrAUS.d_fa_n) / 8)) ->
    wr_at psegsAUS m1 (addr! (ShadowA.shadow_of AddrAUS.sec_asan_globals_lo)) 2328 ->
    wr_at psegsAUS m1 (addr! (ShadowA.shadow_of AddrAUS.seg2_lo)) 1024 ->
    ro_cells psegsAUS m1 (addr! (AddrAUS.sec_rodata_lo + 248))
      [CB 8 [Z_to_bv 8 0xff; Z_to_bv 8 0xff; Z_to_bv 8 0x0f; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0xff; Z_to_bv 8 0xff; Z_to_bv 8 0xaf]] ->
    mem_inv psegsAUS m1 ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    rng RNG IMGSH_LO (IMGSH_HI - IMGSH_LO) ->
    evtF psegsAUS RNG
      (ExitAS.ret_postFSAU ((bv_unsigned sp - ExitAS.UNREG_DEPTH, bv_unsigned sp) :: ExitAS.UW_SAU)
                        ra sp gp (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m)
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -176)) gp (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A)
               t0 t1 t2 y8 (Z_to_bv 64 AddrAUS.d__ZN11__sanitizer21common_flags_dont_useE) a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 2) y19 (Z_to_bv 64 AddrAUS.sec_asan_globals_lo) y21 (Z_to_bv 64 AddrAUS.d_allow_after_dynamic_init)
               (Z_to_bv 64 AddrAUS.d__ZN14__interception11real_memsetE) (Z_to_bv 64 AddrAUS.d__ZN6__asanL14mu_for_globalsE)
               (Z_to_bv 64 AddrAUS.d__ZN6__asan28asan_flags_dont_use_directlyE) (Z_to_bv 64 AddrAUS.d___asan_shadow_memory_dynamic_address)
               (Z_to_bv 64 291) t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f___asan_unregister_globals + 0x1bc)) fc None m1 (seg_rom psegsAUS)).
  Proof.
    intros RNG ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m m1 lo j v8 v40 v48 v56 v64 o1 o2 o3 o4
      t0 t1 t2 y8 a0 a1 a2 a3 a4 a5 a6 a7 y19 y21 t3 t4 t5 t6
      FR ST LO HL SPH MUG MU WM HR UD O1 O2 O3 O4 AI FL SD CP CF78 RMC W1 W2 W3 W4 ROD MI FSTK FIMG FSH.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof HL as HL'. unfold HIGHMEM_LO in HL'.
    zclosed (AddrAUS.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x18).
    zclosed (AddrAUS.d__ZN11__sanitizer21common_flags_dont_useE + 0x78).
    zclosed (2 ^ 60).

    call (unreg_loopSAU _ _ _ _ _ _ _ _ _ _).
    all: grpU MU WM HR W1 W2 W4. 1: at_callU. zlitsU.

    steps_to (AddrAUS.f__ZN6__asan12PoisonShadowEmmh + 0).
    call_sp (poison_metaSAU _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ lo).
    all: grpU MU WM HR W1 W2 W4. 1: at_callU. st_againU ST.

    steps_to (AddrAUS.f___asan_unregister_globals + 0x418).
    amo_step. xstep. amo_step.
    steps_to (AddrAUS.f___asan_unregister_globals + 0x4c8).
    release_frame FR ST (bv_unsigned sp).
    xstep. xstep.
    finish.
  Qed.

  Lemma unreg_specSAU : ExitAS.unreg_stmtSAU UPRE_SAU.
  Proof.
    unfold ExitAS.unreg_stmtSAU.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      UP ART ST LO HL SPH MI HR TP A0 A1 FSTK FIMG FSH.
    subst tp a0 a1.
    destruct UP as (FL & MUG & UD & (o1 & O1) & (o2 & O2) & (o3 & O3) & (o4 & O4) & W1 & W2 & W3).
    destruct ART as (G40 & G50 & GBC8 & RMC & SD & DSU & AI & KHE & CP & MCS & PSC & CF20 & CF78 & RVF & RMCH & RRD & RFW
                     & RSN & RMCH2 & CF50 & CFF8 & AF60 & CV & RSL & RSH).
    clear GBC8 DSU KHE MCS PSC CF20 RVF RMCH RRD RFW RSN RMCH2 CF50 CFF8 AF60 CV RSL G40 G50.

    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs with psegsAUS in RMC, SD, AI, CP, CF78, RSH.

    pose proof (unreg_gotSAU m HR) as GOT. pose proof (unreg_got30SAU m HR) as GOT30. pose proof (unreg_rodataSAU m MI) as ROD.

    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.SysStep.rw_cells_wr_at psegsAUS m _ _ 1024 RSH) as W4. specialize (W4 ltac:(cbn; lia)). clear RSH.
    zclosed (ShadowA.shadow_of AddrAUS.img_lo). zclosed (ShadowA.shadow_of AddrAUS.d_fa_n).
    zclosed (ShadowA.shadow_of AddrAUS.sec_asan_globals_lo).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof HL as HL'. unfold HIGHMEM_LO in HL'.
    pose proof (munch_refl ((bv_unsigned sp - ExitAS.UNREG_DEPTH, bv_unsigned sp) :: ExitAS.UW_SAU) m) as MU.
    pose proof (wmono_refl psegsAUS m) as WM.
    zclosed (AddrAUS.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x18).
    zclosed (AddrAUS.d__ZN11__sanitizer21common_flags_dont_useE + 0x78).

    xstep.
    destruct (carve176U _ _ _ ST ltac:(lia))
      as [ST' (b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & b8 & b9 & b10 & b11 & b12 & b13 & b14 & b15 & b16 & b17 & b18 & b19
               & b20 & b21 & FR)].
    clear ST. rename ST' into ST.

    steps_to (AddrAUS.f___asan_unregister_globals + 0x20).
    steps_to (AddrAUS.f___asan_unregister_globals + 0x3c).
    steps_to (AddrAUS.f___asan_unregister_globals + 0x60).
    steps_to (AddrAUS.f___asan_unregister_globals + 0x84).
    steps_to (AddrAUS.f___asan_unregister_globals + 0xa8).
    amo_step. xstep. amo_step.
    steps_to (AddrAUS.f___asan_unregister_globals + 0x138).
    steps_to (AddrAUS.f___asan_unregister_globals + 0x15c).
    steps_to (AddrAUS.f___asan_unregister_globals + 0x178).
    steps_to (AddrAUS.f___asan_unregister_globals + 0x1bc).

    eapply (unreg_restSAU RNG ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m).
    all: first [ exact FR | exact ST | exact MU | exact WM | exact HR | exact UD | exact MUG | exact LO | exact HL | exact SPH
               | exact MI | exact FSTK | exact FIMG | exact FSH | exact ROD | exact W1 | exact W2 | exact W3 | exact W4
               | eassumption ].
  Qed.
End Top.
