(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require A_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Notation wz z := (Z_to_bv 64 z).

Definition A_WI : Z := AddrAS.f_want_inf.
Definition A_WI_RET_HGET : Z := (addr! (AddrAS.f_want_inf + 0x48)).
Definition A_WI_RET_ZALLOC : Z := (addr! (AddrAS.f_want_inf + 0x7c)).
Definition A_WI_CHOICE : Z := (addr! (AddrAS.f_want_inf + 0xf4)).
Definition A_WI_RET_I2 : Z := (addr! (AddrAS.f_want_inf + 0x218)).
Definition A_WI_RET_NOTE : Z := (addr! (AddrAS.f_want_inf + 0x234)).
Definition A_WI_RET_HPUT : Z := (addr! (AddrAS.f_want_inf + 0x27c)).
Definition A_WI_HGET : Z := AddrAS.f_dsl_hget.
Definition A_WI_ZALLOC : Z := AddrAS.f_dsl_zalloc.
Definition A_WI_I2 : Z := AddrAS.f_inflateInit2_.
Definition A_WI_NOTE : Z := AddrAS.f_dsl_note.
Definition A_WI_HPUT : Z := AddrAS.f_dsl_hput.
Definition A_WI_VERSION : Z := AddrAS.d___str__43.
Definition A_WI_FMT : Z := AddrAS.d___str__187.
Definition K_INFA : Z := 4.

Lemma wi_nshz8 : forall x, 0 <= x -> x mod 8 = 0 -> nshz x 8 = 1%nat.
Proof.
  intros x H0 H8. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  replace ((x + 8 - 1) / 8 - x / 8 + 1) with 1 by (Z.div_mod_to_equations; lia). reflexivity.
Qed.

Definition wiA_wb (v : vmc) (P : list byte) : Z :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.iwb_of (8 + u8_val v P mod 8) (Z.to_N (u8_val (set_pc v (u8_pc v)) P mod 5)).

Definition wiA_v2 (v : vmc) : vmc := set_pc (set_pc v (u8_pc v)) (u8_pc (set_pc v (u8_pc v))).

Lemma wi_land7 : forall b, 0 <= b -> Z.land b 7 = b mod 8.
Proof. intros b Hb. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma wi_lts_small : forall a b, 0 <= a < 2^63 -> 0 <= b < 2^63 -> bv_lts (Z_to_bv 64 a) (Z_to_bv 64 b) = (a <? b).
Proof.
  intros a b Ha Hb. unfold bv_lts. rewrite !zb_signed, !unsigned_lit by lia.
  destruct (Z.ltb_spec0 a (2^63)); destruct (Z.ltb_spec0 b (2^63)); lia.
Qed.

Fixpoint checkNA (k : nat) (f : Z -> bool) : bool := match k with O => true | S k' => f (Z.of_nat k') && checkNA k' f end.
Lemma checkNA_sound : forall k f, checkNA k f = true -> forall b, 0 <= b < Z.of_nat k -> f b = true.
Proof.
  induction k as [|k IH]; intros f H b Hb; [lia|]. cbn [checkNA] in H. apply andb_prop in H as [H1 H2].
  destruct (Z.eq_dec b (Z.of_nat k)) as [->|NE]; [exact H1|]. apply IH; [exact H2| lia].
Qed.

Section WantInfA.
  Context {rc : runConstT}.
  Variables (RNG : footprint)
            (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
            (F : bvmap 5 word) (fc : bv 32) (sp vA hn lo : Z).
  Hypothesis HvA : zu64 vA.
  Hypothesis Hhn : zu64 hn.
  Hypothesis LO : lo + 64 <= sp.
  Hypothesis LOA : ATOP <= lo.
  Hypothesis SPH : sp <= 2^64.
  Hypothesis FSTK : rng RNG lo (sp - lo).

  Definition wi_frameA (m : word -> option byte) (nloc : word) : Prop :=
    rw_cells psegsAS m (sp + -64) [C8 nloc; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

  Definition wi_retA (Q : machine_state -> Prop) (m : word -> option byte) (res : Z)
      (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) : Prop :=
    stk psegsAS m lo sp ->
      Q (MS (mkR x1 (wz sp) x3 x4 y5 y6 y7 x8 x9 (wz res) y11 y12 y13 y14 y15 y16 y17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
            F (ret_pc x1) fc None m (seg_rom psegsAS)).

  Local Ltac wi_epi FR ST := do 9 zstep; release_frame FR ST sp; zstep.

  Lemma wi_hit0A : forall (Q : machine_state -> Prop) (m : word -> option byte) (pv : Z) (nloc : word)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    hn = 0 -> 0 < pv < 2^64 ->
    stk psegsAS m lo (sp + -64) -> wi_frameA m nloc -> mem_inv psegsAS m ->
    wi_retA Q m pv y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) x9 (wz pv) y11 y12 y13 y14 y15 y16 y17
               (wz vA) x19 x20 (wz SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_RET_HGET) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q m pv nloc y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 H0 PV ST FR MI K.
    unfold zu64 in HvA, Hhn. unfold A_WI_RET_HGET, wi_frameA, wi_retA in *. subst hn.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).

    zstep. brF_f B0. clear B0. zstep. zstep. brF_t B1. clear B1.
    wi_epi FR ST.
    apply evtF_done. apply K. exact ST.
  Qed.

  Lemma wi_hitNA : forall (Q : machine_state -> Prop) (m : word -> option byte) (pv : Z) (nloc hv : word)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    hn <> 0 -> 0 < pv < 2^64 -> hn mod 8 = 0 -> sp <= hn -> hn + 8 <= 2 ^ 47 ->
    rw_cells psegsAS m hn [C8 hv] -> shz0 psegsAS m hn 8 ->
    rng RNG hn 8 -> rng RNG (shadow_of hn) 1 ->
    stk psegsAS m lo (sp + -64) -> wi_frameA m nloc -> mem_inv psegsAS m ->
    (forall (m' : word -> option byte),
       munch [(hn, hn + 8)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> rw_cells psegsAS m' hn [C8 nloc] ->
       wi_retA Q m' pv y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) x9 (wz pv) y11 y12 y13 y14 y15 y16 y17
               (wz vA) x19 x20 (wz SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_RET_HGET) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q m pv nloc hv y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HN PV H8 HS H47 HC HSH RH RHS ST FR MI K.
    unfold zu64 in HvA, Hhn. unfold A_WI_RET_HGET, wi_frameA, wi_retA in *.
    unfold shz0 in HSH. rewrite (wi_nshz8 hn) in HSH by lia.
    unfold shadow_of in HSH, RHS. A_u16.shz_rd HSH 0. rewrite Z.add_0_r in RD.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (@ATOP_lo rc) as ALO.
    assert (ESHB : SHB = 2147450880) by reflexivity.
    assert (SHH : Z.shiftr hn 3 + SHB + 1 <= lo)
      by (rewrite ESHB, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (SHL : 0 <= Z.shiftr hn 3 + SHB)
      by (rewrite ESHB, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    pose proof (munch_refl [(hn, hn + 8)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.

    zstep. brF_f B0. clear B0. zstep. zstep. brF_f B1. clear B1.
    zstep. zstep. zstep. zstep. zstep. if_false. zstep. zstep.
    wi_epi FR ST.
    apply evtF_done. eapply K; [exact MU| exact WM| assumption| assumption| exact ST].
  Qed.

  Lemma wi_missA : forall (Q : machine_state -> Prop) (m : word -> option byte)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    evtF psegsAS RNG Q
      (MS (mkR (wz A_WI_RET_ZALLOC) (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) x9 (wz vA) (wz 112) y12 y13 y14 y15 y16 y17
               (wz vA) x19 x20 (wz SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_ZALLOC) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) x9 (wz 0) y11 y12 y13 y14 y15 y16 y17
               (wz vA) x19 x20 (wz SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_RET_HGET) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q m y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 K.
    unfold zu64 in HvA, Hhn. unfold A_WI_RET_HGET, A_WI_RET_ZALLOC, A_WI_ZALLOC in *.

    zstep. brF_t B0. clear B0. zstep. zstep. zstep. exact K.
  Qed.

  Lemma wi_nullA : forall (Q : machine_state -> Prop) (m : word -> option byte) (nloc : word)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    stk psegsAS m lo (sp + -64) -> wi_frameA m nloc -> mem_inv psegsAS m ->
    wi_retA Q m 0 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) x9 (wz 0) y11 y12 y13 y14 y15 y16 y17
               (wz vA) x19 x20 (wz SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_RET_ZALLOC) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q m nloc y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 ST FR MI K.
    unfold zu64 in HvA, Hhn. unfold A_WI_RET_ZALLOC, wi_frameA, wi_retA in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).

    zstep. brF_t B0. clear B0. zstep.
    wi_epi FR ST.
    apply evtF_done. apply K. exact ST.
  Qed.

  Lemma wi_hooksA : forall (Q : machine_state -> Prop) (m : word -> option byte) (q : Z) (z64 z24 j64 j72 j80 : list byte)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    0 < q -> q mod 8 = 0 ->
    (AddrAS.img_hi <= q /\ q + 112 <= 0x7fff7000) \/ (0x10007fff8000 <= q /\ q + 112 <= ATOP) ->
    rw_cells psegsAS m q [CB 64 z64; CB 8 j64; CB 8 j72; CB 8 j80; CB 24 z24] -> shz0 psegsAS m q 112 ->
    rw_cells psegsAS m AddrAS.d_fa_ready [C1 (Z_to_bv 8 1)] -> mem_inv psegsAS m ->
    rng RNG q 112 -> rng RNG (shadow_of q) 14 -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    (forall (m' : word -> option byte) (z10 z11 z12 : word),
       munch [(q + 64, q + 88)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' q [CB 64 z64; C8 (wz AddrAS.f_fa_zalloc_hook); C8 (wz AddrAS.f_fa_zfree_hook); C8 (wz 0); CB 24 z24] ->
       evtF psegsAS RNG Q
         (MS (mkR y1 (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) (wz q) z10 z11 z12 y13 y14 y15 y16 y17
                  (wz vA) x19 x20 (wz SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
             F (wz A_WI_CHOICE) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) x9 (wz q) y11 y12 y13 y14 y15 y16 y17
               (wz vA) x19 x20 (wz SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_RET_ZALLOC) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q m q z64 z24 j64 j72 j80 y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
           Q0 Q8 QI BLK SZQ FAR MI RQ RQS FIMG K.
    unfold zu64 in HvA, Hhn. unfold A_WI_RET_ZALLOC, A_WI_CHOICE in *.
    pose proof (@ATOP_lo rc) as ALO.
    assert (ESHB : SHB = 2147450880) by reflexivity.
    assert (N14 : nshz q 112 = 14%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((q + 112 - 1) / 8 - q / 8 + 1) with 14 by (Z.div_mod_to_equations; lia). reflexivity. }
    unfold shz0 in SZQ. rewrite N14 in SZQ. unfold shadow_of in SZQ, RQS.
    assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).

    assert (SQB : 0 <= Z.shiftr q 3 + SHB /\ (Z.shiftr q 3 + SHB + 14 <= q \/ q + 112 <= Z.shiftr q 3 + SHB)).
    { rewrite ESHB, Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    set (SQ := Z.shiftr q 3 + SHB) in *; assert (ESQ : id (SQ = Z.shiftr q 3 + SHB)) by reflexivity; clearbody SQ.
    pose proof (munch_refl [(q + 64, q + 88)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.

    zstep. brF_f B0. clear B0. zstep. zstep. zstep. zstep. vsh q 64 SQ ESQ. A_u16.shz_rd SZQ 8. zstep. zstep. if_false.

    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.

    zstep. zstep. vsh q 72 SQ ESQ. A_u16.shz_rd SZQ 9. zstep. zstep. if_false.

    zstep. zstep. zstep. zstep. zstep. zstep.

    zstep. zstep. vsh q 80 SQ ESQ. A_u16.shz_rd SZQ 10. zstep. zstep. if_false. zstep.
    eapply K; [exact MU| exact WM| assumption|].
    exact BLK.
  Qed.

  Lemma wi_noteA : forall (Q : machine_state -> Prop) (m : word -> option byte) (q wb : Z) (r : word)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    evtF psegsAS RNG Q
      (MS (mkR (wz A_WI_RET_NOTE) (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) (wz q) (wz vA) (wz A_WI_FMT) (wz wb) r
               y14 y15 y16 y17 (wz vA) (wz wb) r (wz SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_NOTE) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) (wz q) r y11 y12 y13 y14 y15 y16 y17
               (wz vA) (wz wb) x20 (wz SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_RET_I2) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q m q wb r y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 K.
    unfold A_WI_RET_I2, A_WI_RET_NOTE, A_WI_NOTE, A_WI_FMT in *.

    do 7 zstep. exact K.
  Qed.

  Lemma wi_rcbadA : forall (Q : machine_state -> Prop) (m : word -> option byte) (q wb : Z) (r nloc : word)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    bv_unsigned r <> 0 ->
    stk psegsAS m lo (sp + -64) -> wi_frameA m nloc -> mem_inv psegsAS m ->
    wi_retA Q m 0 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) (wz q) y10 y11 y12 y13 y14 y15 y16 y17
               (wz vA) (wz wb) r (wz SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_RET_NOTE) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q m q wb r nloc y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 RN ST FR MI K.
    unfold A_WI_RET_NOTE, wi_frameA, wi_retA in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).

    zstep. brF_f B0. clear B0. zstep.
    wi_epi FR ST.
    apply evtF_done. apply K. exact ST.
  Qed.

  Lemma wi_putA : forall (Q : machine_state -> Prop) (m : word -> option byte) (q wb : Z)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    evtF psegsAS RNG Q
      (MS (mkR (wz A_WI_RET_HPUT) (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) (wz q) (wz vA) (wz K_INFA) (wz q) (wz (wb + 64))
               y14 y15 y16 y17 (wz vA) (wz (wb + 64)) (wz 0) (wz SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_HPUT) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) (wz q) y10 y11 y12 y13 y14 y15 y16 y17
               (wz vA) (wz wb) (wz 0) (wz SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_RET_NOTE) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q m q wb y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 K.
    unfold A_WI_RET_NOTE, A_WI_RET_HPUT, A_WI_HPUT, K_INFA in *.

    zstep. brF_t B0. clear B0. do 6 zstep. exact K.
  Qed.
End WantInfA.
