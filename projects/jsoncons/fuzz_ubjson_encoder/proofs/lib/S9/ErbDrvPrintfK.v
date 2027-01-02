(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: addresses and numbers; taken in part from projects/jsoncons/fuzz_bigint/proofs/lib/Bo0DrvPrintfK.v, lines 64, 150, 236. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require BvWfKernel.

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.jsoncons.fuzz_ubjson_encoder.images Require Import AsanUbsan.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.AsanAcct.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.PropExec S8.CatExec S8.CatSim S8.SeqExec S8.StoreOk S8.ShapeAlg S8.SpinAlg S8.Hoare S8.AsanAcctShape S8.SymExec2 S8.SymExec2Sound S8.SymRun S8.SymDrive S8.SymDriveX
  S8.HeapIface S8.HeapIfaceA S8.HeapIfaceAEx S9.IcptIfaceAB0 S8.DrvKitA S8.DrvNodesLazyK S8.As0DrvKitA S9.Eb0DrvEntry S9.Eb0Drv_defs S9.Eb0DrvLib S9.Eb0DrvRead S9.Eb0DrvPiece S9.Eb0DrvStdio.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require S8.L5Defs S8.L5KnA S8.ArtMem S9.EbrFsInv.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib.S9 Require Import Eb0DrvP_dpA2S9 Eb0DrvP_dpA3S9 Eb0DrvP_dpA4S9.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Require OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib.L5FastLia. Require OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib.L5FastLiaT. Local Ltac lia := L5FastLiaT.plia2.
Open Scope Z_scope.

Definition SOBUF : Z := 6924704.
Definition stdoutA (j : Z) (MV : word -> option byte) : Prop :=
  rdn ASEGS MV (Z_to_bv 64 1319360) 4 = Some (word_to_le_bytes 4 (Z_to_bv 64 5))
  /\ rdn ASEGS MV (Z_to_bv 64 1319456) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 1024))
  /\ rdn ASEGS MV (Z_to_bv 64 1319392) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 (SOBUF + 1024)))
  /\ rdn ASEGS MV (Z_to_bv 64 1319400) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 (SOBUF + 2 * j)))
  /\ rdn ASEGS MV (Z_to_bv 64 1319416) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 SOBUF))
  /\ rdn ASEGS MV (Z_to_bv 64 1319500) 4 = Some (word_to_le_bytes 4 (Z_to_bv 64 4294967295))
  /\ rdn ASEGS MV (Z_to_bv 64 1319504) 4 = Some (word_to_le_bytes 4 (Z_to_bv 64 4294967295))
  /\ (forall a n, 1319360 <= a -> a + n <= 1319360 + 232 -> forall d (k : nat), 0 <= d -> d + Z.of_nat k <= n -> store_ok ASEGS MV (Z_to_bv 64 (a + d)) k = true)
  /\ (forall a n, SOBUF <= a -> a + n <= SOBUF + 1024 -> forall d (k : nat), 0 <= d -> d + Z.of_nat k <= n -> store_ok ASEGS MV (Z_to_bv 64 (a + d)) k = true)
  /\ (forall i, 0 <= i < j -> rdn ASEGS MV (Z_to_bv 64 (SOBUF + 2 * i)) 1 = Some [Z_to_bv 8 48] /\ rdn ASEGS MV (Z_to_bv 64 (SOBUF + 2 * i + 1)) 1 = Some [Z_to_bv 8 10]).

Definition Wpf (S j a : Z) : Prop :=
  S - 3232 <= a < S \/ 1319360 <= a < 1319364 \/ 1319400 <= a < 1319408 \/ SOBUF + 2 * j <= a < SOBUF + 2 * j + 2.

Section FPX_1. Context {fx : PropExec.FPState}.
Variable scfg : SpuriousCfg.
Section PrintfK.
  Variable L : asan_layout.
  Variable ar : asan_run.
  Variable C : asan_statics_cells.
  Variable IL : icpt_layout.
  Variable HI : asan_iface.
  Hypothesis HIok : asan_iface_okB L ar C scfg HI.
  Hypothesis ICok : aicpt_ok L ar IL scfg HI.
  Hypothesis ILY : as0_icpt_layout IL.
  Variable sp0 : word.
  Hypothesis Hsp : 0x7fff80000000 <= bv_unsigned sp0 <= 2 ^ 47.
  Hypothesis Hal : bv_unsigned sp0 mod 16 = 0.
  Hypothesis DL : drv_layoutA L ar IL sp0.
  Hypothesis Hpr : incl PR_CELLS (asc_cells C).
  Variable M0 : word -> option byte.
  #[local] Notation dinvA := (dinv ar HI sp0 M0).
  #[local] Notation usp := (bv_unsigned sp0).
  #[local] Notation rom := (seg_rom ASEGS).

  #[using="L C IL HIok ICok ILY Hsp DL Hpr"] Lemma printf2_run : forall LB LK cr A M (model : Model) R (S canz : Z) K,
    dinvA LB LK cr A M model ->
    let MV := mrestrict (ahid A model) M in
    usp - 4096 <= S -> S + 32 <= usp -> S mod 16 = 0 -> 0 <= canz < 2 ^ 64 ->
    getr R 1%bv = Z_to_bv 64 692548 -> getr R 2%bv = Z_to_bv 64 S -> getr R 10%bv = Z_to_bv 64 85823 -> getr R 11%bv = Z_to_bv 64 (S + 24) ->
    (forall a n, usp - 6144513 <= a -> a + n <= usp -> forall d (k : nat), 0 <= d -> d + Z.of_nat k <= n -> store_ok ASEGS MV (Z_to_bv 64 (a + d)) k = true) ->
    (forall i, 65536 <= i < 1306624 -> MV (Z_to_bv 64 i) = None) ->
    rdn ASEGS MV (Z_to_bv 64 6922688) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 canz)) ->
    rdn ASEGS MV (Z_to_bv 64 (S + 24)) 4 = Some (word_to_le_bytes 4 (Z_to_bv 64 0)) ->
    stdoutA 0 MV ->
    (forall (fx' : PropExec.FPState) R' M1 (model1 : Model),
        dinvA LB LK cr A M1 model1 -> same_but_materialized model model1 ->
        (forall x, In x AS0DRVP_dpA2.KS_dpA2 -> getr R' (Z_to_bv 5 (Z.of_nat x)) = getr R (Z_to_bv 5 (Z.of_nat x))) ->
        getr R' 10%bv = Z_to_bv 64 2 ->
        stdoutA 1 (mrestrict (ahid A model1) M1) ->
        (forall a, 0 <= a < 2 ^ 64 -> ~ Wpf S 0 a -> M1 (Z_to_bv 64 a) = M (Z_to_bv 64 a)) ->
        (forall a, 0 <= a < 2 ^ 64 -> ~ Wpf S 0 a -> mrestrict (ahid A model1) M1 (Z_to_bv 64 a) = MV (Z_to_bv 64 a)) ->
        (forall a : word, MV a <> None -> mrestrict (ahid A model1) M1 a <> None) ->
        srealizes ASEGS scfg (mkCfg (@mkst fx' R' (Z_to_bv 64 0xa9144) M1 rom) model1) K) ->
    srealizes ASEGS scfg (mkCfg (@mkst fx R (Z_to_bv 64 0x64558) M rom) model) K.
  Proof.
    intros LB LK cr A M model R S canz K D MV HS1 HS2 HS16 Hcan R1 R2 R10 R11 WIN IMG CAN ARG SO KONT.
    pose proof Hsp as Hsp'. destruct SO as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & FW & BW & BC).
    assert (PC : forall a n v, In (a, n, v) PR_CELLS -> rdn ASEGS MV (Z_to_bv 64 a) (Z.to_nat n) = Some (word_to_le_bytes (Z.to_nat n) (Z_to_bv 64 v)))
      by (intros a n v Hin; exact (pr_cell_vis scfg L ar C IL HI HIok sp0 Hsp DL Hpr M0 _ _ _ _ _ _ a n v D Hin)).
    assert (P1 : forall a v, In (a, 1, v) PR_CELLS -> 0 <= v < 2 ^ 64 -> rdn ASEGS MV (Z_to_bv 64 a) 1 = Some [Z_to_bv 8 v]).
    { intros a v Hin Hv. rewrite <- (ArtMem.art_bytes1 v Hv). exact (PC a 1 v Hin). }
    set (V := fun n : nat => match n with 2%nat => S | 40%nat => canz | _ => 0 end).
    destruct (AS0DRVP_dpA2.dpA2_conc fx R MV V) as (fx' & R' & MV' & GR & _ & FRZ & MS & KS & _ & Q10 & _ & _ & _ & _ & _ & _ & _ & O1 & O2 & O3 & O4).
    all: cbn [V].
    all: try assumption.
    all: try (clear - Hsp' HS1 HS2 Hcan; lia).
    -   intros d k Hd Hk. apply (WIN (S - 3232) 3232); lia.
    -   intros i Hi. apply (store_ok_defined sp0); [lia|]. apply (WIN (S - 3232) 3232); lia.
    -
      intros i Hi. apply (stk_sh0 scfg L ar C IL HI HIok sp0 Hsp DL M0 _ _ _ _ _ _ _ D).
      Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
      clear - Hsp' Hal HS1 HS2 HS16 Hi. lia.
      Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
    -
      apply EbrFsInv.cell_zero_bytes; [right; reflexivity | lia | lia |]. intros j Hj. unfold byte_at.
      apply (img_sh0 scfg L ar IL HI ICok sp0 DL M0 _ _ _ _ _ _ 0x14f00 64 _ D); [lia | lia | lia | | lia].
      rewrite (aicl_poison IL ILY). repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil.
    -
      apply EbrFsInv.cell_zero_bytes; [right; reflexivity | lia | lia |]. intros j Hj. unfold byte_at.
      apply (img_sh0 scfg L ar IL HI ICok sp0 DL M0 _ _ _ _ _ _ 0x14f40 64 _ D); [lia | lia | lia | | lia].
      rewrite (aicl_poison IL ILY). repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil.
    -
      apply EbrFsInv.cell_zero_bytes; [right; reflexivity | lia | lia |]. intros j Hj. unfold byte_at.
      apply (img_sh0 scfg L ar IL HI ICok sp0 DL M0 _ _ _ _ _ _ 0x69a980 64 _ D); [lia | lia | lia | | lia].
      rewrite (aicl_poison IL ILY). repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil.
    - intros d k Hd Hk. apply (FW 1319360 4); lia.
    - intros d k Hd Hk. apply (FW 1319400 8); lia.
    - intros d k Hd Hk. apply (BW 6924704 1); unfold SOBUF; lia.
    - intros d k Hd Hk. apply (BW 6924705 1); unfold SOBUF; lia.
    - apply P1; [unfold PR_CELLS; cbn [In]; tauto | lia].
    - apply P1; [unfold PR_CELLS; cbn [In]; tauto | lia].
    - exact (PC 0x1460f8 8 0x7fff8000 ltac:(unfold PR_CELLS; cbn [In]; tauto)).
    - exact (PC 0x13f750 8 0x12d72c ltac:(unfold PR_CELLS; cbn [In]; tauto)).
    - exact (PC 0x13f758 8 0x127448 ltac:(unfold PR_CELLS; cbn [In]; tauto)).
    - apply P1; [unfold PR_CELLS; cbn [In]; tauto | lia].
    - exact (PC 0x13f8d0 8 0x12fc30 ltac:(unfold PR_CELLS; cbn [In]; tauto)).
    - exact (PC 0x13f8d8 8 0x130034 ltac:(unfold PR_CELLS; cbn [In]; tauto)).
    -
      unfold V in FRZ, MS; cbn beta iota in FRZ, MS.
      assert (FRW : forall a, 0 <= a < 2 ^ 64 -> ~ Wpf S 0 a -> MV' (Z_to_bv 64 a) = MV (Z_to_bv 64 a)).
      { intros a Ha Hn. apply FRZ; [exact Ha | | | | |]; intros X; apply Hn; unfold Wpf, SOBUF; lia. }
      apply (drv_piece scfg L ar C IL HI HIok sp0 Hsp DL M0 LB LK cr A M model fx fx' R (Z_to_bv 64 0x64558) R' (Z_to_bv 64 0xa9144) MV' (Wpf S 0) K D MS GR FRW).
      + intros a [Ha|[Ha|[Ha|Ha]]]; unfold CWA; [right; left; lia | | |]; right; right.
        * exists 0x1420d0, 0x1423c8. split; [unfold IMG_W_A; cbn [In]; tauto | lia].
        * exists 0x1420d0, 0x1423c8. split; [unfold IMG_W_A; cbn [In]; tauto | lia].
        * exists 0x67a1b0, 0x69b638. split; [unfold IMG_W_A; cbn [In]; tauto | unfold SOBUF in Ha; lia].
      + intros M1 model1 D1 SBM VIS FR1. apply (KONT fx' R' M1 model1 D1 SBM KS Q10); [|exact FR1 | rewrite VIS; exact FRW | rewrite VIS; exact GR].
        rewrite VIS. unfold stdoutA.
        assert (TR : forall a (n : nat) bs, rdn ASEGS MV (Z_to_bv 64 a) n = Some bs -> 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
                     (forall i, a <= i < a + Z.of_nat n -> ~ Wpf S 0 i) -> rdn ASEGS MV' (Z_to_bv 64 a) n = Some bs).
        { intros a n bs Hr Ha Hn Ho. apply (rdn_tr MV MV' a n bs Hr Ha Hn). intros i Hi. apply FRW; [lia | exact (Ho i Hi)]. }
        split; [exact O1|]. split; [apply TR; [exact F2 | lia | cbn; lia | intros i Hi; unfold Wpf, SOBUF; cbn in Hi; lia]|].
        split; [apply TR; [exact F3 | lia | cbn; lia | intros i Hi; unfold Wpf, SOBUF; cbn in Hi; lia]|].
        split; [exact O2|].
        split; [apply TR; [exact F5 | lia | cbn; lia | intros i Hi; unfold Wpf, SOBUF; cbn in Hi; lia]|].
        split; [apply TR; [exact F6 | lia | cbn; lia | intros i Hi; unfold Wpf, SOBUF; cbn in Hi; lia]|].
        split; [apply TR; [exact F7 | lia | cbn; lia | intros i Hi; unfold Wpf, SOBUF; cbn in Hi; lia]|].
        split; [intros a n H1 H2 d k Hd Hk; apply (store_ok_mono ASEGS k MV MV' _ GR); apply (FW a n); assumption|].
        split; [intros a n H1 H2 d k Hd Hk; apply (store_ok_mono ASEGS k MV MV' _ GR); apply (BW a n); assumption|].
        intros i Hi. destruct (Z.eq_dec i 0) as [->|N]; [split; [exact O4 | exact O3]|].
        destruct (BC i ltac:(lia)) as (B1 & B2).
        split; (apply TR; [assumption | unfold SOBUF; lia | unfold SOBUF; cbn; lia | intros x Hx; unfold Wpf, SOBUF in *; cbn in Hx; lia]).
  Qed.

  #[using="L C IL HIok ICok ILY Hsp DL Hpr"] Lemma printf3_run : forall LB LK cr A M (model : Model) R (S canz : Z) K,
    dinvA LB LK cr A M model ->
    let MV := mrestrict (ahid A model) M in
    usp - 4096 <= S -> S + 32 <= usp -> S mod 16 = 0 -> 0 <= canz < 2 ^ 64 ->
    getr R 1%bv = Z_to_bv 64 692548 -> getr R 2%bv = Z_to_bv 64 S -> getr R 10%bv = Z_to_bv 64 85823 -> getr R 11%bv = Z_to_bv 64 (S + 24) ->
    (forall a n, usp - 6144513 <= a -> a + n <= usp -> forall d (k : nat), 0 <= d -> d + Z.of_nat k <= n -> store_ok ASEGS MV (Z_to_bv 64 (a + d)) k = true) ->
    (forall i, 65536 <= i < 1306624 -> MV (Z_to_bv 64 i) = None) ->
    rdn ASEGS MV (Z_to_bv 64 6922688) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 canz)) ->
    rdn ASEGS MV (Z_to_bv 64 (S + 24)) 4 = Some (word_to_le_bytes 4 (Z_to_bv 64 0)) ->
    stdoutA 1 MV ->
    (forall (fx' : PropExec.FPState) R' M1 (model1 : Model),
        dinvA LB LK cr A M1 model1 -> same_but_materialized model model1 ->
        (forall x, In x AS0DRVP_dpA3.KS_dpA3 -> getr R' (Z_to_bv 5 (Z.of_nat x)) = getr R (Z_to_bv 5 (Z.of_nat x))) ->
        getr R' 10%bv = Z_to_bv 64 2 ->
        stdoutA 2 (mrestrict (ahid A model1) M1) ->
        (forall a, 0 <= a < 2 ^ 64 -> ~ Wpf S 1 a -> M1 (Z_to_bv 64 a) = M (Z_to_bv 64 a)) ->
        (forall a, 0 <= a < 2 ^ 64 -> ~ Wpf S 1 a -> mrestrict (ahid A model1) M1 (Z_to_bv 64 a) = MV (Z_to_bv 64 a)) ->
        (forall a : word, MV a <> None -> mrestrict (ahid A model1) M1 a <> None) ->
        srealizes ASEGS scfg (mkCfg (@mkst fx' R' (Z_to_bv 64 0xa9144) M1 rom) model1) K) ->
    srealizes ASEGS scfg (mkCfg (@mkst fx R (Z_to_bv 64 0x64558) M rom) model) K.
  Proof.
    intros LB LK cr A M model R S canz K D MV HS1 HS2 HS16 Hcan R1 R2 R10 R11 WIN IMG CAN ARG SO KONT.
    pose proof Hsp as Hsp'. destruct SO as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & FW & BW & BC).
    assert (PC : forall a n v, In (a, n, v) PR_CELLS -> rdn ASEGS MV (Z_to_bv 64 a) (Z.to_nat n) = Some (word_to_le_bytes (Z.to_nat n) (Z_to_bv 64 v)))
      by (intros a n v Hin; exact (pr_cell_vis scfg L ar C IL HI HIok sp0 Hsp DL Hpr M0 _ _ _ _ _ _ a n v D Hin)).
    assert (P1 : forall a v, In (a, 1, v) PR_CELLS -> 0 <= v < 2 ^ 64 -> rdn ASEGS MV (Z_to_bv 64 a) 1 = Some [Z_to_bv 8 v]).
    { intros a v Hin Hv. rewrite <- (ArtMem.art_bytes1 v Hv). exact (PC a 1 v Hin). }
    set (V := fun n : nat => match n with 2%nat => S | 40%nat => canz | _ => 0 end).
    destruct (AS0DRVP_dpA3.dpA3_conc fx R MV V) as (fx' & R' & MV' & GR & _ & FRZ & MS & KS & _ & Q10 & _ & _ & _ & _ & _ & _ & _ & O1 & O2 & O3 & O4).
    all: cbn [V].
    all: try assumption.
    all: try (clear - Hsp' HS1 HS2 Hcan; lia).
    -   intros d k Hd Hk. apply (WIN (S - 3232) 3232); lia.
    -   intros i Hi. apply (store_ok_defined sp0); [lia|]. apply (WIN (S - 3232) 3232); lia.
    -
      intros i Hi. apply (stk_sh0 scfg L ar C IL HI HIok sp0 Hsp DL M0 _ _ _ _ _ _ _ D).
      Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
      clear - Hsp' Hal HS1 HS2 HS16 Hi. lia.
      Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
    -
      apply EbrFsInv.cell_zero_bytes; [right; reflexivity | lia | lia |]. intros j Hj. unfold byte_at.
      apply (img_sh0 scfg L ar IL HI ICok sp0 DL M0 _ _ _ _ _ _ 0x14f00 64 _ D); [lia | lia | lia | | lia].
      rewrite (aicl_poison IL ILY). repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil.
    -
      apply EbrFsInv.cell_zero_bytes; [right; reflexivity | lia | lia |]. intros j Hj. unfold byte_at.
      apply (img_sh0 scfg L ar IL HI ICok sp0 DL M0 _ _ _ _ _ _ 0x14f40 64 _ D); [lia | lia | lia | | lia].
      rewrite (aicl_poison IL ILY). repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil.
    -
      apply EbrFsInv.cell_zero_bytes; [right; reflexivity | lia | lia |]. intros j Hj. unfold byte_at.
      apply (img_sh0 scfg L ar IL HI ICok sp0 DL M0 _ _ _ _ _ _ 0x69a980 64 _ D); [lia | lia | lia | | lia].
      rewrite (aicl_poison IL ILY). repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil.
    - intros d k Hd Hk. apply (FW 1319360 4); lia.
    - intros d k Hd Hk. apply (FW 1319400 8); lia.
    - intros d k Hd Hk. apply (BW 6924706 1); unfold SOBUF; lia.
    - intros d k Hd Hk. apply (BW 6924707 1); unfold SOBUF; lia.
    - apply P1; [unfold PR_CELLS; cbn [In]; tauto | lia].
    - apply P1; [unfold PR_CELLS; cbn [In]; tauto | lia].
    - exact (PC 0x1460f8 8 0x7fff8000 ltac:(unfold PR_CELLS; cbn [In]; tauto)).
    - exact (PC 0x13f750 8 0x12d72c ltac:(unfold PR_CELLS; cbn [In]; tauto)).
    - exact (PC 0x13f758 8 0x127448 ltac:(unfold PR_CELLS; cbn [In]; tauto)).
    - apply P1; [unfold PR_CELLS; cbn [In]; tauto | lia].
    - exact (PC 0x13f8d0 8 0x12fc30 ltac:(unfold PR_CELLS; cbn [In]; tauto)).
    - exact (PC 0x13f8d8 8 0x130034 ltac:(unfold PR_CELLS; cbn [In]; tauto)).
    -
      unfold V in FRZ, MS; cbn beta iota in FRZ, MS.
      assert (FRW : forall a, 0 <= a < 2 ^ 64 -> ~ Wpf S 1 a -> MV' (Z_to_bv 64 a) = MV (Z_to_bv 64 a)).
      { intros a Ha Hn. apply FRZ; [exact Ha | | | | |]; intros X; apply Hn; unfold Wpf, SOBUF; lia. }
      apply (drv_piece scfg L ar C IL HI HIok sp0 Hsp DL M0 LB LK cr A M model fx fx' R (Z_to_bv 64 0x64558) R' (Z_to_bv 64 0xa9144) MV' (Wpf S 1) K D MS GR FRW).
      + intros a [Ha|[Ha|[Ha|Ha]]]; unfold CWA; [right; left; lia | | |]; right; right.
        * exists 0x1420d0, 0x1423c8. split; [unfold IMG_W_A; cbn [In]; tauto | lia].
        * exists 0x1420d0, 0x1423c8. split; [unfold IMG_W_A; cbn [In]; tauto | lia].
        * exists 0x67a1b0, 0x69b638. split; [unfold IMG_W_A; cbn [In]; tauto | unfold SOBUF in Ha; lia].
      + intros M1 model1 D1 SBM VIS FR1. apply (KONT fx' R' M1 model1 D1 SBM KS Q10); [|exact FR1 | rewrite VIS; exact FRW | rewrite VIS; exact GR].
        rewrite VIS. unfold stdoutA.
        assert (TR : forall a (n : nat) bs, rdn ASEGS MV (Z_to_bv 64 a) n = Some bs -> 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
                     (forall i, a <= i < a + Z.of_nat n -> ~ Wpf S 1 i) -> rdn ASEGS MV' (Z_to_bv 64 a) n = Some bs).
        { intros a n bs Hr Ha Hn Ho. apply (rdn_tr MV MV' a n bs Hr Ha Hn). intros i Hi. apply FRW; [lia | exact (Ho i Hi)]. }
        split; [exact O1|]. split; [apply TR; [exact F2 | lia | cbn; lia | intros i Hi; unfold Wpf, SOBUF; cbn in Hi; lia]|].
        split; [apply TR; [exact F3 | lia | cbn; lia | intros i Hi; unfold Wpf, SOBUF; cbn in Hi; lia]|].
        split; [exact O2|].
        split; [apply TR; [exact F5 | lia | cbn; lia | intros i Hi; unfold Wpf, SOBUF; cbn in Hi; lia]|].
        split; [apply TR; [exact F6 | lia | cbn; lia | intros i Hi; unfold Wpf, SOBUF; cbn in Hi; lia]|].
        split; [apply TR; [exact F7 | lia | cbn; lia | intros i Hi; unfold Wpf, SOBUF; cbn in Hi; lia]|].
        split; [intros a n H1 H2 d k Hd Hk; apply (store_ok_mono ASEGS k MV MV' _ GR); apply (FW a n); assumption|].
        split; [intros a n H1 H2 d k Hd Hk; apply (store_ok_mono ASEGS k MV MV' _ GR); apply (BW a n); assumption|].
        intros i Hi. destruct (Z.eq_dec i 1) as [->|N]; [split; [exact O4 | exact O3]|].
        destruct (BC i ltac:(lia)) as (B1 & B2).
        split; (apply TR; [assumption | unfold SOBUF; lia | unfold SOBUF; cbn; lia | intros x Hx; unfold Wpf, SOBUF in *; cbn in Hx; lia]).
  Qed.

  #[using="L C IL HIok ICok ILY Hsp DL Hpr"] Lemma printf4_run : forall LB LK cr A M (model : Model) R (S canz : Z) K,
    dinvA LB LK cr A M model ->
    let MV := mrestrict (ahid A model) M in
    usp - 4096 <= S -> S + 32 <= usp -> S mod 16 = 0 -> 0 <= canz < 2 ^ 64 ->
    getr R 1%bv = Z_to_bv 64 692548 -> getr R 2%bv = Z_to_bv 64 S -> getr R 10%bv = Z_to_bv 64 85823 -> getr R 11%bv = Z_to_bv 64 (S + 24) ->
    (forall a n, usp - 6144513 <= a -> a + n <= usp -> forall d (k : nat), 0 <= d -> d + Z.of_nat k <= n -> store_ok ASEGS MV (Z_to_bv 64 (a + d)) k = true) ->
    (forall i, 65536 <= i < 1306624 -> MV (Z_to_bv 64 i) = None) ->
    rdn ASEGS MV (Z_to_bv 64 6922688) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 canz)) ->
    rdn ASEGS MV (Z_to_bv 64 (S + 24)) 4 = Some (word_to_le_bytes 4 (Z_to_bv 64 0)) ->
    stdoutA 2 MV ->
    (forall (fx' : PropExec.FPState) R' M1 (model1 : Model),
        dinvA LB LK cr A M1 model1 -> same_but_materialized model model1 ->
        (forall x, In x AS0DRVP_dpA4.KS_dpA4 -> getr R' (Z_to_bv 5 (Z.of_nat x)) = getr R (Z_to_bv 5 (Z.of_nat x))) ->
        getr R' 10%bv = Z_to_bv 64 2 ->
        stdoutA 3 (mrestrict (ahid A model1) M1) ->
        (forall a, 0 <= a < 2 ^ 64 -> ~ Wpf S 2 a -> M1 (Z_to_bv 64 a) = M (Z_to_bv 64 a)) ->
        (forall a, 0 <= a < 2 ^ 64 -> ~ Wpf S 2 a -> mrestrict (ahid A model1) M1 (Z_to_bv 64 a) = MV (Z_to_bv 64 a)) ->
        (forall a : word, MV a <> None -> mrestrict (ahid A model1) M1 a <> None) ->
        srealizes ASEGS scfg (mkCfg (@mkst fx' R' (Z_to_bv 64 0xa9144) M1 rom) model1) K) ->
    srealizes ASEGS scfg (mkCfg (@mkst fx R (Z_to_bv 64 0x64558) M rom) model) K.
  Proof.
    intros LB LK cr A M model R S canz K D MV HS1 HS2 HS16 Hcan R1 R2 R10 R11 WIN IMG CAN ARG SO KONT.
    pose proof Hsp as Hsp'. destruct SO as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & FW & BW & BC).
    assert (PC : forall a n v, In (a, n, v) PR_CELLS -> rdn ASEGS MV (Z_to_bv 64 a) (Z.to_nat n) = Some (word_to_le_bytes (Z.to_nat n) (Z_to_bv 64 v)))
      by (intros a n v Hin; exact (pr_cell_vis scfg L ar C IL HI HIok sp0 Hsp DL Hpr M0 _ _ _ _ _ _ a n v D Hin)).
    assert (P1 : forall a v, In (a, 1, v) PR_CELLS -> 0 <= v < 2 ^ 64 -> rdn ASEGS MV (Z_to_bv 64 a) 1 = Some [Z_to_bv 8 v]).
    { intros a v Hin Hv. rewrite <- (ArtMem.art_bytes1 v Hv). exact (PC a 1 v Hin). }
    set (V := fun n : nat => match n with 2%nat => S | 40%nat => canz | _ => 0 end).
    destruct (AS0DRVP_dpA4.dpA4_conc fx R MV V) as (fx' & R' & MV' & GR & _ & FRZ & MS & KS & _ & Q10 & _ & _ & _ & _ & _ & _ & _ & O1 & O2 & O3 & O4).
    all: cbn [V].
    all: try assumption.
    all: try (clear - Hsp' HS1 HS2 Hcan; lia).
    -   intros d k Hd Hk. apply (WIN (S - 3232) 3232); lia.
    -   intros i Hi. apply (store_ok_defined sp0); [lia|]. apply (WIN (S - 3232) 3232); lia.
    -
      intros i Hi. apply (stk_sh0 scfg L ar C IL HI HIok sp0 Hsp DL M0 _ _ _ _ _ _ _ D).
      Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
      clear - Hsp' Hal HS1 HS2 HS16 Hi. lia.
      Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
    -
      apply EbrFsInv.cell_zero_bytes; [right; reflexivity | lia | lia |]. intros j Hj. unfold byte_at.
      apply (img_sh0 scfg L ar IL HI ICok sp0 DL M0 _ _ _ _ _ _ 0x14f00 64 _ D); [lia | lia | lia | | lia].
      rewrite (aicl_poison IL ILY). repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil.
    -
      apply EbrFsInv.cell_zero_bytes; [right; reflexivity | lia | lia |]. intros j Hj. unfold byte_at.
      apply (img_sh0 scfg L ar IL HI ICok sp0 DL M0 _ _ _ _ _ _ 0x14f40 64 _ D); [lia | lia | lia | | lia].
      rewrite (aicl_poison IL ILY). repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil.
    -
      apply EbrFsInv.cell_zero_bytes; [right; reflexivity | lia | lia |]. intros j Hj. unfold byte_at.
      apply (img_sh0 scfg L ar IL HI ICok sp0 DL M0 _ _ _ _ _ _ 0x69a980 64 _ D); [lia | lia | lia | | lia].
      rewrite (aicl_poison IL ILY). repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil.
    - intros d k Hd Hk. apply (FW 1319360 4); lia.
    - intros d k Hd Hk. apply (FW 1319400 8); lia.
    - intros d k Hd Hk. apply (BW 6924708 1); unfold SOBUF; lia.
    - intros d k Hd Hk. apply (BW 6924709 1); unfold SOBUF; lia.
    - apply P1; [unfold PR_CELLS; cbn [In]; tauto | lia].
    - apply P1; [unfold PR_CELLS; cbn [In]; tauto | lia].
    - exact (PC 0x1460f8 8 0x7fff8000 ltac:(unfold PR_CELLS; cbn [In]; tauto)).
    - exact (PC 0x13f750 8 0x12d72c ltac:(unfold PR_CELLS; cbn [In]; tauto)).
    - exact (PC 0x13f758 8 0x127448 ltac:(unfold PR_CELLS; cbn [In]; tauto)).
    - apply P1; [unfold PR_CELLS; cbn [In]; tauto | lia].
    - exact (PC 0x13f8d0 8 0x12fc30 ltac:(unfold PR_CELLS; cbn [In]; tauto)).
    - exact (PC 0x13f8d8 8 0x130034 ltac:(unfold PR_CELLS; cbn [In]; tauto)).
    -
      unfold V in FRZ, MS; cbn beta iota in FRZ, MS.
      assert (FRW : forall a, 0 <= a < 2 ^ 64 -> ~ Wpf S 2 a -> MV' (Z_to_bv 64 a) = MV (Z_to_bv 64 a)).
      { intros a Ha Hn. apply FRZ; [exact Ha | | | | |]; intros X; apply Hn; unfold Wpf, SOBUF; lia. }
      apply (drv_piece scfg L ar C IL HI HIok sp0 Hsp DL M0 LB LK cr A M model fx fx' R (Z_to_bv 64 0x64558) R' (Z_to_bv 64 0xa9144) MV' (Wpf S 2) K D MS GR FRW).
      + intros a [Ha|[Ha|[Ha|Ha]]]; unfold CWA; [right; left; lia | | |]; right; right.
        * exists 0x1420d0, 0x1423c8. split; [unfold IMG_W_A; cbn [In]; tauto | lia].
        * exists 0x1420d0, 0x1423c8. split; [unfold IMG_W_A; cbn [In]; tauto | lia].
        * exists 0x67a1b0, 0x69b638. split; [unfold IMG_W_A; cbn [In]; tauto | unfold SOBUF in Ha; lia].
      + intros M1 model1 D1 SBM VIS FR1. apply (KONT fx' R' M1 model1 D1 SBM KS Q10); [|exact FR1 | rewrite VIS; exact FRW | rewrite VIS; exact GR].
        rewrite VIS. unfold stdoutA.
        assert (TR : forall a (n : nat) bs, rdn ASEGS MV (Z_to_bv 64 a) n = Some bs -> 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
                     (forall i, a <= i < a + Z.of_nat n -> ~ Wpf S 2 i) -> rdn ASEGS MV' (Z_to_bv 64 a) n = Some bs).
        { intros a n bs Hr Ha Hn Ho. apply (rdn_tr MV MV' a n bs Hr Ha Hn). intros i Hi. apply FRW; [lia | exact (Ho i Hi)]. }
        split; [exact O1|]. split; [apply TR; [exact F2 | lia | cbn; lia | intros i Hi; unfold Wpf, SOBUF; cbn in Hi; lia]|].
        split; [apply TR; [exact F3 | lia | cbn; lia | intros i Hi; unfold Wpf, SOBUF; cbn in Hi; lia]|].
        split; [exact O2|].
        split; [apply TR; [exact F5 | lia | cbn; lia | intros i Hi; unfold Wpf, SOBUF; cbn in Hi; lia]|].
        split; [apply TR; [exact F6 | lia | cbn; lia | intros i Hi; unfold Wpf, SOBUF; cbn in Hi; lia]|].
        split; [apply TR; [exact F7 | lia | cbn; lia | intros i Hi; unfold Wpf, SOBUF; cbn in Hi; lia]|].
        split; [intros a n H1 H2 d k Hd Hk; apply (store_ok_mono ASEGS k MV MV' _ GR); apply (FW a n); assumption|].
        split; [intros a n H1 H2 d k Hd Hk; apply (store_ok_mono ASEGS k MV MV' _ GR); apply (BW a n); assumption|].
        intros i Hi. destruct (Z.eq_dec i 2) as [->|N]; [split; [exact O4 | exact O3]|].
        destruct (BC i ltac:(lia)) as (B1 & B2).
        split; (apply TR; [assumption | unfold SOBUF; lia | unfold SOBUF; cbn; lia | intros x Hx; unfold Wpf, SOBUF in *; cbn in Hx; lia]).
  Qed.

End PrintfK.
End FPX_1.
