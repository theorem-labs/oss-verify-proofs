(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Ltac rp_shk :=
  first [ if_false
        | lazymatch goal with |- evtF ?s ?r ?q (MS ?R ?Fr (if ?c then ?a else ?b) ?x ?y ?z ?w) =>
            change (evtF s r q (MS R Fr b x y z w)) end
        | idtac ].

Definition A_RP : Z := AddrAUS.f_dsl_report.
Definition A_RP_LOOP : Z := (addr! (AddrAUS.f_dsl_report + 0x44)).
Definition A_RP_TAIL : Z := (addr! (AddrAUS.f_dsl_report + 0x9c)).
Definition A_RP_FMT : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__184.

Lemma fnv_step_wz : forall h (b : byte),
  Z_to_bv 64 (Z.lxor h (bv_unsigned b) * 1099511628211) = Z_to_bv 64 (DslBytes.fnv_step h (bv_unsigned b)).
Proof.
  intros h b. rewrite DslBytes.fnv_step_spec. unfold DslBytes.fnv_prime, DslBytes.two64.
  symmetry. apply Z_to_bv_mod64'.
Qed.

Lemma fnv_step_range : forall h x, 0 <= DslBytes.fnv_step h x < 2 ^ 64.
Proof.
  intros h x. rewrite DslBytes.fnv_step_spec. unfold DslBytes.two64. apply Z.mod_pos_bound. lia.
Qed.

Lemma fnv_fold_skip : forall (p : list byte) k b h, nth_error p (Z.to_nat k) = Some b -> 0 <= k ->
  DslBytes.fnv_fold h (map bv_unsigned (skipn (Z.to_nat k) p))
  = DslBytes.fnv_fold (DslBytes.fnv_step h (bv_unsigned b)) (map bv_unsigned (skipn (Z.to_nat (k + 1)) p)).
Proof.
  intros p k b h NB K0. replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia.
  revert p NB. generalize (Z.to_nat k) as i. clear K0.
  induction i as [|i IH]; intros p NB; destruct p as [|b0 p]; cbn in NB |- *; try discriminate.
  - inversion NB; subst. reflexivity.
  - apply IH. exact NB.
Qed.

Section RepA.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32) (P : Z) (p : list byte).
  Hypothesis P0 : 0 <= P.
  Hypothesis PE : P + Z.of_nat (length p) + 16 <= 2 ^ 47.

  Lemma rpA_loop : forall (c : nat) (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (k h : Z) (m : mem)
      (x1 x2 x3 x4 x8 x9 x10 x12 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr.u8ro OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m P p -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m P (Z.of_nat (length p)) -> 0 < P ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG P (Z.of_nat (length p)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of P) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz P (Z.of_nat (length p)))) ->
    (1 <= c)%nat -> 0 <= k -> k + Z.of_nat c = Z.of_nat (length p) -> 0 <= h < 2 ^ 64 ->
    (forall (y29 y30 : word),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 x2 x3 x4 (wz 1) (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.fnv_prime) (wz (P + Z.of_nat (length p))) x8 x9 x10 (wz (P + Z.of_nat (length p))) x12
                                 (wz P) x14 (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.fnv_fold h (map bv_unsigned (skipn (Z.to_nat k) p)))) x16 (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB)
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 (wz 0) y29 y30 x31)
                            F (wz A_RP_TAIL) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 x2 x3 x4 (wz 1) (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.fnv_prime) (wz (P + k)) x8 x9 x10 (wz (P + k)) x12
                              (wz P) x14 (wz h) x16 (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 (wz (Z.of_nat c)) x29 x30 x31)
                         F (wz A_RP_LOOP) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
  Proof.
    induction c as [|c IH]; intros Q RNG k h m x1 x2 x3 x4 x8 x9 x10 x12 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      x29 x30 x31 MI PB SZ PP RP RS C1 K0 KC HR K; [lia|].
    unfold A_RP_LOOP, A_RP_TAIL, DslBytes.fnv_prime in *.
    set (len := Z.of_nat (length p)) in *.
    pose proof (munch_refl ([] : list (Z * Z)) m) as MU. pose proof (wmono_refl psegsAUS m) as WM.

    destruct (nth_error_in p k K0 ltac:(lia)) as (b & NB & _).
    pose proof (u8ro_read psegsAUS m P p k b (wa (P + k)) PB NB K0 eq_refl) as RB.
    destruct (shz_read psegsAUS m P len (P + k) P0 ltac:(lia) ltac:(lia) SZ ltac:(lia)) as (ks & RDP & AOK).
    set (QS := Z.shiftr (P + k) 3 + SHB) in *.
    assert (RDQ : ov_read_bytes psegsAUS m (wa QS) 1 = Some [Z_to_bv 8 ks])
      by (rewrite PropExec.ov_rdn, Mem.rdn_unfold; unfold shadow_of in RDP; fold QS in RDP; rewrite RDP; reflexivity).
    assert (RQS : rng RNG QS 1).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RS| |]; unfold QS, shadow_of, nshz, SHB;
        rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        rewrite ?Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia. }
    assert (RPK : rng RNG (P + k) 1) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RP| lia| lia]).
    assert (KR : 0 <= ks < 8) by (destruct AOK as [A0|(A1 & A2)]; lia).

    zstep. first [brF_f U1; try clear U1| if_false].

    zstep. zstep.
    match goal with
    | |- context [?a <? 1] =>
        replace (a <? 1) with false by (symmetry; apply Z.ltb_ge; rewrite ?Z.mod_small by lia; lia)
    end.
    cbn [Z.b2z Z.lxor].
    zstep. first [brF_f U2; try clear U2| if_false].

    zstep. first [brF_f U3; try clear U3| if_false].

    zstep. zstep.
    try replace (((P + k) mod 18446744073709551616) ≫ 3 + SHB) with QS by (rewrite Z.mod_small by lia; reflexivity).
    zstep.
    rewrite (sxb_small ks) by lia.

    assert (KK : forall y30 : word,
      evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 (wz 1) (wz 1099511628211) (wz (P + k)) x8 x9 x10 (wz (P + k)) x12
                               (wz P) x14 (wz h) x16 (wz SHB) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 (wz (Z.of_nat (S c))) (wz ks) y30 x31)
                          F (wz (addr! (AddrAUS.f_dsl_report + 0x68))) fc None m (seg_rom psegsAUS))).
    { intros y30.

      do 6 zstep.
      rewrite fnv_step_wz.
      replace (Z.of_nat (S c) + -1) with (Z.of_nat c) by lia.

      zstep.
      destruct c as [|c'].
      - cbn [Z.of_nat] in *.
        first [brF_f G3; try clear G3| if_false]. zstep.
        rewrite (fnv_fold_skip p k b h NB K0) in K.
        replace (Z.to_nat (k + 1)) with (length p) in K by lia. rewrite skipn_all in K.
        cbn [map DslBytes.fnv_fold fold_left] in K.
        replace (P + k + 1) with (P + len) by lia. apply K.
      - first [brF_t G3; try clear G3| if_true].
        replace (P + k + 1) with (P + (k + 1)) by lia.
        eapply (IH Q RNG (k + 1) (DslBytes.fnv_step h (bv_unsigned b)) m); try eassumption; try lia.
        + apply fnv_step_range.
        + intros y29 y30'. rewrite (fnv_fold_skip p k b h NB K0) in K. apply K. }
    destruct (Z.eqb_spec ks 0) as [KZ|KN].
    - subst ks. zstep. rp_shk. apply (KK x30).
    - assert (KR' : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia).
      zstep. brF_t K3. clear K3.
      zstep. zstep.
      rewrite (lts_land7 (P + k) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia).
      apply KK.
  Qed.

  Lemma rpA_run : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (m : mem) (lo sp vA W : Z) (rcw : word)
      (x1 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo sp -> lo + 16 <= sp -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= lo -> sp <= 2 ^ 47 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shbase_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr.u8ro OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m P p -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m P (Z.of_nat (length p)) -> 0 < P ->
    (P + Z.of_nat (length p) <= lo \/ sp <= P) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (sp - 16) 16 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG P (Z.of_nat (length p)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of P) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz P (Z.of_nat (length p)))) ->
    (forall (m' : mem) (y5 y6 y7 y16 y17 y28 y29 y30 : word),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(sp - 16, sp)] m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' lo sp ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (wz sp) x3 x4 y5 y6 y7 x8 x9 (wz vA) (wz A_RP_FMT) (wz W) rcw (wz (Z.of_nat (length p)))
                                 (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.fnv64 (map bv_unsigned p))) y16 y17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 x31)
                            F (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_note) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz W) rcw (wz P) (wz (Z.of_nat (length p)))
                              x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A_RP) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
  Proof.
    intros Q RNG m lo sp vA W rcw x1 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
      ST LO HL SPH MI SHB0 PB SZ PP PAP RF RIMG RP RS K.
    pose proof SHB0 as [GOT SHV]. unfold A_SHGOT, A_SHVAR in GOT, SHV.
    unfold A_RP, A_RP_FMT in *.
    destruct (stk_carve psegsAUS m lo sp 16 ST ltac:(lia)) as [ST1 [junk FRj]].
    change (Z.of_nat 16) with 16 in ST1, FRj.
    pose proof (rw_cells_split_CB psegsAUS m (sp - 16) [] 16 junk [] [8%nat; 8%nat] FRj eq_refl) as FR2.
    cbn [app mk_CB_cells] in FR2.

    assert (SPL : 0x10007fff8000 <= sp - 16) by (unfold HIGHMEM_LO in HL; lia).
    destruct SZ as (r & LAST & SZU).
    assert (SPS : shadow_of P + Z.of_nat (length (shz_bytes P (Z.of_nat (length p)) r)) <= SHB + 2 ^ 44).
    { unfold shz_bytes, nshz, shadow_of, SHB. rewrite length_app, repeat_length. cbn [length].
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      set (T := (P + Z.of_nat (length p) - 1) / 8 - P / 8 + 1).
      assert (TB : 0 <= T) by (unfold T; Z.div_mod_to_equations; lia).
      assert (PT : P / 8 + T <= 2 ^ 44 - 1) by (unfold T; Z.div_mod_to_equations; lia). clearbody T.
      assert (T0 : 0 <= P / 8 <= 2 ^ 44) by (Z.div_mod_to_equations; lia).
      assert (E1 : (Nat.pred (Z.to_nat T) + 1 <= Z.to_nat T + 1)%nat) by (apply Nat.add_le_mono_r, Nat.le_pred_l).
      apply Nat2Z.inj_le in E1. rewrite (Nat2Z.inj_add (Z.to_nat T)), Z2Nat.id in E1 by lia.
      set (X := Z.of_nat (Nat.pred (Z.to_nat T) + 1)) in *. clearbody X.
      assert (LB : Z.of_nat (length p) / 8 <= 2 ^ 44) by (Z.div_mod_to_equations; lia).
      lia. }
    assert (SPS2 : shadow_of P + Z.of_nat (length (shz_bytes P (Z.of_nat (length p)) r)) <= sp - 16) by (unfold SHB in SPS; lia).
    assert (PAP2 : P + (Z.of_nat (length p)) <= sp - 16 \/ sp <= P) by lia.
    pose proof (munch_refl [(sp - 16, sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.

    zstep. replace (sp + -16) with (sp - 16) by lia. zstep. zstep. zstep. zstep. zstep.

    assert (TL : forall (y5 y6 y7 y11 y13 y17 y28 y29 y30 : word),
      evtF psegsAUS RNG Q (MS (mkR x1 (wz (sp - 16)) x3 x4 y5 y6 y7 x8 x9 (wz vA) y11 (wz W) y13 (wz (Z.of_nat (length p)))
                                (wz (DslBytes.fnv64 (map bv_unsigned p))) rcw y17
                                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 x31)
                           F (wz A_RP_TAIL) fc None m0 (seg_rom psegsAUS))).
    { intros y5 y6 y7 y11 y13 y17 y28 y29 y30. unfold A_RP_TAIL.
      do 4 zstep. zstep. replace (sp - 16 + 16) with sp by lia. zstep.
      eapply K; [eassumption| eassumption| eassumption| exact ST]. }
    destruct (Nat.eq_dec (length p) 0) as [L0|L1].
    -
      assert (EL : Z.of_nat (length p) = 0) by (rewrite L0; reflexivity).
      brF_t G0. try clear G0.
      zstep.
      replace (wz 1469598103934665603) with (wz (DslBytes.fnv64 (map bv_unsigned p)))
        by (destruct p; [reflexivity| discriminate]).
      apply TL.
    -
      assert (EL : Z.of_nat (length p) <> 0) by lia.
      brF_f G0. try clear G0.
      do 5 zstep.
      replace (0 <? P) with true by (symmetry; apply Z.ltb_lt; lia). cbn [Z.b2z].
      do 6 zstep.
      pose proof (rpA_loop (length p) Q RNG 0 DslBytes.fnv_basis m0) as LOOP.
      replace (P + 0) with P in LOOP by lia.
      eapply LOOP;
        [eassumption| eassumption| exists r; split; [exact LAST| eassumption]| exact PP| exact RP| exact RS| lia| lia| lia
        | unfold DslBytes.fnv_basis; lia|].
      intros y29 y30. cbn [skipn]. apply TL.
  Qed.

  Lemma rpA_run_g : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (m : mem) (lo sp vA W : Z) (rcw : word)
      (x1 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo sp -> lo + 16 <= sp -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= lo -> sp <= 2 ^ 47 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shbase_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr.u8ro OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m P p ->
    (0 < Z.of_nat (length p) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m P (Z.of_nat (length p))) ->
    (0 < Z.of_nat (length p) -> 0 < P) ->
    (P + Z.of_nat (length p) <= lo \/ sp <= P) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (sp - 16) 16 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG P (Z.of_nat (length p)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of P) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz P (Z.of_nat (length p)))) ->
    (forall (m' : mem) (y5 y6 y7 y16 y17 y28 y29 y30 : word),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(sp - 16, sp)] m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' lo sp ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (wz sp) x3 x4 y5 y6 y7 x8 x9 (wz vA) (wz A_RP_FMT) (wz W) rcw (wz (Z.of_nat (length p)))
                                 (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.fnv64 (map bv_unsigned p))) y16 y17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 x31)
                            F (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_note) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz W) rcw (wz P) (wz (Z.of_nat (length p)))
                              x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A_RP) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
  Proof.
    intros Q RNG m lo sp vA W rcw x1 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
      ST LO HL SPH MI SHB0 PB SZ PP PAP RF RIMG RP RS K.
    destruct (Nat.eq_dec (length p) 0) as [L0|L1].
    2: { eapply rpA_run; try eassumption; [apply SZ; lia| apply PP; lia]. }
    pose proof SHB0 as [GOT SHV]. unfold A_SHGOT, A_SHVAR in GOT, SHV.
    unfold A_RP, A_RP_FMT in *.
    destruct (stk_carve psegsAUS m lo sp 16 ST ltac:(lia)) as [ST1 [junk FRj]].
    change (Z.of_nat 16) with 16 in ST1, FRj.
    pose proof (rw_cells_split_CB psegsAUS m (sp - 16) [] 16 junk [] [8%nat; 8%nat] FRj eq_refl) as FR2.
    cbn [app mk_CB_cells] in FR2.
    assert (SPL : 0x10007fff8000 <= sp - 16) by (unfold HIGHMEM_LO in HL; lia).
    assert (PAP2 : P + (Z.of_nat (length p)) <= sp - 16 \/ sp <= P) by lia.
    pose proof (munch_refl [(sp - 16, sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.

    zstep. replace (sp + -16) with (sp - 16) by lia. zstep. zstep. zstep. zstep. zstep.

    assert (TL : forall (y5 y6 y7 y11 y13 y17 y28 y29 y30 : word),
      evtF psegsAUS RNG Q (MS (mkR x1 (wz (sp - 16)) x3 x4 y5 y6 y7 x8 x9 (wz vA) y11 (wz W) y13 (wz (Z.of_nat (length p)))
                                (wz (DslBytes.fnv64 (map bv_unsigned p))) rcw y17
                                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 x31)
                           F (wz A_RP_TAIL) fc None m0 (seg_rom psegsAUS))).
    { intros y5 y6 y7 y11 y13 y17 y28 y29 y30. unfold A_RP_TAIL.
      do 4 zstep. zstep. replace (sp - 16 + 16) with sp by lia. zstep.
      eapply K; [eassumption| eassumption| eassumption| exact ST]. }

    assert (EL : Z.of_nat (length p) = 0) by (rewrite L0; reflexivity).
    brF_t G0. try clear G0.
    zstep.
    replace (wz 1469598103934665603) with (wz (DslBytes.fnv64 (map bv_unsigned p)))
      by (destruct p; [reflexivity| discriminate]).
    apply TL.
  Qed.
End RepA.
