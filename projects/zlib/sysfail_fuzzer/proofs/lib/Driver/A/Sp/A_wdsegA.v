(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA ASegKitA A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition A_WD : Z := AddrAS.f_want_def.
Definition A_WD_RET_HGET : Z := (addr! (AddrAS.f_want_def + 0x54)).
Definition A_WD_CREATE : Z := (addr! (AddrAS.f_want_def + 0x7c)).
Definition A_WD_RET : Z := (addr! (AddrAS.f_want_def + 0x3cc)).

Definition wd_frameA (j0 : list byte) (nw x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 : word) : list cell :=
  [CB 8 j0; C8 nw; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

Ltac u8_prelude vA v PRE SZV SZP RV RP FVS FPS :=
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP); unfold VSIZE in *;
  pose proof (wf_h_len v WF) as HL; pose proof (wf_pc v WF) as Rpc; pose proof (wf_prog_len v WF) as Rpl;
  pose proof (wf_prog v WF) as Rpg; pose proof (wf_frame_end v WF) as Rfe; unfold zu64 in Rpc, Rpl, Rpg, Rfe;
  assert (N81 : nshz vA 648 = 81%nat)
    by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        replace ((vA + 648 - 1) / 8 - vA / 8 + 1) with 81 by (Z.div_mod_to_equations; lia); reflexivity);
  pose proof SZV as SZV'; unfold shz0 in SZV'; rewrite N81 in SZV'; unfold shadow_of in SZV';
  rewrite N81 in FVS; unfold shadow_of in FVS, FPS; change (Z.of_nat 81) with 81 in FVS;
  assert (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81) by (rewrite repeat_length; reflexivity);
  assert (SV0 : 0 <= Z.shiftr vA 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia);
  assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia);
  assert (PB47 : mv_prog v + mv_prog_len v <= 2 ^ 47) by (unfold amem_rng, SHB in RP; lia);
  destruct SZP as (r & LAST & SZU); unfold shadow_of in SZU;
  assert (NBv : Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r))
                = (mv_prog v + mv_prog_len v - 1) / 8 - mv_prog v / 8 + 1)
    by (unfold shz_bytes, nshz; rewrite length_app, repeat_length; cbn [length];
        rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia);
  assert (HNS : Z.of_nat (nshz (mv_prog v) (mv_prog_len v)) = Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r)))
    by (rewrite NBv; unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        rewrite Z2Nat.id; [reflexivity|]; Z.div_mod_to_equations; lia);
  rewrite HNS in FPS; clear HNS;
  assert (SP0 : 0 <= Z.shiftr (mv_prog v) 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia);
  assert (SVR : (Z.shiftr vA 3 + SHB + 81 <= vA
                 /\ Z.shiftr (mv_prog v) 3 + SHB + Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r)) <= vA)
                \/ (vA + 648 <= Z.shiftr vA 3 + SHB /\ vA + 648 <= Z.shiftr (mv_prog v) 3 + SHB))
    by (rewrite NBv; unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia);
  set (NB := Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r))) in *;
  assert (HNB : Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r)) = NB) by reflexivity;
  clearbody NB; assert (NBR : id (NB = (mv_prog v + mv_prog_len v - 1) / 8 - mv_prog v / 8 + 1)) by exact NBv; clear NBv;
  set (SV := Z.shiftr vA 3 + SHB) in *; assert (ESV : id (SV = Z.shiftr vA 3 + SHB)) by reflexivity; clearbody SV;
  set (SPB := Z.shiftr (mv_prog v) 3 + SHB) in *; assert (EPB : id (SPB = Z.shiftr (mv_prog v) 3 + SHB)) by reflexivity;
  clearbody SPB.

Ltac u8_opnd v r LAST EPB SZU NB NBR SPB :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
    let SZPc := fresh "SZPc" in
    assert (SZPc : shz psegsAS mc (mv_prog v) (mv_prog_len v))
      by (exists r; split; [exact LAST| unfold id in EPB; unfold shadow_of; rewrite <- EPB; exact SZU]);
    destruct (shz_read psegsAS mc (mv_prog v) (mv_prog_len v) (mv_prog v + mv_pc v) ltac:(lia) ltac:(lia) ltac:(lia)
                SZPc ltac:(lia)) as (ks & RDP & AOK);
    unfold shadow_of in RDP; clear SZPc;
    set (QS := Z.shiftr (mv_prog v + mv_pc v) 3 + SHB) in *;
    assert (RDQ : ov_read_bytes psegsAS mc (wa QS) 1 = Some [Z_to_bv 8 ks]) by (rewrite ov_rdn, rdn_unfold, RDP; reflexivity);
    assert (QSin : SPB <= QS /\ QS + 1 <= SPB + NB)
      by (unfold QS; unfold id in EPB, NBR; rewrite EPB, NBR; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          assert (mv_prog v / 8 <= (mv_prog v + mv_pc v) / 8) by (apply Z.div_le_mono; lia);
          assert ((mv_prog v + mv_pc v) / 8 <= (mv_prog v + mv_prog_len v - 1) / 8) by (apply Z.div_le_mono; lia);
          lia)
  end.

Ltac u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU :=
  eapply K;
  [ vat_close; exact V | exact PB | exact MI
  | unfold shz0, VSIZE; rewrite N81; unfold shadow_of; first [exact SZV' | unfold id in ESV; rewrite <- ESV; exact SZV']
  | exists r; split; [exact LAST| unfold shadow_of; unfold id in EPB; rewrite <- EPB; exact SZU]
  | exact MU | exact WM ].

Ltac brlit :=
  lazymatch goal with |- evtF ?s ?r ?q (MS ?R ?Fr (if ?c then ?a else ?b) ?x ?y ?z ?w) =>
    first [ change (evtF s r q (MS R Fr a x y z w)) | change (evtF s r q (MS R Fr b x y z w)) ] end.

Ltac modk_mask b BR k mask :=
  match goal with |- context [Z.land ?e mask] =>
    lazymatch e with context [bv_unsigned b] => idtac end;
    replace (Z.land e mask) with (bv_unsigned b mod k)
      by (clear - BR; generalize dependent (bv_unsigned b); intros bb Hb; byte_eq20 bb Hb) end.

Ltac modk_any b BR k :=
  lazymatch goal with |- context [Z.land ?e 255] =>
    replace (Z.land e 255) with (bv_unsigned b mod k)
      by (clear - BR; generalize dependent (bv_unsigned b); intros bb Hb; byte_eq20 bb Hb) end.

Ltac modk_val b BR val :=
  match goal with |- context [Z.land ?e 255] =>
    lazymatch e with context [bv_unsigned b] => idtac end;
    replace (Z.land e 255) with val
      by (clear - BR; generalize dependent (bv_unsigned b); intros bb Hb; byte_eq20 bb Hb) end.

Section Seg.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (SP vA : Z).

  Lemma wdA_w1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (hn : Z) (j0 j8 jsv : list byte)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    2 ^ 32 <= SP - 96 -> SP <= 2 ^ 47 ->
    mem_inv psegsAS m -> shbase_ok psegsAS m -> rw_cells psegsAS m (SP + -96) [CB 8 j0; CB 8 j8; CB 80 jsv] ->
    rng RNG (SP + -96) 96 -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    (forall m', munch [(SP + -96, SP)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> shbase_ok psegsAS m' ->
       rw_cells psegsAS m' (SP + -96) (wd_frameA j0 (wz 0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24) ->
       forall y10 : word,
       evtF psegsAS RNG Q (MS (mkR (wz A_WD_RET_HGET) (wz (SP + -96)) x3 x4 x5 x6 x7 (wz hn) x9 (wz vA) (wz 3)
                                 (wz (SP + -88)) x13 x14 x15 x16 x17 (wz vA) x19 x20 x21 x22 x23 (wz SHB) x25 x26 x27
                                 x28 x29 x30 x31)
                            F (wz AddrAS.f_dsl_hget) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz hn) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A_WD) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 SH MI SHB0 FR RF RIMG K. unfold A_WD, A_WD_RET_HGET, wd_frameA in *.
    pose proof SHB0 as [GOT SHV]. unfold A_SHGOT, A_SHVAR in GOT, SHV.
    pose proof (munch_refl [(SP + -96, SP)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.

    do 21 zstep.
    eapply K; try eassumption. split; eassumption.
  Qed.

  Lemma wdA_w2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (e hn n : Z) (hv : word)
      (y1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= e < 2 ^ 64 -> 2 ^ 32 <= SP - 96 -> SP <= 2 ^ 47 -> 0 <= n < 2 ^ 64 ->
    mem_inv psegsAS m -> rw_cells psegsAS m (SP + -88) [C8 (wz n)] -> rng RNG (SP + -96) 96 ->
    (e <> 0 -> hn <> 0 -> SP <= hn /\ hn + 8 <= 2 ^ 47 /\ rw_cells psegsAS m hn [C8 hv]
                /\ u8ro psegsAS m (Z.shiftr hn 3 + SHB) [Z_to_bv 8 0] /\ rng RNG hn 8 /\ rng RNG (Z.shiftr hn 3 + SHB) 1
                /\ Z.shiftr hn 3 + SHB + 1 <= SP - 96) ->
    (e = 0 -> forall y10 : word,
       evtF psegsAS RNG Q (MS (mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 (wz hn) x9 y10 x11 x12 x13 x14 x15 x16 x17
                                 (wz vA) x19 x20 x21 x22 x23 (wz SHB) x25 x26 x27 x28 x29 x30 x31)
                            F (wz A_WD_CREATE) fc None m (seg_rom psegsAS))) ->
    (e <> 0 -> hn = 0 ->
       evtF psegsAS RNG Q (MS (mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 (wz hn) (wz e) (wz e) x11 x12 x13 x14 x15 x16 x17
                                 (wz vA) x19 x20 x21 x22 x23 (wz SHB) x25 x26 x27 x28 x29 x30 x31)
                            F (wz A_WD_RET) fc None m (seg_rom psegsAS))) ->
    (e <> 0 -> hn <> 0 -> forall m', munch [(hn, hn + 8)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' hn [C8 (wz n)] -> rw_cells psegsAS m' (SP + -88) [C8 (wz n)] -> forall y10 : word,
       evtF psegsAS RNG Q (MS (mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 (wz hn) (wz e) y10 x11 x12 x13 x14 x15 x16 x17
                                 (wz vA) (wz n) x20 x21 x22 x23 (wz SHB) x25 x26 x27 x28 x29 x30 x31)
                            F (wz A_WD_RET) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 (wz hn) x9 (wz e) x11 x12 x13 x14 x15 x16 x17
                              (wz vA) x19 x20 x21 x22 x23 (wz SHB) x25 x26 x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_WD_RET_HGET)) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros ER S0 SH NR MI CN RF HNF KC KR KS. unfold A_WD_RET_HGET, A_WD_CREATE, A_WD_RET in *.
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    rewrite (ret_pc_even (addr! (AddrAS.f_want_def + 0x54))) by (cbn; lia).

    zstep. destruct (Z.eq_dec e 0) as [E0|E1].
    - subst e. brF_t G0. try clear G0. apply KC. reflexivity.
    - brF_f G0. try clear G0.

      zstep. zstep. destruct (Z.eq_dec hn 0) as [H0|H1].
      + subst hn. brF_t G1. try clear G1. apply KR; [exact E1| reflexivity].
      + brF_f G1. try clear G1.
        destruct (HNF E1 H1) as (HL & HH & CH & SHH & RH & RSH & SEP).
        pose proof (shr3_leA hn ltac:(lia)) as Q0.
        pose proof (munch_refl [(hn, hn + 8)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
        sh1 SHH.

        zstep. zstep. zstep. zstep. zstep. shk. zstep. zstep.
        eapply KS; eassumption.
  Qed.

  Lemma wdA_ret : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (j0 : list byte)
      (nw x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 : word)
      (y1 x3 x4 x5 x6 x7 y8 y9 x10 x11 x12 x13 x14 x15 x16 x17 y18 y19 y20 y21 y22 y23 y24 x25 x26 x27 x28 x29 x30 x31 : word),
    2 ^ 32 <= SP - 96 -> SP <= 2 ^ 47 ->
    rw_cells psegsAS m (SP + -96) (wd_frameA j0 nw x1 x8 x9 x18 x19 x20 x21 x22 x23 x24) -> rng RNG (SP + -96) 96 ->
    evtF psegsAS RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 y9 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (ret_pc x1) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 y8 y9 x10 x11 x12 x13 x14 x15 x16 x17
                              y18 y19 y20 y21 y22 y23 y24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A_WD_RET) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 SH FR RF K. unfold A_WD_RET, wd_frameA in *.

    do 13 zstep.
    replace (SP + -96 + 96) with SP by lia.
    exact K.
  Qed.

  Definition A_WD_RET_ZA : Z := (addr! (AddrAS.f_want_def + 0x88)).
  Definition A_WD_NONE : Z := (addr! (AddrAS.f_want_def + 0x3c8)).
  Definition A_WD_U1 : Z := (addr! (AddrAS.f_want_def + 0x100)).

  Definition hookA (fr hook : Z) : Z := if fr =? 0 then 0 else hook.

  Lemma wdA_w3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (hn : Z)
      (y1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz A_WD_RET_ZA) (wz (SP + -96)) x3 x4 x5 x6 x7 (wz hn) x9 (wz vA) (wz 112) x12 x13 x14 x15
                              x16 x17 (wz vA) x19 x20 x21 x22 x23 (wz SHB) x25 x26 x27 x28 x29 x30 x31)
                         F (wz AddrAS.f_dsl_zalloc) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 (wz hn) x9 x10 x11 x12 x13 x14 x15 x16 x17
                              (wz vA) x19 x20 x21 x22 x23 (wz SHB) x25 x26 x27 x28 x29 x30 x31)
                         F (wz A_WD_CREATE) fc None m (seg_rom psegsAS)).
  Proof. intros until x31. intros K. unfold A_WD_CREATE, A_WD_RET_ZA in *. zstep. zstep. zstep. exact K. Qed.

  Lemma wdA_r0 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (y1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 x8 (wz 0) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A_WD_RET) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A_WD_NONE) fc None m (seg_rom psegsAS)).
  Proof. intros until x31. intros K. unfold A_WD_NONE, A_WD_RET in *. zstep. exact K. Qed.

  Lemma wdA_w4 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (zs fr : Z) (w64 w72 w80 : word)
      (y1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= zs < 2 ^ 64 -> 2 ^ 32 <= SP - 96 -> SP <= 2 ^ 47 -> (fr = 0 \/ fr = 1) ->
    (zs <> 0 -> AddrAS.img_hi <= zs /\ zs + 112 <= 2 ^ 47
                /\ (Z.shiftr zs 3 + SHB + 14 <= zs \/ zs + 112 <= Z.shiftr zs 3 + SHB)
                /\ mem_inv psegsAS m /\ ro_cells psegsAS m AddrAS.d_fa_ready [C1 (Z_to_bv 8 fr)]
                /\ rw_cells psegsAS m (zs + 64) [C8 w64; C8 w72; C8 w80]
                /\ u8ro psegsAS m (Z.shiftr (zs + 64) 3 + SHB) [Z_to_bv 8 0] /\ u8ro psegsAS m (Z.shiftr (zs + 72) 3 + SHB) [Z_to_bv 8 0]
                /\ u8ro psegsAS m (Z.shiftr (zs + 80) 3 + SHB) [Z_to_bv 8 0]
                /\ rng RNG (zs + 64) 24 /\ rng RNG (Z.shiftr zs 3 + SHB) 14
                /\ rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo)) ->
    (zs = 0 ->
       evtF psegsAS RNG Q (MS (mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 x8 x9 (wz zs) x11 x12 x13 x14 x15 x16 x17
                                 (wz vA) x19 x20 x21 x22 x23 (wz SHB) x25 x26 x27 x28 x29 x30 x31)
                            F (wz A_WD_NONE) fc None m (seg_rom psegsAS))) ->
    (zs <> 0 -> forall m', munch [(zs + 64, zs + 88)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (zs + 64) [C8 (wz (hookA fr AddrAS.f_fa_zalloc_hook)); C8 (wz (hookA fr AddrAS.f_fa_zfree_hook));
                                    C8 (wz 0)] ->
       forall y10 y11 y12 : word,
       evtF psegsAS RNG Q (MS (mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 x8 (wz zs) y10 y11 y12 x13 x14 x15 x16 x17
                                 (wz vA) x19 x20 x21 x22 x23 (wz SHB) x25 x26 x27 x28 x29 x30 x31)
                            F (wz A_WD_U1) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 x8 x9 (wz zs) x11 x12 x13 x14 x15 x16 x17
                              (wz vA) x19 x20 x21 x22 x23 (wz SHB) x25 x26 x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_WD_RET_ZA)) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros ZR S0 SH FRV ZF K0 K1. unfold A_WD_RET_ZA, A_WD_NONE, A_WD_U1 in *.
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    rewrite (ret_pc_even (addr! (AddrAS.f_want_def + 0x88))) by (cbn; lia).
    zstep. destruct (Z.eq_dec zs 0) as [Z0|Z1].
    - subst zs. brF_t G0. try clear G0. exact (K0 eq_refl).
    - brF_f G0. try clear G0.
      destruct (ZF Z1) as (ZL & ZH & ZS & MI & CFR & CZ & SH64 & SH72 & SH80 & RZ & RSZ & RIMG).
      pose proof (shr3_leA zs ltac:(lia)) as Q0.
      pose proof (shr3_rngA zs 64 ltac:(lia) ltac:(lia)) as G64. pose proof (shr3_rngA zs 72 ltac:(lia) ltac:(lia)) as G72.
      pose proof (shr3_rng14_20 zs 80 ltac:(lia) ltac:(lia)) as G80.
      pose proof (munch_refl [(zs + 64, zs + 88)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
      sh1 SH64.

      zstep. zstep. zstep. zstep. zstep. zstep. shk.

      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      sh1 SH72.

      zstep. zstep. zstep. zstep. shk. zstep. zstep. zstep. zstep. zstep. zstep.
      sh1 SH80.

      zstep. zstep. zstep. zstep. shk. zstep.
      destruct FRV as [-> | ->]; cbn [hookA Z.eqb] in K1;
        eapply K1; [exact Z1| eassumption ..].
  Qed.

  Definition A_WD_U2 : Z := (addr! (AddrAS.f_want_def + 0x1ac)).

  Lemma wdA_u1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte) (hn zs : Z)
      (y1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegsAS m vA v -> u8ro psegsAS m (mv_prog v) P -> mem_inv psegsAS m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz0 psegsAS m vA VSIZE -> shz psegsAS m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y11 y14 y15 : word),
       VAT psegsAS m' vA (set_pc v (u8_pc v)) -> u8ro psegsAS m' (mv_prog v) P -> mem_inv psegsAS m' ->
       shz0 psegsAS m' vA VSIZE -> shz psegsAS m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegsAS m m' ->
       evtF psegsAS RNG Q (MS (mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 (wz hn) (wz zs) (wz (vA + 16)) y11
                                 (wz (Z.shiftr vA 3 + SHB + 2)) (wz (mv_frame_end v)) y14 y15 x16 x17
                                 (wz vA) (wz (u8_val v P mod 11 - 1)) x20 x21 x22 x23 (wz SHB) x25 x26 x27 x28 x29 x30 x31)
                            F (wz A_WD_U2) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 (wz hn) (wz zs) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz vA) x19 x20 x21 x22 x23 (wz SHB) x25 x26 x27 x28 x29 x30 x31)
                         F (wz A_WD_U1) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZV SZP RV RP FV FVS FP FPS K. unfold A_WD_U1, A_WD_U2 in *.
    u8_prelude vA v PRE SZV SZP RV RP FVS FPS.

    zstep. zstep. zstep. vsh vA 16 SV ESV. shz_rd SZV' 2. zstep. zstep. shk.

    zstep. zstep. zstep. vsh vA 32 SV ESV. shz_rd SZV' 4. zstep. zstep. shk.

    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    vat_open V.
    zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2.
      assert (EPC1 : u8_pc v = mv_pc v + 1)
        by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).

      zstep. zstep. replace (Z.shiftr vA 3 + SHB) with SV by (unfold id in ESV; lia).
      shz_rd SZV' 0. fix0. zstep. zstep. shk. zstep. zstep. shk.

      zstep. zstep. zstep. zstep. zstep. zstep.
      u8_opnd v r LAST EPB SZU NB NBR SPB.
      zstep.
      assert (EU : u8_val v P = zbyte_at P (mv_pc v))
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
      rewrite EU, EPC1 in K.
      destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB1 & ZB).
      pose proof (u8ro_read psegsAS _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RB.
      pose proof (bv_unsigned_in_range 8 b) as BR. unfold bv_modulus in BR. change (2 ^ Z.of_N 8) with 256 in BR.
      rewrite ZB in K. unfold id in ESV. subst SV.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. shk.
        do 15 zstep.
        modk_any b BR 11. replace (bv_unsigned b mod 11 + -1) with (bv_unsigned b mod 11 - 1) by lia.
        u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
      + assert (KR : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia).
        rewrite (sxb_small ks) by lia.
        zstep. brF_t K3. clear K3.

        zstep. zstep.
        rewrite (lts_land7 (mv_prog v + mv_pc v) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia).
        do 15 zstep.
        modk_any b BR 11. replace (bv_unsigned b mod 11 + -1) with (bv_unsigned b mod 11 - 1) by lia.
        u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
    -
      brF_t K2. clear K2. zstep.
      assert (EU : u8_val v P = 0)
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
      assert (EPC : set_pc v (u8_pc v) = v).
      { unfold u8_pc. replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia).
        destruct v; reflexivity. }
      rewrite EU, EPC in K. change (0 mod 11 - 1) with (-1) in K.
      unfold id in ESV. subst SV.
      u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
  Qed.

  Definition A_WD_U3 : Z := (addr! (AddrAS.f_want_def + 0x204)).

  Lemma wdA_u2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte) (hn zs : Z)
      (y1 x3 x4 x5 x6 x7 x11 x14 x15 x16 x17 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegsAS m vA v -> u8ro psegsAS m (mv_prog v) P -> mem_inv psegsAS m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz0 psegsAS m vA VSIZE -> shz psegsAS m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y11 y15 : word),
       VAT psegsAS m' vA (set_pc v (u8_pc v)) -> u8ro psegsAS m' (mv_prog v) P -> mem_inv psegsAS m' ->
       shz0 psegsAS m' vA VSIZE -> shz psegsAS m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegsAS m m' ->
       evtF psegsAS RNG Q (MS (mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 (wz hn) (wz zs) (wz (vA + 16)) y11
                                 (wz (Z.shiftr vA 3 + SHB + 2)) (wz (mv_frame_end v)) (wz (u8_val v P mod 8)) y15 x16 x17
                                 (wz vA) x19 x20 x21 x22 x23 (wz SHB) x25 x26 x27 x28 x29 x30 x31)
                            F (wz A_WD_U3) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 (wz hn) (wz zs) (wz (vA + 16)) x11
                              (wz (Z.shiftr vA 3 + SHB + 2)) (wz (mv_frame_end v)) x14 x15 x16 x17
                              (wz vA) x19 x20 x21 x22 x23 (wz SHB) x25 x26 x27 x28 x29 x30 x31)
                         F (wz A_WD_U2) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZV SZP RV RP FV FVS FP FPS K. unfold A_WD_U2, A_WD_U3 in *.
    u8_prelude vA v PRE SZV SZP RV RP FVS FPS.

    shz_rd SZV' 2. zstep. zstep. shk.

    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    vat_open V.
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2.
      assert (EPC1 : u8_pc v = mv_pc v + 1)
        by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).

      zstep. zstep. replace (Z.shiftr vA 3 + SHB) with SV by (unfold id in ESV; lia).
      shz_rd SZV' 0. fix0. zstep. zstep. shk. zstep. zstep. shk.

      zstep. zstep. zstep. zstep. zstep. zstep.
      u8_opnd v r LAST EPB SZU NB NBR SPB.
      zstep.
      assert (EU : u8_val v P = zbyte_at P (mv_pc v))
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
      rewrite EU, EPC1 in K.
      destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB1 & ZB).
      pose proof (u8ro_read psegsAS _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RB.
      pose proof (bv_unsigned_in_range 8 b) as BR. unfold bv_modulus in BR. change (2 ^ Z.of_N 8) with 256 in BR.
      rewrite ZB in K. unfold id in ESV. subst SV.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. shk.

        zstep. zstep. zstep.
        modk_mask b BR 8 7.
        u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
      + assert (KR : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia).
        rewrite (sxb_small ks) by lia.
        zstep. brF_t K3. clear K3.
        zstep. zstep.
        rewrite (lts_land7 (mv_prog v + mv_pc v) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia).
        zstep. zstep. zstep.
        modk_mask b BR 8 7.
        u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
    - brF_t K2. clear K2. zstep.
      assert (EU : u8_val v P = 0)
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
      assert (EPC : set_pc v (u8_pc v) = v).
      { unfold u8_pc. replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia).
        destruct v; reflexivity. }
      rewrite EU, EPC in K. change (0 mod 8) with 0 in K.
      unfold id in ESV. subst SV.
      u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
  Qed.

  Definition A_WD_U4 : Z := (addr! (AddrAS.f_want_def + 0x290)).

  Definition wbA (bs w : Z) : Z :=
    let base := if ((8 + bs =? 8) && negb (w =? 0))%bool then 9 else 8 + bs in
    if w =? 0 then base else if w =? 1 then - base else base + 16.

  Lemma wdA_u3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte) (hn zs bs : Z)
      (y1 x3 x4 x5 x6 x7 x11 x15 x16 x17 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegsAS m vA v -> u8ro psegsAS m (mv_prog v) P -> mem_inv psegsAS m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz0 psegsAS m vA VSIZE -> shz psegsAS m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> 0 <= bs < 8 ->
    (forall (m' : mem) (y11 y14 y15 y16 : word),
       VAT psegsAS m' vA (set_pc v (u8_pc v)) -> u8ro psegsAS m' (mv_prog v) P -> mem_inv psegsAS m' ->
       shz0 psegsAS m' vA VSIZE -> shz psegsAS m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegsAS m m' ->
       evtF psegsAS RNG Q (MS (mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 (wz hn) (wz zs) (wz (vA + 16)) y11
                                 (wz (Z.shiftr vA 3 + SHB + 2)) (wz (mv_frame_end v)) y14 y15 y16 x17
                                 (wz vA) x19 (wz (wbA bs (u8_val v P mod 3))) x21 x22 x23 (wz SHB) x25 x26 x27 x28 x29 x30 x31)
                            F (wz A_WD_U4) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 (wz hn) (wz zs) (wz (vA + 16)) x11
                              (wz (Z.shiftr vA 3 + SHB + 2)) (wz (mv_frame_end v)) (wz bs) x15 x16 x17
                              (wz vA) x19 x20 x21 x22 x23 (wz SHB) x25 x26 x27 x28 x29 x30 x31)
                         F (wz A_WD_U3) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZV SZP RV RP FV FVS FP FPS RIMG BSR K. unfold A_WD_U3, A_WD_U4 in *.
    u8_prelude vA v PRE SZV SZP RV RP FVS FPS.

    shz_rd SZV' 2. zstep. zstep. shk.

    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    vat_open V.
    zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2.
      assert (EPC1 : u8_pc v = mv_pc v + 1)
        by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
      zstep. zstep. replace (Z.shiftr vA 3 + SHB) with SV by (unfold id in ESV; lia).
      shz_rd SZV' 0. fix0. zstep. zstep. shk. zstep. zstep. shk.
      zstep. zstep. zstep. zstep. zstep. zstep.
      u8_opnd v r LAST EPB SZU NB NBR SPB.
      zstep.
      assert (EU : u8_val v P = zbyte_at P (mv_pc v))
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
      rewrite EU, EPC1 in K.
      destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB1 & ZB).
      pose proof (u8ro_read psegsAS _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RB.
      pose proof (bv_unsigned_in_range 8 b) as BR. unfold bv_modulus in BR. change (2 ^ Z.of_N 8) with 256 in BR.
      rewrite ZB in K. unfold id in ESV. subst SV.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. shk.

        do 7 zstep.
        match goal with |- context [wz ?E] =>
          lazymatch E with context [bv_unsigned b] => idtac end;
          replace E with (bv_unsigned b mod 3) by (clear - BR; generalize dependent (bv_unsigned b); intros bb Hb; byte_eq20 bb Hb)
        end.
        assert (W3 : bv_unsigned b mod 3 = 0 \/ bv_unsigned b mod 3 = 1 \/ bv_unsigned b mod 3 = 2)
          by (pose proof (Z.mod_pos_bound (bv_unsigned b) 3 ltac:(lia)); lia).
        destruct (Z.eq_dec bs 0) as [B0|B1].
        * subst bs. zstep. first [brlit | brF_f G5; try clear G5].

          zstep. zstep. zstep.
          destruct W3 as [W|[W|W]]; rewrite W in *; cbn [wbA] in K.
          -- brlit. u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
          -- brlit. zstep. zstep. brlit. zstep. zstep. u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
          -- brlit. zstep. zstep. brlit. zstep. u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
        * zstep. brF_t G5. try clear G5.

          zstep.
          destruct W3 as [W|[W|W]]; rewrite W in *.
          -- brlit.
             replace (wbA bs 0) with (bs + 8) in K by (unfold wbA; replace (8 + bs =? 8) with false by (symmetry; apply Z.eqb_neq; lia); cbn; lia).
             u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
          -- brlit. zstep. zstep. brlit. zstep. zstep.
             replace (wbA bs 1) with (- (bs + 8)) in K by (unfold wbA; replace (8 + bs =? 8) with false by (symmetry; apply Z.eqb_neq; lia); cbn; lia).
             u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
          -- brlit. zstep. zstep. brlit. zstep.
             replace (wbA bs 2) with (bs + 24) in K by (unfold wbA; replace (8 + bs =? 8) with false by (symmetry; apply Z.eqb_neq; lia); cbn; lia).
             u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
      + assert (KR : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia).
        rewrite (sxb_small ks) by lia.
        zstep. brF_t K3. clear K3.

        zstep. zstep.
        rewrite (lts_land7 (mv_prog v + mv_pc v) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia).
        do 7 zstep.
        match goal with |- context [wz ?E] =>
          lazymatch E with context [bv_unsigned b] => idtac end;
          replace E with (bv_unsigned b mod 3) by (clear - BR; generalize dependent (bv_unsigned b); intros bb Hb; byte_eq20 bb Hb)
        end.
        assert (W3 : bv_unsigned b mod 3 = 0 \/ bv_unsigned b mod 3 = 1 \/ bv_unsigned b mod 3 = 2)
          by (pose proof (Z.mod_pos_bound (bv_unsigned b) 3 ltac:(lia)); lia).
        destruct (Z.eq_dec bs 0) as [B0|B1].
        * subst bs. zstep. first [brlit | brF_f G5; try clear G5].
          zstep. zstep. zstep.
          destruct W3 as [W|[W|W]]; rewrite W in *; cbn [wbA] in K.
          -- brlit. u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
          -- brlit. zstep. zstep. brlit. zstep. zstep. u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
          -- brlit. zstep. zstep. brlit. zstep. u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
        * zstep. brF_t G5. try clear G5.
          zstep.
          destruct W3 as [W|[W|W]]; rewrite W in *.
          -- brlit.
             replace (wbA bs 0) with (bs + 8) in K by (unfold wbA; replace (8 + bs =? 8) with false by (symmetry; apply Z.eqb_neq; lia); cbn; lia).
             u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
          -- brlit. zstep. zstep. brlit. zstep. zstep.
             replace (wbA bs 1) with (- (bs + 8)) in K by (unfold wbA; replace (8 + bs =? 8) with false by (symmetry; apply Z.eqb_neq; lia); cbn; lia).
             u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
          -- brlit. zstep. zstep. brlit. zstep.
             replace (wbA bs 2) with (bs + 24) in K by (unfold wbA; replace (8 + bs =? 8) with false by (symmetry; apply Z.eqb_neq; lia); cbn; lia).
             u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
    -
      brF_t K2. clear K2.
      assert (EU : u8_val v P = 0)
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
      assert (EPC : set_pc v (u8_pc v) = v).
      { unfold u8_pc. replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia).
        destruct v; reflexivity. }
      rewrite EU, EPC in K. change (0 mod 3) with 0 in K.
      replace (wbA bs 0) with (bs + 8) in K by (unfold wbA; destruct (8 + bs =? 8); cbn; lia).
      unfold id in ESV. subst SV.
      u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
  Qed.

  Definition A_WD_U5 : Z := (addr! (AddrAS.f_want_def + 0x304)).

  Lemma wdA_u4 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte) (hn zs : Z)
      (y1 x3 x4 x5 x6 x7 x11 x14 x15 x16 x17 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegsAS m vA v -> u8ro psegsAS m (mv_prog v) P -> mem_inv psegsAS m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz0 psegsAS m vA VSIZE -> shz psegsAS m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y11 y14 y15 : word),
       VAT psegsAS m' vA (set_pc v (u8_pc v)) -> u8ro psegsAS m' (mv_prog v) P -> mem_inv psegsAS m' ->
       shz0 psegsAS m' vA VSIZE -> shz psegsAS m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegsAS m m' ->
       evtF psegsAS RNG Q (MS (mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 (wz hn) (wz zs) (wz (vA + 16)) y11
                                 (wz (Z.shiftr vA 3 + SHB + 2)) (wz (mv_frame_end v)) y14 y15 x16 x17
                                 (wz vA) x19 x20 (wz (u8_val v P mod 9 + 1)) x22 x23 (wz SHB) x25 x26 x27 x28 x29 x30 x31)
                            F (wz A_WD_U5) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 (wz hn) (wz zs) (wz (vA + 16)) x11
                              (wz (Z.shiftr vA 3 + SHB + 2)) (wz (mv_frame_end v)) x14 x15 x16 x17
                              (wz vA) x19 x20 x21 x22 x23 (wz SHB) x25 x26 x27 x28 x29 x30 x31)
                         F (wz A_WD_U4) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZV SZP RV RP FV FVS FP FPS K. unfold A_WD_U4, A_WD_U5 in *.
    u8_prelude vA v PRE SZV SZP RV RP FVS FPS.

    shz_rd SZV' 2. zstep. zstep. shk.

    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    vat_open V.
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2.
      assert (EPC1 : u8_pc v = mv_pc v + 1)
        by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
      zstep. zstep. replace (Z.shiftr vA 3 + SHB) with SV by (unfold id in ESV; lia).
      shz_rd SZV' 0. fix0. zstep. zstep. shk. zstep. zstep. shk.
      zstep. zstep. zstep. zstep. zstep. zstep.
      u8_opnd v r LAST EPB SZU NB NBR SPB.
      zstep.
      assert (EU : u8_val v P = zbyte_at P (mv_pc v))
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
      rewrite EU, EPC1 in K.
      destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB1 & ZB).
      pose proof (u8ro_read psegsAS _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RB.
      pose proof (bv_unsigned_in_range 8 b) as BR. unfold bv_modulus in BR. change (2 ^ Z.of_N 8) with 256 in BR.
      rewrite ZB in K. unfold id in ESV. subst SV.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. shk.

        do 10 zstep.
        modk_val b BR (bv_unsigned b mod 9 + 1).
        u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
      + assert (KR : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia).
        rewrite (sxb_small ks) by lia.
        zstep. brF_t K3. clear K3.

        zstep. zstep.
        rewrite (lts_land7 (mv_prog v + mv_pc v) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia).
        do 10 zstep.
        modk_val b BR (bv_unsigned b mod 9 + 1).
        u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
    -
      brF_t K2. clear K2. zstep.
      assert (EU : u8_val v P = 0)
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
      assert (EPC : set_pc v (u8_pc v) = v).
      { unfold u8_pc. replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia).
        destruct v; reflexivity. }
      rewrite EU, EPC in K. change (0 mod 9 + 1) with 1 in K.
      unfold id in ESV. subst SV.
      u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
  Qed.

  Definition A_WD_INIT : Z := (addr! (AddrAS.f_want_def + 0x374)).

  Lemma wdA_u5 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte) (hn zs : Z)
      (y1 x3 x4 x5 x6 x7 x11 x14 x15 x16 x17 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegsAS m vA v -> u8ro psegsAS m (mv_prog v) P -> mem_inv psegsAS m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz0 psegsAS m vA VSIZE -> shz psegsAS m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y10 y11 y12 y13 : word),
       VAT psegsAS m' vA (set_pc v (u8_pc v)) -> u8ro psegsAS m' (mv_prog v) P -> mem_inv psegsAS m' ->
       shz0 psegsAS m' vA VSIZE -> shz psegsAS m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegsAS m m' ->
       evtF psegsAS RNG Q (MS (mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 (wz hn) (wz zs) y10 y11 y12 y13 x14 x15 x16 x17
                                 (wz vA) x19 x20 x21 (wz (u8_val v P mod 5)) x23 (wz SHB) x25 x26 x27 x28 x29 x30 x31)
                            F (wz A_WD_INIT) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 (wz hn) (wz zs) (wz (vA + 16)) x11
                              (wz (Z.shiftr vA 3 + SHB + 2)) (wz (mv_frame_end v)) x14 x15 x16 x17
                              (wz vA) x19 x20 x21 x22 x23 (wz SHB) x25 x26 x27 x28 x29 x30 x31)
                         F (wz A_WD_U5) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZV SZP RV RP FV FVS FP FPS K. unfold A_WD_U5, A_WD_INIT in *.
    u8_prelude vA v PRE SZV SZP RV RP FVS FPS.

    shz_rd SZV' 2. zstep. zstep. shk.

    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    vat_open V.
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2.
      assert (EPC1 : u8_pc v = mv_pc v + 1)
        by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).

      zstep. zstep. replace (Z.shiftr vA 3 + SHB) with SV by (unfold id in ESV; lia).
      shz_rd SZV' 0. fix0. zstep. zstep. shk. zstep. zstep. shk.

      zstep. zstep. zstep. zstep. zstep. zstep.
      u8_opnd v r LAST EPB SZU NB NBR SPB.
      zstep.
      assert (EU : u8_val v P = zbyte_at P (mv_pc v))
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
      rewrite EU, EPC1 in K.
      destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB1 & ZB).
      pose proof (u8ro_read psegsAS _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RB.
      pose proof (bv_unsigned_in_range 8 b) as BR. unfold bv_modulus in BR. change (2 ^ Z.of_N 8) with 256 in BR.
      rewrite ZB in K. unfold id in ESV. subst SV.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. shk.

        do 9 zstep.
        modk_val b BR (bv_unsigned b mod 5).
        u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
      + assert (KR : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia).
        rewrite (sxb_small ks) by lia.
        zstep. brF_t K3. clear K3.

        zstep. zstep.
        rewrite (lts_land7 (mv_prog v + mv_pc v) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia).
        do 9 zstep.
        modk_val b BR (bv_unsigned b mod 5).
        u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
    -
      brF_t K2. clear K2. zstep.
      assert (EU : u8_val v P = 0)
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
      assert (EPC : set_pc v (u8_pc v) = v).
      { unfold u8_pc. replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia).
        destruct v; reflexivity. }
      rewrite EU, EPC in K. change (0 mod 5) with 0 in K.
      unfold id in ESV. subst SV.
      u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
  Qed.

  Definition A_WD_RET_DI : Z := (addr! (AddrAS.f_want_def + 0x39c)).
  Definition A_WD_RET_NOTE : Z := (addr! (AddrAS.f_want_def + 0x3c4)).
  Definition A_WD_RET_HPUT : Z := (addr! (AddrAS.f_want_def + 0x418)).

  Lemma wdA_c1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (zs lv wb ml st : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz A_WD_RET_DI) (wz (SP + -96)) x3 x4 x5 x6 x7 x8 (wz zs) (wz zs) (wz lv) (wz 8) (wz wb)
                              (wz ml) (wz st) (wz AddrAS.d___str__43) (wz 112)
                              (wz vA) (wz lv) (wz wb) (wz ml) (wz st) x23 (wz SHB) x25 x26 x27 x28 x29 x30 x31)
                         F (wz AddrAS.f_deflateInit2_) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 x8 (wz zs) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz vA) (wz lv) (wz wb) (wz ml) (wz st) x23 (wz SHB) x25 x26 x27 x28 x29 x30 x31)
                         F (wz A_WD_INIT) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold A_WD_INIT, A_WD_RET_DI in *.

    do 10 zstep. exact K.
  Qed.

  Lemma wdA_c2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (zs lv wb ml st : Z) (r : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz A_WD_RET_NOTE) (wz (SP + -96)) x3 x4 x5 x6 x7 x8 (wz zs) (wz vA) (wz AddrAS.d___str__185)
                              (wz lv) (wz wb) (wz ml) (wz st) r x17
                              (wz vA) (wz lv) (wz wb) (wz ml) (wz st) r (wz SHB) x25 x26 x27 x28 x29 x30 x31)
                         F (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 x8 (wz zs) r x11 x12 x13 x14 x15 x16 x17
                              (wz vA) (wz lv) (wz wb) (wz ml) (wz st) x23 (wz SHB) x25 x26 x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_WD_RET_DI)) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold A_WD_RET_DI, A_WD_RET_NOTE in *.
    rewrite (ret_pc_even (addr! (AddrAS.f_want_def + 0x39c))) by (cbn; lia).

    do 10 zstep. exact K.
  Qed.

  Lemma wdA_c3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (zs wb rr : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= rr < 2 ^ 64 ->
    (rr = 0 ->
       evtF psegsAS RNG Q (MS (mkR (wz A_WD_RET_HPUT) (wz (SP + -96)) x3 x4 x5 x6 x7 x8 (wz zs) (wz vA) (wz 3) (wz zs)
                                 (wz (wb + 64)) x14 x15 x16 x17
                                 (wz vA) (wz (wb + 64)) (wz wb) x21 x22 (wz rr) (wz SHB) x25 x26 x27 x28 x29 x30 x31)
                            F (wz AddrAS.f_dsl_hput) fc None m (seg_rom psegsAS))) ->
    (rr <> 0 ->
       evtF psegsAS RNG Q (MS (mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 x8 (wz zs) x10 x11 x12 x13 x14 x15 x16 x17
                                 (wz vA) x19 (wz wb) x21 x22 (wz rr) (wz SHB) x25 x26 x27 x28 x29 x30 x31)
                            F (wz A_WD_NONE) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 x8 (wz zs) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz vA) x19 (wz wb) x21 x22 (wz rr) (wz SHB) x25 x26 x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_WD_RET_NOTE)) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros RR K0 K1. unfold A_WD_RET_NOTE, A_WD_RET_HPUT, A_WD_NONE in *.
    rewrite (ret_pc_even (addr! (AddrAS.f_want_def + 0x3c4))) by (cbn; lia).

    zstep. destruct (Z.eq_dec rr 0) as [R0|R1].
    - subst rr. brF_t G0. try clear G0.

      do 6 zstep. exact (K0 eq_refl).
    - brF_f G0. try clear G0. exact (K1 R1).
  Qed.

  Lemma wdA_c4 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (hn n : Z) (hv : word)
      (y1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= hn < 2 ^ 64 -> 2 ^ 32 <= SP - 96 -> SP <= 2 ^ 47 -> mem_inv psegsAS m ->
    (hn <> 0 -> SP <= hn /\ hn + 8 <= 2 ^ 47 /\ rw_cells psegsAS m hn [C8 hv]
                /\ u8ro psegsAS m (Z.shiftr hn 3 + SHB) [Z_to_bv 8 0] /\ rng RNG hn 8 /\ rng RNG (Z.shiftr hn 3 + SHB) 1
                /\ Z.shiftr hn 3 + SHB + 1 <= SP - 96) ->
    (hn = 0 ->
       evtF psegsAS RNG Q (MS (mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 (wz hn) x9 x10 x11 x12 x13 x14 x15 x16 x17
                                 (wz vA) (wz n) x20 x21 x22 x23 (wz SHB) x25 x26 x27 x28 x29 x30 x31)
                            F (wz A_WD_RET) fc None m (seg_rom psegsAS))) ->
    (hn <> 0 -> forall m', munch [(hn, hn + 8)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' hn [C8 (wz n)] -> forall y10 : word,
       evtF psegsAS RNG Q (MS (mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 (wz hn) x9 y10 x11 x12 x13 x14 x15 x16 x17
                                 (wz vA) (wz n) x20 x21 x22 x23 (wz SHB) x25 x26 x27 x28 x29 x30 x31)
                            F (wz A_WD_RET) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR y1 (wz (SP + -96)) x3 x4 x5 x6 x7 (wz hn) x9 x10 x11 x12 x13 x14 x15 x16 x17
                              (wz vA) (wz n) x20 x21 x22 x23 (wz SHB) x25 x26 x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_WD_RET_HPUT)) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros HR S0 SH MI HNF KR KS. unfold A_WD_RET_HPUT, A_WD_RET in *.
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    rewrite (ret_pc_even (addr! (AddrAS.f_want_def + 0x418))) by (cbn; lia).

    zstep. destruct (Z.eq_dec hn 0) as [H0|H1].
    - subst hn. brF_f G1. try clear G1.

      zstep. exact (KR eq_refl).
    - brF_t G1. try clear G1.
      destruct (HNF H1) as (HL & HH & CH & SHH & RH & RSH & SEP).
      pose proof (shr3_leA hn ltac:(lia)) as Q0.
      pose proof (munch_refl [(hn, hn + 8)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
      sh1 SHH.

      zstep. zstep. zstep. zstep. shk. zstep. zstep.
      eapply KS; eassumption.
  Qed.
End Seg.
