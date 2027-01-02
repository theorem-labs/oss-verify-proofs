(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA ASegKitA A_flag A_wdsegA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition SA19_ENTRY : Z := (addr! (AddrAS.f_dsl_step + 0x21f4)).
Definition SA19_RET_WI : Z := (addr! (AddrAS.f_dsl_step + 0x2200)).
Definition SA19_RET_U16 : Z := (addr! (AddrAS.f_dsl_step + 0x3864)).
Definition SA19_RET_IP : Z := (addr! (AddrAS.f_dsl_step + 0x3880)).
Definition SA19_RET_NOTE : Z := (addr! (AddrAS.f_dsl_step + 0x3d54)).
Definition SA19_NFMT : Z := AddrAS.d___str__61.

Lemma sa19_entry_arm : SA19_ENTRY = SA_ARM_ENTRY 19.
Proof. vm_compute. reflexivity. Qed.

Lemma snez19A_mod : forall r M, M = 2^64 -> -2^31 <= r < 2^31 -> Z.b2z (0 <? r mod M) = if r =? 0 then 0 else 1.
Proof.
  intros r M -> R. destruct (Z.eqb_spec r 0) as [->|NE]; [reflexivity|].
  assert (NZ : r mod 2^64 <> 0).
  { destruct (Z.lt_ge_cases r 0) as [LT|GE].
    - rewrite <- (Z.mod_unique r (2^64) (-1) (r + 2^64)) by lia. lia.
    - rewrite Z.mod_small by lia. exact NE. }
  pose proof (Z.mod_pos_bound r (2^64) ltac:(lia)) as PB.
  destruct (Z.ltb_spec 0 (r mod 2^64)); [reflexivity| lia].
Qed.
Lemma snez19A_land : forall r M, M = Z.ones 64 -> -2^31 <= r < 2^31 -> Z.b2z (0 <? Z.land r M) = if r =? 0 then 0 else 1.
Proof. intros r M -> R. rewrite Z.land_ones by lia. exact (snez19A_mod r _ eq_refl R). Qed.

Definition rd19_pre (RNG : footprint) (vA : Z) (v : vmc) (P : list byte) (m : mem) : Prop :=
  VAT psegsAS m vA v /\ u8ro psegsAS m (mv_prog v) P /\ mem_inv psegsAS m /\ u8_pre vA v P /\ 0 < mv_prog_len v
  /\ shz0 psegsAS m vA VSIZE /\ shz psegsAS m (mv_prog v) (mv_prog_len v)
  /\ amem_rng vA VSIZE /\ amem_rng (mv_prog v) (mv_prog_len v)
  /\ rng RNG vA VSIZE /\ rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE))
  /\ rng RNG (mv_prog v) (mv_prog_len v) /\ rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))).
Definition rd19_post (vA : Z) (v : vmc) (P : list byte) (m m' : mem) : Prop :=
  VAT psegsAS m' vA (set_pc v (u8_pc v)) /\ u8ro psegsAS m' (mv_prog v) P /\ mem_inv psegsAS m'
  /\ shz0 psegsAS m' vA VSIZE /\ shz psegsAS m' (mv_prog v) (mv_prog_len v)
  /\ munch [(vA + 16, vA + 24)] m m' /\ wmono psegsAS m m'.
Definition rd19_val (v : vmc) (P : list byte) : Z := u8_val v P mod 19 - 1.
Definition rd19_c (v : vmc) : vmc := set_pc v (u8_pc v).
Lemma rd19_val_range : forall (v : vmc) (P : list byte), -1 <= rd19_val v P < 18.
Proof. intros v P. unfold rd19_val. pose proof (Z.mod_pos_bound (u8_val v P) 19 ltac:(lia)) as B. lia. Qed.

Section SA19Walk.
  Context {rc : runConstT}.

  Lemma sa19_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA19_RET_WI) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz 0) x12 x13 x14 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_want_inf) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA19_ENTRY) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA19_ENTRY, SA19_RET_WI in *.

    do 3 zstep. exact K.
  Qed.

  Lemma sa19_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA : Z) (v : vmc) (P : list byte) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    VAT psegsAS m vA v -> u8ro psegsAS m (mv_prog v) P -> mem_inv psegsAS m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz0 psegsAS m vA VSIZE -> shz psegsAS m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y11 y12 y13 : word),
       VAT psegsAS m' vA (set_pc v (u8_pc v)) -> u8ro psegsAS m' (mv_prog v) P -> mem_inv psegsAS m' ->
       shz0 psegsAS m' vA VSIZE -> shz psegsAS m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegsAS m m' ->
       evtF psegsAS RNG Q (MS (mkR (wz SA19_RET_U16) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) y11 y12 y13 x14 x15 x16 x17
                                 x18 x19 (wz vA) x21 x10 (wz (u8_val v P mod 19 - 1)) x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                            FR (wz AddrAS.f_dsl_u16) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                         FR (wz SA19_RET_WI) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZV SZP RV RP FV FVS FP FPS K. unfold SA19_RET_WI, SA19_RET_U16 in *.
    u8_prelude vA v PRE SZV SZP RV RP FVS FPS.

    zstep. zstep. zstep. vsh vA 16 SV ESV. shz_rd SZV' 2. zstep. zstep. brlit.

    zstep. zstep. zstep. zstep. vsh vA 32 SV ESV. shz_rd SZV' 4. zstep. zstep. brlit.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    vat_open V.

    zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_t K2. clear K2.
      assert (EPC1 : u8_pc v = mv_pc v + 1)
        by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).

      zstep. zstep. replace (Z.shiftr vA 3 + SHB) with SV by (unfold id in ESV; lia).
      shz_rd SZV' 0. fix0. zstep. zstep. brlit. zstep. zstep. brlit.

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
      + subst ks. zstep. brlit.

        do 12 zstep.
        modk_any b BR 19. replace (bv_unsigned b mod 19 + -1) with (bv_unsigned b mod 19 - 1) by lia.
        u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
      + assert (KR : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia).
        rewrite (sxb_small ks) by lia.

        zstep. brF_f K3. clear K3.
        zstep. zstep. zstep.
        rewrite (lts_land7 (mv_prog v + mv_pc v) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia).
        brlit. zstep.
        do 12 zstep.
        modk_any b BR 19. replace (bv_unsigned b mod 19 + -1) with (bv_unsigned b mod 19 - 1) by lia.
        u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
    - brF_f K2. clear K2.

      zstep. zstep. zstep. zstep.
      assert (EU : u8_val v P = 0)
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
      assert (EPC : set_pc v (u8_pc v) = v).
      { unfold u8_pc. replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia).
        destruct v; reflexivity. }
      rewrite EU, EPC in K. change (0 mod 19 - 1) with (-1) in K.
      unfold id in ESV. subst SV.
      u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
  Qed.

  Lemma sa19_s1r : forall (Q : machine_state -> Prop) (RNG : footprint) (vA : Z) (v : vmc) (P : list byte) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    rd19_pre RNG vA v P m ->
    (forall (m' : mem) (y11 y12 y13 : word), rd19_post vA v P m m' ->
       evtF psegsAS RNG Q (MS (mkR (wz SA19_RET_U16) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) y11 y12 y13 x14 x15 x16 x17
                                 x18 x19 (wz vA) x21 x10 (wz (rd19_val v P)) x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                            FR (wz AddrAS.f_dsl_u16) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                         FR (wz SA19_RET_WI) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros (V & PB & MI & PRE & PLP & SZV & SZP & RV & RP & FV & FVS & FP & FPS) K.
    eapply (sa19_s1 Q RNG vA v P m FR fc); [exact V| exact PB| exact MI| exact PRE| exact PLP| exact SZV| exact SZP
                                           | exact RV| exact RP| exact FV| exact FVS| exact FP| exact FPS|].
    intros m' y11 y12 y13 V' PB' MI' SZV' SZP' MU WM. unfold rd19_val in K.
    apply K. unfold rd19_post.
    exact (conj V' (conj PB' (conj MI' (conj SZV' (conj SZP' (conj MU WM)))))).
  Qed.

  Lemma sa19_s3 : forall (Q : machine_state -> Prop) (RNG : footprint) (pv : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= pv < 2^64 ->
    (pv = 0 -> evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                                         x18 x19 x20 x21 (wz pv) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                                    FR (wz SA_DEPI) fc None m (seg_rom psegsAS))) ->
    (pv <> 0 -> evtF psegsAS RNG Q (MS (mkR (wz SA19_RET_IP) x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) x23 x10 x13 x14 x15 x16 x17
                                          x18 x19 x20 x21 (wz pv) x23 x10 x25 x26 x27 x28 x29 x30 x31)
                                     FR (wz AddrAS.f_inflatePrime) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz pv) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA19_RET_U16) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros PR K0 K1. unfold SA19_RET_U16, SA19_RET_IP, SA_DEPI in *.

    zstep.
    destruct (Z.eq_dec pv 0) as [PZ|PNZ].
    - subst pv. brF_f B0. try clear B0.  zstep. exact (K0 eq_refl).
    - brF_t B0. try clear B0.

      do 5 zstep. exact (K1 PNZ).
  Qed.

  Lemma sa19_s4 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA19_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x20 (wz SA19_NFMT) x23 x24 x10 x15 x16 x17
                              x18 x19 x20 x10 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA19_RET_IP) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA19_RET_IP, SA19_RET_NOTE, SA19_NFMT in *.

    do 9 zstep.
    first [exact K | repeat rewrite Z.add_0_r; exact K | idtac "S4GOAL"; fail 1].
  Qed.

  Lemma sa19_tail : forall (Q : machine_state -> Prop) (RNG : footprint) (rcz : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= rcz < 2^31 ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz (if rcz =? 0 then 0 else 1)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA_DEPI) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz rcz) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA19_RET_NOTE) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros RC K. unfold SA19_RET_NOTE, SA_DEPI in *.

    do 2 zstep.
    first [ match goal with |- context [Z.b2z (0 <? ?e)] =>
              replace (Z.b2z (0 <? e)) with (if rcz =? 0 then 0 else 1)
                by (symmetry; first [exact (snez19A_mod rcz _ eq_refl RC) | exact (snez19A_land rcz _ eq_refl RC)]) end
          | idtac "TAILPRE";
            match goal with |- evtF _ _ _ (MS (mkR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?s5 _ _ _ _ _ _ _ _ _ _) _ _ _ _ _ _) =>
              idtac s5 end; fail 1 ].
    first [exact K | idtac "TAILGOAL"; fail 1].
  Qed.
End SA19Walk.
