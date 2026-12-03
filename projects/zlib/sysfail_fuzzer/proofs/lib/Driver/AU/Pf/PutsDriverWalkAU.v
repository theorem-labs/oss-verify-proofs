(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA A_flag A_wdsegA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition SA47_ENTRY : Z := (addr! (AddrAUS.f_dsl_step + 0x634)).
Definition SA47_RET_HGET : Z := (addr! (AddrAUS.f_dsl_step + 0x644)).
Definition SA47_RET_CSTR : Z := (addr! (AddrAUS.f_dsl_step + 0x654)).
Definition SA47_RET_GZPS : Z := (addr! (AddrAUS.f_dsl_step + 0x678)).
Definition SA47_RET_STRLEN : Z := (addr! (AddrAUS.f_dsl_step + 0x684)).
Definition SA47_ERR2 : Z := (addr! (AddrAUS.f_dsl_step + 0x690)).
Definition SA47_RET_ERR : Z := (addr! (AddrAUS.f_dsl_step + 0x6a0)).
Definition SA47_RET_NOTE : Z := (addr! (AddrAUS.f_dsl_step + 0x2eb0)).
Definition SA47_NFMT : Z := AddrAUS.d___str__103.
Definition SA47_STRLEN : Z := AddrAUS.f___interceptor_trampoline_strlen.
Definition SA47_E_OFF : Z := 144.
Definition SA47_E_SH : Z := 18.

Lemma sa47_entry_arm : SA47_ENTRY = SAU_ARM_ENTRY 47.
Proof. vm_compute. reflexivity. Qed.

Lemma sa47_srlw31_sign : forall rcz, -2^31 <= rcz < 2^31 ->
  bv_swrap 32 (Z.shiftr (bv_wrap 32 (rcz mod 2^64)) 31) = if rcz <? 0 then 1 else 0.
Proof.
  intros rcz R.
  assert (E : bv_wrap 32 (rcz mod 2^64) = if rcz <? 0 then rcz + 2^32 else rcz).
  { unfold bv_wrap. change (bv_modulus 32) with (2^32).
    destruct (Z.ltb_spec rcz 0) as [N|N].
    - rewrite <- (Z.mod_unique rcz (2^64) (-1) (rcz + 2^64)) by lia.
      symmetry. apply (Z.mod_unique _ _ (2^32 - 1)); lia.
    - rewrite (Z.mod_small rcz (2^64)) by lia. apply Z.mod_small; lia. }
  rewrite E. rewrite Z.shiftr_div_pow2 by lia.
  assert (H : forall z, -2^31 <= z < 2^31 -> bv_swrap 32 z = z).
  { intros z Rz. apply bv_swrap_small. change (bv_half_modulus 32) with (2^31). lia. }
  destruct (Z.ltb_spec rcz 0) as [N|N].
  - rewrite <- (Z.div_unique (rcz + 2^32) (2^31) 1 (rcz + 2^31)) by lia. apply H; lia.
  - rewrite (Z.div_small rcz (2^31)) by lia. apply H; lia.
Qed.

Ltac rn47A m :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : mem_inv psegsAUS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsAUS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.

Tactic Notation "dbg47" string(tag) := idtac tag; match goal with |- ?G => idtac G end.

Section SA47WalkA.
  Context {rc : runConstT}.

  Lemma sa47_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAUS RNG Q (MS (mkR (wz SA47_RET_HGET) x2 x3 x4 x5 x6 x7 x8 x9 x27 (wz 5) (wz 0) x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAUS.f_dsl_hget) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA47_ENTRY) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros K. unfold SA47_ENTRY, SA47_RET_HGET in *.

    do 4 zstep.
    first [exact K | dbg47 "S0GOAL"; fail 1].
  Qed.

  Lemma sa47_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAUS RNG Q (MS (mkR (wz SA47_RET_CSTR) x2 x3 x4 x5 x6 x7 x8 x9 x27 (wz 4096) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x10 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAUS.f_dsl_cstr) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA47_RET_HGET) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros K. unfold SA47_RET_HGET, SA47_RET_CSTR in *.

    do 4 zstep.
    first [exact K | dbg47 "S1GOAL"; fail 1].
  Qed.

  Lemma sa47_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (FB pv sv : Z) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= pv < 2^64 -> 0 <= sv < 2^64 ->
    (pv = 0 ->
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz sv) x11 x12 x13 x14 x15 x16 x17
                                 (wz FB) x19 x20 x21 (wz 0) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS))) ->
    (pv <> 0 -> sv = 0 ->
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17
                                 (wz FB) x19 x20 x21 (wz pv) (wz 0) x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS))) ->
    (pv <> 0 -> sv <> 0 ->
       evtF psegsAUS RNG Q (MS (mkR (wz SA47_RET_GZPS) x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) (wz sv) x12 x13 x14 x15 x16 x17
                                 (wz FB) x19 x20 (wz (FB + 144)) (wz pv) (wz sv) x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAUS.f_gzputs) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz sv) x11 x12 x13 x14 x15 x16 x17
                              (wz FB) x19 x20 x21 (wz pv) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA47_RET_CSTR) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros PVR SVR K0 K1 KC. unfold SA47_RET_CSTR, SA47_RET_GZPS, SAU_DEPI in *.

    zstep.
    destruct (Z.eq_dec pv 0) as [PZ|PNZ].
    - subst pv. brF_f B0. try clear B0.

      zstep.
      first [exact (K0 eq_refl) | dbg47 "S2GOAL0"; fail 1].
    - brF_t B0. try clear B0.

      do 2 zstep.
      destruct (Z.eq_dec sv 0) as [SZ|SNZ].
      + subst sv. brF_f B1. try clear B1.

        zstep.
        first [exact (K1 PNZ eq_refl) | dbg47 "S2GOAL1"; fail 1].
      + brF_t B1. try clear B1.

        do 4 zstep.
        first [exact (KC PNZ SNZ) | dbg47 "S2GOALC"; fail 1].
  Qed.

  Lemma sa47_s3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAUS RNG Q (MS (mkR (wz SA47_RET_STRLEN) x2 x3 x4 x5 x6 x7 x8 x9 x23 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x10 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA47_STRLEN) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA47_RET_GZPS) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros K. unfold SA47_RET_GZPS, SA47_RET_STRLEN, SA47_STRLEN in *.

    do 3 zstep.
    first [exact K | dbg47 "S3GOAL"; fail 1].
  Qed.

  Lemma sa47_s9 : forall (Q : machine_state -> Prop) (RNG : footprint) (rcz : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= rcz < 2^31 ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz (if rcz <? 0 then 1 else 0)) x22 x23 (wz rcz) x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 (wz rcz) x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA47_RET_NOTE) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros RC K. unfold SA47_RET_NOTE, SAU_DEPI in *.

    zstep.
    first [ rewrite (sa47_srlw31_sign rcz RC)
          | match goal with |- context [Z_to_bv 64 ?e] =>
              lazymatch e with context [Z.shiftr] => idtac end;
              replace e with (if rcz <? 0 then 1 else 0)
                by (symmetry;
                    first [ exact (sa47_srlw31_sign rcz RC)
                          | rewrite <- (sa47_srlw31_sign rcz RC); reflexivity
                          | rewrite <- (sa47_srlw31_sign rcz RC); f_equal; f_equal;
                            rewrite ?Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; reflexivity ])
            end
          | dbg47 "S9PRE"; fail 1 ].

    zstep.
    first [exact K | dbg47 "S9GOAL"; fail 1].
  Qed.
End SA47WalkA.

Section SA47WalkB.
  Context {rc : runConstT}.

  Lemma sa47_err1 : forall (Q : machine_state -> Prop) (RNG : footprint) (SFB : Z) (sb : bv 8) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SFB -> SFB + 32 <= 2^64 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (SFB + 18) [C1 sb] -> rng RNG (SFB + 18) 1 ->
    (forall m', munch [(SFB + 18, SFB + 19)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (SFB + 18) [C1 (Z_to_bv 8 4)] ->
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 4) x11 x12 x13 x14 x15 x16 x17
                                 x18 (wz SFB) x20 x21 x22 x10 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA47_ERR2) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz SFB) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA47_RET_STRLEN) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros S0 S1 MI C RS K. unfold SA47_RET_STRLEN, SA47_ERR2 in *.
    pose proof (munch_refl [(SFB + 18, SFB + 19)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.

    do 3 zstep.
    rn47A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAUS mx (SFB + 18) _ |- _ => rename H into CN end | idtac "noC"] end.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact CN]
          | dbg47 "ERR1GOAL"; fail 1].
  Qed.

  Lemma sa47_err2 : forall (Q : machine_state -> Prop) (RNG : footprint) (FB : Z) (w : word) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= FB -> FB + 256 <= 2^64 -> FB mod 8 = 0 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (FB + 144) [C4 w] ->
    rng RNG (FB + 144) 4 ->
    (forall m', munch [(FB + 144, FB + 148)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (FB + 144) [C4 (wz 0)] ->
       evtF psegsAUS RNG Q (MS (mkR (wz SA47_RET_ERR) x2 x3 x4 x5 x6 x7 x8 x9 x22 (wz (FB + 144)) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz (FB + 144)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAUS.f_gzerror) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz (FB + 144)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA47_ERR2) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros F0 F1 F8 MI C RS K. unfold SA47_ERR2, SA47_RET_ERR in *.
    pose proof (munch_refl [(FB + 144, FB + 148)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.

    do 4 zstep.
    rn47A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAUS mx (FB + 144) _ |- _ => rename H into CN end | idtac "noC"] end.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact CN]
          | dbg47 "ERR2GOAL"; fail 1].
  Qed.

  Lemma sa47_note : forall (Q : machine_state -> Prop) (RNG : footprint) (vA FB SFB e : Z) (sb : bv 8) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    -2^31 <= e < 2^31 -> 0 <= FB -> FB + 256 <= 2^64 -> FB mod 8 = 0 -> 0 <= SFB -> SFB + 32 <= 2^64 ->
    mem_inv psegsAUS m -> rw_cells psegsAUS m (FB + 144) [C4 (wz e)] -> rw_cells psegsAUS m (SFB + 18) [C1 sb] ->
    rng RNG (FB + 144) 4 -> rng RNG (SFB + 18) 1 ->
    (forall m', munch [(SFB + 18, SFB + 19)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (SFB + 18) [C1 (Z_to_bv 8 (-8))] ->
       evtF psegsAUS RNG Q (MS (mkR (wz SA47_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz SA47_NFMT) x23 x24 (wz e) x15
                                 x16 x17 x18 (wz SFB) x20 (wz (FB + 144)) x22 x23 x24 x25 x26 (wz vA) x28 x29 x30 x31)
                            FR (wz AddrAUS.f_dsl_note) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz SFB) x20 (wz (FB + 144)) x22 x23 x24 x25 x26 (wz vA) x28 x29 x30 x31)
                         FR (wz SA47_RET_ERR) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros ER F0 F1 F8 S0 S1 MI CE C RE RS K. unfold SA47_RET_ERR, SA47_RET_NOTE, SA47_NFMT in *.
    pose proof (munch_refl [(SFB + 18, SFB + 19)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.

    do 2 zstep.

    first [ let v := eval vm_compute in (2^64 - 8) in replace (wz (-8)) with (wz v) by (apply bv_eq; reflexivity) | idtac ].
    do 9 zstep.
    first [rewrite (sx32_small e) by lia | idtac].
    repeat rewrite Z.add_0_r.
    rn47A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAUS mx (SFB + 18) _ |- _ => rename H into CN end | idtac "noC"] end.
    assert (E8a : ltac:(let v := eval vm_compute in (2^64 - 8) in exact (Z_to_bv 8 v = Z_to_bv 8 (-8))))
      by (apply bv_eq; reflexivity).
    assert (E8b : Z_to_bv 8 248 = Z_to_bv 8 (-8)) by (apply bv_eq; reflexivity).
    first [rewrite E8a in CN | rewrite E8b in CN | idtac].
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact CN]
          | idtac "NOTEGOAL"; match type of CN with ?T => idtac "CN:" T end; dbg47 "NOTEGOAL2"; fail 1].
  Qed.
End SA47WalkB.
