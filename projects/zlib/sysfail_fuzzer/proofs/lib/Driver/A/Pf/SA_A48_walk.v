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

Definition SA48_ENTRY : Z := (addr! (AddrAS.f_dsl_step + 0xc68)).
Definition SA48_RET_HGET : Z := (addr! (AddrAS.f_dsl_step + 0xc78)).
Definition SA48_RET_U32 : Z := (addr! (AddrAS.f_dsl_step + 0x2e58)).
Definition SA48_RET_CSTR : Z := (addr! (AddrAS.f_dsl_step + 0x2e68)).
Definition SA48_RET_U16 : Z := (addr! (AddrAS.f_dsl_step + 0x2e74)).
Definition SA48_RET_MEMSET : Z := (addr! (AddrAS.f_dsl_step + 0x2ec0)).
Definition SA48_SW : Z := (addr! (AddrAS.f_dsl_step + 0x2ec8)).
Definition SA48_F0 : Z := (addr! (AddrAS.f_dsl_step + 0x2ef4)).
Definition SA48_F1 : Z := (addr! (AddrAS.f_dsl_step + 0x51c4)).
Definition SA48_F2 : Z := (addr! (AddrAS.f_dsl_step + 0x5188)).
Definition SA48_F3 : Z := (addr! (AddrAS.f_dsl_step + 0x5198)).
Definition SA48_F4 : Z := (addr! (AddrAS.f_dsl_step + 0x5178)).
Definition SA48_F5 : Z := (addr! (AddrAS.f_dsl_step + 0x51dc)).
Definition SA48_F6 : Z := (addr! (AddrAS.f_dsl_step + 0x5200)).
Definition SA48_F7 : Z := (addr! (AddrAS.f_dsl_step + 0x51ac)).
Definition SA48_F8 : Z := (addr! (AddrAS.f_dsl_step + 0x521c)).
Definition SA48_RET_PFA : Z := (addr! (AddrAS.f_dsl_step + 0x51d8)).
Definition SA48_RET_PFB : Z := (addr! (AddrAS.f_dsl_step + 0x51fc)).
Definition SA48_RET_PF : Z := (addr! (AddrAS.f_dsl_step + 0x5234)).
Definition SA48_ERR2 : Z := (addr! (AddrAS.f_dsl_step + 0x5240)).
Definition SA48_RET_GZERR : Z := (addr! (AddrAS.f_dsl_step + 0x5250)).
Definition SA48_RET_NOTE : Z := (addr! (AddrAS.f_dsl_step + 0x5278)).
Definition SA48_ASTR : Z := AddrAS.d_sc_astr.
Definition SA48_JT : Z := AddrAS.a_dsl_step_9.
Definition SA48_NFMT : Z := AddrAS.d___str__112.    

 
Definition JT48A : list byte :=
  Eval vm_compute in
    map (fun i => match seg_rom psegsAS (wa (AddrAS.a_dsl_step_9 + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end)
        (seq 0 32).
Lemma jt48A_bytes : forall m, mem_inv psegsAS m -> bytes_at psegsAS m AddrAS.a_dsl_step_9 JT48A.
Proof.
  intros m MI. apply ro_bytes_at. { exact MI. } { lia. } { cbn. lia. }
  apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.
Lemma jt48A_read : forall m (k : Z), mem_inv psegsAS m -> 0 <= k < 8 ->
  ov_read_bytes psegsAS m (wa (AddrAS.a_dsl_step_9 + 4 * k)) 4 = Some (firstn 4 (skipn (Z.to_nat (4 * k)) JT48A)).
Proof.
  intros m k MI Hk.
  pose proof (bytes_at_ov_read psegsAS m AddrAS.a_dsl_step_9 JT48A (Z.to_nat (4 * k)) 4 (jt48A_bytes m MI)) as R.
  rewrite Z2Nat.id in R by lia. apply R. cbn [length JT48A]. lia.
Qed.

Lemma sa48_entry_arm : SA48_ENTRY = SA_ARM_ENTRY 48.
Proof. vm_compute. reflexivity. Qed.

Lemma unsigned_lit8A : forall b, 0 <= b < 256 -> bv_unsigned (Z_to_bv 8 b) = b.
Proof. intros b B. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256. apply Z.mod_small. exact B. Qed.
Lemma bv_ltu_lit48A : forall a b, 0 <= a < 2^64 -> 0 <= b < 2^64 -> bv_ltu (Z_to_bv 64 a) (Z_to_bv 64 b) = (a <? b).
Proof. intros a b A B. unfold bv_ltu. rewrite !unsigned_lit by lia. reflexivity. Qed.
Lemma land255A48 : forall n, 0 <= n -> Z.land n 255 = n mod 256.
Proof. intros n H. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma byte1_48A : forall n, 0 <= n < 2^32 ->
  Z.shiftr (Z.land (Z.shiftl n 48) 18446744073709551615) 56 = Z.shiftr n 8 mod 256.
Proof.
  intros n R. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite !Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia.
  change (2 ^ 48) with 281474976710656. change (2 ^ 56) with 72057594037927936. change (2 ^ 8) with 256.
  change (2 ^ 64) with 18446744073709551616.
  Z.div_mod_to_equations. nia.
Qed.
Lemma byte1_48B : forall n, 0 <= n < 2^32 ->
  Z.shiftr ((Z.shiftl n 48) mod 18446744073709551616) 56 = Z.shiftr n 8 mod 256.
Proof.
  intros n R. rewrite !Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia.
  change (2 ^ 48) with 281474976710656. change (2 ^ 56) with 72057594037927936. change (2 ^ 8) with 256.
  Z.div_mod_to_equations. nia.
Qed.
Lemma lxor63_48A : forall a, 0 <= a < 2^63 -> Z.lxor a 9223372036854775808 = a + 9223372036854775808.
Proof.
  intros a A.
  assert (E : Z.land a (Z.ones 63) = a) by (rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  assert (L : Z.land a 9223372036854775808 = 0).
  { rewrite <- E, <- Z.land_assoc. replace (Z.land (Z.ones 63) 9223372036854775808) with 0 by reflexivity.
    apply Z.land_0_r. }
  rewrite (Z.add_nocarry_lxor a 9223372036854775808 L). reflexivity.
Qed.
Lemma lxor63s_48A : forall a, -2^63 <= a < 2^63 ->
  Z.lxor (a mod 18446744073709551616) 9223372036854775808 = a + 9223372036854775808.
Proof.
  intros a A. destruct (Z_le_gt_dec 0 a) as [H|H].
  - rewrite Z.mod_small by lia. apply lxor63_48A. lia.
  - set (y := a + 9223372036854775808).
    assert (Y : 0 <= y < 9223372036854775808) by (unfold y; lia).
    assert (E : a mod 18446744073709551616 = y + 9223372036854775808).
    { replace a with ((y + 9223372036854775808) + (-1) * 18446744073709551616) by (unfold y; lia).
      rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
    rewrite E, <- (lxor63_48A y Y), Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r. unfold y. reflexivity.
Qed.
Lemma slti1_48A : forall r, -2^31 <= r < 2^31 ->
  Z.b2z (Z.lxor (Z.land r 18446744073709551615) 9223372036854775808 <? 9223372036854775809) = if r <? 1 then 1 else 0.
Proof.
  intros r R. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  change (2 ^ 64) with 18446744073709551616. rewrite (lxor63s_48A r) by lia.
  destruct (Z.ltb_spec r 1); destruct (Z.ltb_spec (r + 9223372036854775808) 9223372036854775809); cbn; lia.
Qed.

Lemma slti1_48B : forall r, -2^31 <= r < 2^31 ->
  Z.b2z (Z.lxor (r mod 18446744073709551616) 9223372036854775808 <? 9223372036854775809) = if r <? 1 then 1 else 0.
Proof.
  intros r R. rewrite (lxor63s_48A r) by lia.
  destruct (Z.ltb_spec r 1); destruct (Z.ltb_spec (r + 9223372036854775808) 9223372036854775809); cbn; lia.
Qed.

Ltac rn48A m :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : mem_inv psegsAS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsAS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.

Section SA48Walk.
  Context {rc : runConstT}.

   
  Lemma sa48_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA48_RET_HGET) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz 5) (wz 0) x13 x14 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_dsl_hget) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA48_ENTRY) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA48_ENTRY, SA48_RET_HGET in *.
     
    do 4 zstep. exact K.
  Qed.

  

  Lemma sa48_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA : Z) (v : vmc) (P : list byte) (m : mem)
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
       evtF psegsAS RNG Q (MS (mkR (wz SA48_RET_U32) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) y11 y12 y13 x14 x15 x16 x17
                                 x18 x19 (wz vA) x21 x10 (wz (u8_val v P mod 9)) x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                            FR (wz AddrAS.f_dsl_u32) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                         FR (wz SA48_RET_HGET) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZV SZP RV RP FV FVS FP FPS K. unfold SA48_RET_HGET, SA48_RET_U32 in *.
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
         
        do 11 zstep.
        modk_any b BR 9.
        u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
      + assert (KR : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia).
        rewrite (sxb_small ks) by lia.
         
        zstep. brF_f K3. clear K3.
        zstep. zstep. zstep.
        rewrite (lts_land7 (mv_prog v + mv_pc v) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia).
        brlit. zstep.
        do 11 zstep.
        modk_any b BR 9.
        u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
    - brF_f K2. clear K2.
       
      zstep. zstep. zstep. zstep.
      assert (EU : u8_val v P = 0)
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
      assert (EPC : set_pc v (u8_pc v) = v).
      { unfold u8_pc. replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia).
        destruct v; reflexivity. }
      rewrite EU, EPC in K. change (0 mod 9) with 0 in K.
      unfold id in ESV. subst SV.
      u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
  Qed.

   
  Lemma sa48_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA48_RET_CSTR) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz 255) x12 x13 x14 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x10 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_dsl_cstr) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA48_RET_U32) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA48_RET_U32, SA48_RET_CSTR in *.
     
    do 4 zstep. exact K.
  Qed.

   
  Lemma sa48_s3 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA48_RET_U16) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x10 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_dsl_u16) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA48_RET_CSTR) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA48_RET_CSTR, SA48_RET_U16 in *.
     
    do 3 zstep. exact K.
  Qed.

  

  Lemma sa48_s4 : forall (Q : machine_state -> Prop) (RNG : footprint) (hv cs u b0 : Z) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= hv < 2^64 -> 0 <= cs < 2^64 -> 0 <= u < 2^64 -> 0 <= b0 < 256 -> mem_inv psegsAS m ->
    rw_cells psegsAS m SA48_ASTR [C1 (Z_to_bv 8 b0)] -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    (hv = 0 -> evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz u) x11 x12 x13 x14 x15 x16 x17
                                         x18 x19 x20 x21 (wz hv) x23 x24 x25 (wz cs) x27 x28 x29 x30 x31)
                                    FR (wz SA_DEPI) fc None m (seg_rom psegsAS))) ->
    (hv <> 0 -> cs = 0 -> evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz u) x11 x12 x13 x14 x15 x16 x17
                                                    x18 x19 x20 x21 (wz hv) x23 x24 x25 (wz cs) x27 x28 x29 x30 x31)
                                               FR (wz SA_DEPI) fc None m (seg_rom psegsAS))) ->
    (hv <> 0 -> cs <> 0 -> b0 = 65 ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz b0) (wz 65) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz SA48_ASTR) (wz hv) x23 (wz (Z.min u 40000)) x25 (wz cs) x27 x28 x29 x30 x31)
                            FR (wz SA48_SW) fc None m (seg_rom psegsAS))) ->
    (hv <> 0 -> cs <> 0 -> b0 <> 65 ->
       evtF psegsAS RNG Q (MS (mkR (wz SA48_RET_MEMSET) x2 x3 x4 x5 x6 x7 x8 x9 (wz SA48_ASTR) (wz 65) (wz 40000) x13 x14
                                 x15 x16 x17 x18 x19 x20 (wz SA48_ASTR) (wz hv) x23 (wz (Z.min u 40000)) x25 (wz cs)
                                 (wz 40960) x28 x29 x30 x31)
                            FR (wz AddrAS.f___asan_memset) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz u) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz hv) x23 x24 x25 (wz cs) x27 x28 x29 x30 x31)
                         FR (wz SA48_RET_U16) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros HR CR UR BR MI CA RIMG K0 K1 KA KM.
    unfold SA48_RET_U16, SA48_SW, SA48_RET_MEMSET, SA48_ASTR, SA_DEPI in *.
     
    zstep.
    destruct (Z.eq_dec hv 0) as [HZ|HNZ].
    - subst hv. brF_f B0. try clear B0. zstep. exact (K0 eq_refl).
    - brF_t B0. try clear B0.
       
      zstep.
      destruct (Z.eq_dec cs 0) as [CZ|CNZ].
      + subst cs. brF_f B1. try clear B1. zstep. exact (K1 HNZ eq_refl).
      + brF_t B1. try clear B1.
         
        do 4 zstep.
        match goal with |- context [bv_ltu (Z_to_bv 64 u) (Z_to_bv 64 ?k)] =>
          replace k with 40000 by (vm_compute; reflexivity) end.
        rewrite (bv_ltu_lit48A u 40000) by lia.
        destruct (Z.ltb_spec u 40000) as [LT|GE].
        * rewrite Z.min_l in KA, KM by lia. cbn [negb].
           
          do 5 zstep. rewrite (unsigned_lit8A b0 BR).
          destruct (Z.eq_dec b0 65) as [E|E].
          -- subst b0. brF_t B2. try clear B2. exact (KA HNZ CNZ eq_refl).
          -- brF_f B2. try clear B2.
              
             do 5 zstep. exact (KM HNZ CNZ E).
        * rewrite Z.min_r in KA, KM by lia. cbn [negb].
           
          zstep.
          do 5 zstep. rewrite (unsigned_lit8A b0 BR).
          destruct (Z.eq_dec b0 65) as [E|E].
          -- subst b0. brF_t B2. try clear B2. exact (KA HNZ CNZ eq_refl).
          -- brF_f B2. try clear B2.
             do 5 zstep. exact (KM HNZ CNZ E).
  Qed.

   
  Lemma sa48_s5 : forall (Q : machine_state -> Prop) (RNG : footprint) (w : bv 8) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    mem_inv psegsAS m -> rw_cells psegsAS m (SA48_ASTR + 40000) [C1 w] ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    (forall m', munch [(SA48_ASTR + 40000, SA48_ASTR + 40001)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (SA48_ASTR + 40000) [C1 (Z_to_bv 8 0)] ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz (SA48_ASTR + 40960)) x22 x23 x24 x25 x26 (wz 40960) x28 x29 x30 x31)
                            FR (wz SA48_SW) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz SA48_ASTR) x22 x23 x24 x25 x26 (wz 40960) x28 x29 x30 x31)
                         FR (wz SA48_RET_MEMSET) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros MI C RIMG K. unfold SA48_RET_MEMSET, SA48_SW, SA48_ASTR in *.
    assert (EA : AddrAS.d_sc_astr + 40000 = (addr! (AddrAS.d_sc_astr + 40000))) by reflexivity.
    assert (EA1 : AddrAS.d_sc_astr + 40001 = (addr! (AddrAS.d_sc_astr + 40001))) by reflexivity.
    rewrite EA in C, K. rewrite EA1 in K.
    pose proof (munch_refl [((addr! (AddrAS.d_sc_astr + 40000)), (addr! (AddrAS.d_sc_astr + 40001)))] m) as MU.
    pose proof (wmono_refl psegsAS m) as WM.
     
    do 2 zstep.
    rn48A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAS mx _ [C1 _] |- _ => rename H into C1 end | idtac "noC"] end.
    eapply K; eassumption.
  Qed.

  Ltac swk48A m MI k Kk :=
    let B := fresh "B" in brF_t B; try clear B;
    let RD := fresh "RD" in pose proof (jt48A_read m k MI ltac:(lia)) as RD; vm_compute in RD;
    do 7 zstep; apply Kk; reflexivity.

  

  Lemma sa48_sw : forall (Q : machine_state -> Prop) (RNG : footprint) (f FB : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= f < 9 -> 0 <= FB < 2^47 -> mem_inv psegsAS m -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    (f = 0 -> forall y10 y11 : word,
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 x12 x13 x14 x15 x16 x17
                                 (wz FB) x19 x20 (wz (FB + 128)) x22 (wz f) x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA48_F0) fc None m (seg_rom psegsAS))) ->
    (f = 1 -> forall y10 y11 : word,
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 x12 x13 x14 x15 x16 x17
                                 (wz FB) x19 x20 (wz (FB + 128)) x22 (wz f) x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA48_F1) fc None m (seg_rom psegsAS))) ->
    (f = 2 -> forall y10 y11 : word,
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 x12 x13 x14 x15 x16 x17
                                 (wz FB) x19 x20 (wz (FB + 128)) x22 (wz f) x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA48_F2) fc None m (seg_rom psegsAS))) ->
    (f = 3 -> forall y10 y11 : word,
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 x12 x13 x14 x15 x16 x17
                                 (wz FB) x19 x20 (wz (FB + 128)) x22 (wz f) x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA48_F3) fc None m (seg_rom psegsAS))) ->
    (f = 4 -> forall y10 y11 : word,
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 x12 x13 x14 x15 x16 x17
                                 (wz FB) x19 x20 (wz (FB + 128)) x22 (wz f) x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA48_F4) fc None m (seg_rom psegsAS))) ->
    (f = 5 -> forall y10 y11 : word,
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 x12 x13 x14 x15 x16 x17
                                 (wz FB) x19 x20 (wz (FB + 128)) x22 (wz f) x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA48_F5) fc None m (seg_rom psegsAS))) ->
    (f = 6 -> forall y10 y11 : word,
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 x12 x13 x14 x15 x16 x17
                                 (wz FB) x19 x20 (wz (FB + 128)) x22 (wz f) x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA48_F6) fc None m (seg_rom psegsAS))) ->
    (f = 7 -> forall y10 y11 : word,
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 x12 x13 x14 x15 x16 x17
                                 (wz FB) x19 x20 (wz (FB + 128)) x22 (wz f) x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA48_F7) fc None m (seg_rom psegsAS))) ->
    (f = 8 -> evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 7) x11 x12 x13 x14 x15 x16 x17
                                        (wz FB) x19 x20 (wz (FB + 128)) x22 (wz f) x24 x25 x26 x27 x28 x29 x30 x31)
                                   FR (wz SA48_F8) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              (wz FB) x19 x20 x21 x22 (wz f) x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA48_SW) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros FR9 FB0 MI RIMG K0 K1 K2 K3 K4 K5 K6 K7 K8.
    unfold SA48_SW, SA48_F0, SA48_F1, SA48_F2, SA48_F3, SA48_F4, SA48_F5, SA48_F6, SA48_F7, SA48_F8 in *.
     
    zstep. zstep. zstep.
    assert (FC : f = 0 \/ f = 1 \/ f = 2 \/ f = 3 \/ f = 4 \/ f = 5 \/ f = 6 \/ f = 7 \/ f = 8) by lia.
     
    destruct FC as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]].
    - swk48A m MI 0 K0.
    - swk48A m MI 1 K1.
    - swk48A m MI 2 K2.
    - swk48A m MI 3 K3.
    - swk48A m MI 4 K4.
    - swk48A m MI 5 K5.
    - swk48A m MI 6 K6.
    - swk48A m MI 7 K7.
    - brF_f B; try clear B. zstep. exact (K8 eq_refl).
  Qed.

   
  Lemma sa48_f0 : forall (Q : machine_state -> Prop) (RNG : footprint) (n : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    0 <= n < 2^32 ->
    evtF psegsAS RNG Q (MS (mkR (wz SA48_RET_PFA) x2 x3 x4 x5 x6 x7 x8 x9 x22 (wz AddrAS.d___str__103) (wz (bv_swrap 32 n))
                              x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 (wz n) x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_gzprintf) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 (wz n) x26 x27 x28 x29 x30 x31)
                         FR (wz SA48_F0) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros NR K. unfold SA48_F0, SA48_RET_PFA in *.
     
    do 6 zstep.
    repeat rewrite Z.add_0_r.
    first [exact K | idtac "F0GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa48_f1 : forall (Q : machine_state -> Prop) (RNG : footprint) (n : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    0 <= n < 2^32 ->
    evtF psegsAS RNG Q (MS (mkR (wz SA48_RET_PFA) x2 x3 x4 x5 x6 x7 x8 x9 x22 (wz AddrAS.d___str__104) (wz (bv_swrap 32 n))
                              x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 (wz n) x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_gzprintf) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 (wz n) x26 x27 x28 x29 x30 x31)
                         FR (wz SA48_F1) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros NR K. unfold SA48_F1, SA48_RET_PFA in *.
     
    do 5 zstep.
    repeat rewrite Z.add_0_r.
    first [exact K | idtac "F1GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa48_f2 : forall (Q : machine_state -> Prop) (RNG : footprint) (n : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    0 <= n < 2^32 ->
    evtF psegsAS RNG Q (MS (mkR (wz SA48_RET_PFA) x2 x3 x4 x5 x6 x7 x8 x9 x22 (wz AddrAS.d___str__105) (wz (bv_swrap 32 n))
                              x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 (wz n) x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_gzprintf) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 (wz n) x26 x27 x28 x29 x30 x31)
                         FR (wz SA48_F2) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros NR K. unfold SA48_F2, SA48_RET_PFA in *.
     
    do 6 zstep.
    repeat rewrite Z.add_0_r.
    first [exact K | idtac "F2GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa48_f3 : forall (Q : machine_state -> Prop) (RNG : footprint) (n : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    0 <= n < 2^32 ->
    evtF psegsAS RNG Q (MS (mkR (wz SA48_RET_PFA) x2 x3 x4 x5 x6 x7 x8 x9 x22 (wz AddrAS.d___str__106) x26
                              x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 (wz n) x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_gzprintf) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 (wz n) x26 x27 x28 x29 x30 x31)
                         FR (wz SA48_F3) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros NR K. unfold SA48_F3, SA48_RET_PFA in *.
     
    do 6 zstep.
    repeat rewrite Z.add_0_r.
    first [exact K | idtac "F3GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa48_f4 : forall (Q : machine_state -> Prop) (RNG : footprint) (n : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    0 <= n < 2^32 ->
    evtF psegsAS RNG Q (MS (mkR (wz SA48_RET_PFA) x2 x3 x4 x5 x6 x7 x8 x9 x22 (wz AddrAS.d___str__107) (wz (n mod 256))
                              x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 (wz n) x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_gzprintf) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 (wz n) x26 x27 x28 x29 x30 x31)
                         FR (wz SA48_F4) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros NR K. unfold SA48_F4, SA48_RET_PFA in *.
     
    do 6 zstep.
    repeat rewrite Z.add_0_r.
    rewrite (land255A48 n) by lia.
    first [exact K | idtac "F4GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa48_f5 : forall (Q : machine_state -> Prop) (RNG : footprint) (n : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    0 <= n < 2^32 ->
    evtF psegsAS RNG Q (MS (mkR (wz SA48_RET_PFB) x2 x3 x4 x5 x6 x7 x8 x9 x22 (wz AddrAS.d___str__108) (wz (bv_swrap 32 n))
                              (wz (Z.shiftr n 8 mod 256)) (wz (Z.shiftr n 16)) x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 (wz n)
                              x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_gzprintf) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 (wz n) x26 x27 x28 x29 x30 x31)
                         FR (wz SA48_F5) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros NR K. unfold SA48_F5, SA48_RET_PFB in *.
     
    do 8 zstep.
    repeat rewrite Z.add_0_r.
    first [rewrite (byte1_48B n NR) | rewrite (byte1_48A n NR)
          | idtac "F5PRE"; match goal with |- ?G => idtac G end; fail 1].
    first [exact K | idtac "F5GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa48_f6 : forall (Q : machine_state -> Prop) (RNG : footprint) (n : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    0 <= n < 2^32 ->
    evtF psegsAS RNG Q (MS (mkR (wz SA48_RET_PF) x2 x3 x4 x5 x6 x7 x8 x9 x22 (wz AddrAS.d___str__109) x24 (wz SA48_ASTR)
                              x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 (wz n) x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_gzprintf) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 (wz n) x26 x27 x28 x29 x30 x31)
                         FR (wz SA48_F6) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros NR K. unfold SA48_F6, SA48_RET_PF, SA48_ASTR in *.
     
    do 8 zstep.
    repeat rewrite Z.add_0_r.
    first [exact K | idtac "F6GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa48_f7 : forall (Q : machine_state -> Prop) (RNG : footprint) (n : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    0 <= n < 2^32 ->
    evtF psegsAS RNG Q (MS (mkR (wz SA48_RET_PF) x2 x3 x4 x5 x6 x7 x8 x9 x22 (wz AddrAS.d___str__110) x26 x26
                              x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 (wz n) x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_gzprintf) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 (wz n) x26 x27 x28 x29 x30 x31)
                         FR (wz SA48_F7) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros NR K. unfold SA48_F7, SA48_RET_PF in *.
     
    do 7 zstep.
    repeat rewrite Z.add_0_r.
    first [exact K | idtac "F7GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa48_f8 : forall (Q : machine_state -> Prop) (RNG : footprint) (n : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    0 <= n < 2^32 ->
    evtF psegsAS RNG Q (MS (mkR (wz SA48_RET_PF) x2 x3 x4 x5 x6 x7 x8 x9 x22 (wz AddrAS.d___str__111) (wz (bv_swrap 32 n))
                              (wz (bv_swrap 32 n)) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 (wz n) x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_gzprintf) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 (wz n) x26 x27 x28 x29 x30 x31)
                         FR (wz SA48_F8) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros NR K. unfold SA48_F8, SA48_RET_PF in *.
     
    do 6 zstep.
    repeat rewrite Z.add_0_r.
    first [exact K | idtac "F8GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa48_j1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA48_RET_PF) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA48_RET_PFA) fc None m (seg_rom psegsAS)).
  Proof. intros until x31. intros K. unfold SA48_RET_PFA, SA48_RET_PF in *. zstep. exact K. Qed.
  Lemma sa48_j2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA48_RET_PF) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA48_RET_PFB) fc None m (seg_rom psegsAS)).
  Proof. intros until x31. intros K. unfold SA48_RET_PFB, SA48_RET_PF in *. zstep. exact K. Qed.

   
  Lemma sa48_err1 : forall (Q : machine_state -> Prop) (RNG : footprint) (SFB : Z) (sb : bv 8) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SFB -> SFB + 32 <= 2^64 -> mem_inv psegsAS m -> rw_cells psegsAS m (SFB + 16) [C1 sb] -> rng RNG (SFB + 16) 1 ->
    (forall m', munch [(SFB + 16, SFB + 17)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (SFB + 16) [C1 (Z_to_bv 8 4)] ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 4) x11 x12 x13 x14 x15 x16 x17
                                 x18 (wz SFB) x20 x21 x22 x23 x24 x10 x26 x27 x28 x29 x30 x31)
                            FR (wz SA48_ERR2) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz SFB) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA48_RET_PF) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 S1 MI C RS K. unfold SA48_RET_PF, SA48_ERR2 in *.
    pose proof (munch_refl [(SFB + 16, SFB + 17)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
     
    do 3 zstep.
    rn48A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAS mx (SFB + 16) _ |- _ => rename H into C1 end | idtac "noC"] end.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact C1]
          | idtac "ERR1GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa48_err2 : forall (Q : machine_state -> Prop) (RNG : footprint) (FB : Z) (w : word) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= FB -> FB + 256 <= 2^64 -> FB mod 8 = 0 -> mem_inv psegsAS m -> rw_cells psegsAS m (FB + 128) [C4 w] ->
    rng RNG (FB + 128) 4 ->
    (forall m', munch [(FB + 128, FB + 132)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (FB + 128) [C4 (wz 0)] ->
       evtF psegsAS RNG Q (MS (mkR (wz SA48_RET_GZERR) x2 x3 x4 x5 x6 x7 x8 x9 x22 (wz (FB + 128)) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz (FB + 128)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_gzerror) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz (FB + 128)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA48_ERR2) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros F0 F1 F8 MI C RS K. unfold SA48_ERR2, SA48_RET_GZERR in *.
    pose proof (munch_refl [(FB + 128, FB + 132)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
     
    do 4 zstep.
    rn48A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAS mx (FB + 128) _ |- _ => rename H into C1 end | idtac "noC"] end.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact C1]
          | idtac "ERR2GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

  

  Lemma sa48_note : forall (Q : machine_state -> Prop) (RNG : footprint) (vA FB SFB e : Z) (sb : bv 8) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= e < 2^31 -> 0 <= FB -> FB + 256 <= 2^64 -> FB mod 8 = 0 -> 0 <= SFB -> SFB + 32 <= 2^64 ->
    mem_inv psegsAS m -> rw_cells psegsAS m (FB + 128) [C4 (wz e)] -> rw_cells psegsAS m (SFB + 16) [C1 sb] ->
    rng RNG (FB + 128) 4 -> rng RNG (SFB + 16) 1 ->
    (forall m', munch [(SFB + 16, SFB + 17)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (SFB + 16) [C1 (Z_to_bv 8 (-8))] ->
       evtF psegsAS RNG Q (MS (mkR (wz SA48_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz SA48_NFMT) x23 x24 x25 (wz e)
                                 x16 x17 x18 (wz SFB) (wz vA) (wz (FB + 128)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_dsl_note) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz SFB) (wz vA) (wz (FB + 128)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA48_RET_GZERR) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros ER F0 F1 F8 S0 S1 MI CE C RE RS K. unfold SA48_RET_GZERR, SA48_RET_NOTE, SA48_NFMT in *.
    pose proof (munch_refl [(SFB + 16, SFB + 17)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    

    do 2 zstep.
     
    replace (wz (-8)) with (wz 18446744073709551608) by (apply bv_eq; reflexivity).
    do 8 zstep.
    first [rewrite (sx32_small e) by lia | idtac].
    repeat rewrite Z.add_0_r.
    rn48A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAS mx (SFB + 16) _ |- _ => rename H into C1 end | idtac "noC"] end.
    assert (E8a : Z_to_bv 8 18446744073709551608 = Z_to_bv 8 (-8)) by (apply bv_eq; reflexivity).
    assert (E8b : Z_to_bv 8 248 = Z_to_bv 8 (-8)) by (apply bv_eq; reflexivity).
    first [rewrite E8a in C1 | rewrite E8b in C1 | idtac].
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact C1]
          | idtac "NOTEGOAL"; match type of C1 with ?T => idtac "C1:" T end; fail 1].
  Qed.

   
  Lemma sa48_tail : forall (Q : machine_state -> Prop) (RNG : footprint) (rcz : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= rcz < 2^31 ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz (if rcz <? 1 then 1 else 0)) x22 x23 x24 (wz rcz) x26 x27 x28 x29 x30 x31)
                         FR (wz SA_DEPI) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 (wz rcz) x26 x27 x28 x29 x30 x31)
                         FR (wz SA48_RET_NOTE) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros RC K. unfold SA48_RET_NOTE, SA_DEPI in *.
     
    do 2 zstep.
    first [rewrite (slti1_48B rcz RC) | rewrite (slti1_48A rcz RC)
          | idtac "TAILPRE"; match goal with |- ?G => idtac G end; fail 1].
    first [exact K | idtac "TAILGOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.
End SA48Walk.
