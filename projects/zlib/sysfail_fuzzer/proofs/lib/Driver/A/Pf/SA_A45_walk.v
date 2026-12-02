(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate SA_A45_walk to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/F_apopulate.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition SA45_ENTRY : Z := (addr! (AddrAS.f_dsl_step + 0x1f08)).
Definition SA45_RET_HGET : Z := (addr! (AddrAS.f_dsl_step + 0x1f18)).    
Definition SA45_RET_STAGE : Z := (addr! (AddrAS.f_dsl_step + 0x1f34)).   
Definition SA45_RET_FLAGA : Z := (addr! (AddrAS.f_dsl_step + 0x1fe0)).   
Definition SA45_RET_FLAGB : Z := (addr! (AddrAS.f_dsl_step + 0x374c)).   
Definition SA45_MID : Z := (addr! (AddrAS.f_dsl_step + 0x375c)).         
Definition SA45_RET_GZFW : Z := (addr! (AddrAS.f_dsl_step + 0x3c28)).    
Definition SA45_ERR2 : Z := (addr! (AddrAS.f_dsl_step + 0x3c38)).        
Definition SA45_RET_GZERR : Z := (addr! (AddrAS.f_dsl_step + 0x3c48)).   
Definition SA45_RET_NOTE : Z := (addr! (AddrAS.f_dsl_step + 0x3c74)).    
Definition SA45_K17PC : Z := (addr! (AddrAS.f_dsl_step + 0x1fc0)).       
Definition SA45_SCIO : Z := AddrAS.d_sc_io.                               
Definition SA45_FMT : Z := AddrAS.d___str__100.                           
Definition SA45_K17V : Z := (2^64 + 16) / 17.                             

Definition rom_b45 (a : Z) : Z := match seg_rom psegsAS (wa a) with Some b => bv_unsigned b | None => 0 end.
Definition rom_w45 (a : Z) : Z := rom_b45 a + 256 * rom_b45 (a + 1) + 65536 * rom_b45 (a + 2) + 16777216 * rom_b45 (a + 3).
Definition sx_45 (bits v : Z) : Z := if v <? 2 ^ (bits - 1) then v else v - 2 ^ bits.
Definition SA45_K17 : Z :=
  Eval vm_compute in
    (SA45_K17PC + sx_45 32 (rom_w45 SA45_K17PC - rom_w45 SA45_K17PC mod 4096)
     + sx_45 12 (rom_w45 (SA45_K17PC + 4) / 1048576)).

Lemma sa45_entry_arm : SA_ARM_ENTRY 45 = SA45_ENTRY.
Proof. vm_compute. reflexivity. Qed.

Lemma k17_cell45A : forall m, mem_inv psegsAS m -> ro_cells psegsAS m SA45_K17 [C8 (Z_to_bv 64 SA45_K17V)].
Proof.
  intros m MI. unfold SA45_K17, SA45_K17V.
  split; [cbn; repeat split; try reflexivity; try exact I; try lia
         | cbn [cells_bytes cbytes]; rewrite ?app_nil_r;
           apply ro_bytes_at; [exact MI | lia | vm_compute; congruence | apply ro_bytes_b_sound; vm_compute; reflexivity]].
Qed.

Ltac mod17_45 b BR :=
  match goal with |- context [Z_to_bv 64 ?e] =>
    lazymatch e with context [bv_unsigned b] => idtac end;
    lazymatch e with bv_unsigned b => fail | _ => idtac end;
    replace e with (bv_unsigned b mod 17)
      by (clear - BR; generalize dependent (bv_unsigned b); intros bb Hb; byte_eq20 bb Hb)
  end.

Lemma divu_lit45A : forall x y, 0 <= x < 2^64 -> 0 < y < 2^64 ->
  mul_div M_DIVU (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (x / y).
Proof.
  intros x y Hx Hy. unfold mul_div. rewrite (unsigned_lit y) by lia.
  replace (y =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  assert (B : 0 <= x / y <= x) by (split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; nia]).
  apply bv_eq. rewrite bv_divu_unsigned, !unsigned_lit by lia. reflexivity.
Qed.

Ltac close45A m K A :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
    let MI1 := fresh "MI1" in let MU1 := fresh "MU1" in let WM1 := fresh "WM1" in let CS1 := fresh "CS1" in
    first [lazymatch goal with H : mem_inv psegsAS mx |- _ => rename H into MI1 end | idtac];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac];
    first [lazymatch goal with H : wmono psegsAS m mx |- _ => rename H into WM1 end | idtac];
    first [lazymatch goal with H : rw_cells psegsAS mx A _ |- _ => rename H into CS1 end | idtac];
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact CS1]
          | idtac; match goal with |- ?G => idtac G end;
            first [match type of CS1 with ?T => idtac T end | idtac]; fail 1]
  end.

Definition res45 (rcz f zf ni : Z) : Z :=
  if (rcz =? 0) && ((f =? 1) || ((zf =? 0) && negb (ni =? 0))) then 1 else 0.

Ltac show45 :=
  lazymatch goal with
  | |- evtF _ _ _ (MS ?R _ ?pc _ _ _ _) => idtac R; idtac pc
  | |- ?G => idtac G
  end.

Section SA45Walk.
  Context {rc : runConstT}.

  Lemma sa45_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA45_RET_HGET) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz 5) (wz 0) x13 x14 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_dsl_hget) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA45_ENTRY) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA45_ENTRY, SA45_RET_HGET in *.
    zrun_toA K.
  Qed.

  Lemma sa45_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA : Z) (pv : word) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA45_RET_STAGE) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz SA45_SCIO) (wz 32768) (wz 1)
                              x14 x15 x16 x17 x18 x19 (wz vA) x21 x22 pv x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_stage_bytes) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 pv x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA45_RET_HGET) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA45_RET_HGET, SA45_RET_STAGE, SA45_SCIO in *.
    zrun_toA K.
  Qed.

  Lemma sa45_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA : Z) (v : vmc) (P : list byte) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    VAT psegsAS m vA v -> u8ro psegsAS m (mv_prog v) P -> mem_inv psegsAS m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz0 psegsAS m vA VSIZE -> shz psegsAS m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    (forall mc : mem, mem_inv psegsAS mc -> ro_cells psegsAS mc SA45_K17 [C8 (Z_to_bv 64 SA45_K17V)]) ->
    (mv_pc v < mv_frame_end v -> forall (m' : mem) (y11 y12 y13 : word),
       VAT psegsAS m' vA (set_pc v (u8_pc v)) -> u8ro psegsAS m' (mv_prog v) P -> mem_inv psegsAS m' ->
       shz0 psegsAS m' vA VSIZE -> shz psegsAS m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegsAS m m' ->
       evtF psegsAS RNG Q (MS (mkR (wz SA45_RET_FLAGA) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) y11 y12 y13 x14 x15 x16 x17
                                 x18 x19 (wz vA) x21 x10 x23 (wz (u8_val v P mod 17)) x25 x26 (wz SHB) x28 x29 x30 x31)
                            FR (wz AddrAS.f_dsl_flag) fc None m' (seg_rom psegsAS))) ->
    (mv_frame_end v <= mv_pc v -> forall (m' : mem) (y11 y12 y13 : word),
       VAT psegsAS m' vA (set_pc v (u8_pc v)) -> u8ro psegsAS m' (mv_prog v) P -> mem_inv psegsAS m' ->
       shz0 psegsAS m' vA VSIZE -> shz psegsAS m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegsAS m m' ->
       evtF psegsAS RNG Q (MS (mkR (wz SA45_RET_FLAGB) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) y11 y12 y13 x14 x15 x16 x17
                                 x18 x19 (wz vA) x21 x10 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                            FR (wz AddrAS.f_dsl_flag) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                         FR (wz SA45_RET_STAGE) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZV SZP RV RP FV FVS FP FPS RIMG CKP KA KB.
    unfold SA45_RET_STAGE, SA45_RET_FLAGA, SA45_RET_FLAGB in *.
    u8_prelude vA v PRE SZV SZP RV RP FVS FPS.

    zstep. zstep. zstep. vsh vA 16 SV ESV. shz_rd SZV' 2. zstep. zstep. brlit.

    zstep. zstep. zstep. zstep. vsh vA 32 SV ESV. shz_rd SZV' 4. zstep. zstep. brlit.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    vat_open V.

    zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_t K2. clear K2. specialize (KA LT). clear KB.
      assert (EPC1 : u8_pc v = mv_pc v + 1)
        by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).

      zstep. zstep. replace (Z.shiftr vA 3 + SHB) with SV by (unfold id in ESV; lia).
      shz_rd SZV' 0. fix0. zstep. zstep. brlit. zstep. zstep. brlit.

      zstep. zstep. zstep. zstep. zstep. zstep.
      u8_opnd v r LAST EPB SZU NB NBR SPB.

      zstep.
      assert (EU : u8_val v P = zbyte_at P (mv_pc v))
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
      rewrite EU, EPC1 in KA.
      destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB1 & ZB).
      pose proof (u8ro_read psegsAS _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RB.
      pose proof (bv_unsigned_in_range 8 b) as BR. unfold bv_modulus in BR. change (2 ^ Z.of_N 8) with 256 in BR.
      rewrite ZB in KA. unfold id in ESV. subst SV.

      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
        first [ lazymatch goal with H : mem_inv psegsAS mc |- _ =>
                  pose proof (CKP mc H) as CK; unfold SA45_K17, SA45_K17V in CK end
              | idtac; fail 1 ] end.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brlit.

        first [ do 9 zstep
              | idtac; match goal with |- ?G => idtac G end; fail 1 ].
        first [ mod17_45 b BR
              | idtac; lazymatch goal with |- evtF _ _ _ (MS ?R _ _ _ _ _ _) => idtac R end; fail 1 ].
        first [ u8_close KA V PB MI MU WM N81 SZV' ESV r LAST EPB SZU
              | idtac; match goal with |- ?G => idtac G end; fail 1 ].
      + assert (KR : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia).
        rewrite (sxb_small ks) by lia.

        zstep. brF_f K3. clear K3.
        zstep. zstep. zstep.
        rewrite (lts_land7 (mv_prog v + mv_pc v) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia).
        brlit. zstep.
        first [ do 9 zstep
              | idtac; match goal with |- ?G => idtac G end; fail 1 ].
        first [ mod17_45 b BR
              | idtac; lazymatch goal with |- evtF _ _ _ (MS ?R _ _ _ _ _ _) => idtac R end; fail 1 ].
        first [ u8_close KA V PB MI MU WM N81 SZV' ESV r LAST EPB SZU
              | idtac; match goal with |- ?G => idtac G end; fail 1 ].
    - brF_f K2. clear K2. specialize (KB GE). clear KA.

      zstep. zstep. zstep.
      assert (EPC : set_pc v (u8_pc v) = v).
      { unfold u8_pc. replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia).
        destruct v; reflexivity. }
      rewrite EPC in KB.
      unfold id in ESV. subst SV.
      first [ u8_close KB V PB MI MU WM N81 SZV' ESV r LAST EPB SZU
            | idtac; match goal with |- ?G => idtac G end; fail 1 ].
  Qed.

  Lemma sa45_s3a : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 n sz : Z) (w : word) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= n < 2^64 -> 0 <= sz < 17 -> 0 <= S1 -> S1 + 88 <= 2^64 -> S1 mod 8 = 0 -> mem_inv psegsAS m ->
    rw_cells psegsAS m (S1 + 80) [C8 w] -> rng RNG (S1 + 80) 8 ->
    (forall (m' : mem) (y10 : word), munch [(S1 + 80, S1 + 88)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (S1 + 80) [C8 (wz (if sz =? 0 then 1 else 0))] ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) y10 x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz (if sz =? 0 then n else n / sz)) x23 (wz sz) x10 x26 x27 x28 x29 x30 x31)
                            FR (wz SA45_MID) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz n) x23 (wz sz) x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA45_RET_FLAGA) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros NR SR S0 SH S8 MI C RS K. unfold SA45_RET_FLAGA, SA45_MID in *.
    pose proof (munch_refl [(S1 + 80, S1 + 88)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.

    zstep. zstep.
    destruct (Z.eq_dec sz 0) as [SZ|SZ].
    - subst sz. brF_f B0. try clear B0.

      do 3 zstep.
      close45A m K (S1 + 80).
    - brF_t B0. try clear B0.

      do 2 zstep.
      first [ rewrite (divu_lit45A n sz) by lia
            | idtac; lazymatch goal with |- evtF _ _ _ (MS ?R _ _ _ _ _ _) => idtac R end; fail 1 ].

      zstep.
      rewrite (proj2 (Z.eqb_neq sz 0) SZ) in K.
      close45A m K (S1 + 80).
  Qed.

  Lemma sa45_s3b : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 : Z) (w : word) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 88 <= 2^64 -> S1 mod 8 = 0 -> mem_inv psegsAS m ->
    rw_cells psegsAS m (S1 + 80) [C8 w] -> rng RNG (S1 + 80) 8 ->
    (forall (m' : mem) (y10 : word), munch [(S1 + 80, S1 + 88)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (S1 + 80) [C8 (wz 1)] ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) y10 x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 (wz 0) x10 x26 x27 x28 x29 x30 x31)
                            FR (wz SA45_MID) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA45_RET_FLAGB) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 SH S8 MI C RS K. unfold SA45_RET_FLAGB, SA45_MID in *.
    pose proof (munch_refl [(S1 + 80, S1 + 88)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.

    do 4 zstep.
    close45A m K (S1 + 80).
  Qed.

  Lemma sa45_s4 : forall (Q : machine_state -> Prop) (RNG : footprint) (pv FB sz ni f : Z) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x26 x27 x28 x29 x30 x31 : word),
    0 <= pv < 2^64 -> 0 <= f <= 1 ->
    (pv = 0 ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                                 (wz FB) x19 x20 x21 (wz ni) (wz pv) (wz sz) (wz f) x26 x27 x28 x29 x30 x31)
                            FR (wz SA_DEPI) fc None m (seg_rom psegsAS))) ->
    (pv <> 0 ->
       evtF psegsAS RNG Q (MS (mkR (wz SA45_RET_GZFW) x2 x3 x4 x5 x6 x7 x8 x9 (wz SA45_SCIO)
                                 (wz (if f =? 0 then sz else 2^32 + 1)) (wz (if f =? 0 then ni else 2^32)) (wz pv)
                                 x14 x15 x16 x17
                                 (wz FB) x19 x20 (wz (FB + 176)) (wz ni) (wz pv) (wz sz) (wz f) x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_gzfwrite) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              (wz FB) x19 x20 x21 (wz ni) (wz pv) (wz sz) (wz f) x26 x27 x28 x29 x30 x31)
                         FR (wz SA45_MID) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros PVR F01 K0 KC. unfold SA45_MID, SA45_RET_GZFW, SA45_SCIO, SA_DEPI in *.
    zrun_brA.
    destruct (Z.eq_dec pv 0) as [PZ|PNZ].
    - subst pv. brF_f B0. try clear B0. zrun_toA (K0 eq_refl).
    - brF_t B0. try clear B0. specialize (KC PNZ). clear K0.
      zrun_brA.
      destruct (Z.eq_dec f 0) as [FZ|FNZ].
      + subst f. brF_t B1. try clear B1.
        first [ zrun_toA KC
              | idtac; lazymatch goal with |- evtF _ _ _ (MS ?R _ ?pc _ _ _ _) => idtac R; idtac pc end; fail 1 ].
      + assert (F1 : f = 1) by lia. subst f. brF_f B1. try clear B1.
        first [ zrun_toA KC
              | idtac; lazymatch goal with |- evtF _ _ _ (MS ?R _ ?pc _ _ _ _) => idtac R; idtac pc end; fail 1 ].
  Qed.

  Lemma sa45_s5a : forall (Q : machine_state -> Prop) (RNG : footprint) (SFB f : Z) (sb : bv 8) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    0 <= f <= 1 -> 0 <= SFB -> SFB + 32 <= 2^64 -> mem_inv psegsAS m -> rw_cells psegsAS m (SFB + 22) [C1 sb] ->
    rng RNG (SFB + 22) 1 ->
    (forall m', munch [(SFB + 22, SFB + 23)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (SFB + 22) [C1 (Z_to_bv 8 4)] ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 4) x11 x12 x13 x14 x15 x16 x17
                                 x18 (wz SFB) x20 x21 x22 x23 x24 (wz f) x10 (wz f) x28 x29 x30 x31)
                            FR (wz SA45_ERR2) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz SFB) x20 x21 x22 x23 x24 (wz f) x26 x27 x28 x29 x30 x31)
                         FR (wz SA45_RET_GZFW) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros F01 S0 S1 MI C RS K. unfold SA45_RET_GZFW, SA45_ERR2 in *.
    pose proof (munch_refl [(SFB + 22, SFB + 23)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    assert (FC : f = 0 \/ f = 1) by lia.
    destruct FC as [-> | ->].
    - do 4 zstep. close45A m K (SFB + 22).
    - do 4 zstep. close45A m K (SFB + 22).
  Qed.

  Lemma sa45_s5b : forall (Q : machine_state -> Prop) (RNG : footprint) (FB : Z) (w : word) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= FB -> FB + 256 <= 2^64 -> FB mod 8 = 0 -> mem_inv psegsAS m -> rw_cells psegsAS m (FB + 176) [C4 w] ->
    rng RNG (FB + 176) 4 ->
    (forall m', munch [(FB + 176, FB + 180)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (FB + 176) [C4 (wz 0)] ->
       evtF psegsAS RNG Q (MS (mkR (wz SA45_RET_GZERR) x2 x3 x4 x5 x6 x7 x8 x9 x23 (wz (FB + 176)) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz (FB + 176)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_gzerror) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz (FB + 176)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA45_ERR2) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros F0 F1 F8 MI C RS K. unfold SA45_ERR2, SA45_RET_GZERR in *.
    pose proof (munch_refl [(FB + 176, FB + 180)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    do 4 zstep.
    close45A m K (FB + 176).
  Qed.

  Lemma sa45_s6 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA FB SFB e : Z) (sb : bv 8) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= e < 2^31 -> 0 <= FB -> FB + 256 <= 2^64 -> FB mod 8 = 0 -> 0 <= SFB -> SFB + 32 <= 2^64 ->
    mem_inv psegsAS m -> rw_cells psegsAS m (FB + 176) [C4 (wz e)] -> rw_cells psegsAS m (SFB + 22) [C1 sb] ->
    rng RNG (FB + 176) 4 -> rng RNG (SFB + 22) 1 ->
    (forall m', munch [(SFB + 22, SFB + 23)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (SFB + 22) [C1 (Z_to_bv 8 (-8))] ->
       evtF psegsAS RNG Q (MS (mkR (wz SA45_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz SA45_FMT) x24 x22 x25 x26
                                 (wz e) x17 x18 (wz SFB) (wz vA) (wz (FB + 176)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_dsl_note) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz SFB) (wz vA) (wz (FB + 176)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA45_RET_GZERR) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros ER F0 F1 F8 S0 S1 MI CE C RE RS K. unfold SA45_RET_GZERR, SA45_RET_NOTE, SA45_FMT in *.
    pose proof (munch_refl [(SFB + 22, SFB + 23)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.

    do 2 zstep.

    first [replace (wz (-8)) with (wz 18446744073709551608) by (apply bv_eq; reflexivity) | idtac].

    first [ do 9 zstep
          | idtac; lazymatch goal with |- evtF _ _ _ (MS ?R _ ?pc _ _ _ _) => idtac R; idtac pc end; fail 1 ].
    first [rewrite (sx32_small e) by lia | idtac].
    repeat rewrite Z.add_0_r.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : mem_inv psegsAS mx |- _ => rename H into MI1 end | idtac];
      first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac];
      first [lazymatch goal with H : wmono psegsAS m mx |- _ => rename H into WM1 end | idtac];
      first [lazymatch goal with H : rw_cells psegsAS mx (SFB + 22) _ |- _ => rename H into CS1 end | idtac] end.
    assert (E8a : Z_to_bv 8 18446744073709551608 = Z_to_bv 8 (-8)) by (apply bv_eq; reflexivity).
    assert (E8b : Z_to_bv 8 248 = Z_to_bv 8 (-8)) by (apply bv_eq; reflexivity).
    first [rewrite E8a in CS1 | rewrite E8b in CS1 | idtac].
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact CS1]
          | idtac; match goal with |- ?G => idtac G end;
            first [match type of CS1 with ?T => idtac T end | idtac]; fail 1].
  Qed.

  Lemma sa45_s7 : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 f rcz zf ni : Z) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x28 x29 x30 x31 : word),
    0 <= f <= 1 -> 0 <= rcz < 2^64 -> 0 <= zf <= 1 -> 0 <= ni < 2^64 ->
    0 <= S1 -> S1 + 88 <= 2^64 -> S1 mod 8 = 0 -> mem_inv psegsAS m ->
    rw_cells psegsAS m (S1 + 80) [C8 (wz zf)] -> rng RNG (S1 + 80) 8 ->
    (forall y10 y11 : word,
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz (res45 rcz f zf ni)) (wz ni) x23 x24 x25 (wz rcz) (wz f) x28 x29 x30 x31)
                            FR (wz SA_DEPI) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz ni) x23 x24 x25 (wz rcz) (wz f) x28 x29 x30 x31)
                         FR (wz SA45_RET_NOTE) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros F01 RR ZR NR S0 SH S8 MI C RS K. unfold SA45_RET_NOTE, SA_DEPI, res45 in *.
    assert (FC : f = 0 \/ f = 1) by lia. assert (ZC : zf = 0 \/ zf = 1) by lia.
    destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
    - subst rcz.
      destruct FC as [-> | ->]; destruct ZC as [-> | ->].
      + 
        destruct (Z.eq_dec ni 0) as [NZ|NNZ].
        * subst ni.
          first [ zrun_brA  ].
          first [ brlit | (let B := fresh "B" in brF_f B; try clear B)  ].
          first [ do 3 zstep; apply K  ].
        * rewrite (proj2 (Z.eqb_neq ni 0) NNZ) in K.
          first [ zrun_brA  ].
          first [ brlit | (let B := fresh "B" in brF_f B; try clear B)  ].
          first [ do 3 zstep  ].
          first [ rewrite (snez_u64A ni) by lia; rewrite (proj2 (Z.eqb_neq ni 0) NNZ) | idtac; show45 ].
          first [ apply K  ].
      + first [ zrun_brA  ].
        first [ brlit | (let B := fresh "B" in brF_t B; try clear B)  ].
        first [ do 3 zstep; apply K  ].
      + first [ zrun_brA  ].
        first [ brlit | (let B := fresh "B" in brF_t B; try clear B)  ].
        first [ do 3 zstep; apply K  ].
      + first [ zrun_brA  ].
        first [ brlit | (let B := fresh "B" in brF_t B; try clear B)  ].
        first [ do 3 zstep; apply K  ].
    - 
      rewrite (proj2 (Z.eqb_neq rcz 0) RNZ) in K.

      zstep.
      first [ rewrite (snez_u64A rcz) by lia; rewrite (proj2 (Z.eqb_neq rcz 0) RNZ) | idtac; show45 ].
      destruct FC as [-> | ->]; destruct ZC as [-> | ->].
      all: first [ zrun_brA  ].
      all: first [ brlit | (let B := fresh "B" in brF_t B; try clear B)  ].

      all: first [ do 3 zstep  ].
      all: first [ rewrite (proj2 (Z.ltb_ge rcz 1)) by lia | idtac; show45 ].
      all: first [ apply K  ].
  Qed.
End SA45Walk.
