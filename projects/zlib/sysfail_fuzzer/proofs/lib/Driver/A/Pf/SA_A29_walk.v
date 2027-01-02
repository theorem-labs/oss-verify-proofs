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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_fill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hgetA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition SA29_ENTRY : Z := (addr! (AddrAS.f_dsl_step + 0x24f8)).
Definition SA29_TAKE : Z := (addr! (AddrAS.f_dsl_step + 0x2594)).
Definition SA29_RET_TAKE : Z := (addr! (AddrAS.f_dsl_step + 0x25a4)).     
Definition SA29_JOIN : Z := (addr! (AddrAS.f_dsl_step + 0x25a8)).
Definition SA29_RET_SET : Z := (addr! (AddrAS.f_dsl_step + 0x25b0)).      
Definition SA29_RET_DIG : Z := (addr! (AddrAS.f_dsl_step + 0x25c0)).      
Definition SA29_RET_NOTE : Z := (addr! (AddrAS.f_dsl_step + 0x25dc)).     
Definition SA29_FILL : Z := (addr! (AddrAS.f_dsl_step + 0x3e70)).
Definition SA29_RET_U16 : Z := (addr! (AddrAS.f_dsl_step + 0x3e78)).      
Definition SA29_FILLSET : Z := (addr! (AddrAS.f_dsl_step + 0x3e8c)).      
Definition SA29_HGET : Z := (addr! (AddrAS.f_dsl_step + 0x3f24)).
Definition SA29_RET_HGET : Z := (addr! (AddrAS.f_dsl_step + 0x3f40)).     
Definition SA29_EXIT : Z := (addr! (AddrAS.f_dsl_step + 0x5090)).         
Definition SA29_FMT : Z := AddrAS.d___str__81.    
 
Definition SA29_TARGET (r : Z) : Z := if r =? 1 then SA29_FILL else if r =? 0 then SA29_TAKE else SA29_HGET.


Definition sa29_src_regs (r : Z) (y21 y22 : word) : Prop :=
  (r = 1 -> y21 = wz 1 /\ y22 = wz 1) /\ (2 <= r -> y21 = wz 1 /\ y22 = wz r).

Lemma sa29_entry_arm : SA29_ENTRY = SA_ARM_ENTRY 29.
Proof. vm_compute. reflexivity. Qed.
Lemma sa29_exit_depi : SA29_EXIT = SA_DEPI.
Proof. vm_compute. reflexivity. Qed.
Lemma sa29_target1 : SA29_TARGET 1 = SA29_FILL.
Proof. reflexivity. Qed.
Lemma sa29_target0 : SA29_TARGET 0 = SA29_TAKE.
Proof. reflexivity. Qed.
Lemma sa29_target23 : forall r, r <> 1 -> r <> 0 -> SA29_TARGET r = SA29_HGET.
Proof.
  intros r N1 N0. unfold SA29_TARGET.
  rewrite (proj2 (Z.eqb_neq r 1) N1), (proj2 (Z.eqb_neq r 0) N0). reflexivity.
Qed.
 
Lemma zext32_smallA : forall n, 0 <= n < 2^32 -> Z.shiftr ((Z.shiftl n 32) mod 2^64) 32 = n.
Proof.
  intros n R. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  rewrite Z.mod_small by lia. rewrite Z.div_mul by lia. reflexivity.
Qed.

 
Local Ltac u8_close29 K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU :=
  eapply K;
  [ vat_close; exact V | exact PB | exact MI
  | unfold shz0, VSIZE; rewrite N81; unfold shadow_of; first [exact SZV' | unfold id in ESV; rewrite <- ESV; exact SZV']
  | exists r; split; [exact LAST| unfold shadow_of; unfold id in EPB; rewrite <- EPB; exact SZU]
  | exact MU | exact WM
  | unfold sa29_src_regs; split; intros; split;
    first [reflexivity | (f_equal; lia) | (exfalso; lia) | (idtac "SRCREGS"; match goal with |- ?G => idtac G end; fail 1)] ].

Section SA29Walk.
  Context {rc : runConstT}.

   
  Lemma sa29_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA : Z) (v : vmc) (P : list byte) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    VAT psegsAS m vA v -> u8ro psegsAS m (mv_prog v) P -> mem_inv psegsAS m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz0 psegsAS m vA VSIZE -> shz psegsAS m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y10 y11 y12 y13 y21 y22 : word),
       VAT psegsAS m' vA (set_pc v (u8_pc v)) -> u8ro psegsAS m' (mv_prog v) P -> mem_inv psegsAS m' ->
       shz0 psegsAS m' vA VSIZE -> shz psegsAS m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegsAS m m' ->
       sa29_src_regs (u8_val v P mod 4) y21 y22 ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 y13 x14 x15 x16 x17
                                 x18 x19 (wz vA) y21 y22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                            FR (wz (SA29_TARGET (u8_val v P mod 4))) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                         FR (wz SA29_ENTRY) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZV SZP RV RP FV FVS FP FPS K. unfold SA29_ENTRY in *.
    u8_prelude vA v PRE SZV SZP RV RP FVS FPS.
     
    zstep. zstep. zstep. vsh vA 16 SV ESV. shz_rd SZV' 2. zstep. zstep. brlit.
     
    zstep. zstep. zstep. vsh vA 32 SV ESV. shz_rd SZV' 4. zstep. zstep. brlit.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    vat_open V.
     
    zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2.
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
       
      assert (SLOW : ks = 0 \/ ks <> 0) by lia.
      

      destruct SLOW as [K0|KN];
        [ subst ks; zstep; brlit
        | assert (KR : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia);
          rewrite (sxb_small ks) by lia;
          zstep; brF_f K3; clear K3;
          zstep; zstep; zstep;
          rewrite (lts_land7 (mv_prog v + mv_pc v) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia);
          brlit; zstep ].
       
      all: zstep; zstep; modk_mask b BR 4 3; zstep; zstep.
      all: pose proof (Z.mod_pos_bound (bv_unsigned b) 4 ltac:(lia)) as RB4.
      all: destruct (Z.eq_dec (bv_unsigned b mod 4) 1) as [R1|R1N].
      all: try (brF_f K4; clear K4; zstep;
                rewrite R1 in K; rewrite sa29_target1 in K; unfold SA29_FILL in K;
                u8_close29 K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU).
      all: try (brF_t K4; clear K4; zstep;
                destruct (Z.eq_dec (bv_unsigned b mod 4) 0) as [R0|R0N];
                [ brF_t K5; clear K5;
                  rewrite R0 in K; rewrite sa29_target0 in K; unfold SA29_TAKE in K;
                  u8_close29 K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU
                | brF_f K5; clear K5; zstep;
                  rewrite (sa29_target23 _ R1N R0N) in K; unfold SA29_HGET in K;
                  u8_close29 K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU ]).
      all: idtac "U8-OPEN"; match goal with |- ?G => idtac G end; fail 1.
    - brF_t K2. clear K2.
      assert (EU : u8_val v P = 0)
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
      assert (EPC : set_pc v (u8_pc v) = v).
      { unfold u8_pc. replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia).
        destruct v; reflexivity. }
      rewrite EU, EPC in K. change (0 mod 4) with 0 in K. rewrite sa29_target0 in K. unfold SA29_TAKE in K.
      unfold id in ESV. subst SV.
      u8_close29 K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
  Qed.

   
  Lemma sa29_take0 : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 vA : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA29_RET_TAKE) x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz 65536) (wz (S1 + 112)) x13
                              x14 x15 x16 x17 x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_dsl_take) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA29_TAKE) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA29_TAKE, SA29_RET_TAKE in *.
    do 4 zstep. exact K.
  Qed.

   
  Lemma sa29_take1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz 0) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA29_JOIN) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA29_RET_TAKE) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA29_RET_TAKE, SA29_JOIN in *.
    zstep. exact K.
  Qed.

   
  Lemma sa29_join : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 : Z) (w : word) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsAS m -> rw_cells psegsAS m (S1 + 112) [C8 w] -> rng RNG (S1 + 112) 8 ->
    evtF psegsAS RNG Q (MS (mkR (wz SA29_RET_SET) x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 w x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_tramp_sysm_file_set) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA29_JOIN) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros MI CW RC K. unfold SA29_JOIN, SA29_RET_SET in *.
    do 2 zstep. exact K.
  Qed.

   
  Lemma sa29_set_nz : forall (Q : machine_state -> Prop) (RNG : footprint) (r : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= r < 2^64 -> r <> 0 ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz 2) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA_DEPI) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA29_RET_SET) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros RR RNZ K. unfold SA29_RET_SET, SA_DEPI in *.
    zstep. brF_f B. try clear B.
    do 3 zstep. exact K.
  Qed.

   
  Lemma sa29_set_z : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 : Z) (w : word) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsAS m -> rw_cells psegsAS m (S1 + 112) [C8 w] -> rng RNG (S1 + 112) 8 ->
    evtF psegsAS RNG Q (MS (mkR (wz SA29_RET_DIG) x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz 0) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 w x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_tramp_sysm_file_digest) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz 0) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA29_RET_SET) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros MI CW RC K. unfold SA29_RET_SET, SA29_RET_DIG in *.
    zstep. brF_t B. try clear B.
    do 2 zstep. exact K.
  Qed.

  

  Lemma sa29_note : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA29_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x20 (wz SA29_FMT) x21 x22 x10 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA29_RET_DIG) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA29_RET_DIG, SA29_RET_NOTE, SA29_FMT in *.
    do 7 zstep. exact K.
  Qed.

   
  Lemma sa29_done : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz 0) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA_DEPI) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA29_RET_NOTE) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA29_RET_NOTE, SA_DEPI in *.
    do 2 zstep. exact K.
  Qed.

   
  Lemma sa29_fill0 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA29_RET_U16) x2 x3 x4 x5 x6 x7 x8 x9 x20 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_dsl_u16) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA29_FILL) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA29_FILL, SA29_RET_U16 in *.
    do 2 zstep. exact K.
  Qed.

  

  Lemma sa29_u16_zero : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 : Z) (w : word) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsAS m -> rw_cells psegsAS m (S1 + 112) [C8 w] -> rng RNG (S1 + 112) 8 ->
    (forall (m' : mem) (y13 : word),
       rw_cells psegsAS m' (S1 + 112) [C8 (wz 0)] -> munch [(S1 + 112, S1 + 120)] m m' -> wmono psegsAS m m' ->
       mem_inv psegsAS m' ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz AddrAS.d_sc_file) x11 x12 y13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA29_JOIN) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz 0) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA29_RET_U16) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros MI CW RC K. unfold SA29_RET_U16, SA29_JOIN in *.
    pose proof (munch_refl [(S1 + 112, S1 + 120)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    zstep. zstep.
    first [ rewrite (zext32_smallA 0) by lia | idtac ].
    zstep. zstep. brF_f B. try clear B.
    do 4 zstep.
    first [ match goal with |- context [MS _ _ _ _ None ?m0 _] => eapply (K m0); eassumption end
          | idtac "U16ZERO"; match goal with |- ?G => idtac G end; fail 1 ].
  Qed.

   
  Lemma sa29_u16_nz : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 n : Z) (w : word) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < n < 65536 -> mem_inv psegsAS m -> rw_cells psegsAS m (S1 + 112) [C8 w] -> rng RNG (S1 + 112) 8 ->
    (forall m' : mem,
       rw_cells psegsAS m' (S1 + 112) [C8 (wz n)] -> munch [(S1 + 112, S1 + 120)] m m' -> wmono psegsAS m m' ->
       mem_inv psegsAS m' ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz n) x11 x12 (wz n) x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA29_FILLSET) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz n) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA29_RET_U16) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros NR MI CW RC K. unfold SA29_RET_U16, SA29_FILLSET in *.
    pose proof (munch_refl [(S1 + 112, S1 + 120)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    zstep. zstep.
     
    first [ rewrite (Z.mod_small n) by lia | rewrite (zext32_smallA n) by lia | idtac ].
    zstep. zstep. brF_t B. try clear B.
    first [ match goal with |- context [MS _ _ _ _ None ?m0 _] => eapply (K m0); eassumption end
          | idtac "U16NZ"; match goal with |- ?G => idtac G end; fail 1 ].
  Qed.

  

  Lemma sa29_hget0 : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 r : Z) (u : word) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    (r = 2 \/ r = 3) -> mem_inv psegsAS m -> rw_cells psegsAS m (S1 + 104) [C8 u] -> rng RNG (S1 + 104) 8 ->
    (forall m' : mem,
       rw_cells psegsAS m' (S1 + 104) [C8 (wz 0)] -> munch [(S1 + 104, S1 + 112)] m m' -> wmono psegsAS m m' ->
       mem_inv psegsAS m' ->
       evtF psegsAS RNG Q (MS (mkR (wz SA29_RET_HGET) x2 x3 x4 x5 x6 x7 x8 (wz S1) x20
                                 (wz (if r =? 2 then 1 else 2)) (wz (S1 + 104)) x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz r) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_dsl_hget) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz r) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA29_HGET) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros RR MI CW RC K. unfold SA29_HGET, SA29_RET_HGET in *.
    pose proof (munch_refl [(S1 + 104, S1 + 112)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    destruct RR as [-> | ->].
    all: do 7 zstep.
    all: first [ match goal with |- context [MS _ _ _ _ None ?m0 _] => exact (K m0 CW MU WM MI) end
               | idtac "HGET0"; match goal with |- ?G => idtac G end; fail 1 ].
  Qed.

   
  Lemma sa29_hget_null : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz 2) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA_DEPI) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA29_RET_HGET) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA29_RET_HGET, SA_DEPI in *.
    zstep. brF_f B. try clear B.
    do 3 zstep. exact K.
  Qed.

  

  Lemma sa29_hget_ok : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 p : Z) (w u : word) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p < 2^64 -> mem_inv psegsAS m -> rw_cells psegsAS m (S1 + 104) [C8 w] -> rw_cells psegsAS m (S1 + 112) [C8 u] ->
    rng RNG (S1 + 104) 8 -> rng RNG (S1 + 112) 8 ->
    (forall m' : mem,
       rw_cells psegsAS m' (S1 + 112) [C8 w] -> munch [(S1 + 112, S1 + 120)] m m' -> wmono psegsAS m m' ->
       mem_inv psegsAS m' ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz p) w x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x22 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA29_JOIN) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz p) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA29_RET_HGET) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros PR MI C104 CW R104 RC K. unfold SA29_RET_HGET, SA29_JOIN in *.
    pose proof (munch_refl [(S1 + 112, S1 + 120)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    zstep. brF_t B. try clear B.
    do 4 zstep.
    first [ match goal with |- context [MS _ _ _ _ None ?m0 _] => exact (K m0 CW MU WM MI) end
          | idtac "HGETOK"; match goal with |- ?G => idtac G end; fail 1 ].
  Qed.
End SA29Walk.



Definition SA29_LOOP : Z := (addr! (AddrAS.f_dsl_step + 0x3eb0)).
 
Definition SA29_MUL : Z := Eval vm_compute in
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.rand_mult_lo
   + (if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.rand_mult_lo <? 2^31 then 0 else 2^64 - 2^32)).

Lemma shr168A : forall a, a mod 8 = 0 -> Z.shiftr (a + 168) 3 = Z.shiftr a 3 + 21.
Proof. intros a H. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations. lia. Qed.
Lemma shr8A : forall a i, a mod 8 = 0 -> 0 <= i -> Z.shiftr (a + i) 3 = Z.shiftr a 3 + i / 8.
Proof.
  intros a i H I. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
  replace (a + i) with (a / 8 * 8 + i) by (Z.div_mod_to_equations; lia).
  rewrite Z.div_add_l by lia. reflexivity.
Qed.

Section SA29Loop.
  Context {rc : runConstT}.
  Variables (RNG : footprint) (S1 vA nn SV SPQ : Z) (v : vmc) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x6 x7 x8 x18 x19 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word).
  Hypotheses (NP : 0 < nn < 65536) (RV : amem_rng vA 648) (AL : vA mod 8 = 0)
    (RQ : amem_rng AddrAS.d_sc_file 65536) (QAL : AddrAS.d_sc_file mod 8 = 0)
    (CV : AddrAS.d_sc_file + 65536 <= vA \/ vA + 648 <= AddrAS.d_sc_file)
    (ESV : SV = Z.shiftr vA 3 + SHB) (EPQ : SPQ = Z.shiftr AddrAS.d_sc_file 3 + SHB)
    (SV0 : SHB <= SV) (SVT : SV + 81 <= HIGHMEM_LO) (SP0 : SHB <= SPQ) (SPT : SPQ + 8192 <= HIGHMEM_LO)
    (FV : rng RNG vA 648) (FVS : rng RNG SV 81) (FQ : rng RNG AddrAS.d_sc_file 65536) (FQS : rng RNG SPQ 8192).

   
  Definition fill_post29 (done : list byte) (k : nat) (r : Z) : machine_state -> Prop :=
    fun ms' => exists (y5 y11 y12 y13 y14 y15 y16 y17 : word) (m' : mem),
      ms' = MS (mkR x1 x2 x3 x4 y5 x6 x7 x8 (wz S1) (wz AddrAS.d_sc_file) y11 y12 y13 y14 y15 y16 y17
                    x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
               FR (wz SA29_JOIN) fc None m' (seg_rom psegsAS)
      /\ munch [(vA + 168, vA + 176); (AddrAS.d_sc_file, AddrAS.d_sc_file + nn)] m m' /\ wmono psegsAS m m'
      /\ mem_inv psegsAS m'
      /\ VAT psegsAS m' vA (set_rng v (H_fill.fb_last k r))
      /\ rw_cells psegsAS m' AddrAS.d_sc_file [CB (Z.to_nat nn) (done ++ map (Z_to_bv 8) (H_fill.fb_list k r))]
      /\ u8ro psegsAS m' SV (repeat (Z_to_bv 8 0) 81) /\ u8ro psegsAS m' SPQ (repeat (Z_to_bv 8 0) 8192).

  

  Lemma sa29_loop : forall (k : nat) (i r : Z) (done rest : list byte) (y5 y17 : word) (m1 : mem),
    Z.to_nat (nn - i) = k -> 0 <= i < nn -> length done = Z.to_nat i -> Z.of_nat (length (done ++ rest)) = nn ->
    0 <= r < 2^64 ->
    VAT psegsAS m1 vA (set_rng v r) -> u8arr psegsAS m1 AddrAS.d_sc_file (done ++ rest) -> mem_inv psegsAS m1 ->
    u8ro psegsAS m1 SV (repeat (Z_to_bv 8 0) 81) -> u8ro psegsAS m1 SPQ (repeat (Z_to_bv 8 0) 8192) ->
    munch [(vA + 168, vA + 176); (AddrAS.d_sc_file, AddrAS.d_sc_file + nn)] m m1 -> wmono psegsAS m m1 ->
    evtF psegsAS RNG (fill_post29 done k r)
      (MS (mkR x1 x2 x3 x4 y5 x6 x7 x8 (wz S1) (wz AddrAS.d_sc_file) (wz (vA + 168)) (wz (AddrAS.d_sc_file + i))
               (wz (nn - i)) (wz SA29_MUL) (wz (SV + 21)) (wz (AddrAS.d_sc_file + i)) y17
               x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
          FR (wz SA29_LOOP) fc None m1 (seg_rom psegsAS)).
  Proof.
    induction k as [|k IH]; intros i r done rest y5 y17 m1 Hk Hi LD LDR Hr V1 QA1 MI SZV SZQ MU WM; [lia|].
    assert (I8 : 0 <= i / 8 < 8192) by (Z.div_mod_to_equations; lia).
     
    assert (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81) by (rewrite repeat_length; reflexivity).
    assert (HN8192 : Z.of_nat (length (repeat (Z_to_bv 8 0) 8192)) = 8192) by (rewrite repeat_length; reflexivity).
    pose proof (A_hgetA.amem_rng_bnd _ _ RV) as [VA0 VA47].
    pose proof (A_hgetA.amem_rng_bnd _ _ RQ) as [Q0 Q47].
    pose proof (A_hgetA.shadow_side2A vA 648 _ _ _ _ RV SV0 SVT SP0 SPT) as SVR.
    pose proof (A_hgetA.shadow_side2A AddrAS.d_sc_file 65536 _ _ _ _ RQ SV0 SVT SP0 SPT) as SVRC.
    pose proof (H_fill.xorshift_next_range r Hr) as Hr'.
    rewrite length_app in LDR.
    vat_open V1.
    unfold SA29_LOOP, SA29_MUL.
     
    shz_rd SZV 21. zstep. zstep. first [if_true | brlit | (idtac "LOOP-B1"; match goal with |- ?G => idtac G end; fail 1)].
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    first [rewrite (H_fill.xs_eq r) by lia | (idtac "LOOP-XS"; match goal with |- ?G => idtac G end; fail 1)].
     
    zstep. zstep. zstep.
    first [ replace (Z.shiftr (AddrAS.d_sc_file + i) 3 + SHB) with (SPQ + i / 8)
              by (rewrite EPQ, (shr8A _ i QAL) by lia; lia)
          | (idtac "LOOP-SQ"; match goal with |- ?G => idtac G end; fail 1) ].
     
    set (k8 := i / 8) in *. clearbody k8.
     
    assert (K8N : (Z.to_nat k8 < Z.to_nat 8192)%nat) by (apply Z2Nat.inj_lt; lia).
    pose proof (u8ro_read psegsAS _ SPQ (repeat (Z_to_bv 8 0) 8192) k8 (Z_to_bv 8 0) (wa (SPQ + k8)) SZQ
                  (zeros_nthA 8192 (Z.to_nat k8) K8N) ltac:(lia) eq_refl) as RDQ8.
     
    zstep. zstep. first [if_false | brlit | (idtac "LOOP-B2"; match goal with |- ?G => idtac G end; fail 1)].
     
    zstep. zstep. zstep. zstep.
     
    pose proof (u8arr_store_ok psegsAS _ _ _ i (wz (AddrAS.d_sc_file + i)) QA1 ltac:(rewrite length_app; lia)
                  ltac:(unfold wa; f_equal; lia)) as SOK.
    zstep.
    first [ rewrite (H_fill.le1_fill (DslState.xorshift_next r)) by lia
          | (idtac "LOOP-MUL"; match goal with |- ?G => idtac G end; fail 1) ].
    pose proof (u8arr_write psegsAS _ _ _ i (Z_to_bv 8 (DslState.fill_byte (DslState.xorshift_next r))) QA1
                  ltac:(rewrite length_app; lia)) as QA2.
    clear QA1. store_done. try clear SOK.
    destruct rest as [|x0 rest']; [cbn [length] in LDR; lia|].
    replace (Z.to_nat i) with (length done) in QA2 by lia. rewrite H_fill.upd_at_app in QA2.
     
    zstep. zstep.
    destruct (Z.eq_dec (nn - i) 1) as [LAST|MORE].
    -  
      first [if_false | (brF_f B9; clear B9) | (idtac "LOOP-B3"; match goal with |- ?G => idtac G end; fail 1)].
      zstep.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. unfold fill_post29. do 9 eexists.
      split; [first [reflexivity | (idtac "LOOP-END"; match goal with |- ?G => idtac G end; fail 1)]|].
      split; [match goal with H : munch _ m _ |- _ => exact H end|].
      split; [match goal with H : wmono _ m _ |- _ => exact H end|].
      split; [assumption|].
      replace k with 0%nat by lia. cbn [H_fill.fb_last H_fill.fb_list map].
      split. { vat_close. match goal with H : rw_cells _ _ vA _ |- _ => exact H end. }
      destruct rest' as [|? ?]; [| cbn [length] in LDR; lia].
      split.
      { pose proof (rw_cells_of_u8arr _ _ _ _ QA2) as QC2. rewrite length_app in QC2. cbn [length] in QC2.
        replace (length done + 1)%nat with (Z.to_nat nn) in QC2 by lia. exact QC2. }
      split; assumption.
    -  
      first [if_true | (brF_t B9; clear B9) | (idtac "LOOP-B4"; match goal with |- ?G => idtac G end; fail 1)].
      replace (AddrAS.d_sc_file + i + 1) with (AddrAS.d_sc_file + (i + 1)) by lia.
      replace (nn - i + -1) with (nn - (i + 1)) by lia.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono.
      { lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
          eapply (IH (i + 1) (DslState.xorshift_next r)
                     (done ++ [Z_to_bv 8 (DslState.fill_byte (DslState.xorshift_next r))]) rest' _ _ mx) end.
        all: first [ lia
                   | (rewrite length_app; cbn [length]; lia)
                   | (rewrite <- app_assoc; cbn [app]; rewrite length_app; cbn [length] in LDR |- *; lia)
                   | (vat_close; match goal with H : rw_cells _ _ vA _ |- _ => exact H end)
                   | (rewrite <- app_assoc; cbn [app]; exact QA2)
                   | assumption
                   | (match goal with H : munch _ m _ |- _ => exact H end)
                   | (match goal with H : wmono _ m _ |- _ => exact H end)
                   | (idtac "LOOP-IH"; match goal with |- ?G => idtac G end; fail 1) ]. }
      cbv beta. intros ms' P. unfold fill_post29 in P |- *.
      destruct P as (z5 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & m' & -> & MU' & WM' & MI' & V' & Q' & SV' & SQ').
      exists z5, z11, z12, z13, z14, z15, z16, z17, m'. split; [reflexivity|].
      split; [exact MU'|]. split; [exact WM'|]. split; [exact MI'|]. split; [exact V'|].
      split; [rewrite <- app_assoc in Q'; exact Q'|]. split; [exact SV'| exact SQ'].
  Qed.

  

  Lemma sa29_fill : forall (Q : machine_state -> Prop) (r0 : Z) (junk : list byte) (y5 y10 y11 y12 y14 y15 y16 y17 : word),
    length junk = Z.to_nat nn -> 0 <= r0 < 2^64 ->
    VAT psegsAS m vA (set_rng v r0) -> rw_cells psegsAS m AddrAS.d_sc_file [CB (Z.to_nat nn) junk] -> mem_inv psegsAS m ->
    u8ro psegsAS m SV (repeat (Z_to_bv 8 0) 81) -> u8ro psegsAS m SPQ (repeat (Z_to_bv 8 0) 8192) ->
    (forall ms', fill_post29 [] (Z.to_nat nn) r0 ms' -> Q ms') ->
    evtF psegsAS RNG Q
      (MS (mkR x1 x2 x3 x4 y5 x6 x7 x8 (wz S1) y10 y11 y12 (wz nn) y14 y15 y16 y17
               x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
          FR (wz SA29_FILLSET) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q r0 junk y5 y10 y11 y12 y14 y15 y16 y17 LJ R0 V0 QC MI SZV SZQ KQ.
    pose proof (A_hgetA.amem_rng_bnd _ _ RV) as [VA0 VA47].
    unfold SA29_FILLSET.
    do 9 zstep.
    first [ replace (Z.shiftr (vA + 168) 3 + SHB) with (SV + 21) by (rewrite ESV, (shr168A vA AL); lia)
          | (idtac "FILL-A5"; match goal with |- ?G => idtac G end; fail 1) ].
    replace (Z_to_bv 64 nn) with (Z_to_bv 64 (nn - 0)) by (f_equal; lia).
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono; [| exact KQ].
    first [ eapply (sa29_loop (Z.to_nat nn) 0 r0 [] junk _ _ m)
          | (idtac "FILL-LOOP"; match goal with |- ?G => idtac G end; fail 1) ].
    all: first [ lia
               | reflexivity
               | (cbn [app length]; rewrite LJ; lia)
               | exact V0
               | (cbn [app]; exact (u8arr_of_rw_cells _ _ _ _ _ QC))
               | assumption
               | exact (munch_refl _ m)
               | exact (wmono_refl psegsAS m)
               | (idtac "FILL-PRE"; match goal with |- ?G => idtac G end; fail 1) ].
  Qed.
End SA29Loop.
