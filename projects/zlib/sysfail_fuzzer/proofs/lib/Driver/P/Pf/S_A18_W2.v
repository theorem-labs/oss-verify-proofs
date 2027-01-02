(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep InitMem MState Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A18_W1.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition S18_RA_ZN : Z := (addr! (AddrPS.f_dsl_step + 0x2f84)).
Definition S18_J2 : Z := (addr! (AddrPS.f_dsl_step + 0x2f90)).
Definition S18_RA_ZC : Z := (addr! (AddrPS.f_dsl_step + 0x2fa0)).
Definition S18_J3 : Z := (addr! (AddrPS.f_dsl_step + 0x2fac)).
Definition S18_RA_GH : Z := (addr! (AddrPS.f_dsl_step + 0x2ff4)).
Definition S18_RA_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x3020)).
Definition S_FMT_IHDR : Z := AddrPS.a_dsl_step_79.    
Abbreviation S_IH_REC := (AddrPS.d_ihdr) (only parsing).

Lemma land_ones64_IH : forall x, 0 <= x < 2^64 -> Z.land x 18446744073709551615 = x.
Proof. intros x Hx. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. exact Hx. Qed.

Lemma s18_w7 : forall (Q : machine_state -> Prop) (nm u3 : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= u3 < 65536 -> 0 <= nm < 2^64 ->
  (nm = 0 ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                          (Z_to_bv 64 nm) (Z_to_bv 64 0) (Z_to_bv 64 (129 * (u3 / 129))) (Z_to_bv 64 (u3 mod 129)) x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 S18_J2) fc None m (seg_rom psegsS))) ->
  (nm <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S18_RA_ZN) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 nm) x12 x13 x14 x15 x16 x17 x18 x19 x20
                          (Z_to_bv 64 nm) (Z_to_bv 64 u3) (Z_to_bv 64 (129 * (u3 / 129))) (Z_to_bv 64 (u3 mod 129)) x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 AddrPS.f_dsl_zalloc) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                        (Z_to_bv 64 nm) (Z_to_bv 64 u3) (Z_to_bv 64 (129 * (u3 / 129))) x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S18_J1) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros UR NR KZ KA. unfold S18_J1, S18_J2, S18_RA_ZN in *.
   
  zstep. rewrite <- (Z.mod_eq u3 129) by lia.
   
  zstep. destruct (Z.eq_dec nm 0) as [N0|NN0].
  - subst nm. br_t Br. clear Br.   zstep. eapply KZ. reflexivity.
  - br_f Br. clear Br.   zstep. zstep. zstep. apply KA. exact NN0.
Qed.

Lemma s18_w8 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                        x21 x10 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S18_J2) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                        x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S18_RA_ZN) fc None m (seg_rom psegsS)).
Proof. intros until x31. intros K. unfold S18_RA_ZN, S18_J2 in *. zstep. zstep. exact K. Qed.

Lemma s18_w9 : forall (Q : machine_state -> Prop) (cm : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= cm < 2^64 ->
  (cm = 0 ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                          x21 x22 (Z_to_bv 64 0) (Z_to_bv 64 cm) x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 S18_J3) fc None m (seg_rom psegsS))) ->
  (cm <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S18_RA_ZC) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 cm) x12 x13 x14 x15 x16 x17 x18 x19 x20
                          x21 x22 x23 (Z_to_bv 64 cm) x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 AddrPS.f_dsl_zalloc) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                        x21 x22 x23 (Z_to_bv 64 cm) x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S18_J2) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros CR KZ KA. unfold S18_J2, S18_J3, S18_RA_ZC in *.
   
  zstep. destruct (Z.eq_dec cm 0) as [C0|CN0].
  - subst cm. br_t Br. clear Br.   zstep. apply KZ. reflexivity.
  - br_f Br. clear Br.   zstep. zstep. zstep. apply KA. exact CN0.
Qed.

Lemma s18_w10 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                        x21 x22 x10 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S18_J3) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                        x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S18_RA_ZC) fc None m (seg_rom psegsS)).
Proof. intros until x31. intros K. unfold S18_RA_ZC, S18_J3 in *. zstep. zstep. exact K. Qed.

 
Definition hcellsIH (pe emx pn nmx pc cmx : Z) : list cell :=
  [C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
   C8 (Z_to_bv 64 pe); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 emx); C8 (Z_to_bv 64 pn); C4 (Z_to_bv 64 nmx);
   CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 pc); C4 (Z_to_bv 64 cmx); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
   CB 4 (repeat (Z_to_bv 8 0) 4)].

Lemma hcells_zeroIH : forall m p, rw_cells psegsS m p [CB 80 (repeat (Z_to_bv 8 0) 80)] -> rw_cells psegsS m p (hcellsIH 0 0 0 0 0 0).
Proof.
  intros m p H. eapply rw_cells_recast; [exact H| | | reflexivity].
  - unfold hcellsIH. cbn. repeat split; reflexivity.
  - unfold hcellsIH. cbn [cells_bytes cbytes]. rewrite !le8_zero, !le4_zero. cbn [repeat app]. reflexivity.
Qed.

 
Ltac selIH :=
  lazymatch goal with |- _ = (if ?p =? 0 then 0 else ?e) =>
    destruct (Z.eqb_spec p 0) as [PZ|PZ];
    [ subst p | ];
    repeat match goal with |- context [?a <? ?b] =>
      first [ replace (a <? b) with true by (symmetry; apply Z.ltb_lt; lia)
            | replace (a <? b) with false by (symmetry; apply Z.ltb_ge; lia) ] end;
    repeat match goal with |- context [?a =? ?b] =>
      first [ replace (a =? b) with true by (symmetry; apply Z.eqb_eq; lia)
            | replace (a =? b) with false by (symmetry; apply Z.eqb_neq; lia) ] end;
    cbn [Z.b2z];
    try (change (1 + -1) with 0); try (change (0 + -1) with (-1));
    rewrite ?Z.land_0_l, ?Z.land_0_r, ?Z.land_m1_l, ?Z.land_m1_r;
    rewrite ?(Z.land_comm 18446744073709551615), ?land_ones64_IH by lia;
    rewrite ?Z.land_0_l, ?Z.land_0_r, ?Z.land_m1_l, ?Z.land_m1_r;
    try reflexivity;
    match goal with |- ?g => idtac "selIH: no form matched in" g end; fail
  end.

Lemma s18_w11 : forall (Q : machine_state -> Prop) (h pv pe pn pc em nm cm : Z) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x26 x27 x28 x29 x30 x31 : word),
  0 <= h -> h + 80 <= 2^64 -> 0 <= pv < 2^64 ->
  0 <= pe < 2^64 -> 0 <= pn < 2^64 -> 0 <= pc < 2^64 -> 0 <= em < 2^64 -> 0 <= nm < 2^64 -> 0 <= cm < 2^64 ->
  mem_inv psegsS m -> rw_cells psegsS m h [CB 80 (repeat (Z_to_bv 8 0) 80)] ->
  (forall (m' : word -> option byte) (emx nmx cmx : Z),
     emx = (if pe =? 0 then 0 else em) -> nmx = (if pn =? 0 then 0 else nm) -> cmx = (if pc =? 0 then 0 else cm) ->
     rw_cells psegsS m' h (hcellsIH pe emx pn nmx pc cmx) ->
     munch [(h, h + 80)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S18_RA_GH) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 em) (Z_to_bv 64 pv) (Z_to_bv 64 h) x12 x13 x14
                          x15 x16 x17 (Z_to_bv 64 h) (Z_to_bv 64 pv) (Z_to_bv 64 pe) (Z_to_bv 64 nmx) (Z_to_bv 64 pn) (Z_to_bv 64 pc)
                          (Z_to_bv 64 cmx) (Z_to_bv 64 emx) x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 AddrPS.f_inflateGetHeader) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 em) x10 x11 x12 x13 x14 x15 x16 x17
                        (Z_to_bv 64 h) (Z_to_bv 64 pv) (Z_to_bv 64 pe) (Z_to_bv 64 nm) (Z_to_bv 64 pn) (Z_to_bv 64 pc)
                        (Z_to_bv 64 cm) x10 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S18_J3) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros H0 HB PVR PER PNR PCR EMR NMR CMR MI HZ K.
  unfold S18_J3, S18_RA_GH in *.
  pose proof (hcells_zeroIH _ _ HZ) as HC. clear HZ. unfold hcellsIH in HC.
  pose proof (munch_refl [(h, h + 80)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  

  do 9 zstep.
   
  do 6 zstep.
   
  do 3 zstep.
  eapply K; [selIH| selIH| selIH| unfold hcellsIH; eassumption| exact MU| exact WM| eassumption].
Qed.

 
Lemma le8_Z_to_bv : forall v, le8 (Z_to_bv 64 v) = Z_to_le_bytes 8 v.
Proof.
  intros v. rewrite <- store_bytes_8', Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  apply (Z_to_le_bytes_mod 8 v 64). lia.
Qed.

 
Lemma rw_cells_C8_loIH : forall m A v, rw_cells psegsS m A [C8 (Z_to_bv 64 v)] ->
  rw_cells psegsS m A [C1 (Z_to_bv 8 v); CB 7 (Z_to_le_bytes 7 (Z.shiftr v 8))].
Proof.
  intros m A v [[WF BA] WR]. cbn [cells_bytes cbytes] in BA. rewrite le8_Z_to_bv in BA.
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [exact I|]. split; [reflexivity|exact I].
  - cbn [cells_bytes cbytes Z_to_le_bytes app] in BA |- *. exact BA.
  - exact WR.
Qed.

 
Lemma wb_lo : forall hnv, bv_unsigned (Z_to_bv 8 hnv) + -64 = hnv mod 256 - 64.
Proof. intros hnv. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256. lia. Qed.

Lemma s18_w12 : forall (Q : machine_state -> Prop) (sp hnv emx nmx cmx : Z) (rc : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 : word),
  0 <= emx < 2^64 -> 0 <= nmx < 2^64 -> 0 <= cmx < 2^64 ->
  rw_cells psegsS m (sp + 112) [C8 (Z_to_bv 64 hnv)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S18_RA_NOTE) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 rc
                        x8 (Z_to_bv 64 S_FMT_IHDR) (Z_to_bv 64 (hnv mod 256 - 64)) (Z_to_bv 64 emx)
                        (Z_to_bv 64 nmx) (Z_to_bv 64 cmx) rc x17
                        x18 x19 x20 (Z_to_bv 64 nmx) x22 x23 (Z_to_bv 64 cmx) (Z_to_bv 64 emx) x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 AddrPS.f_dsl_note) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 rc x11 x12 x13 x14 x15 x16 x17
                        x18 x19 x20 (Z_to_bv 64 nmx) x22 x23 (Z_to_bv 64 cmx) (Z_to_bv 64 emx) x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S18_RA_GH) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros EXR NXR CXR HN K.
  unfold S18_RA_GH, S18_RA_NOTE, S_FMT_IHDR in *.
   
  zstep.
   
  pose proof (rw_cells_C8_loIH _ _ _ HN) as HN1. zstep. clear HN1.
   
  do 9 zstep.
  rewrite wb_lo.
  exact K.
Qed.

Lemma s18_w13 : forall (Q : machine_state -> Prop) (h pe pn pc emx nmx cmx : Z)
    (rc w40 w48 w56 w64 w72 w76 w80 w84 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x26 x27 x28 x29 x30 x31 : word),
  0 <= h < 2^64 -> 0 <= pe < 2^64 -> 0 <= pn < 2^64 -> 0 <= pc < 2^64 ->
  0 <= emx < 2^64 -> 0 <= nmx < 2^64 -> 0 <= cmx < 2^64 ->
  mem_inv psegsS m ->
  rw_cells psegsS m S_IH_REC [C8 w40; C8 w48; C8 w56; C8 w64; C4 w72; C4 w76; C4 w80; C4 w84] ->
   
  (bv_unsigned rc <> 0 ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 1) x10 x11 x12 x13 x14 x15 x16 x17
                          (Z_to_bv 64 h) x19 (Z_to_bv 64 pe) (Z_to_bv 64 nmx) (Z_to_bv 64 pn) (Z_to_bv 64 pc) (Z_to_bv 64 cmx)
                          (Z_to_bv 64 emx) x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS))) ->
   
  (forall (m' : word -> option byte) (y10 : word), bv_unsigned rc = 0 ->
     rw_cells psegsS m' S_IH_REC [C8 (Z_to_bv 64 h); C8 (Z_to_bv 64 pe); C8 (Z_to_bv 64 pn); C8 (Z_to_bv 64 pc);
                                  C4 (Z_to_bv 64 emx); C4 (Z_to_bv 64 nmx); C4 (Z_to_bv 64 cmx); C4 (Z_to_bv 64 0)] ->
     munch [(S_IH_REC, S_IH_REC + 48)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 rc y10 x11 x12 x13 x14 x15 x16 x17
                          (Z_to_bv 64 h) x19 (Z_to_bv 64 pe) (Z_to_bv 64 nmx) (Z_to_bv 64 pn) (Z_to_bv 64 pc) (Z_to_bv 64 cmx)
                          (Z_to_bv 64 emx) x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DEPI) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 rc x10 x11 x12 x13 x14 x15 x16 x17
                        (Z_to_bv 64 h) x19 (Z_to_bv 64 pe) (Z_to_bv 64 nmx) (Z_to_bv 64 pn) (Z_to_bv 64 pc) (Z_to_bv 64 cmx)
                        (Z_to_bv 64 emx) x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S18_RA_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros HR PER PNR PCR EXR NXR CXR MI IH KE KO.
  unfold S18_RA_NOTE, S_DEPI in *.
  pose proof (munch_refl [(S_IH_REC, S_IH_REC + 48)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep.
  destruct (Z.eq_dec (bv_unsigned rc) 0) as [R0|RN].
  2: { br_t Br. clear Br.   zstep. zstep. apply KE. exact RN. }
  br_f Br. clear Br.
  

  do 11 zstep.
  eapply KO; [exact R0| eassumption| exact MU| exact WM| eassumption].
Qed.
