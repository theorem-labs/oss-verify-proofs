(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Fixed Require Contract.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP Require Import IbCtx6p IbLib6p IbCb6p IbA_Type1p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].

 
Lemma type_need_B : forall (M : word -> option byte) (R : bvmap 5 word) (FR S CP hold bits have nx byte : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 18 = zw hold -> getr R 22 = zw bits -> getr R 21 = zw have ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 < CP < 2 ^ 63 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 2 -> 0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (nx + 1 <= FR + 120 \/ FR + 136 <= nx) ->
  cell DPSImg.psegsS M (S + 12) 4 0 -> cell DPSImg.psegsS M (FR + 120) 8 CP ->
  cell DPSImg.psegsS M (FR + 128) 8 nx -> cell DPSImg.psegsS M nx 1 byte ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  exists R', msteps DPSImg.psegsS (mkst R (zw (pcb_arm TYPE)) M s6p_rom)
                (mkst R' (zw sw_pc) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    

    /\ getr R' 18 = zw (hold + byte * 2 ^ bits) /\ getr R' 22 = zw (bits + 8) /\ getr R' 21 = zw (have - 1)
    /\ (forall q, reg_in q [10; 11; 18; 21; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S CP hold bits have nx byte H2 H26 H18 H21 H20 HFR HFRa HS HSa HCP Hh Hb Hhv Hnx Hby HnF Cl CCP Cnx Cby WN.
  unfold pcb_arm, sw_pc. cbn [Z.eqb Pos.eqb TYPE]. symex_pc_lit.
  assert (Hh2 : hold < 4) by (assert (2 ^ bits <= 4) by (apply (Z.pow_le_mono_r 2 bits 2); lia); lia).
  symex DPSImg.psegsS ityn_C 30%nat [true; false; true] [RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (18, EVar 34%nat); (22, EVar 35%nat); (21, EVar 36%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 4); (35%nat, 3); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 256); (39%nat, 2^63)]
    NoRegions [FR; S; hold; bits; have; nx; byte; CP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x154))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-NB" G end.
  exists R'. split; [exact Hms|].
  assert (P4 : 2 ^ bits <= 4) by (apply (Z.pow_le_mono_r 2 bits 2); lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  split; [symex_reg HR (18%bv : reg) as A; rewrite A, zalu_sll_small by nia; f_equal; lia|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal;
          assert (Hb3 : bits = 0 \/ bits = 1 \/ bits = 2) by lia; destruct Hb3 as [-> | [-> | ->]]; reflexivity|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia| fr_done Hfr].
Qed.

 
Definition itc_C : cfg := CFG [] [] [ELit AddrPS.f_ib_in] [AddrPS.f_ib_in] [].
Lemma type_need_C1 : forall (M : word -> option byte) (R : bvmap 5 word) (FR S CP bits : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 22 = zw bits -> getr R 21 = zw 0 ->
  getr R 23 = zw AddrPS.f_ib_in ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 <= bits <= 2 -> 0 < CP < 2 ^ 63 ->
  cell DPSImg.psegsS M (S + 12) 4 0 -> cell DPSImg.psegsS M (FR + 120) 8 CP ->
  exists R', msteps DPSImg.psegsS (mkst R (zw (pcb_arm TYPE)) M s6p_rom) (mkst R' (zw AddrPS.f_ib_in) M s6p_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (FR + 128) /\ getr R' 1 = zw (addr! (AddrPS.f_inflateBack + 0x40c))
    /\ (forall q, reg_in q [1; 10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S CP bits H2 H26 H21 H20 H22 HFR HFRa HS HSa Hb HCP Cl CCP.
  unfold pcb_arm. cbn [Z.eqb Pos.eqb TYPE]. symex_pc_lit.
  symex DPSImg.psegsS itc_C 20%nat [true; false; false] [RVal (ELit 0); RVal (EVar 35%nat)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (22, EVar 34%nat); (21, ELit 0); (23, ELit AddrPS.f_ib_in)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 3); (35%nat, 2^63)]
    NoRegions [FR; S; bits; CP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x154))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-NC1" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

 
Lemma type_need_C2 : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold bits n nx byte : Z),
  getr R 2 = zw FR -> getr R 18 = zw hold -> getr R 22 = zw bits -> getr R 10 = zw n ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 2 -> 0 < n < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (nx + 1 <= FR + 128 \/ FR + 136 <= nx) ->
  cell DPSImg.psegsS M (FR + 128) 8 nx -> cell DPSImg.psegsS M nx 1 byte ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  exists R', msteps DPSImg.psegsS (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x40c))) M s6p_rom)
                (mkst R' (zw sw_pc) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ bits) /\ getr R' 22 = zw (bits + 8) /\ getr R' 21 = zw (n - 1)
    /\ (forall q, reg_in q [10; 11; 18; 21; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold bits n nx byte H2 H18 H21 H10 HFR HFRa Hh Hb Hn Hnx Hby HnF Cnx Cby WN.
  unfold sw_pc. symex_pc_lit.
  assert (Hh2 : hold < 4) by (assert (2 ^ bits <= 4) by (apply (Z.pow_le_mono_r 2 bits 2); lia); lia).
  symex DPSImg.psegsS ityn_C 20%nat [false] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EVar 32%nat); (18, EVar 34%nat); (22, EVar 35%nat); (10, EVar 36%nat)]
    [(32%nat, 2^63); (34%nat, 4); (35%nat, 3); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 256)]
    NoRegions [FR; 0; hold; bits; n; nx; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x40c))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-NC2" G end.
  exists R'. split; [exact Hms|].
  assert (P4 : 2 ^ bits <= 4) by (apply (Z.pow_le_mono_r 2 bits 2); lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  split; [symex_reg HR (18%bv : reg) as A; rewrite A, zalu_sll_small by nia; f_equal; lia|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal;
          assert (Hb3 : bits = 0 \/ bits = 1 \/ bits = 2) by lia; destruct Hb3 as [-> | [-> | ->]]; reflexivity|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia| fr_done Hfr].
Qed.

 
Definition itf_C : cfg := CFG [] [] [] [(addr! (AddrPS.f_inflateBack + 0xe94))] [].
Lemma type_need_C0 : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', msteps DPSImg.psegsS (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x40c))) M s6p_rom)
                (mkst R' (zw (addr! (AddrPS.f_inflateBack + 0xe94))) M s6p_rom)
    /\ (forall q, reg_in q [21]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R H10. symex_pc_lit.
  symex DPSImg.psegsS itf_C 5%nat [true] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x40c))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-NC0" G end.
  exists R'. split; [exact Hms| fr_done Hfr].
Qed.

 
Section SwitchA.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FR S ZP hold bits : Z).
  Hypotheses (H2 : getr R 2 = zw FR) (H26 : getr R 19 = zw S) (H18 : getr R 18 = zw hold) (H21 : getr R 22 = zw bits)
             (HFR : 0 < FR < 2 ^ 63) (HFRa : FR mod 16 = 0) (HS : 0 < S < 2 ^ 63)
             (HSa : S mod 16 = 0) (Hh : 0 <= hold < 2 ^ 64) (Hb : 3 <= bits < 64)
             (HSF : S + 144 <= FR \/ FR + 240 <= S)
             (WS : forall x : word, S + 8 <= bv_unsigned x < S + 16 -> M x <> None).

  Lemma type_swA_stored : (hold / 2) mod 4 = 0 -> cell DPSImg.psegsS M (FR + 32) 8 STORED ->
    exists R', msteps DPSImg.psegsS (mkst R (zw sw_pc) M s6p_rom)
                  (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (S + 12)) (Z_to_le_bytes 4 (hold mod 2))) (zw (S + 8))
                                                 (Z_to_le_bytes 4 STORED)) s6p_rom)
      /\ getr R' 18 = zw (hold / 2 ^ 3) /\ getr R' 22 = zw (bits - 3) /\ getr R' 10 = zw STORED
      /\ (forall q, reg_in q [10; 11; 18; 22]%bv = false -> getr R' q = getr R q).
  Proof using H2 H26 H18 H21 HFR HFRa HS HSa Hh Hb HSF WS.
    intros Ht Cst. unfold sw_pc, pcb_disp. symex_pc_lit. unfold STORED in Cst.
    assert (Ht' : hold mod 2 ^ 3 / 2 ^ 1 = 0) by (rewrite bits12b by lia; exact Ht).
    symex DPSImg.psegsS ity_C 20%nat [false; true] [RVal (ELit 16193); RVal (ELit 16193)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (18, EVar 34%nat); (22, EVar 35%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64)]
      NoRegions [FR; S; hold; bits] NoVals F0 F0'
      (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x434))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-A-ST" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.

  Lemma type_swA_table : (hold / 2) mod 4 = 2 ->
    exists R', msteps DPSImg.psegsS (mkst R (zw sw_pc) M s6p_rom)
                  (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (S + 12)) (Z_to_le_bytes 4 (hold mod 2))) (zw (S + 8))
                                                 (Z_to_le_bytes 4 TABLE)) s6p_rom)
      /\ getr R' 18 = zw (hold / 2 ^ 3) /\ getr R' 22 = zw (bits - 3) /\ getr R' 10 = zw TABLE
      /\ (forall q, reg_in q [10; 11; 18; 22]%bv = false -> getr R' q = getr R q).
  Proof using H2 H26 H18 H21 HFR HFRa HS HSa Hh Hb HSF WS.
    intros Ht. unfold sw_pc, pcb_disp. symex_pc_lit.
    assert (Ht' : hold mod 2 ^ 3 / 2 ^ 1 = 2) by (rewrite bits12b by lia; exact Ht).
    symex DPSImg.psegsS ity_C 20%nat [true; false] [RVal (ELit 16196)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (18, EVar 34%nat); (22, EVar 35%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64)]
      NoRegions [FR; S; hold; bits] NoVals F0 F0'
      (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x434))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-A-TAB" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.

  Definition type_swA_fixed_layout := Fixed.Store.bind S AddrPS.d_lenfix AddrPS.d_distfix
    (Fixed.Store.arm (hold mod 2) LEN).
  Definition type_swA_fixed_trace (n : word -> option byte) :=
    exists R', msteps DPSImg.psegsS (mkst R (zw sw_pc) M s6p_rom)
                  (mkst R' (zw pcb_disp)
                     n s6p_rom)
      /\ getr R' 18 = zw (hold / 2 ^ 3) /\ getr R' 22 = zw (bits - 3) /\ getr R' 10 = zw LEN
      /\ (forall q, reg_in q [1; 10; 11; 12; 13; 18; 22]%bv = false -> getr R' q = getr R q).

  Local Lemma type_swA_fixed_machine : (hold / 2) mod 4 = 1 -> cell DPSImg.psegsS M (FR + 32) 8 STORED ->
    (forall x : word, S + 120 <= bv_unsigned x < S + 144 -> M x <> None) ->
    (forall x : word, S + 8 <= bv_unsigned x < S + 16 -> M x <> None) ->
    type_swA_fixed_trace (Fixed.Store.write type_swA_fixed_layout Fixed.Spec.model M).
  Proof using H2 H26 H18 H21 HFR HFRa HS HSa Hh Hb HSF.
    clear WS. intros Ht Cst WS2 WS. unfold type_swA_fixed_trace. unfold sw_pc, pcb_disp. symex_pc_lit. unfold STORED in Cst.
    assert (Ht' : hold mod 2 ^ 3 / 2 ^ 1 = 1) by (rewrite bits12b by lia; exact Ht).
    symex DPSImg.psegsS ity_C 50%nat [false; false] [RVal (ELit 16193); RVal (ELit 16200)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (18, EVar 34%nat); (22, EVar 35%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64)]
      NoRegions [FR; S; hold; bits] NoVals F0 F0'
      (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x434))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-A-FIX" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.


  Lemma type_swA_fixed_contract : (hold / 2) mod 4 = 1 -> cell DPSImg.psegsS M (FR + 32) 8 STORED ->
    Fixed.Contract.contract type_swA_fixed_layout M type_swA_fixed_trace.
  Proof using H2 H26 H18 H21 HFR HFRa HS HSa Hh Hb HSF.
    intros Ht Cst. apply Fixed.Contract.lift.
    - unfold Fixed.Store.fits, type_swA_fixed_layout. cbn. lia.
    - intros [[_ [Table Side]] _]. apply (type_swA_fixed_machine Ht Cst Table).
      intros x X. apply Side. cbn. lia.
  Qed.

  Lemma type_swA_fixed : (hold / 2) mod 4 = 1 -> cell DPSImg.psegsS M (FR + 32) 8 STORED ->
    (forall x : word, S + 120 <= bv_unsigned x < S + 144 -> M x <> None) ->
    exists R', msteps DPSImg.psegsS (mkst R (zw sw_pc) M s6p_rom)
                  (mkst R' (zw pcb_disp)
                     (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (S + 12)) (Z_to_le_bytes 4 (hold mod 2)))
                        (zw (S + 120)) (Z_to_le_bytes 8 AddrPS.d_infback__fixedtables__lenfix))
                        (zw (S + 128)) (Z_to_le_bytes 8 AddrPS.d_infback__fixedtables__distfix))
                        (zw (S + 136)) (Z_to_le_bytes 8 (5 * 2 ^ 32 + 9))) (zw (S + 8)) (Z_to_le_bytes 4 LEN)) s6p_rom)
      /\ getr R' 18 = zw (hold / 2 ^ 3) /\ getr R' 22 = zw (bits - 3) /\ getr R' 10 = zw LEN
      /\ (forall q, reg_in q [1; 10; 11; 12; 13; 18; 22]%bv = false -> getr R' q = getr R q).
  Proof using H2 H26 H18 H21 HFR HFRa HS HSa Hh Hb HSF WS.
    intros Ht Cst Table.
    exact (Fixed.Contract.lower _ _ _ (type_swA_fixed_contract Ht Cst)
      (Fixed.Contract.arm_ready _ _ _ _ _ _ WS Table)).
  Qed.
  Lemma type_swA_bad : (hold / 2) mod 4 = 3 -> getr R 27 = zw ZP -> 0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 ->
    (ZP + 56 <= FR \/ FR + 240 <= ZP + 48) -> (ZP + 56 <= S + 8 \/ S + 16 <= ZP + 48) ->
    cell DPSImg.psegsS M (FR + 96) 8 BAD ->
    (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
    exists R', msteps DPSImg.psegsS (mkst R (zw sw_pc) M s6p_rom)
                  (mkst R' (zw pcb_disp)
                     (wbytes (wbytes (wbytes M (zw (S + 12)) (Z_to_le_bytes 4 (hold mod 2))) (zw (ZP + 48))
                                     (Z_to_le_bytes 8 AddrPS.a_inflateBack_5)) (zw (S + 8)) (Z_to_le_bytes 4 BAD)) s6p_rom)
      /\ getr R' 18 = zw (hold / 2 ^ 3) /\ getr R' 22 = zw (bits - 3) /\ getr R' 10 = zw BAD
      /\ (forall q, reg_in q [10; 11; 18; 22]%bv = false -> getr R' q = getr R q).
  Proof using H2 H26 H18 H21 HFR HFRa HS HSa Hh Hb HSF WS.
    intros Ht H9 HZ HZa HZF HZS Cbad WZ. unfold sw_pc, pcb_disp. symex_pc_lit. unfold BAD in Cbad.
    assert (Ht' : hold mod 2 ^ 3 / 2 ^ 1 = 3) by (rewrite bits12b by lia; exact Ht).
    symex DPSImg.psegsS ity_C 20%nat [true; true] [RVal (ELit 16209); RVal (ELit 16209)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (18, EVar 34%nat); (22, EVar 35%nat); (27, EVar 36%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^63)]
      NoRegions [FR; S; hold; bits; ZP] NoVals F0 F0'
      (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x434))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-A-BAD" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.
End SwitchA.
End FXG.
