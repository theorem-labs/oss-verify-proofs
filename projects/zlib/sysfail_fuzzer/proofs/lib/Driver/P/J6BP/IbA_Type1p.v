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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP Require Import IbCtx6p IbLib6p IbCb6p.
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

Definition ity_C : cfg := CFG [] [] [] [pcb_disp] [].
 
Definition sw_pc : Z := (addr! (AddrPS.f_inflateBack + 0x434)).
Definition ityn_C : cfg := CFG [] [] [] [sw_pc] [].

 
Lemma type_last_regs : forall (M : word -> option byte) (R : bvmap 5 word) (FR S hold bits l : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 18 = zw hold -> getr R 22 = zw bits ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ 64 -> 0 <= bits < 64 -> 0 < l < 2 ^ 31 ->
  cell DPSImg.psegsS M (S + 12) 4 l -> cell DPSImg.psegsS M (FR + 96) 8 BAD ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  exists R', msteps DPSImg.psegsS (mkst R (zw (pcb_arm TYPE)) M s6p_rom)
                (mkst R' (zw pcb_disp) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 DONE)) s6p_rom)
    /\ getr R' 18 = zw (Z.shiftr hold (Z.land bits 7)) /\ getr R' 22 = zw (bits - Z.land bits 7)
    /\ getr R' 10 = zw DONE /\ (forall q, reg_in q [10; 18; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S hold bits l H2 H26 H18 H21 HFR HFRa HS HSa Hh Hb Hl Cl Cbad WS.
  unfold pcb_arm, pcb_disp. cbn [Z.eqb Pos.eqb TYPE]. symex_pc_lit.
  unfold BAD in Cbad.
  symex DPSImg.psegsS ity_C 20%nat [false] [RVal (EVar 36%nat); RVal (ELit 16209); RVal (ELit 16208)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (18, EVar 34%nat); (22, EVar 35%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^31)]
    NoRegions [FR; S; hold; bits; l] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x154))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LAST" G end.
  assert (L7 : Z.land bits 7 = bits mod 2 ^ 3) by (change 7 with (Z.ones 3); apply Z.land_ones; lia).
  exists R'. split; [unfold DONE; exact Hms|].
  split.
  { symex_reg HR (18%bv : reg) as A. rewrite A, zalu_srl_small by (pose proof (Z.mod_pos_bound bits (2 ^ 3)); lia).
    f_equal. rewrite L7, Z.shiftr_div_pow2 by (pose proof (Z.mod_pos_bound bits (2 ^ 3)); lia). reflexivity. }
  split.
  { symex_reg HR (22%bv : reg) as A. rewrite A. f_equal. rewrite L7.
    change (-8) with (Z.lnot (Z.ones 3)). rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia.
    rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia. pose proof (Z.div_mod bits (2 ^ 3) ltac:(lia)). lia. }
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

 
Lemma bits12 : forall h, 0 <= h -> ((h * 2 ^ 61) mod 2 ^ 64) / 2 ^ 62 = (h / 2) mod 4.
Proof. intros h Hh. Z.div_mod_to_equations. nia. Qed.
Lemma bits12b : forall h, 0 <= h -> h mod 2 ^ 3 / 2 ^ 1 = (h / 2) mod 4.
Proof. intros h Hh. Z.div_mod_to_equations. nia. Qed.

 
Section SwitchB.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FR S ZP hold bits : Z).
  Hypotheses (H2 : getr R 2 = zw FR) (H26 : getr R 19 = zw S) (H18 : getr R 18 = zw hold) (H21 : getr R 22 = zw bits)
             (HFR : 0 < FR < 2 ^ 63) (HFRa : FR mod 16 = 0) (HS : 0 < S < 2 ^ 63)
             (HSa : S mod 16 = 0) (Hh : 0 <= hold < 2 ^ 64) (Hb : 3 <= bits < 64)
             (HSF : S + 144 <= FR \/ FR + 240 <= S) (Cl : cell DPSImg.psegsS M (S + 12) 4 0)
             (WS : forall x : word, S + 8 <= bv_unsigned x < S + 16 -> M x <> None).

  

  Lemma type_swB_stored : (hold / 2) mod 4 = 0 -> cell DPSImg.psegsS M (FR + 32) 8 STORED ->
    exists R', msteps DPSImg.psegsS (mkst R (zw (pcb_arm TYPE)) M s6p_rom)
                  (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (S + 12)) (Z_to_le_bytes 4 (hold mod 2))) (zw (S + 8))
                                                 (Z_to_le_bytes 4 STORED)) s6p_rom)
      /\ getr R' 18 = zw (hold / 2 ^ 3) /\ getr R' 22 = zw (bits - 3) /\ getr R' 10 = zw STORED
      /\ (forall q, reg_in q [8; 10; 11; 18; 22]%bv = false -> getr R' q = getr R q).
  Proof using H2 H26 H18 H21 HFR HFRa HS HSa Hh Hb HSF Cl WS.
    intros Ht Cst. unfold pcb_arm, pcb_disp. cbn [Z.eqb Pos.eqb TYPE]. symex_pc_lit. unfold STORED in Cst.
    assert (Ht' : hold mod 2 ^ 3 / 2 ^ 1 = 0) by (rewrite bits12b by lia; exact Ht).
    symex DPSImg.psegsS ity_C 30%nat [true; true; false; true] [RVal (ELit 0); RVal (ELit 16193); RVal (ELit 16193)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (18, EVar 34%nat); (22, EVar 35%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64)]
      NoRegions [FR; S; hold; bits] NoVals F0 F0'
      (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x154))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-B-ST" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.

  Lemma type_swB_table : (hold / 2) mod 4 = 2 ->
    exists R', msteps DPSImg.psegsS (mkst R (zw (pcb_arm TYPE)) M s6p_rom)
                  (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (S + 12)) (Z_to_le_bytes 4 (hold mod 2))) (zw (S + 8))
                                                 (Z_to_le_bytes 4 TABLE)) s6p_rom)
      /\ getr R' 18 = zw (hold / 2 ^ 3) /\ getr R' 22 = zw (bits - 3) /\ getr R' 10 = zw TABLE
      /\ (forall q, reg_in q [8; 10; 11; 18; 22]%bv = false -> getr R' q = getr R q).
  Proof using H2 H26 H18 H21 HFR HFRa HS HSa Hh Hb HSF Cl WS.
    intros Ht. unfold pcb_arm, pcb_disp. cbn [Z.eqb Pos.eqb TYPE]. symex_pc_lit.
    assert (Ht' : hold mod 2 ^ 3 / 2 ^ 1 = 2) by (rewrite bits12b by lia; exact Ht).
    symex DPSImg.psegsS ity_C 30%nat [true; true; true; false] [RVal (ELit 0); RVal (ELit 16196)]    
      [(2, EVar 32%nat); (19, EVar 33%nat); (18, EVar 34%nat); (22, EVar 35%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64)]
      NoRegions [FR; S; hold; bits] NoVals F0 F0'
      (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x154))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-B-TAB" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.

  Definition type_swB_fixed_layout := Fixed.Store.bind S AddrPS.d_lenfix AddrPS.d_distfix
    (Fixed.Store.arm (hold mod 2) LEN).
  Definition type_swB_fixed_trace (n : word -> option byte) :=
    exists R', msteps DPSImg.psegsS (mkst R (zw (pcb_arm TYPE)) M s6p_rom)
                  (mkst R' (zw pcb_disp)
                     n s6p_rom)
      /\ getr R' 18 = zw (hold / 2 ^ 3) /\ getr R' 22 = zw (bits - 3) /\ getr R' 10 = zw LEN
      /\ (forall q, reg_in q [1; 10; 11; 12; 13; 18; 22]%bv = false -> getr R' q = getr R q).

  Local Lemma type_swB_fixed_machine : (hold / 2) mod 4 = 1 -> cell DPSImg.psegsS M (FR + 32) 8 STORED ->
    (forall x : word, S + 120 <= bv_unsigned x < S + 144 -> M x <> None) ->
    (forall x : word, S + 8 <= bv_unsigned x < S + 16 -> M x <> None) ->
    type_swB_fixed_trace (Fixed.Store.write type_swB_fixed_layout Fixed.Spec.model M).
  Proof using H2 H26 H18 H21 HFR HFRa HS HSa Hh Hb HSF Cl.
    clear WS. intros Ht Cst WS2 WS. unfold type_swB_fixed_trace. unfold pcb_arm, pcb_disp. cbn [Z.eqb Pos.eqb TYPE]. symex_pc_lit. unfold STORED in Cst.
    assert (Ht' : hold mod 2 ^ 3 / 2 ^ 1 = 1) by (rewrite bits12b by lia; exact Ht).
    symex DPSImg.psegsS ity_C 60%nat [true; true; false; false]
      [RVal (ELit 0); RVal (ELit 16193); RVal (ELit 16200)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (18, EVar 34%nat); (22, EVar 35%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64)]
      NoRegions [FR; S; hold; bits] NoVals F0 F0'
      (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x154))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-B-FIX" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.


  Lemma type_swB_fixed_contract : (hold / 2) mod 4 = 1 -> cell DPSImg.psegsS M (FR + 32) 8 STORED ->
    Fixed.Contract.contract type_swB_fixed_layout M type_swB_fixed_trace.
  Proof using H2 H26 H18 H21 HFR HFRa HS HSa Hh Hb HSF Cl.
    intros Ht Cst. apply Fixed.Contract.lift.
    - unfold Fixed.Store.fits, type_swB_fixed_layout. cbn. lia.
    - intros [[_ [Table Side]] _]. apply (type_swB_fixed_machine Ht Cst Table).
      intros x X. apply Side. cbn. lia.
  Qed.

  Lemma type_swB_fixed : (hold / 2) mod 4 = 1 -> cell DPSImg.psegsS M (FR + 32) 8 STORED ->
    (forall x : word, S + 120 <= bv_unsigned x < S + 144 -> M x <> None) ->
    exists R', msteps DPSImg.psegsS (mkst R (zw (pcb_arm TYPE)) M s6p_rom)
                  (mkst R' (zw pcb_disp)
                     (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (S + 12)) (Z_to_le_bytes 4 (hold mod 2)))
                        (zw (S + 120)) (Z_to_le_bytes 8 AddrPS.d_infback__fixedtables__lenfix))
                        (zw (S + 128)) (Z_to_le_bytes 8 AddrPS.d_infback__fixedtables__distfix))
                        (zw (S + 136)) (Z_to_le_bytes 8 (5 * 2 ^ 32 + 9))) (zw (S + 8)) (Z_to_le_bytes 4 LEN)) s6p_rom)
      /\ getr R' 18 = zw (hold / 2 ^ 3) /\ getr R' 22 = zw (bits - 3) /\ getr R' 10 = zw LEN
      /\ (forall q, reg_in q [1; 10; 11; 12; 13; 18; 22]%bv = false -> getr R' q = getr R q).
  Proof using H2 H26 H18 H21 HFR HFRa HS HSa Hh Hb HSF Cl WS.
    intros Ht Cst Table.
    exact (Fixed.Contract.lower _ _ _ (type_swB_fixed_contract Ht Cst)
      (Fixed.Contract.arm_ready _ _ _ _ _ _ WS Table)).
  Qed.
  Lemma type_swB_bad : (hold / 2) mod 4 = 3 -> getr R 27 = zw ZP -> 0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 ->
    (ZP + 56 <= FR \/ FR + 240 <= ZP + 48) -> (ZP + 56 <= S + 8 \/ S + 16 <= ZP + 48) ->
    cell DPSImg.psegsS M (FR + 96) 8 BAD ->
    (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
    exists R', msteps DPSImg.psegsS (mkst R (zw (pcb_arm TYPE)) M s6p_rom)
                  (mkst R' (zw pcb_disp)
                     (wbytes (wbytes (wbytes M (zw (S + 12)) (Z_to_le_bytes 4 (hold mod 2))) (zw (ZP + 48))
                                     

                                     (Z_to_le_bytes 8 AddrPS.a_inflateBack_5)) (zw (S + 8)) (Z_to_le_bytes 4 BAD)) s6p_rom)
      /\ getr R' 18 = zw (hold / 2 ^ 3) /\ getr R' 22 = zw (bits - 3) /\ getr R' 10 = zw BAD
      /\ (forall q, reg_in q [8; 10; 11; 18; 22]%bv = false -> getr R' q = getr R q).
  Proof using H2 H26 H18 H21 HFR HFRa HS HSa Hh Hb HSF Cl WS.
    intros Ht H9 HZ HZa HZF HZS Cbad WZ. unfold pcb_arm, pcb_disp. cbn [Z.eqb Pos.eqb TYPE]. symex_pc_lit.
    unfold BAD in Cbad.
    assert (Ht' : hold mod 2 ^ 3 / 2 ^ 1 = 3) by (rewrite bits12b by lia; exact Ht).
    symex DPSImg.psegsS ity_C 30%nat [true; true; true; true] [RVal (ELit 0); RVal (ELit 16209); RVal (ELit 16209)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (18, EVar 34%nat); (22, EVar 35%nat); (27, EVar 36%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^63)]
      NoRegions [FR; S; hold; bits; ZP] NoVals F0 F0'
      (mkst R (zw (addr! (AddrPS.f_inflateBack + 0x154))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-B-BAD" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.
End SwitchB.
End FXG.
