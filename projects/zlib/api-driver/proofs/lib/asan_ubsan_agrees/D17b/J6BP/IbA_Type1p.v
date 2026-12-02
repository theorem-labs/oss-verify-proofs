(* ZIB_P, arm group Stored + Type + Done (g-residue): the TYPE arm's machine walks on the plain image (           
   head +0x164, body +0x40c, NEEDBITS(3) +0x414 .. +0x450, switch A +0x450 (after a pull), switch B +0x500 (bits >= 3
   at entry), stored / fixed +0x51c, bad +0x5b8, join +0x5c8), and the model lemmas of J6B/IbA_Type (       ),
   copied unchanged (they name no image).  P has two copies of the switch, so the bits >= 3 path is one walk from the
   head to the dispatch (the type_swB_ lemmas), where U went through type_to_sw.  s0 = 0x4000 is the switch's base for the
   TABLE / LEN constants (lui at +0x418 / +0x500). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbCb6p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].

Definition ity_C : cfg := CFG [] [] [] [pcb_disp] [].
(* the NEEDBITS(3) segment ends at +0x450 (switch A), where BITS(1) / BITS(2) are read *)
Definition sw_pc : Z := (addr! (AddrP.f_inflateBack + 0x434)).
Definition ityn_C : cfg := CFG [] [] [] [sw_pc] [].

(** last <> 0: BYTEBITS, mode = DONE, back to the dispatch *)
Lemma type_last_regs : forall (M : word -> option byte) (R : bvmap 5 word) (FR S hold bits l : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 18 = zw hold -> getr R 22 = zw bits ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ 64 -> 0 <= bits < 64 -> 0 < l < 2 ^ 31 ->
  cell DPImg.psegs M (S + 12) 4 l -> cell DPImg.psegs M (FR + 96) 8 BAD ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw (pcb_arm TYPE)) M s6p_rom)
                (mkst R' (zw pcb_disp) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 DONE)) s6p_rom)
    /\ getr R' 18 = zw (Z.shiftr hold (Z.land bits 7)) /\ getr R' 22 = zw (bits - Z.land bits 7)
    /\ getr R' 10 = zw DONE /\ (forall q, reg_in q [10; 18; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S hold bits l H2 H26 H18 H21 HFR HFRa HS HSa Hh Hb Hl Cl Cbad WS.
  unfold pcb_arm, pcb_disp. cbn [Z.eqb Pos.eqb TYPE]. symex_pc_lit.
  unfold BAD in Cbad.
  symex DPImg.psegs ity_C 20%nat [false] [RVal (EVar 36%nat); RVal (ELit 16209); RVal (ELit 16208)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (18, EVar 34%nat); (22, EVar 35%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^31)]
    NoRegions [FR; S; hold; bits; l] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x154))) M s6p_rom) R' HR Hfr Hms.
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

(** BITS(2) after DROPBITS(1), as the machine computes it (sll 61; srl 62), and symex's normal form of it *)
Lemma bits12 : forall h, 0 <= h -> ((h * 2 ^ 61) mod 2 ^ 64) / 2 ^ 62 = (h / 2) mod 4.
Proof. intros h Hh. Z.div_mod_to_equations. nia. Qed.
Lemma bits12b : forall h, 0 <= h -> h mod 2 ^ 3 / 2 ^ 1 = (h / 2) mod 4.
Proof. intros h Hh. Z.div_mod_to_equations. nia. Qed.

(** ** last = 0, bits >= 3 at entry: switch B (+0x500), one walk from the head to the dispatch *)
Section SwitchB.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FR S ZP hold bits : Z).
  Hypotheses (H2 : getr R 2 = zw FR) (H26 : getr R 19 = zw S) (H18 : getr R 18 = zw hold) (H21 : getr R 22 = zw bits)
             (HFR : 0 < FR < 2 ^ 63) (HFRa : FR mod 16 = 0) (HS : 0 < S < 2 ^ 63)
             (HSa : S mod 16 = 0) (Hh : 0 <= hold < 2 ^ 64) (Hb : 3 <= bits < 64)
             (HSF : S + 144 <= FR \/ FR + 240 <= S) (Cl : cell DPImg.psegs M (S + 12) 4 0)
             (WS : forall x : word, S + 8 <= bv_unsigned x < S + 16 -> M x <> None).

  (* zlib 1.4 (                 , STATEMENT EDITS in this section, read off inflateBack + 0x154, + 0x3f4 .. + 0x548):
     1.4 has ONE copy of the switch (+ 0x434; 1.3.1 had two); STORED is at 32(sp) (1.3.1: 24(sp)); the fixed tables
     come from a call to inflate_fixed (a 44-byte leaf, walked inline: it writes a1, a2, a3 and the three state
     cells), so the frame constant 5 * 2^32 + 9 (1.3.1: 16(sp)) is gone; the mode is read back at + 0x544. *)
  Lemma type_swB_stored : (hold / 2) mod 4 = 0 -> cell DPImg.psegs M (FR + 32) 8 STORED ->
    exists R', msteps DPImg.psegs (mkst R (zw (pcb_arm TYPE)) M s6p_rom)
                  (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (S + 12)) (Z_to_le_bytes 4 (hold mod 2))) (zw (S + 8))
                                                 (Z_to_le_bytes 4 STORED)) s6p_rom)
      /\ getr R' 18 = zw (hold / 2 ^ 3) /\ getr R' 22 = zw (bits - 3) /\ getr R' 10 = zw STORED
      /\ (forall q, reg_in q [8; 10; 11; 18; 22]%bv = false -> getr R' q = getr R q).
  Proof using H2 H26 H18 H21 HFR HFRa HS HSa Hh Hb HSF Cl WS.
    intros Ht Cst. unfold pcb_arm, pcb_disp. cbn [Z.eqb Pos.eqb TYPE]. symex_pc_lit. unfold STORED in Cst.
    assert (Ht' : hold mod 2 ^ 3 / 2 ^ 1 = 0) by (rewrite bits12b by lia; exact Ht).
    symex DPImg.psegs ity_C 30%nat [true; true; false; true] [RVal (ELit 0); RVal (ELit 16193); RVal (ELit 16193)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (18, EVar 34%nat); (22, EVar 35%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64)]
      NoRegions [FR; S; hold; bits] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x154))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-B-ST" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.

  Lemma type_swB_table : (hold / 2) mod 4 = 2 ->
    exists R', msteps DPImg.psegs (mkst R (zw (pcb_arm TYPE)) M s6p_rom)
                  (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (S + 12)) (Z_to_le_bytes 4 (hold mod 2))) (zw (S + 8))
                                                 (Z_to_le_bytes 4 TABLE)) s6p_rom)
      /\ getr R' 18 = zw (hold / 2 ^ 3) /\ getr R' 22 = zw (bits - 3) /\ getr R' 10 = zw TABLE
      /\ (forall q, reg_in q [8; 10; 11; 18; 22]%bv = false -> getr R' q = getr R q).
  Proof using H2 H26 H18 H21 HFR HFRa HS HSa Hh Hb HSF Cl WS.
    intros Ht. unfold pcb_arm, pcb_disp. cbn [Z.eqb Pos.eqb TYPE]. symex_pc_lit.
    assert (Ht' : hold mod 2 ^ 3 / 2 ^ 1 = 2) by (rewrite bits12b by lia; exact Ht).
    symex DPImg.psegs ity_C 30%nat [true; true; true; false] [RVal (ELit 0); RVal (ELit 16196)]   (* 1.4: same path shape *)
      [(2, EVar 32%nat); (19, EVar 33%nat); (18, EVar 34%nat); (22, EVar 35%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64)]
      NoRegions [FR; S; hold; bits] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x154))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-B-TAB" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.

  Lemma type_swB_fixed : (hold / 2) mod 4 = 1 -> cell DPImg.psegs M (FR + 32) 8 STORED ->
    (forall x : word, S + 120 <= bv_unsigned x < S + 144 -> M x <> None) ->
    exists R', msteps DPImg.psegs (mkst R (zw (pcb_arm TYPE)) M s6p_rom)
                  (mkst R' (zw pcb_disp)
                     (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (S + 12)) (Z_to_le_bytes 4 (hold mod 2)))
                        (zw (S + 120)) (Z_to_le_bytes 8 AddrP.d_infback__fixedtables__lenfix))
                        (zw (S + 128)) (Z_to_le_bytes 8 AddrP.d_infback__fixedtables__distfix))
                        (zw (S + 136)) (Z_to_le_bytes 8 (5 * 2 ^ 32 + 9))) (zw (S + 8)) (Z_to_le_bytes 4 LEN)) s6p_rom)
      /\ getr R' 18 = zw (hold / 2 ^ 3) /\ getr R' 22 = zw (bits - 3) /\ getr R' 10 = zw LEN
      /\ (forall q, reg_in q [1; 10; 11; 12; 13; 18; 22]%bv = false -> getr R' q = getr R q).
  Proof using H2 H26 H18 H21 HFR HFRa HS HSa Hh Hb HSF Cl WS.
    intros Ht Cst WS2. unfold pcb_arm, pcb_disp. cbn [Z.eqb Pos.eqb TYPE]. symex_pc_lit. unfold STORED in Cst.
    assert (Ht' : hold mod 2 ^ 3 / 2 ^ 1 = 1) by (rewrite bits12b by lia; exact Ht).
    symex DPImg.psegs ity_C 60%nat [true; true; false; false]
      [RVal (ELit 0); RVal (ELit 16193); RVal (ELit 16200)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (18, EVar 34%nat); (22, EVar 35%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64)]
      NoRegions [FR; S; hold; bits] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x154))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-B-FIX" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.

  Lemma type_swB_bad : (hold / 2) mod 4 = 3 -> getr R 27 = zw ZP -> 0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 ->
    (ZP + 56 <= FR \/ FR + 240 <= ZP + 48) -> (ZP + 56 <= S + 8 \/ S + 16 <= ZP + 48) ->
    cell DPImg.psegs M (FR + 96) 8 BAD ->
    (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
    exists R', msteps DPImg.psegs (mkst R (zw (pcb_arm TYPE)) M s6p_rom)
                  (mkst R' (zw pcb_disp)
                     (wbytes (wbytes (wbytes M (zw (S + 12)) (Z_to_le_bytes 4 (hold mod 2))) (zw (ZP + 48))
                                     (* zlib 1.4: "invalid block type" is AddrP.a_inflateBack_5 =         (the 1.4
                                        table numbers it 5; a_inflateBack_6 is "invalid literal/lengths set") *)
                                     (Z_to_le_bytes 8 AddrP.a_inflateBack_5)) (zw (S + 8)) (Z_to_le_bytes 4 BAD)) s6p_rom)
      /\ getr R' 18 = zw (hold / 2 ^ 3) /\ getr R' 22 = zw (bits - 3) /\ getr R' 10 = zw BAD
      /\ (forall q, reg_in q [8; 10; 11; 18; 22]%bv = false -> getr R' q = getr R q).
  Proof using H2 H26 H18 H21 HFR HFRa HS HSa Hh Hb HSF Cl WS.
    intros Ht H9 HZ HZa HZF HZS Cbad WZ. unfold pcb_arm, pcb_disp. cbn [Z.eqb Pos.eqb TYPE]. symex_pc_lit.
    unfold BAD in Cbad.
    assert (Ht' : hold mod 2 ^ 3 / 2 ^ 1 = 3) by (rewrite bits12b by lia; exact Ht).
    symex DPImg.psegs ity_C 30%nat [true; true; true; true] [RVal (ELit 0); RVal (ELit 16209); RVal (ELit 16209)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (18, EVar 34%nat); (22, EVar 35%nat); (27, EVar 36%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^63)]
      NoRegions [FR; S; hold; bits; ZP] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x154))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-B-BAD" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.
End SwitchB.
End FXG.
