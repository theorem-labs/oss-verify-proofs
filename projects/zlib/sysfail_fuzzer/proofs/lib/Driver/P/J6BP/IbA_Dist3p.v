(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP Require Import IbCtx6p. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6BP Require Import IbA_LenSp. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP Require Import IbA_LenSym2p. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP Require Import IbA_Dist2p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Local Ltac side_step :=
  first [ match goal with |- context [szwrap 32 ?x] => rewrite (szwrap32_small x) by lia end
        | match goal with |- context [szwrap 64 ?x] => rewrite (szwrap64_small x) by lia end
        | match goal with |- context [?x mod 2 ^ 64] => rewrite (Z.mod_small x (2 ^ 64)) by lia end
        | match goal with |- context [?x mod 2 ^ 32] => rewrite (Z.mod_small x (2 ^ 32)) by lia end
        | match goal with |- context [if ?a <? ?b then _ else _] =>
            first [rewrite (proj2 (Z.ltb_lt a b)) by lia | rewrite (proj2 (Z.ltb_ge a b)) by lia] end
        | rewrite Z.sub_0_l
        | rewrite Z.sub_0_r
        | rewrite Z.land_m1_l
        | rewrite Z.land_0_l ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ => rewrite ?szwrap64_32_small by lia; repeat side_step; first [ sep_solve | lia ]
  end.
Local Ltac regv HR r :=
  let Q := fresh "Q" in symex_reg HR r as Q; rewrite Q; f_equal; repeat side_step; lia.

 
Local Ltac sums_small :=
  repeat match goal with |- context [(?a + ?b) mod 2 ^ 64] => rewrite (Z.mod_small (a + b) (2 ^ 64)) by lia end.

 
Local Ltac ls2_side TAB :=
  sums_small; rewrite ?ls_idx2_probe by lia;
  lazymatch goal with
  | |- exists bs, rdn _ _ (zw _) 1 = Some bs /\ bytes_le_to_Z bs = code_bits _ =>
      apply (ctab_read_bits DPSImg.psegsS _ _ _ _ _ _ TAB); unfold ls_idx2 in *; rewrite ?Z.mod_small by lia; lia
  | |- exists bs, rdn _ _ (zw _) 1 = Some bs /\ bytes_le_to_Z bs = code_op _ =>
      apply (ctab_read_op DPSImg.psegsS _ _ _ _ _ _ TAB); unfold ls_idx2 in *; rewrite ?Z.mod_small by lia; lia
  | |- exists bs, rdn _ _ (zw _) 2 = Some bs /\ bytes_le_to_Z bs = code_val _ =>
      apply (ctab_read_val DPSImg.psegsS _ _ _ _ _ _ TAB); unfold ls_idx2 in *; rewrite ?Z.mod_small by lia; lia
  | |- _ => unfold ls_idx2 in *; rewrite ?Z.mod_small by lia; lia
  end.

 
Definition dd_H2 : Z := (addr! (AddrPS.f_inflateBack + 0xcac)).
Definition dd_C2 : Z := (addr! (AddrPS.f_inflateBack + 0xccc)).
Definition dd_T : Z := (addr! (AddrPS.f_inflateBack + 0xcf4)).
Definition dd_R2 : Z := (addr! (AddrPS.f_inflateBack + 0xcbc)).
Definition ddH2_C : cfg := CFG [] [] [] [(addr! (AddrPS.f_inflateBack + 0xcac))] [].
Definition ddC2_C : cfg := CFG [] [] [] [(addr! (AddrPS.f_inflateBack + 0xccc))] [].
Definition ddT_C : cfg := CFG [] [] [] [(addr! (AddrPS.f_inflateBack + 0xcf4))] [].
Definition ddI2_C : cfg := CFG [] [] [ELit AddrPS.f_ib_in] [AddrPS.f_ib_in] [].
Definition ddF2_C : cfg := CFG [] [] [] [(addr! (AddrPS.f_inflateBack + 0xf20))] [].

 
Lemma dd_term : forall (M : word -> option byte) (R : bvmap 5 word) (A n i hold bits : Z) (tab : Z -> Z),
  getr R 12 = zw (A + 4 * i) -> getr R 25 = zw (code_bits (tab i)) -> getr R 18 = zw hold -> getr R 22 = zw bits ->
  0 < A -> A + 4 * n < 2 ^ 63 -> 0 <= i < n ->
  cells DPSImg.psegsS M A 4 4 n tab -> 15 < code_op (tab i) ->
  0 <= hold < 2 ^ 64 -> code_bits (tab i) <= bits < 64 ->
  exists R', msteps DPSImg.psegsS (mkst R (zw dd_B) M s6p_rom) (mkst R' (zw dd_T) M s6p_rom)
    /\ getr R' 18 = zw (hold / 2 ^ code_bits (tab i)) /\ getr R' 22 = zw (bits - code_bits (tab i))
    /\ getr R' 13 = zw (code_op (tab i)) /\ getr R' 8 = zw (code_val (tab i))
    /\ getr R' 10 = zw (Z.land (code_op (tab i)) 64)
    /\ (forall q, reg_in q [8; 10; 11; 13; 18; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R A n i hold bits tab H12 H24 H18 H21 HA HAn Hi TAB Hop Hh Hb.
  unfold dd_B, dd_T. symex_pc_lit.
  pose proof (code_bits_range (tab i)). pose proof (code_val_range (tab i)). pose proof (code_op_range (tab i)).
  symex DPSImg.psegsS ddT_C 20%nat [true] [RVal (EVar 36%nat); RVal (EVar 37%nat)]
    [(12, EVar 32%nat); (25, EVar 33%nat); (18, EVar 34%nat); (22, EVar 35%nat)]
    [(32%nat, 2^63); (33%nat, 64); (34%nat, 2^64); (35%nat, 64); (36%nat, 256); (37%nat, 65536)]
    NoRegions [A + 4 * i; code_bits (tab i); hold; bits; code_op (tab i); code_val (tab i)] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0xc10))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: try (ls2_side TAB).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DTERM" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as Q; rewrite Q; f_equal; apply zalu_srl_small; lia|].
  split; [regv HR (22%bv : reg)|].
  split; [regv HR (13%bv : reg)|]. split; [regv HR (8%bv : reg)|].
  split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.





Lemma dd_link_hit : forall (M : word -> option byte) (R : bvmap 5 word) (FR ZP OUT A n i hold bits : Z) (tab : Z -> Z),
  getr R 2 = zw FR -> getr R 27 = zw ZP -> getr R 9 = zw OUT -> getr R 10 = zw A -> getr R 12 = zw (A + 4 * i) ->
  getr R 25 = zw (code_bits (tab i)) -> getr R 18 = zw hold -> getr R 22 = zw bits ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 <= ZP < 2 ^ 64 -> 0 <= OUT < 2 ^ 64 -> 0 < A -> A + 4 * n < 2 ^ 63 ->
  0 <= i < n -> (A + 4 * n <= FR + 8 \/ FR + 24 <= A) ->
  cells DPSImg.psegsS M A 4 4 n tab -> code_op (tab i) <= 15 -> code_bits (tab i) + code_op (tab i) <= 15 ->
  0 <= hold < 2 ^ 64 -> code_bits (tab i) <= bits < 64 -> ls_idx2 (tab i) hold < n ->
  (forall x : word, FR + 8 <= bv_unsigned x < FR + 24 -> M x <> None) ->
  code_bits (tab i) + code_bits (tab (ls_idx2 (tab i) hold)) <= bits ->
  exists R', msteps DPSImg.psegsS (mkst R (zw dd_B) M s6p_rom)
                (mkst R' (zw dd_C2)
                      (wbytes (wbytes M (zw (FR + 16)) (Z_to_le_bytes 8 OUT)) (zw (FR + 8)) (Z_to_le_bytes 8 ZP)) s6p_rom)
    /\ getr R' 12 = zw (A + 4 * ls_idx2 (tab i) hold) /\ getr R' 11 = zw (code_bits (tab (ls_idx2 (tab i) hold)))
    /\ getr R' 27 = zw (Z.ones (code_bits (tab i) + code_op (tab i))) /\ getr R' 8 = zw (code_val (tab i))
    /\ (forall q, reg_in q [8; 11; 12; 13; 27]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR ZP OUT A n i hold bits tab H2 H27 H9 H10 H12 H24 H18 H21 HFR HFRa HZP HOUT HA HAn Hi DtF TAB Hop Hbo Hh Hb
    Hix WF Hcb.
  unfold dd_B, dd_C2. symex_pc_lit.
  pose proof (code_bits_range (tab i)). pose proof (code_val_range (tab i)). pose proof (code_op_range (tab i)).
  pose proof (ls_idx2_nonneg (tab i) hold) as I0.
  pose proof (code_bits_range (tab (ls_idx2 (tab i) hold))) as Rb2.
  symex DPSImg.psegsS ddC2_C 40%nat [false; true] [RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat)]
    [(2, EVar 32%nat); (9, EVar 33%nat); (10, EVar 34%nat); (12, EVar 35%nat); (25, EVar 36%nat); (18, EVar 37%nat);
     (22, EVar 38%nat); (27, EVar 42%nat)]
    [(32%nat, 2^63); (33%nat, 2^64); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 16); (37%nat, 2^64); (38%nat, 64);
     (39%nat, 16); (40%nat, 65536); (41%nat, 256); (42%nat, 2^64)]
    NoRegions [FR; OUT; A; A + 4 * i; code_bits (tab i); hold; bits; code_op (tab i); code_val (tab i);
               code_bits (tab (ls_idx2 (tab i) hold)); ZP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0xc10))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: try (ls2_side TAB).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DLKH" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; sums_small; rewrite ls_idx2_probe by lia; f_equal;
          unfold ls_idx2; rewrite ?Z.mod_small by (unfold ls_idx2 in *; lia); lia|].
  split; [regv HR (11%bv : reg)|].
  split; [symex_reg HR (27%bv : reg) as Q; rewrite Q; sums_small; apply ls_mask_reg; lia|].
  split; [regv HR (8%bv : reg)|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

 
Lemma dd_link_miss : forall (M : word -> option byte) (R : bvmap 5 word) (FR ZP OUT A n i hold bits : Z) (tab : Z -> Z),
  getr R 2 = zw FR -> getr R 27 = zw ZP -> getr R 9 = zw OUT -> getr R 10 = zw A -> getr R 12 = zw (A + 4 * i) ->
  getr R 25 = zw (code_bits (tab i)) -> getr R 18 = zw hold -> getr R 22 = zw bits ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 <= ZP < 2 ^ 64 -> 0 <= OUT < 2 ^ 64 -> 0 < A -> A + 4 * n < 2 ^ 63 ->
  0 <= i < n -> (A + 4 * n <= FR + 8 \/ FR + 24 <= A) ->
  cells DPSImg.psegsS M A 4 4 n tab -> code_op (tab i) <= 15 -> code_bits (tab i) + code_op (tab i) <= 15 ->
  0 <= hold < 2 ^ 64 -> code_bits (tab i) <= bits < 64 -> ls_idx2 (tab i) hold < n ->
  (forall x : word, FR + 8 <= bv_unsigned x < FR + 24 -> M x <> None) ->
  bits < code_bits (tab i) + code_bits (tab (ls_idx2 (tab i) hold)) ->
  exists R', msteps DPSImg.psegsS (mkst R (zw dd_B) M s6p_rom)
                (mkst R' (zw dd_H2)
                      (wbytes (wbytes M (zw (FR + 16)) (Z_to_le_bytes 8 OUT)) (zw (FR + 8)) (Z_to_le_bytes 8 ZP)) s6p_rom)
    /\ getr R' 12 = zw (A + 4 * ls_idx2 (tab i) hold) /\ getr R' 11 = zw (code_bits (tab (ls_idx2 (tab i) hold)))
    /\ getr R' 27 = zw (Z.ones (code_bits (tab i) + code_op (tab i))) /\ getr R' 8 = zw (code_val (tab i))
    /\ getr R' 9 = zw bits
    /\ (forall q, reg_in q [8; 9; 11; 12; 13; 27]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR ZP OUT A n i hold bits tab H2 H27 H9 H10 H12 H24 H18 H21 HFR HFRa HZP HOUT HA HAn Hi DtF TAB Hop Hbo Hh Hb
    Hix WF Hcb.
  unfold dd_B, dd_H2. symex_pc_lit.
  pose proof (code_bits_range (tab i)). pose proof (code_val_range (tab i)). pose proof (code_op_range (tab i)).
  pose proof (ls_idx2_nonneg (tab i) hold) as I0.
  pose proof (code_bits_range (tab (ls_idx2 (tab i) hold))) as Rb2.
  symex DPSImg.psegsS ddH2_C 40%nat [false; false] [RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat)]
    [(2, EVar 32%nat); (9, EVar 33%nat); (10, EVar 34%nat); (12, EVar 35%nat); (25, EVar 36%nat); (18, EVar 37%nat);
     (22, EVar 38%nat); (27, EVar 42%nat)]
    [(32%nat, 2^63); (33%nat, 2^64); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 16); (37%nat, 2^64); (38%nat, 64);
     (39%nat, 16); (40%nat, 65536); (41%nat, 256); (42%nat, 2^64)]
    NoRegions [FR; OUT; A; A + 4 * i; code_bits (tab i); hold; bits; code_op (tab i); code_val (tab i);
               code_bits (tab (ls_idx2 (tab i) hold)); ZP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0xc10))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: try (ls2_side TAB).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DLKM" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; sums_small; rewrite ls_idx2_probe by lia; f_equal;
          unfold ls_idx2; rewrite ?Z.mod_small by (unfold ls_idx2 in *; lia); lia|].
  split; [regv HR (11%bv : reg)|].
  split; [symex_reg HR (27%bv : reg) as Q; rewrite Q; sums_small; apply ls_mask_reg; lia|].
  split; [regv HR (8%bv : reg)|]. split; [regv HR (9%bv : reg)|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

 
Lemma dd_pull2_hit : forall (M : word -> option byte) (R : bvmap 5 word) (FR A n c hold bits have nx byte : Z)
                            (tab : Z -> Z),
  getr R 2 = zw FR -> getr R 10 = zw A -> getr R 25 = zw (code_bits c) -> getr R 8 = zw (code_val c) ->
  getr R 27 = zw (Z.ones (code_bits c + code_op c)) -> getr R 18 = zw hold -> getr R 9 = zw bits ->
  getr R 22 = zw bits -> getr R 21 = zw have ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < A -> A + 4 * n < 2 ^ 63 ->
  code_bits c + code_op c <= 15 ->
  0 <= hold < 2 ^ bits -> code_bits c <= bits <= 40 -> ls_idx2 c (hold + byte * 2 ^ bits) < n ->
  0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 -> (nx + 1 <= FR + 128 \/ FR + 136 <= nx) ->
  (A + 4 * n <= FR + 128 \/ FR + 136 <= A) ->
  cells DPSImg.psegsS M A 4 4 n tab -> cell DPSImg.psegsS M (FR + 128) 8 nx -> cell DPSImg.psegsS M nx 1 byte ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  code_bits c + code_bits (tab (ls_idx2 c (hold + byte * 2 ^ bits))) <= bits + 8 ->
  exists R', msteps DPSImg.psegsS (mkst R (zw dd_H2) M s6p_rom)
                (mkst R' (zw dd_C2) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ bits) /\ getr R' 9 = zw (bits + 8) /\ getr R' 22 = zw (bits + 8)
    /\ getr R' 21 = zw (have - 1) /\ getr R' 12 = zw (A + 4 * ls_idx2 c (hold + byte * 2 ^ bits))
    /\ getr R' 11 = zw (code_bits (tab (ls_idx2 c (hold + byte * 2 ^ bits))))
    /\ (forall q, reg_in q [9; 11; 12; 13; 18; 21; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR A n c hold bits have nx byte tab H2 H10 H24 H8 H25 H18 H9 H21 H20 HFR HFRa HA HAn Hbo Hh Hb Hix
    Hhv Hnx Hby DnF DtF TAB Cnx Cby WN Hcb.
  unfold dd_H2, dd_C2. symex_pc_lit.
  pose proof (code_bits_range c). pose proof (code_val_range c). pose proof (code_op_range c).
  assert (P40 : 2 ^ bits <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia).
  assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
  assert (Hh' : 0 <= hold + byte * 2 ^ bits < 2 ^ 64) by nia.
  pose proof (ls_idx2_nonneg c (hold + byte * 2 ^ bits)) as I1.
  set (h' := hold + byte * 2 ^ bits) in *.
  pose proof (code_bits_range (tab (ls_idx2 c h'))) as Rb2.
  assert (O15 : 0 <= Z.ones (code_bits c + code_op c) < 2 ^ 15).
  { unfold Z.ones. rewrite Z.shiftl_1_l. rewrite <- Z.sub_1_r.
    pose proof (Z.pow_le_mono_r 2 (code_bits c + code_op c) 15 ltac:(lia) ltac:(lia)).
    pose proof (Z.pow_pos_nonneg 2 (code_bits c + code_op c) ltac:(lia) ltac:(lia)). lia. }
  assert (Eix : ((zaluw ALU_SRL (Z.land h' (Z.ones (code_bits c + code_op c))) (code_bits c) + code_val c) * 2 ^ 32)
                  mod 2 ^ 64 / 2 ^ 30 = 4 * ls_idx2 c h') by (unfold ls_idx2; apply ls_idx2_core; lia).
  symex DPSImg.psegsS ddC2_C 40%nat [true; true] [RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat)]
    [(2, EVar 32%nat); (10, EVar 33%nat); (25, EVar 34%nat); (8, EVar 35%nat); (27, EVar 36%nat); (18, EVar 37%nat);
     (9, EVar 38%nat); (22, EVar 38%nat); (21, EVar 39%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16); (35%nat, 65536); (36%nat, 2^15); (37%nat, 2^40); (38%nat, 41);
     (39%nat, 2^31); (41%nat, 2^63); (42%nat, 256); (43%nat, 256)]
    NoRegions [FR; A; code_bits c; code_val c; Z.ones (code_bits c + code_op c); hold; bits; have; 0; nx; byte;
               code_bits (tab (ls_idx2 c h'))] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0xcac))) M s6p_rom) R' HR Hfr Hms.
  all: rewrite ?Sll, ?Eh in *.
  all: rewrite ?Eix in *.
  all: try side.
  all: try (ls2_side TAB).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DP2H" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as Q; rewrite Q; rewrite ?Sll, ?Eh; reflexivity|].
  split; [regv HR (9%bv : reg)|]. split; [regv HR (22%bv : reg)|]. split; [regv HR (21%bv : reg)|].
  split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; rewrite ?Sll, ?Eh; rewrite ?Eix; f_equal; repeat side_step;
          unfold ls_idx2 in *; lia|].
  split; [regv HR (11%bv : reg)|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

 
Lemma dd_pull2_miss : forall (M : word -> option byte) (R : bvmap 5 word) (FR A n c hold bits have nx byte : Z)
                             (tab : Z -> Z),
  getr R 2 = zw FR -> getr R 10 = zw A -> getr R 25 = zw (code_bits c) -> getr R 8 = zw (code_val c) ->
  getr R 27 = zw (Z.ones (code_bits c + code_op c)) -> getr R 18 = zw hold -> getr R 9 = zw bits ->
  getr R 22 = zw bits -> getr R 21 = zw have ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < A -> A + 4 * n < 2 ^ 63 ->
  code_bits c + code_op c <= 15 ->
  0 <= hold < 2 ^ bits -> code_bits c <= bits <= 40 -> ls_idx2 c (hold + byte * 2 ^ bits) < n ->
  0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 -> (nx + 1 <= FR + 128 \/ FR + 136 <= nx) ->
  (A + 4 * n <= FR + 128 \/ FR + 136 <= A) ->
  cells DPSImg.psegsS M A 4 4 n tab -> cell DPSImg.psegsS M (FR + 128) 8 nx -> cell DPSImg.psegsS M nx 1 byte ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  bits + 8 < code_bits c + code_bits (tab (ls_idx2 c (hold + byte * 2 ^ bits))) ->
  exists R', msteps DPSImg.psegsS (mkst R (zw dd_H2) M s6p_rom)
                (mkst R' (zw dd_H2) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ bits) /\ getr R' 9 = zw (bits + 8) /\ getr R' 22 = zw (bits + 8)
    /\ getr R' 21 = zw (have - 1) /\ getr R' 12 = zw (A + 4 * ls_idx2 c (hold + byte * 2 ^ bits))
    /\ getr R' 11 = zw (code_bits (tab (ls_idx2 c (hold + byte * 2 ^ bits))))
    /\ (forall q, reg_in q [9; 11; 12; 13; 18; 21; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR A n c hold bits have nx byte tab H2 H10 H24 H8 H25 H18 H9 H21 H20 HFR HFRa HA HAn Hbo Hh Hb Hix
    Hhv Hnx Hby DnF DtF TAB Cnx Cby WN Hcb.
  unfold dd_H2. symex_pc_lit.
  pose proof (code_bits_range c). pose proof (code_val_range c). pose proof (code_op_range c).
  assert (P40 : 2 ^ bits <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia).
  assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
  assert (Hh' : 0 <= hold + byte * 2 ^ bits < 2 ^ 64) by nia.
  pose proof (ls_idx2_nonneg c (hold + byte * 2 ^ bits)) as I1.
  set (h' := hold + byte * 2 ^ bits) in *.
  pose proof (code_bits_range (tab (ls_idx2 c h'))) as Rb2.
  assert (O15 : 0 <= Z.ones (code_bits c + code_op c) < 2 ^ 15).
  { unfold Z.ones. rewrite Z.shiftl_1_l. rewrite <- Z.sub_1_r.
    pose proof (Z.pow_le_mono_r 2 (code_bits c + code_op c) 15 ltac:(lia) ltac:(lia)).
    pose proof (Z.pow_pos_nonneg 2 (code_bits c + code_op c) ltac:(lia) ltac:(lia)). lia. }
  assert (Eix : ((zaluw ALU_SRL (Z.land h' (Z.ones (code_bits c + code_op c))) (code_bits c) + code_val c) * 2 ^ 32)
                  mod 2 ^ 64 / 2 ^ 30 = 4 * ls_idx2 c h') by (unfold ls_idx2; apply ls_idx2_core; lia).
  symex DPSImg.psegsS ddH2_C 40%nat [true; false] [RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat)]
    [(2, EVar 32%nat); (10, EVar 33%nat); (25, EVar 34%nat); (8, EVar 35%nat); (27, EVar 36%nat); (18, EVar 37%nat);
     (9, EVar 38%nat); (22, EVar 38%nat); (21, EVar 39%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16); (35%nat, 65536); (36%nat, 2^15); (37%nat, 2^40); (38%nat, 41);
     (39%nat, 2^31); (41%nat, 2^63); (42%nat, 256); (43%nat, 256)]
    NoRegions [FR; A; code_bits c; code_val c; Z.ones (code_bits c + code_op c); hold; bits; have; 0; nx; byte;
               code_bits (tab (ls_idx2 c h'))] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0xcac))) M s6p_rom) R' HR Hfr Hms.
  all: rewrite ?Sll, ?Eh in *.
  all: rewrite ?Eix in *.
  all: try side.
  all: try (ls2_side TAB).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DP2M" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as Q; rewrite Q; rewrite ?Sll, ?Eh; reflexivity|].
  split; [regv HR (9%bv : reg)|]. split; [regv HR (22%bv : reg)|]. split; [regv HR (21%bv : reg)|].
  split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; rewrite ?Sll, ?Eh; rewrite ?Eix; f_equal; repeat side_step;
          unfold ls_idx2 in *; lia|].
  split; [regv HR (11%bv : reg)|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

 
Lemma dd_call2 : forall (M : word -> option byte) (R : bvmap 5 word) (FR CP : Z),
  getr R 2 = zw FR -> getr R 21 = zw 0 -> getr R 23 = zw AddrPS.f_ib_in ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < CP < 2 ^ 63 -> cell DPSImg.psegsS M (FR + 120) 8 CP ->
  exists R', msteps DPSImg.psegsS (mkst R (zw dd_H2) M s6p_rom) (mkst R' (zw AddrPS.f_ib_in) M s6p_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (FR + 128) /\ getr R' 1 = zw dd_R2
    /\ (forall q, reg_in q [1; 10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR CP H2 H20 H22 HFR HFRa HCP C120.
  unfold dd_H2, dd_R2. symex_pc_lit.
  symex DPSImg.psegsS ddI2_C 10%nat [false] [RVal (EVar 33%nat)]
    [(2, EVar 32%nat); (21, ELit 0); (23, ELit AddrPS.f_ib_in)]
    [(32%nat, 2^63); (33%nat, 2^63)]
    NoRegions [FR; CP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0xcac))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DC2" G end.
  exists R'. split; [exact Hms|].
  split; [regv HR (10%bv : reg)|]. split; [regv HR (11%bv : reg)|].
  split; [symex_reg HR (1%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

 
Lemma dd_ret2_fail : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', msteps DPSImg.psegsS (mkst R (zw dd_R2) M s6p_rom) (mkst R' (zw (addr! (AddrPS.f_inflateBack + 0xf20))) M s6p_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros M R H10. unfold dd_R2. symex_pc_lit.
  symex DPSImg.psegsS ddF2_C 5%nat [true] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrPS.f_inflateBack + 0xcbc))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|]. intros q. apply Hfr. destruct q; reflexivity.
Qed.

Lemma dd_R2_ret : ret_ok (zw dd_R2).
Proof. unfold dd_R2, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity. Qed.



Lemma dd_end2 : forall (M : word -> option byte) (R : bvmap 5 word) (FR ZP OUT A n i cb hold bits : Z) (tab : Z -> Z),
  getr R 2 = zw FR -> getr R 12 = zw (A + 4 * i) -> getr R 11 = zw (code_bits (tab i)) ->
  getr R 25 = zw cb -> getr R 18 = zw hold -> getr R 22 = zw bits ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  0 <= ZP < 2 ^ 64 -> 0 < OUT < 2 ^ 63 -> 0 < A -> A + 4 * n < 2 ^ 63 -> 0 <= i < n ->
  cells DPSImg.psegsS M A 4 4 n tab -> 0 <= cb <= 15 -> 0 <= hold < 2 ^ 64 -> cb + code_bits (tab i) <= bits < 64 ->
  cell DPSImg.psegsS M (FR + 8) 8 ZP -> cell DPSImg.psegsS M (FR + 16) 8 OUT ->
  exists R', msteps DPSImg.psegsS (mkst R (zw dd_C2) M s6p_rom) (mkst R' (zw dd_T) M s6p_rom)
    /\ getr R' 18 = zw (hold / 2 ^ cb / 2 ^ code_bits (tab i)) /\ getr R' 22 = zw (bits - cb - code_bits (tab i))
    /\ getr R' 25 = zw (code_bits (tab i)) /\ getr R' 8 = zw (code_val (tab i)) /\ getr R' 13 = zw (code_op (tab i))
    /\ getr R' 10 = zw (Z.land (code_op (tab i)) 64) /\ getr R' 27 = zw ZP /\ getr R' 9 = zw OUT
    /\ (forall q, reg_in q [8; 9; 10; 13; 18; 22; 25; 27]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR ZP OUT A n i cb hold bits tab H2 H12 H11 H24 H18 H21 HFR HFRa HZP HCP HA HAn Hi TAB Hcb Hh Hb CZ CC.
  unfold dd_C2, dd_T. symex_pc_lit.
  pose proof (code_bits_range (tab i)). pose proof (code_val_range (tab i)). pose proof (code_op_range (tab i)).
  assert (P0 : 0 < 2 ^ cb) by (apply Z.pow_pos_nonneg; lia).
  assert (D : 0 <= hold / 2 ^ cb <= hold) by (split; [apply Z.div_pos; lia | apply Z.div_le_upper_bound; nia]).
  symex DPSImg.psegsS ddT_C 20%nat (@nil bool)
    [RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat)]
    [(2, EVar 32%nat); (12, EVar 33%nat); (11, EVar 34%nat); (25, EVar 35%nat); (18, EVar 36%nat); (22, EVar 37%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 256); (35%nat, 16); (36%nat, 2^64); (37%nat, 64);
     (38%nat, 256); (39%nat, 65536); (40%nat, 2^64); (41%nat, 2^63)]
    NoRegions [FR; A + 4 * i; code_bits (tab i); cb; hold; bits; code_op (tab i); code_val (tab i); ZP; OUT]
    NoVals F0 F0'
    (mkst R (zw (addr! (AddrPS.f_inflateBack + 0xccc))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: try (ls2_side TAB).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DEND2" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as Q; rewrite Q; f_equal; rewrite (zalu_srl_small hold cb) by lia;
          apply zalu_srl_small; lia|].
  split; [regv HR (22%bv : reg)|]. split; [regv HR (25%bv : reg)|]. split; [regv HR (8%bv : reg)|].
  split; [regv HR (13%bv : reg)|].
  split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; reflexivity|].
  split; [regv HR (27%bv : reg)|]. split; [regv HR (9%bv : reg)|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
