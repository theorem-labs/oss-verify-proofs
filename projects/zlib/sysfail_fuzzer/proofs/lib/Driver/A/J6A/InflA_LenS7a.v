(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InflateGarbBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6BP Require Import IbA_LenSp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6BP Require Import IbA_LenSym2p.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflA_LenS4a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflA_LenS6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import SymSplitF6a.
 
Local Ltac symF_untag := lazymatch goal with |- symF_todo _ ?G => change G; cbv beta iota; symex_cbn end.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.


Local Ltac acc_own :=
  lazymatch goal with
  | |- acc_in ?RNG (zw ?E, ?n) =>
      first
        [ match goal with
          | H : rng RNG ?lo ?len |- _ =>
              first [ constr_eq E lo | lazymatch E with lo + _ => idtac end ];
              eapply (rng_acc_litZ RNG lo len E n); [exact H | reflexivity | clear - H; lia | clear - H; lia]
          end
        | match goal with
          | H : rng RNG (?P / 2 ^ 3 + ?c) ?len |- _ =>
              lazymatch E with P / 2 ^ 3 + _ => idtac | (P + _) / 2 ^ 3 + _ => idtac end;
              eapply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len E n);
                [exact H | reflexivity | clear - H; lia | clear - H; Z.div_mod_to_equations; lia]
          end ]
  end.
Local Ltac symexF_acc_hook0 ::=
  first [ lazymatch goal with
          | |- acc_in _ (zw (shadow_of _), _) => rewrite ShadowSym.shadow_of_div; first [ acc_own | symexF_acc_div ]
          end
        | acc_own ].

Local Ltac lia_hd :=
  first [ lia
        | match goal with H : lhd ?P |- _ => let A := fresh in assert (A : P) by exact H; lia end
        | match goal with H1 : lhd ?P1, H2 : lhd ?P2 |- _ =>
            let A := fresh in let B := fresh in assert (A : P1) by exact H1; assert (B : P2) by exact H2; lia end ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia_hd ]
  end.
Local Ltac sh_sep1 :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450880 + 1 <= _ \/ _ =>
      replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia; sh_sep
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac sums_small :=
  repeat match goal with |- context [(?a + ?b) mod 2 ^ 64] => rewrite (Z.mod_small (a + b) (2 ^ 64)) by lia end.
Local Ltac idx2 :=
  sums_small; rewrite ?ls_idx2_pull by lia;
  try match goal with H : zalu ALU_SLL _ _ = _ |- _ => rewrite !H end;
  try match goal with H : ?a + ?b = ?b + ?a |- _ => rewrite !H end;
  unfold ls_idx2 in *; rewrite ?Z.mod_small by lia.


Local Ltac acc_idx :=
  lazymatch goal with
  | |- acc_in _ (zw ?E0, _) =>
      first [ lazymatch E0 with context [ls_idx2] => idtac end
            | lazymatch E0 with context [_ mod 2 ^ 64] => idtac end ];
      idx2;
      lazymatch goal with
      | |- acc_in ?RNG (zw ?E, ?n) =>
          match goal with
          | H : rng RNG ?lo ?len |- _ =>
              lazymatch E with lo + _ => idtac end;
              eapply (rng_acc_litZ RNG lo len E n);
                [ exact H | reflexivity | clear - H; lia
                | first [ clear - H; lia
                        | (repeat match goal with H' : _ \/ _ |- _ => clear H' end); lia ] ]
          end
      end
  end.
Local Ltac symexF_acc_hook0 ::=
  first [ acc_idx
        | lazymatch goal with
          | |- acc_in _ (zw (shadow_of _), _) => rewrite ShadowSym.shadow_of_div; first [ acc_own | symexF_acc_div ]
          end
        | acc_own ].
Local Ltac ls_side TAB :=
  idx2;
  lazymatch goal with
  | |- exists bs, rdn _ _ (zw _) 1 = Some bs /\ bytes_le_to_Z bs = code_bits _ =>
      apply (ctab_read_bits s6a_segs _ _ _ _ _ _ TAB); lia
  | |- exists bs, rdn _ _ (zw _) 1 = Some bs /\ bytes_le_to_Z bs = code_op _ =>
      apply (ctab_read_op s6a_segs _ _ _ _ _ _ TAB); lia
  | |- exists bs, rdn _ _ (zw _) 2 = Some bs /\ bytes_le_to_Z bs = code_val _ =>
      apply (ctab_read_val s6a_segs _ _ _ _ _ _ TAB); lia
  end.
Local Ltac regv HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q;
  first [reflexivity | idx2; f_equal; rewrite ?szwrap32_small, ?szwrap64_small, ?zalu_sll_small by nia; lia].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.

Definition ials_D2 : Z := (addr! (AddrAS.f_inflate + 0x49cc)).    
Definition ia2D_C : cfg := CFG [] [] [] [ials_D2] [].

 
Lemma ia2_dry : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word),
  getr R 27 = zw 0 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ials_H2) M s6a_rom) (mkst R' (zw ials_D2) M s6a_rom)
    /\ (forall q : reg, getr R' q = getr R q).
Proof.
  intros RNG M R H24. unfold ials_H2, ials_D2. symex_pc_lit.
  symF_open s6a_segs ia2D_C 10%nat [false] (@nil (option expr)) [(27, ELit 0)] (@nil (nat * Z)) NoRegions (@nil Z)
    NoVals F0 F0' RNG (mkst R (zw (addr! (AddrAS.f_inflate + 0x31c8))) M s6a_rom) R' HR Hfr Hms.
  6: symF_ob_acc.
  5: symF_ob_sok.
  4: symF_ob_fb.
  3: symF_ob_vb.
  2: symF_ob_pins.
  1: symF_ob_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IA2D" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  intros q. first [apply Hfr; reflexivity | exact (Hfr q)].
Qed.

Section Pull2.
  Variables (M : word -> option byte) (R : bvmap 5 word) (A n i hold bits have np byte sv P L : Z) (tab : Z -> Z).
  Variable RNG : footprint.
  

  Hypothesis H12 : getr R 12 = zw np.
  Hypothesis H19 : getr R 26 = zw np.
  Hypothesis H30 : getr R 30 = zw bits.
  Hypothesis H28 : getr R 28 = zw bits.
  Hypothesis H24 : getr R 27 = zw have.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H29 : getr R 29 = zw (Z.ones (code_bits (tab i) + code_op (tab i))).
  Hypothesis H17 : getr R 17 = zw (code_bits (tab i)).
  Hypothesis H7 : getr R 7 = zw (code_val (tab i)).
  Hypothesis H16 : getr R 16 = zw A.
  Hypothesis H22 : getr R 22 = zw sv.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis HA : 0 < A.
  Hypothesis HAn : A + 4 * n <= 2 ^ 47.
  Hypothesis Hop : 1 <= code_op (tab i) <= 15.
  Hypothesis Hbo : code_bits (tab i) + code_op (tab i) <= 15.
  Hypothesis Hh : 0 <= hold < 2 ^ bits.
  Hypothesis Hb : 0 <= bits <= 40.
  Hypothesis Hhv : 0 < have < 2 ^ 31.
  Hypothesis Hby : 0 <= byte < 256.
  Hypothesis Hsv : 0 <= sv < 2 ^ 64.
  Hypothesis Hix : ls_idx2 (tab i) (hold + byte * 2 ^ bits) < n.
  Hypothesis HP : 0 <= P.
  Hypothesis HL : 0 < L.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hx : P <= np < P + L.
  Hypothesis AmA : LayoutA.amem_rng A (4 * n).
  Hypothesis AmP : LayoutA.amem_rng P L.
  Hypothesis ZA : shz0 s6a_segs M A (4 * n).
  Hypothesis Zp : shz s6a_segs M P L.
  Hypothesis Cby : cell s6a_segs M np 1 byte.
  Hypothesis TAB : cells s6a_segs M A 4 4 n tab.
  Hypothesis RA : rng RNG A (4 * n).
  Hypothesis RAsh : rng RNG (A / 2 ^ 3 + 2147450880) ((A + 4 * n - 1) / 2 ^ 3 - A / 2 ^ 3 + 1).
  Hypothesis Rp : rng RNG P L.
  Hypothesis Rpsh : rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).

  Local Ltac pre :=
    pose proof (code_bits_range (tab i)); pose proof (code_val_range (tab i)); pose proof (code_op_range (tab i));
    pose proof (ls_idx2_nonneg (tab i) (hold + byte * 2 ^ bits)) as I0;
    pose proof (ls_ones_range15 (code_bits (tab i) + code_op (tab i)) ltac:(lia)) as O15;
    pose proof (code_bits_range (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits)))) as Rb2;
    assert (P40 : 2 ^ bits <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia);
    assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia);
    assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia);
    assert (Hh2 : 0 <= hold + byte * 2 ^ bits < 2 ^ 64) by nia;
    assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia;
    pose proof (shadow_of_range np ltac:(lia)) as Rx; rewrite shadow_of_div in Rx;
    unfold SHB in H25, Rx;
    unfold ials_H2; symex_pc_lit.

  Lemma ia2_pull : forall hit : bool,
    (if hit then code_bits (tab i) + code_bits (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits))) <= bits + 8
     else bits + 8 < code_bits (tab i) + code_bits (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits)))) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ials_H2) M s6a_rom)
                  (mkst R' (zw (if hit then ials_C2 else ials_H2)) M s6a_rom)
      /\ getr R' 20 = zw (hold + byte * 2 ^ bits) /\ getr R' 26 = zw (np + 1) /\ getr R' 12 = zw (np + 1)
      /\ getr R' 30 = zw (bits + 8) /\ getr R' 28 = zw (bits + 8) /\ getr R' 27 = zw (have - 1)
      /\ getr R' 11 = zw (A + 4 * ls_idx2 (tab i) (hold + byte * 2 ^ bits))
      /\ getr R' 13 = zw (code_bits (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits))))
      /\ getr R' 22 = zw sv
       
      /\ (forall q, reg_in q [11; 12; 13; 19; 20; 26; 27; 28; 30; 31]%bv = false -> getr R' q = getr R q).
  Proof using H12 H19 H30 H28 H24 H26 H29 H17 H7 H16 H22 H25 HA HAn Hop Hbo Hh Hb Hhv Hby Hsv Hix HP HL HPL Hx
              AmA AmP ZA Zp Cby TAB RA RAsh Rp Rpsh.
    intros hit Ht. pre. unfold ials_C2.
    destruct (sh_byte s6a_segs M P L np Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - destruct hit.
       
      2: symF_open s6a_segs ialsL_C 60%nat [true; false; false; true]
            [RVal (ELit 0); RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat)]
            [(12, EVar 32%nat); (26, EVar 32%nat); (30, EVar 33%nat); (28, EVar 33%nat); (27, EVar 34%nat);
             (20, EVar 35%nat); (29, EVar 36%nat); (17, EVar 37%nat); (7, EVar 38%nat); (16, EVar 39%nat);
             (22, EVar 40%nat); (21, ELit 2147450880)]
            [(32%nat, 2^47); (33%nat, 41); (34%nat, 2^31); (35%nat, 2^40); (36%nat, 2^15); (37%nat, 16);
             (38%nat, 65536); (39%nat, 2^47); (40%nat, 2^64); (42%nat, 256); (43%nat, 256)]
            NoRegions [np; bits; have; hold; Z.ones (code_bits (tab i) + code_op (tab i)); code_bits (tab i);
                       code_val (tab i); A; sv; 0; byte; code_bits (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits)))]
            NoVals F0 F0' RNG
            (mkst R (zw (addr! (AddrAS.f_inflate + 0x31c8))) M s6a_rom) R' HR Hfr Hms.
      7: symF_cut_acc.
       
      10: symF_untag.
      9: symF_untag.
      8: symF_go.
      7: symF_go.
      6: symF_cut_sok.
       
      9: symF_go.
      8: symF_go.
      7: symF_go.
      6: symF_go.
      5: symF_ob_fb.
      4: symF_ob_vb.
      3: symF_ob_pins.
      2: symF_ob_sc.
      1: symF_open s6a_segs ialsL_C 60%nat [true; false; false; false]
            [RVal (ELit 0); RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat)]
            [(12, EVar 32%nat); (26, EVar 32%nat); (30, EVar 33%nat); (28, EVar 33%nat); (27, EVar 34%nat);
             (20, EVar 35%nat); (29, EVar 36%nat); (17, EVar 37%nat); (7, EVar 38%nat); (16, EVar 39%nat);
             (22, EVar 40%nat); (21, ELit 2147450880)]
            [(32%nat, 2^47); (33%nat, 41); (34%nat, 2^31); (35%nat, 2^40); (36%nat, 2^15); (37%nat, 16);
             (38%nat, 65536); (39%nat, 2^47); (40%nat, 2^64); (42%nat, 256); (43%nat, 256)]
            NoRegions [np; bits; have; hold; Z.ones (code_bits (tab i) + code_op (tab i)); code_bits (tab i);
                       code_val (tab i); A; sv; 0; byte; code_bits (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits)))]
            NoVals F0 F0' RNG
            (mkst R (zw (addr! (AddrAS.f_inflate + 0x31c8))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
       
      9: symF_untag.
      8: symF_go.
      7: symF_go.
      6: symF_go.
      5: symF_cut_sok.
       
      8: symF_go.
      7: symF_go.
      6: symF_go.
      5: symF_go.
      4: symF_ob_fb.
      3: symF_ob_vb.
      2: symF_ob_pins.
      1: symF_ob_sc.
       
      14: (try exact Rk; try idx2; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      13: (try exact Rk; try idx2; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      12: (try exact Rk; try idx2; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      11: (try exact Rk; try idx2; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      10: (try exact Rk; try idx2; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      9: (try exact Rk; try idx2; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      8: (try exact Rk; try idx2; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      7: (try exact Rk; try idx2; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      6: (try exact Rk; try idx2; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      5: (try exact Rk; try idx2; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      4: (try exact Rk; try idx2; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      3: (try exact Rk; try idx2; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      2: (try exact Rk; try idx2; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      1: (try exact Rk; try idx2; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IA2P0" G end.
      all: exists R'; split; [hms Hms|];
           (split; [regv HR (20%bv : reg)|]); (split; [regv HR (26%bv : reg)|]); (split; [regv HR (12%bv : reg)|]);
           (split; [regv HR (30%bv : reg)|]); (split; [regv HR (28%bv : reg)|]); (split; [regv HR (27%bv : reg)|]);
           (split; [regv HR (11%bv : reg)|]); (split; [regv HR (13%bv : reg)|]); (split; [regv HR (22%bv : reg)|]);
           fr_done Hfr.
    - pose proof (addr_slow1 np k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      destruct hit.
       
      2: symF_open s6a_segs ialsL_C 60%nat [true; true; true; false; true]
            [RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat)]
            [(12, EVar 32%nat); (26, EVar 32%nat); (30, EVar 33%nat); (28, EVar 33%nat); (27, EVar 34%nat);
             (20, EVar 35%nat); (29, EVar 36%nat); (17, EVar 37%nat); (7, EVar 38%nat); (16, EVar 39%nat);
             (22, EVar 40%nat); (21, ELit 2147450880)]
            [(32%nat, 2^47); (33%nat, 41); (34%nat, 2^31); (35%nat, 2^40); (36%nat, 2^15); (37%nat, 16);
             (38%nat, 65536); (39%nat, 2^47); (40%nat, 2^64); (41%nat, 8); (42%nat, 256); (43%nat, 256)]
            NoRegions [np; bits; have; hold; Z.ones (code_bits (tab i) + code_op (tab i)); code_bits (tab i);
                       code_val (tab i); A; sv; k; byte; code_bits (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits)))]
            NoVals F0 F0' RNG
            (mkst R (zw (addr! (AddrAS.f_inflate + 0x31c8))) M s6a_rom) R' HR Hfr Hms.
      7: symF_cut_acc.
       
      10: symF_untag.
      9: symF_go.
      8: symF_go.
      7: symF_go.
      6: symF_cut_sok.
       
      9: symF_go.
      8: symF_go.
      7: symF_go.
      6: symF_go.
      5: symF_ob_fb.
      4: symF_ob_vb.
      3: symF_ob_pins.
      2: symF_ob_sc.
      1: symF_open s6a_segs ialsL_C 60%nat [true; true; true; false; false]
            [RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat)]
            [(12, EVar 32%nat); (26, EVar 32%nat); (30, EVar 33%nat); (28, EVar 33%nat); (27, EVar 34%nat);
             (20, EVar 35%nat); (29, EVar 36%nat); (17, EVar 37%nat); (7, EVar 38%nat); (16, EVar 39%nat);
             (22, EVar 40%nat); (21, ELit 2147450880)]
            [(32%nat, 2^47); (33%nat, 41); (34%nat, 2^31); (35%nat, 2^40); (36%nat, 2^15); (37%nat, 16);
             (38%nat, 65536); (39%nat, 2^47); (40%nat, 2^64); (41%nat, 8); (42%nat, 256); (43%nat, 256)]
            NoRegions [np; bits; have; hold; Z.ones (code_bits (tab i) + code_op (tab i)); code_bits (tab i);
                       code_val (tab i); A; sv; k; byte; code_bits (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits)))]
            NoVals F0 F0' RNG
            (mkst R (zw (addr! (AddrAS.f_inflate + 0x31c8))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
       
      9: symF_untag.
      8: symF_go.
      7: symF_go.
      6: symF_go.
      5: symF_cut_sok.
       
      8: symF_go.
      7: symF_go.
      6: symF_go.
      5: symF_go.
      4: symF_ob_fb.
      3: symF_ob_vb.
      2: symF_ob_pins.
      1: symF_ob_sc.
       
      14: (try exact Rk; try idx2; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      13: (try exact Rk; try idx2; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      12: (try exact Rk; try idx2; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      11: (try exact Rk; try idx2; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      10: (try exact Rk; try idx2; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      9: (try exact Rk; try idx2; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      8: (try exact Rk; try idx2; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      7: (try exact Rk; try idx2; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      6: (try exact Rk; try idx2; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      5: (try exact Rk; try idx2; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      4: (try exact Rk; try idx2; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      3: (try exact Rk; try idx2; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      2: (try exact Rk; try idx2; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      1: (try exact Rk; try idx2; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx2; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IA2P1" G end.
      all: exists R'; split; [hms Hms|];
           (split; [regv HR (20%bv : reg)|]); (split; [regv HR (26%bv : reg)|]); (split; [regv HR (12%bv : reg)|]);
           (split; [regv HR (30%bv : reg)|]); (split; [regv HR (28%bv : reg)|]); (split; [regv HR (27%bv : reg)|]);
           (split; [regv HR (11%bv : reg)|]); (split; [regv HR (13%bv : reg)|]); (split; [regv HR (22%bv : reg)|]);
           fr_done Hfr.
  Qed.
End Pull2.
End FXG.
