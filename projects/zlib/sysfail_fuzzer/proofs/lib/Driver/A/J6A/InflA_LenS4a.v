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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflA_LenS1a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import SymSplitF6a.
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
Local Ltac ls_side TAB :=
  rewrite ?Z.mod_small by lia;
  lazymatch goal with
  | |- exists bs, rdn _ _ (zw _) 1 = Some bs /\ bytes_le_to_Z bs = code_op _ =>
      apply (ctab_read_op s6a_segs _ _ _ _ _ _ TAB); lia
  | |- exists bs, rdn _ _ (zw _) 2 = Some bs /\ bytes_le_to_Z bs = code_val _ =>
      apply (ctab_read_val s6a_segs _ _ _ _ _ _ TAB); lia
  end.
Local Ltac regv HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q; first [reflexivity | f_equal; rewrite ?szwrap32_small, ?szwrap64_small by lia; lia].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.

Definition ials_J : Z := (addr! (AddrAS.f_inflate + 0x32d0)).    
Definition ials_E : Z := (addr! (AddrAS.f_inflate + 0x330c)).    
Definition ialsJ_C : cfg := CFG [] [] [] [ials_J] [].
Definition ialsE_C : cfg := CFG [] [] [] [ials_E] [].

Section Term.
  Variables (M : word -> option byte) (R : bvmap 5 word) (A n i np have : Z) (tab : Z -> Z).
  Variable RNG : footprint.
  Hypothesis H11 : getr R 11 = zw (A + 4 * i).
  Hypothesis H17 : getr R 17 = zw (code_bits (tab i)).
  Hypothesis H5 : getr R 5 = zw np.
  Hypothesis H6 : getr R 6 = zw have.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis HA : 0 < A.
  Hypothesis HAn : A + 4 * n <= 2 ^ 47.
  Hypothesis Hi : 0 <= i < n.
  Hypothesis Hnp : 0 <= np <= 2 ^ 47.
  Hypothesis Hhv : 0 <= have < 2 ^ 31.
  Hypothesis AmA : LayoutA.amem_rng A (4 * n).
  Hypothesis ZA : shz0 s6a_segs M A (4 * n).
  Hypothesis TAB : cells s6a_segs M A 4 4 n tab.
  Hypothesis RA : rng RNG A (4 * n).
  Hypothesis RAsh : rng RNG (A / 2 ^ 3 + 2147450880) ((A + 4 * n - 1) / 2 ^ 3 - A / 2 ^ 3 + 1).

   
  Lemma iadec_term : (code_op (tab i) = 0 \/ 16 <= code_op (tab i)) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ials_B) M s6a_rom) (mkst R' (zw ials_J) M s6a_rom)
      /\ getr R' 26 = zw np /\ getr R' 27 = zw have /\ getr R' 13 = zw (code_bits (tab i))
      /\ getr R' 7 = zw (code_val (tab i)) /\ getr R' 11 = zw (code_op (tab i))    
      /\ (forall q, reg_in q [7; 11; 12; 13; 26; 27]%bv = false -> getr R' q = getr R q).
  Proof using H11 H17 H5 H6 H25 HA HAn Hi Hnp Hhv AmA ZA TAB RA RAsh.
    intros Hop.
    pose proof (code_bits_range (tab i)). pose proof (code_val_range (tab i)). pose proof (code_op_range (tab i)).
    unfold SHB in H25.
    unfold ials_B, ials_J. symex_pc_lit.
    symF_open s6a_segs ialsJ_C 26%nat [true; true; true]
      [RVal (ELit 0); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat)]
      [(11, EVar 32%nat); (17, EVar 33%nat); (5, EVar 34%nat); (6, EVar 35%nat); (21, ELit 2147450880)]
      [(32%nat, 2^48); (33%nat, 256); (34%nat, 2^48); (35%nat, 2^31); (36%nat, 65536); (37%nat, 256)]
      NoRegions [A + 4 * i; code_bits (tab i); np; have; code_val (tab i); code_op (tab i)]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAS.f_inflate + 0x3124))) M s6a_rom) R' HR Hfr Hms.
    6: symF_ob_acc.
    5: symF_ob_sok.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_ob_sc.
    all: let n := numgoals in idtac "NG-LS4A-1" n.
    all: try (apply ls_opm1_term; lia).
    all: try sh_rd.
    all: try side.
    all: try (ls_side TAB).
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IADT" G end.
    exists R'. split; [hms Hms|].
    split; [regv HR (26%bv : reg)|]. split; [regv HR (27%bv : reg)|]. split; [regv HR (13%bv : reg)|].
    split; [regv HR (7%bv : reg)|]. split; [regv HR (11%bv : reg)|].
    fr_done Hfr.
  Qed.
End Term.

Section Join.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S hb hold bits val back0 : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H14 : getr R 14 = zw ((S + 7164) / 2 ^ 3 + 2147450880).
  Hypothesis H13 : getr R 13 = zw hb.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H15 : getr R 15 = zw bits.
  Hypothesis H7 : getr R 7 = zw val.    
  Hypothesis H28 : getr R 31 = zw (S + 108).
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hhb : 0 <= hb <= bits.
  Hypothesis Hb : bits < 64.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hval : 0 <= val < 65536.
  Hypothesis Hbk : 0 <= back0 <= 15.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 512 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis C248 : cell s6a_segs M (FA + 240) 8 (S + 7164).
  Hypothesis C504 : cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3).
  Hypothesis CB : cell s6a_segs M (S + 7164) 4 back0.
  Hypothesis W7148 : forall x : word, S + 7164 <= bv_unsigned x < S + 7168 -> M x <> None.
  Hypothesis W92 : forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M x <> None.
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Definition jn_mem : word -> option BvBase.byte :=
    wbytes (wbytes M (zw (S + 7164)) (Z_to_le_bytes 4 (back0 + hb))) (zw (S + 108)) (Z_to_le_bytes 4 val).

   
  Lemma iajoin : hb <= 15 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ials_J) M s6a_rom) (mkst R' (zw ials_E) jn_mem s6a_rom)
      /\ getr R' 20 = zw (hold / 2 ^ hb) /\ getr R' 19 = zw (bits - hb) /\ getr R' 16 = zw (S + 7164)
      /\ (forall q, reg_in q [12; 16; 19; 20]%bv = false -> getr R' q = getr R q).
  Proof using H9 H14 H13 H26 H15 H7 H28 H25 HFA HS Hhb Hb Hh Hval Hbk DSF AmS ZS C248 C504 CB W7148 W92 Rf Rs Rsh.
    intros Hhb15.
    assert (B92 : 0 <= (S + 108) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (B48 : 0 <= (S + 7164) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (C504' : cell s6a_segs M (FA + 488) 8 ((S + 108) / 2 ^ 3)) by (rewrite <- Z.shiftr_div_pow2 by lia; exact C504).
    unfold SHB in H25.
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF.
    unfold ials_J, ials_E, jn_mem. symex_pc_lit.
    symF_open s6a_segs ialsE_C 21%nat [true; true]
      [RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (14, EAdd (EVar 33%nat) (ELit 2147450880)); (13, EVar 34%nat); (20, EVar 35%nat);
       (15, EVar 36%nat); (7, EVar 37%nat); (31, EVar 38%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^57); (34%nat, 16); (35%nat, 2^64); (36%nat, 64); (37%nat, 65536); (38%nat, 2^48);
       (39%nat, 2^48); (40%nat, 16); (41%nat, 2^57)]
      NoRegions [FA; (S + 7164) / 2 ^ 3; hb; hold; bits; val; S + 108; S + 7164; back0; (S + 108) / 2 ^ 3]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAS.f_inflate + 0x32d0))) M s6a_rom) R' HR Hfr Hms.
    6: symF_ob_acc.
    5: symF_ob_sok.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_ob_sc.
    all: let n := numgoals in idtac "NG-LS4A-2" n.
    all: try sh_rd.
    all: try sh_sep.
    all: try sh_sep1.
    all: try side.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAJN" G end.
    exists R'. split; [hms Hms|].
    split; [symex_reg HR (20%bv : reg) as Q; rewrite Q; f_equal; apply zalu_srl_small; lia|].
    split; [symex_reg HR (19%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [regv HR (16%bv : reg)|].
    fr_done Hfr.
  Qed.
End Join.
End FXG.
