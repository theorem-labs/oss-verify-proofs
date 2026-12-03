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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6BP Require Import IbA_LenSp. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require InflDec6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflA_LenS1a.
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

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].

 
Definition iapD_C : cfg := CFG [] [] [] [addr! (AddrAS.f_inflate + 0x4948)] [].

 
Lemma iapull_dry : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word),
  getr R 6 = zw 0 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ials_H) M s6a_rom)
                (mkst R' (zw (addr! (AddrAS.f_inflate + 0x4948))) M s6a_rom)
    /\ (forall q : reg, getr R' q = getr R q).
Proof.
  intros RNG M R H6. unfold ials_H. symex_pc_lit.
  symF_open s6a_segs iapD_C 10%nat [false] (@nil (option expr)) [(6, ELit 0)] (@nil (nat * Z)) NoRegions (@nil Z)
    NoVals F0 F0' RNG (mkst R (zw (addr! (AddrAS.f_inflate + 0x3088))) M s6a_rom) R' HR Hfr Hms.
  6: symF_ob_acc.
  5: symF_ob_sok.
  4: symF_ob_fb.
  3: symF_ob_vb.
  2: symF_ob_pins.
  1: symF_ob_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAPD" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  intros q. first [apply Hfr; reflexivity | exact (Hfr q)].
Qed.

 
Lemma ia_mask_ones : forall lb, 1 <= lb <= 15 -> zw (Z.lxor (zaluw ALU_SLL (-1) lb) (-1)) = zw (Z.ones lb).
Proof.
  intros lb H.
  assert (E : lb = 1 \/ lb = 2 \/ lb = 3 \/ lb = 4 \/ lb = 5 \/ lb = 6 \/ lb = 7 \/ lb = 8 \/ lb = 9 \/ lb = 10
              \/ lb = 11 \/ lb = 12 \/ lb = 13 \/ lb = 14 \/ lb = 15) by lia.
  destruct E as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]]]]]; subst lb; apply bv_eq; vm_compute; reflexivity.
Qed.

 
Local Ltac idx := rewrite ?InflDec6.idx1_exec by lia; rewrite ?zalu_sll_small by lia; rewrite ?Z.mod_small by lia.


Local Ltac acc_idx :=
  lazymatch goal with
  | |- acc_in _ (zw _, _) =>
      idx;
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
  idx;
  lazymatch goal with
  | |- exists bs, rdn _ _ (zw _) 1 = Some bs /\ bytes_le_to_Z bs = code_bits _ =>
      apply (ctab_read_bits s6a_segs _ _ _ _ _ _ TAB); lia
  end.
Local Ltac regv HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q; first [reflexivity | idx; f_equal; rewrite ?szwrap32_small, ?szwrap64_small by lia; lia].

Definition iapG_C : cfg := CFG [] [] [] [ials_H] [].

Section Step.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S A n hold b lb p h byte : Z) (tab : Z -> Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H6 : getr R 6 = zw h.
  Hypothesis H5 : getr R 5 = zw p.
  Hypothesis H12 : getr R 12 = zw p.
  Hypothesis H28 : getr R 28 = zw b.    
  Hypothesis H15 : getr R 15 = zw b.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H7 : getr R 7 = zw (Z.ones lb).    
  Hypothesis H16 : getr R 16 = zw A.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HA : 0 < A.
  Hypothesis HAn : A + 4 * n <= 2 ^ 47.
  Hypothesis Hh : 0 <= hold < 2 ^ b.
  Hypothesis Hb : 0 <= b <= 48.
  Hypothesis Hlb : 1 <= lb <= 15.
  Hypothesis Hp : 0 < p < 2 ^ 47.
  Hypothesis Hhv : 1 <= h < 2 ^ 31.
  Hypothesis Hby : 0 <= byte < 256.
  Hypothesis Hix : BITSv (hold + byte * 2 ^ b) lb < n.
  Hypothesis AmA : LayoutA.amem_rng A (4 * n).
  Hypothesis ZA : shz0 s6a_segs M A (4 * n).
  Hypothesis TAB : cells s6a_segs M A 4 4 n tab.
  Hypothesis Shp : cell s6a_segs M (shadow_of p) 1 0.
  Hypothesis Cp : cell s6a_segs M p 1 byte.
  Hypothesis C440 : cell s6a_segs M (FA + 456) 8 (S + 28).
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rp : rng RNG p 1.
  Hypothesis Rpsh : rng RNG (p / 2 ^ 3 + 2147450880) 1.
  Hypothesis RA : rng RNG A (4 * n).
  Hypothesis RAsh : rng RNG (A / 2 ^ 3 + 2147450880) ((A + 4 * n - 1) / 2 ^ 3 - A / 2 ^ 3 + 1).

  Local Ltac pre :=
    pose proof (BITSv_bound (hold + byte * 2 ^ b) lb ltac:(lia)) as Bi;
    pose proof (code_bits_range (tab (BITSv (hold + byte * 2 ^ b) lb))) as Rb;
    assert (Hb2 : 2 ^ b <= 2 ^ 48) by (apply Z.pow_le_mono_r; lia);
    assert (Hh' : 0 <= hold + byte * 2 ^ b < 2 ^ 56) by nia;
    assert (Hbb : 0 <= byte * 2 ^ b < 2 ^ 64) by nia;
    assert (Bm : 0 <= Z.ones lb < 2 ^ 16)
      by (rewrite Z.ones_equiv; assert (2 ^ lb <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia);
          assert (0 < 2 ^ lb) by (apply Z.pow_pos_nonneg; lia); lia);
    assert (BP : 0 <= p / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    unfold SHB in H25; unfold ials_H; symex_pc_lit.

   
  

  Lemma iapull_go0 : b + 8 < code_bits (tab (BITSv (hold + byte * 2 ^ b) lb)) ->
    cell s6a_segs M (FA + 464) 8 (S + 108) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ials_H) M s6a_rom) (mkst R' (zw ials_H) M s6a_rom)
      /\ getr R' 20 = zw (hold + byte * 2 ^ b) /\ getr R' 5 = zw (p + 1) /\ getr R' 12 = zw (p + 1)
      /\ getr R' 6 = zw (h - 1) /\ getr R' 28 = zw (b + 8) /\ getr R' 15 = zw (b + 8)
      /\ getr R' 11 = zw (A + 4 * BITSv (hold + byte * 2 ^ b) lb)
      /\ getr R' 17 = zw (code_bits (tab (BITSv (hold + byte * 2 ^ b) lb))) /\ getr R' 31 = zw (S + 108)
      /\ (forall q, reg_in q [5; 6; 11; 12; 13; 15; 17; 20; 31; 28]%bv = false -> getr R' q = getr R q).
  Proof using H9 H6 H5 H12 H28 H15 H26 H7 H16 H25 HFA HS HA HAn Hh Hb Hlb Hp Hhv Hby Hix AmA ZA TAB Shp Cp C440
              Rf Rp Rpsh RA RAsh.
    intros Hgo C472. pre.
    symF_open s6a_segs iapG_C 40%nat [true; false; false; true]
      [RVal (ELit 0); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat)]
      [(9, EVar 32%nat); (6, EVar 33%nat); (5, EVar 34%nat); (12, EVar 34%nat); (28, EVar 35%nat); (15, EVar 35%nat);
       (20, EVar 36%nat); (7, EVar 37%nat); (16, EVar 38%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^31); (34%nat, 2^47); (35%nat, 49); (36%nat, 2^48); (37%nat, 2^64);
       (38%nat, 2^47); (39%nat, 256); (40%nat, 256); (41%nat, 2^60)]
      NoRegions [FA; h; p; b; hold; Z.ones lb; A; byte;
                 code_bits (tab (BITSv (hold + byte * 2 ^ b) lb)); S + 108]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAS.f_inflate + 0x3088))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
     
    10: symF_go.
    9: symF_untag.
    8: symF_go.
    7: symF_go.
    6: symF_go.
    5: symF_ob_sok.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_ob_sc.
     
    8: (try idx; try sh_rd; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try (rewrite <- ShadowSym.shadow_of_div; apply (ShadowSym.cell1_rd s6a_segs); [exact Shp | lia])).
    7: (try idx; try sh_rd; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try (rewrite <- ShadowSym.shadow_of_div; apply (ShadowSym.cell1_rd s6a_segs); [exact Shp | lia])).
    6: (try idx; try sh_rd; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try (rewrite <- ShadowSym.shadow_of_div; apply (ShadowSym.cell1_rd s6a_segs); [exact Shp | lia])).
    5: (try idx; try sh_rd; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try (rewrite <- ShadowSym.shadow_of_div; apply (ShadowSym.cell1_rd s6a_segs); [exact Shp | lia])).
    4: (try idx; try sh_rd; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try (rewrite <- ShadowSym.shadow_of_div; apply (ShadowSym.cell1_rd s6a_segs); [exact Shp | lia])).
    3: (try idx; try sh_rd; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try (rewrite <- ShadowSym.shadow_of_div; apply (ShadowSym.cell1_rd s6a_segs); [exact Shp | lia])).
    2: (try idx; try sh_rd; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try (rewrite <- ShadowSym.shadow_of_div; apply (ShadowSym.cell1_rd s6a_segs); [exact Shp | lia])).
    1: (try idx; try sh_rd; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try (rewrite <- ShadowSym.shadow_of_div; apply (ShadowSym.cell1_rd s6a_segs); [exact Shp | lia])).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAPG" G end.
    exists R'. split; [symex_pc_lit; lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms
                                                          | |- _ => idtac "HMS-IAPG" T; fail end end|].
    split; [regv HR (20%bv : reg)|]. split; [regv HR (5%bv : reg)|]. split; [regv HR (12%bv : reg)|].
    split; [regv HR (6%bv : reg)|]. split; [regv HR (28%bv : reg)|]. split; [regv HR (15%bv : reg)|].
    split; [regv HR (11%bv : reg)|]. split; [regv HR (17%bv : reg)|]. split; [regv HR (31%bv : reg)|].
    fr_done Hfr.
  Qed.

   
  Lemma iapull_out0 : code_bits (tab (BITSv (hold + byte * 2 ^ b) lb)) <= b + 8 ->
    cell s6a_segs M (FA + 464) 8 (S + 108) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ials_H) M s6a_rom) (mkst R' (zw ials_B) M s6a_rom)
      /\ getr R' 20 = zw (hold + byte * 2 ^ b) /\ getr R' 5 = zw (p + 1) /\ getr R' 12 = zw (p + 1)
      /\ getr R' 6 = zw (h - 1) /\ getr R' 31 = zw (S + 108) /\ getr R' 15 = zw (b + 8)
      /\ getr R' 11 = zw (A + 4 * BITSv (hold + byte * 2 ^ b) lb)
      /\ getr R' 17 = zw (code_bits (tab (BITSv (hold + byte * 2 ^ b) lb))) /\ getr R' 28 = zw (S + 28)
      /\ (forall q, reg_in q [5; 6; 11; 12; 13; 15; 17; 20; 31; 28]%bv = false -> getr R' q = getr R q).
  Proof using H9 H6 H5 H12 H28 H15 H26 H7 H16 H25 HFA HS HA HAn Hh Hb Hlb Hp Hhv Hby Hix AmA ZA TAB Shp Cp C440
              Rf Rp Rpsh RA RAsh.
    intros Hout C472. pre. unfold ials_B.
     
    symF_open s6a_segs ialsB_C 40%nat [true; false; false; false]
      [RVal (ELit 0); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 42%nat); RVal (EVar 41%nat)]
      [(9, EVar 32%nat); (6, EVar 33%nat); (5, EVar 34%nat); (12, EVar 34%nat); (28, EVar 35%nat); (15, EVar 35%nat);
       (20, EVar 36%nat); (7, EVar 37%nat); (16, EVar 38%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^31); (34%nat, 2^47); (35%nat, 49); (36%nat, 2^48); (37%nat, 2^16);
       (38%nat, 2^47); (39%nat, 256); (40%nat, 256); (41%nat, 2^60); (42%nat, 2^60)]
      NoRegions [FA; h; p; b; hold; Z.ones lb; A; byte;
                 code_bits (tab (BITSv (hold + byte * 2 ^ b) lb)); S + 28; S + 108]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAS.f_inflate + 0x3088))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
     
    10-11: symF_go.
    9: symF_go.
    8: symF_go.
    6-7: symF_go.
    5: symF_ob_sok.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_ob_sc.
     
    8: (try idx; try sh_rd; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try (rewrite <- ShadowSym.shadow_of_div; apply (ShadowSym.cell1_rd s6a_segs); [exact Shp | lia])).
    7: (try idx; try sh_rd; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try (rewrite <- ShadowSym.shadow_of_div; apply (ShadowSym.cell1_rd s6a_segs); [exact Shp | lia])).
    6: (try idx; try sh_rd; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try (rewrite <- ShadowSym.shadow_of_div; apply (ShadowSym.cell1_rd s6a_segs); [exact Shp | lia])).
    5: (try idx; try sh_rd; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try (rewrite <- ShadowSym.shadow_of_div; apply (ShadowSym.cell1_rd s6a_segs); [exact Shp | lia])).
    4: (try idx; try sh_rd; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try (rewrite <- ShadowSym.shadow_of_div; apply (ShadowSym.cell1_rd s6a_segs); [exact Shp | lia])).
    3: (try idx; try sh_rd; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try (rewrite <- ShadowSym.shadow_of_div; apply (ShadowSym.cell1_rd s6a_segs); [exact Shp | lia])).
    2: (try idx; try sh_rd; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try (rewrite <- ShadowSym.shadow_of_div; apply (ShadowSym.cell1_rd s6a_segs); [exact Shp | lia])).
    1: (try idx; try sh_rd; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try (rewrite <- ShadowSym.shadow_of_div; apply (ShadowSym.cell1_rd s6a_segs); [exact Shp | lia])).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAPO" G end.
    exists R'. split; [symex_pc_lit; lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms
                                                          | |- _ => idtac "HMS-IAPO" T; fail end end|].
    split; [regv HR (20%bv : reg)|]. split; [regv HR (5%bv : reg)|]. split; [regv HR (12%bv : reg)|].
    split; [regv HR (6%bv : reg)|]. split; [regv HR (31%bv : reg)|]. split; [regv HR (15%bv : reg)|].
    split; [regv HR (11%bv : reg)|]. split; [regv HR (17%bv : reg)|]. split; [regv HR (28%bv : reg)|].
    fr_done Hfr.
  Qed.
End Step.



Section StepK.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S A n hold b lb p h byte k : Z) (tab : Z -> Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H6 : getr R 6 = zw h.
  Hypothesis H5 : getr R 5 = zw p.
  Hypothesis H12 : getr R 12 = zw p.
  Hypothesis H28 : getr R 28 = zw b.    
  Hypothesis H15 : getr R 15 = zw b.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H7 : getr R 7 = zw (Z.ones lb).    
  Hypothesis H16 : getr R 16 = zw A.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HA : 0 < A.
  Hypothesis HAn : A + 4 * n <= 2 ^ 47.
  Hypothesis Hh : 0 <= hold < 2 ^ b.
  Hypothesis Hb : 0 <= b <= 48.
  Hypothesis Hlb : 1 <= lb <= 15.
  Hypothesis Hp : 0 < p < 2 ^ 47.
  Hypothesis Hhv : 1 <= h < 2 ^ 31.
  Hypothesis Hby : 0 <= byte < 256.
  Hypothesis Hk : 1 <= k <= 7.
  Hypothesis Hok : Z.land p 7 < k.
  Hypothesis Hix : BITSv (hold + byte * 2 ^ b) lb < n.
  Hypothesis AmA : LayoutA.amem_rng A (4 * n).
  Hypothesis ZA : shz0 s6a_segs M A (4 * n).
  Hypothesis TAB : cells s6a_segs M A 4 4 n tab.
  Hypothesis Shp : cell s6a_segs M (shadow_of p) 1 k.
  Hypothesis Cp : cell s6a_segs M p 1 byte.
  Hypothesis C440 : cell s6a_segs M (FA + 456) 8 (S + 28).
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rp : rng RNG p 1.
  Hypothesis Rpsh : rng RNG (p / 2 ^ 3 + 2147450880) 1.
  Hypothesis RA : rng RNG A (4 * n).
  Hypothesis RAsh : rng RNG (A / 2 ^ 3 + 2147450880) ((A + 4 * n - 1) / 2 ^ 3 - A / 2 ^ 3 + 1).

  Local Ltac pre :=
    pose proof (BITSv_bound (hold + byte * 2 ^ b) lb ltac:(lia)) as Bi;
    pose proof (code_bits_range (tab (BITSv (hold + byte * 2 ^ b) lb))) as Rb;
    assert (Hb2 : 2 ^ b <= 2 ^ 48) by (apply Z.pow_le_mono_r; lia);
    assert (Hh' : 0 <= hold + byte * 2 ^ b < 2 ^ 56) by nia;
    assert (Hbb : 0 <= byte * 2 ^ b < 2 ^ 64) by nia;
    assert (Bm : 0 <= Z.ones lb < 2 ^ 16)
      by (rewrite Z.ones_equiv; assert (2 ^ lb <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia);
          assert (0 < 2 ^ lb) by (apply Z.pow_pos_nonneg; lia); lia);
    assert (BP : 0 <= p / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (BL : 0 <= Z.land p 7 <= 7) by (rewrite ShadowSym.land7_mod by lia; pose proof (Z.mod_pos_bound p 8 ltac:(lia)); lia); assert (Hok' : p mod 2 ^ 3 < k) by (change (2 ^ 3) with 8; rewrite <- ShadowSym.land7_mod by lia; exact Hok);
    unfold SHB in H25; unfold ials_H; symex_pc_lit.

   
  Lemma iapull_gok : b + 8 < code_bits (tab (BITSv (hold + byte * 2 ^ b) lb)) ->
    cell s6a_segs M (FA + 464) 8 (S + 108) ->    
    exists R', mstepsF s6a_segs RNG (mkst R (zw ials_H) M s6a_rom) (mkst R' (zw ials_H) M s6a_rom)
      /\ getr R' 20 = zw (hold + byte * 2 ^ b) /\ getr R' 5 = zw (p + 1) /\ getr R' 12 = zw (p + 1)
      /\ getr R' 6 = zw (h - 1) /\ getr R' 28 = zw (b + 8) /\ getr R' 15 = zw (b + 8)
      /\ getr R' 11 = zw (A + 4 * BITSv (hold + byte * 2 ^ b) lb)
      /\ getr R' 17 = zw (code_bits (tab (BITSv (hold + byte * 2 ^ b) lb))) /\ getr R' 31 = zw (S + 108)
      /\ (forall q, reg_in q [5; 6; 11; 12; 13; 15; 17; 20; 31; 28]%bv = false -> getr R' q = getr R q).
  Proof using H9 H6 H5 H12 H28 H15 H26 H7 H16 H25 HFA HS HA HAn Hh Hb Hlb Hp Hhv Hby Hk Hok Hix AmA ZA TAB Shp Cp
              C440 Rf Rp Rpsh RA RAsh.
    intros Hgo C472. pre.
    symF_open s6a_segs iapG_C 40%nat [true; true; true; false; true]
      [RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (ELit 0); RVal (EVar 41%nat); RVal (EVar 42%nat)]
      [(9, EVar 32%nat); (6, EVar 33%nat); (5, EVar 34%nat); (12, EVar 34%nat); (28, EVar 35%nat); (15, EVar 35%nat);
       (20, EVar 36%nat); (7, EVar 37%nat); (16, EVar 38%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^31); (34%nat, 2^47); (35%nat, 49); (36%nat, 2^48); (37%nat, 2^16);
       (38%nat, 2^47); (39%nat, 8); (40%nat, 256); (41%nat, 256); (42%nat, 2^60)]
      NoRegions [FA; h; p; b; hold; Z.ones lb; A; k; byte;
                 code_bits (tab (BITSv (hold + byte * 2 ^ b) lb)); S + 108]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAS.f_inflate + 0x3088))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
     
    10: symF_go.
    9: symF_go.
    8: symF_go.
    7: symF_go.
    6: symF_go.
    5: symF_ob_sok.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_ob_sc.
     
    8: (try idx; try sh_rd; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try (rewrite <- ShadowSym.shadow_of_div; apply (ShadowSym.cell1_rd s6a_segs); [exact Shp | lia])).
    7: (try idx; try sh_rd; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try (rewrite <- ShadowSym.shadow_of_div; apply (ShadowSym.cell1_rd s6a_segs); [exact Shp | lia])).
    6: (try idx; try sh_rd; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try (rewrite <- ShadowSym.shadow_of_div; apply (ShadowSym.cell1_rd s6a_segs); [exact Shp | lia])).
    5: (try idx; try sh_rd; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try (rewrite <- ShadowSym.shadow_of_div; apply (ShadowSym.cell1_rd s6a_segs); [exact Shp | lia])).
    4: (try idx; try sh_rd; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try (rewrite <- ShadowSym.shadow_of_div; apply (ShadowSym.cell1_rd s6a_segs); [exact Shp | lia])).
    3: (try idx; try sh_rd; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try (rewrite <- ShadowSym.shadow_of_div; apply (ShadowSym.cell1_rd s6a_segs); [exact Shp | lia])).
    2: (try idx; try sh_rd; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try (rewrite <- ShadowSym.shadow_of_div; apply (ShadowSym.cell1_rd s6a_segs); [exact Shp | lia])).
    1: (try idx; try sh_rd; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try (rewrite <- ShadowSym.shadow_of_div; apply (ShadowSym.cell1_rd s6a_segs); [exact Shp | lia])).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAPGK" G end.
    exists R'. split; [symex_pc_lit; lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms
                                                          | |- _ => idtac "HMS-IAPGK" T; fail end end|].
    split; [regv HR (20%bv : reg)|]. split; [regv HR (5%bv : reg)|]. split; [regv HR (12%bv : reg)|].
    split; [regv HR (6%bv : reg)|]. split; [regv HR (28%bv : reg)|]. split; [regv HR (15%bv : reg)|].
    split; [regv HR (11%bv : reg)|]. split; [regv HR (17%bv : reg)|]. split; [regv HR (31%bv : reg)|].
    fr_done Hfr.
  Qed.

   
  Lemma iapull_outk : code_bits (tab (BITSv (hold + byte * 2 ^ b) lb)) <= b + 8 ->
    cell s6a_segs M (FA + 464) 8 (S + 108) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ials_H) M s6a_rom) (mkst R' (zw ials_B) M s6a_rom)
      /\ getr R' 20 = zw (hold + byte * 2 ^ b) /\ getr R' 5 = zw (p + 1) /\ getr R' 12 = zw (p + 1)
      /\ getr R' 6 = zw (h - 1) /\ getr R' 31 = zw (S + 108) /\ getr R' 15 = zw (b + 8)
      /\ getr R' 11 = zw (A + 4 * BITSv (hold + byte * 2 ^ b) lb)
      /\ getr R' 17 = zw (code_bits (tab (BITSv (hold + byte * 2 ^ b) lb))) /\ getr R' 28 = zw (S + 28)
      /\ (forall q, reg_in q [5; 6; 11; 12; 13; 15; 17; 20; 31; 28]%bv = false -> getr R' q = getr R q).
  Proof using H9 H6 H5 H12 H28 H15 H26 H7 H16 H25 HFA HS HA HAn Hh Hb Hlb Hp Hhv Hby Hk Hok Hix AmA ZA TAB Shp Cp
              C440 Rf Rp Rpsh RA RAsh.
    intros Hout C472. pre. unfold ials_B.
    symF_open s6a_segs ialsB_C 40%nat [true; true; true; false; false]
      [RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (ELit 0); RVal (EVar 41%nat); RVal (EVar 43%nat); RVal (EVar 42%nat)]
      [(9, EVar 32%nat); (6, EVar 33%nat); (5, EVar 34%nat); (12, EVar 34%nat); (28, EVar 35%nat); (15, EVar 35%nat);
       (20, EVar 36%nat); (7, EVar 37%nat); (16, EVar 38%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^31); (34%nat, 2^47); (35%nat, 49); (36%nat, 2^48); (37%nat, 2^16);
       (38%nat, 2^47); (39%nat, 8); (40%nat, 256); (41%nat, 256); (42%nat, 2^60); (43%nat, 2^60)]
      NoRegions [FA; h; p; b; hold; Z.ones lb; A; k; byte;
                 code_bits (tab (BITSv (hold + byte * 2 ^ b) lb)); S + 28; S + 108]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAS.f_inflate + 0x3088))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
     
    10-11: symF_go.
    9: symF_go.
    8: symF_go.
    6-7: symF_go.
    5: symF_ob_sok.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_ob_sc.
     
    8: (try idx; try sh_rd; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try (rewrite <- ShadowSym.shadow_of_div; apply (ShadowSym.cell1_rd s6a_segs); [exact Shp | lia])).
    7: (try idx; try sh_rd; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try (rewrite <- ShadowSym.shadow_of_div; apply (ShadowSym.cell1_rd s6a_segs); [exact Shp | lia])).
    6: (try idx; try sh_rd; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try (rewrite <- ShadowSym.shadow_of_div; apply (ShadowSym.cell1_rd s6a_segs); [exact Shp | lia])).
    5: (try idx; try sh_rd; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try (rewrite <- ShadowSym.shadow_of_div; apply (ShadowSym.cell1_rd s6a_segs); [exact Shp | lia])).
    4: (try idx; try sh_rd; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try (rewrite <- ShadowSym.shadow_of_div; apply (ShadowSym.cell1_rd s6a_segs); [exact Shp | lia])).
    3: (try idx; try sh_rd; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try (rewrite <- ShadowSym.shadow_of_div; apply (ShadowSym.cell1_rd s6a_segs); [exact Shp | lia])).
    2: (try idx; try sh_rd; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try (rewrite <- ShadowSym.shadow_of_div; apply (ShadowSym.cell1_rd s6a_segs); [exact Shp | lia])).
    1: (try idx; try sh_rd; try side; try (ls_side TAB); try (idx; symexF_acc); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try (rewrite <- ShadowSym.shadow_of_div; apply (ShadowSym.cell1_rd s6a_segs); [exact Shp | lia])).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAPOK" G end.
    exists R'. split; [symex_pc_lit; lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms
                                                          | |- _ => idtac "HMS-IAPOK" T; fail end end|].
    split; [regv HR (20%bv : reg)|]. split; [regv HR (5%bv : reg)|]. split; [regv HR (12%bv : reg)|].
    split; [regv HR (6%bv : reg)|]. split; [regv HR (31%bv : reg)|]. split; [regv HR (15%bv : reg)|].
    split; [regv HR (11%bv : reg)|]. split; [regv HR (17%bv : reg)|]. split; [regv HR (28%bv : reg)|].
    fr_done Hfr.
  Qed.
End StepK.
End FXG.
