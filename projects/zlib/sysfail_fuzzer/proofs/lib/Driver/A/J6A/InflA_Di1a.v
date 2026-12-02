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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require InflDec6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6BP Require Import IbA_LenSp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflCtx6a.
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
Local Ltac idx :=
  rewrite ?ls_idx0_probe, ?ls_idx0_probe' by lia; rewrite ?InflDec6.idx1_exec by lia; rewrite ?zalu_sll_small by lia;
  rewrite ?Z.mod_small by lia.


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
  | |- exists bs, rdn _ _ (zw _) 1 = Some bs /\ bytes_le_to_Z bs = code_op _ =>
      apply (ctab_read_op s6a_segs _ _ _ _ _ _ TAB); lia
  | |- exists bs, rdn _ _ (zw _) 2 = Some bs /\ bytes_le_to_Z bs = code_val _ =>
      apply (ctab_read_val s6a_segs _ _ _ _ _ _ TAB); lia
  end.
Local Ltac regv HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q; first [reflexivity | idx; f_equal; rewrite ?szwrap32_small, ?szwrap64_small by lia;
    lia].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.

 
Definition idi_A : Z := (addr! (AddrAS.f_inflate + 0x33b4)).
Definition idi_H : Z := (addr! (AddrAS.f_inflate + 0x3434)).
Definition idi_B : Z := (addr! (AddrAS.f_inflate + 0x34c8)).
Definition idi_D1 : Z := (addr! (AddrAS.f_inflate + 0x48d4)).
Definition idiHB_C : cfg := CFG [] [] [] [idi_H; idi_B] [].
Definition idiD_C : cfg := CFG [] [] [] [idi_D1] [].

Lemma idi_A_eq : idi_A = pca_arm DIST.
Proof. vm_compute. reflexivity. Qed.

Section Entry.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S A n hold bits db nx have : Z) (tab : Z -> Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H19 : getr R 19 = zw bits.
  Hypothesis H7 : getr R 1 = zw (S + 8).
  Hypothesis H21 : getr R 26 = zw nx.
  Hypothesis H24 : getr R 27 = zw have.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HA : 0 < A.
  Hypothesis HAn : A + 4 * n <= 2 ^ 47.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hb : 0 <= bits < 64.
  Hypothesis Hdb : 1 <= db <= 15.
  Hypothesis Hix : BITSv hold db < n.
  Hypothesis Hnx : 0 <= nx < 2 ^ 63.
  Hypothesis Hhv : 0 <= have < 2 ^ 31.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 512 <= S.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmA : LayoutA.amem_rng A (4 * n).
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis ZA : shz0 s6a_segs M A (4 * n).
  Hypothesis C160 : cell s6a_segs M (FA + 192) 8 (S + 128).
  Hypothesis C184 : cell s6a_segs M (FA + 120) 8 (S + 140).
  Hypothesis C200 : cell s6a_segs M (FA + 216) 8 (S + 116).
  Hypothesis C112 : cell s6a_segs M (S + 128) 8 A.
  Hypothesis C124 : cell s6a_segs M (S + 140) 4 db.
  Hypothesis TAB : cells s6a_segs M A 4 4 n tab.
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis RA : rng RNG A (4 * n).
  Hypothesis RAsh : rng RNG (A / 2 ^ 3 + 2147450880) ((A + 4 * n - 1) / 2 ^ 3 - A / 2 ^ 3 + 1).

  Local Ltac pre :=
    pose proof (BITSv_bound hold db ltac:(lia)) as Bi;
    pose proof (code_bits_range (tab (BITSv hold db))) as Rb;
    assert (B112 : 0 <= (S + 128) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound;
      lia]);
    assert (B124 : 0 <= (S + 140) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound;
      lia]);
    unfold SHB in H25;
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF;
    unfold idi_A; symex_pc_lit.

  

  Local Ltac entry_open brs R' HR Hfr Hms :=
    symF_open s6a_segs idiHB_C 40%nat brs
      [RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat);
       RVal (ELit 0); RVal (EVar 42%nat); RVal (EVar 43%nat)]
      [(9, EVar 32%nat); (20, EVar 33%nat); (19, EVar 34%nat); (1, EVar 35%nat); (26, EVar 36%nat);
       (27, EVar 37%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 64); (35%nat, 2^60); (36%nat, 2^63); (37%nat, 2^31);
       (38%nat, 2^60); (39%nat, 2^60); (40%nat, 2^60); (41%nat, 16); (42%nat, 256); (43%nat, 2^60)]
      NoRegions [FA; hold; bits; S + 8; nx; have; S + 128; S + 140; A; db; code_bits (tab (BITSv hold db)); S + 116]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAS.f_inflate + 0x33b4))) M s6a_rom) R' HR Hfr Hms.
  Local Ltac entry_side :=
    try idx; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx; symexF_acc);
    try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).

   
  Lemma idi_entry_hit : code_bits (tab (BITSv hold db)) <= bits ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw idi_A) M s6a_rom) (mkst R' (zw idi_B) M s6a_rom)
      /\ getr R' 11 = zw (A + 4 * BITSv hold db) /\ getr R' 16 = zw (code_bits (tab (BITSv hold db)))
      /\ getr R' 15 = zw A /\ getr R' 1 = zw (S + 8) /\ getr R' 6 = zw (Z.lxor (zaluw ALU_SLL (-1) db) (-1))
      /\ getr R' 17 = zw nx /\ getr R' 5 = zw have /\ getr R' 14 = zw bits /\ getr R' 23 = zw (S + 116)
      /\ (forall q, reg_in q [5; 6; 11; 12; 13; 14; 15; 16; 17; 23]%bv = false -> getr R' q = getr R q).
  Proof using H9 H26 H19 H7 H21 H24 H25 HFA HS HA HAn Hh Hb Hdb Hix Hnx Hhv DSF AmF AmS AmA ZS ZA
              C160 C184 C200 C112 C124 TAB Rf Rs Rsh RA RAsh.
    intros Hcb. pre. unfold idi_B.
    entry_open [true; false; false; true] R' HR Hfr Hms.
    6: symF_cut_acc.
     
    14: symF_go.
    13: symF_untag.
    12: symF_go.
    11: symF_go.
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
     
    9: (entry_side).
    8: (entry_side).
    7: (entry_side).
    6: (entry_side).
    5: (entry_side).
    4: (entry_side).
    3: (entry_side).
    2: (entry_side).
    1: (entry_side).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDIH" G end.
    exists R'. split; [hms Hms|].
    split; [regv HR (11%bv : reg)|]. split; [regv HR (16%bv : reg)|]. split; [regv HR (15%bv : reg)|].
    split; [regv HR (1%bv : reg)|]. split; [regv HR (6%bv : reg)|]. split; [regv HR (17%bv : reg)|].
    split; [regv HR (5%bv : reg)|]. split; [regv HR (14%bv : reg)|]. split; [regv HR (23%bv : reg)|].
    fr_done Hfr.
  Qed.

   
  Lemma idi_entry_miss : bits < code_bits (tab (BITSv hold db)) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw idi_A) M s6a_rom) (mkst R' (zw idi_H) M s6a_rom)
      /\ getr R' 15 = zw A /\ getr R' 1 = zw (S + 8) /\ getr R' 6 = zw (Z.lxor (zaluw ALU_SLL (-1) db) (-1))
      /\ getr R' 17 = zw nx /\ getr R' 12 = zw nx /\ getr R' 5 = zw have /\ getr R' 14 = zw bits
      /\ getr R' 7 = zw bits /\ getr R' 23 = zw (S + 116)
      /\ (forall q, reg_in q [5; 6; 7; 11; 12; 13; 14; 15; 16; 17; 23]%bv = false -> getr R' q = getr R q).
  Proof using H9 H26 H19 H7 H21 H24 H25 HFA HS HA HAn Hh Hb Hdb Hix Hnx Hhv DSF AmF AmS AmA ZS ZA
              C160 C184 C200 C112 C124 TAB Rf Rs Rsh RA RAsh.
    intros Hcb. pre. unfold idi_H.
    entry_open [true; false; false; false] R' HR Hfr Hms.
    6: symF_cut_acc.
     
    14: symF_go.
    13: symF_go.
    11-12: symF_go.
    9-10: symF_go.
    7-8: symF_go.
    6: symF_go.
    5: symF_cut_sok.
     
    9-11: symF_go.
    6-8: symF_go.
    5: symF_go.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_ob_sc.
     
    9: (entry_side).
    8: (entry_side).
    7: (entry_side).
    6: (entry_side).
    5: (entry_side).
    4: (entry_side).
    3: (entry_side).
    2: (entry_side).
    1: (entry_side).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDIM" G end.
    exists R'. split; [hms Hms|].
    split; [regv HR (15%bv : reg)|]. split; [regv HR (1%bv : reg)|]. split; [regv HR (6%bv : reg)|].
    split; [regv HR (17%bv : reg)|]. split; [regv HR (12%bv : reg)|]. split; [regv HR (5%bv : reg)|].
    split; [regv HR (14%bv : reg)|]. split; [regv HR (7%bv : reg)|]. split; [regv HR (23%bv : reg)|].
    fr_done Hfr.
  Qed.
End Entry.

 
Lemma idpull_dry : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word),
  getr R 5 = zw 0 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw idi_H) M s6a_rom) (mkst R' (zw idi_D1) M s6a_rom)
    /\ (forall q : reg, getr R' q = getr R q).
Proof.
  intros RNG M R H5. unfold idi_H, idi_D1. symex_pc_lit.
  symexF s6a_segs idiD_C 10%nat [false] (@nil (option expr)) [(5, ELit 0)] (@nil (nat * Z)) NoRegions (@nil Z)
    NoVals F0 F0' RNG (mkst R (zw (addr! (AddrAS.f_inflate + 0x3434))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDPD" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  intros q. first [apply Hfr; reflexivity | exact (Hfr q)].
Qed.

 
Section Step.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S A n hold b db p h byte P L : Z) (tab : Z -> Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H5 : getr R 5 = zw h.
  Hypothesis H17 : getr R 17 = zw p.
  Hypothesis H12 : getr R 12 = zw p.
  Hypothesis H7 : getr R 7 = zw b.    
  Hypothesis H14 : getr R 14 = zw b.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H6 : getr R 6 = zw (Z.ones db).
  Hypothesis H15 : getr R 15 = zw A.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HA : 0 < A.
  Hypothesis HAn : A + 4 * n <= 2 ^ 47.
  Hypothesis Hh : 0 <= hold < 2 ^ b.
  Hypothesis Hb : 0 <= b <= 48.
  Hypothesis Hdb : 1 <= db <= 15.
  Hypothesis Hhv : 1 <= h < 2 ^ 31.
  Hypothesis Hby : 0 <= byte < 256.
  Hypothesis Hix : BITSv (hold + byte * 2 ^ b) db < n.
  Hypothesis HP : 0 <= P.
  Hypothesis HL : 0 < L.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hx : P <= p < P + L.
  Hypothesis Zp : shz s6a_segs M P L.
  Hypothesis AmA : LayoutA.amem_rng A (4 * n).
  Hypothesis ZA : shz0 s6a_segs M A (4 * n).
  Hypothesis TAB : cells s6a_segs M A 4 4 n tab.
  Hypothesis Cp : cell s6a_segs M p 1 byte.
  

  Hypothesis C472 : cell s6a_segs M (FA + 456) 8 (S + 28).
   
  Hypothesis C480 : cell s6a_segs M (FA + 480) 8 (S + 56).
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis FpP : rng RNG P L.
  Hypothesis FpPs : rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).
  Hypothesis RA : rng RNG A (4 * n).
  Hypothesis RAsh : rng RNG (A / 2 ^ 3 + 2147450880) ((A + 4 * n - 1) / 2 ^ 3 - A / 2 ^ 3 + 1).

  Local Ltac pre :=
    pose proof (BITSv_bound (hold + byte * 2 ^ b) db ltac:(lia)) as Bi;
    pose proof (code_bits_range (tab (BITSv (hold + byte * 2 ^ b) db))) as Rb;
    assert (Hb2 : 2 ^ b <= 2 ^ 48) by (apply Z.pow_le_mono_r; lia);
    assert (Hh' : 0 <= hold + byte * 2 ^ b < 2 ^ 56) by nia;
    assert (Hbb : 0 <= byte * 2 ^ b < 2 ^ 64) by nia;
    assert (Bm : 0 <= Z.ones db < 2 ^ 16)
      by (rewrite Z.ones_equiv; assert (2 ^ db <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia);
          assert (0 < 2 ^ db) by (apply Z.pow_pos_nonneg; lia); lia);
    pose proof (shadow_of_range p ltac:(lia)) as Rx; rewrite shadow_of_div in Rx;
    unfold SHB in H25; unfold idi_H; symex_pc_lit.

  

  Local Ltac step_open cfg brs rds k R' HR Hfr Hms :=
    symF_open s6a_segs cfg 40%nat brs rds
      [(9, EVar 32%nat); (5, EVar 33%nat); (17, EVar 34%nat); (12, EVar 34%nat); (7, EVar 35%nat);
       (14, EVar 35%nat); (20, EVar 36%nat); (6, EVar 37%nat); (15, EVar 38%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^31); (34%nat, 2^47); (35%nat, 49); (36%nat, 2^48); (37%nat, 2^16);
       (38%nat, 2^47); (39%nat, 256); (40%nat, 256); (41%nat, 2^60); (42%nat, 8); (43%nat, 2^60)]
      NoRegions [FA; h; p; b; hold; Z.ones db; A; byte; code_bits (tab (BITSv (hold + byte * 2 ^ b) db)); S + 28; k;
                 S + 56]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAS.f_inflate + 0x3434))) M s6a_rom) R' HR Hfr Hms.

  Local Ltac step_side Rk :=
    try exact Rk; try idx; try sh_rd; try sh_sep; try side; try (ls_side TAB); try (idx; symexF_acc);
    try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).

  Local Ltac post HR Hfr :=
    split; [regv HR (20%bv : reg)|]; split; [regv HR (17%bv : reg)|]; split; [regv HR (12%bv : reg)|];
    split; [regv HR (5%bv : reg)|]; split; [regv HR (7%bv : reg)|]; split; [regv HR (14%bv : reg)|];
    split; [regv HR (11%bv : reg)|]; split; [regv HR (16%bv : reg)|]; split; [regv HR (28%bv : reg)|];
    fr_done Hfr.

   
  Lemma idpull_go : b + 8 < code_bits (tab (BITSv (hold + byte * 2 ^ b) db)) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw idi_H) M s6a_rom) (mkst R' (zw idi_H) M s6a_rom)
      /\ getr R' 20 = zw (hold + byte * 2 ^ b) /\ getr R' 17 = zw (p + 1) /\ getr R' 12 = zw (p + 1)
      /\ getr R' 5 = zw (h - 1) /\ getr R' 7 = zw (b + 8) /\ getr R' 14 = zw (b + 8)
      /\ getr R' 11 = zw (A + 4 * BITSv (hold + byte * 2 ^ b) db)
      /\ getr R' 16 = zw (code_bits (tab (BITSv (hold + byte * 2 ^ b) db))) /\ getr R' 28 = zw (S + 28)
      /\ (forall q, reg_in q [5; 7; 11; 12; 13; 14; 16; 17; 20; 28]%bv = false -> getr R' q = getr R q).
  Proof using H9 H5 H17 H12 H7 H14 H26 H6 H15 H25 HFA HS HA HAn Hh Hb Hdb Hhv Hby Hix HP HL HPL Hx Zp AmA ZA TAB
              Cp C472 Rf FpP FpPs RA RAsh.
    intros Hgo. pre.
    destruct (sh_byte s6a_segs M P L p Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - step_open idiHB_C [true; false; false; true]
        [RVal (ELit 0); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat)] 0 R' HR Hfr Hms.
      6: symF_cut_acc.
       
      10: symF_go.
      9: symF_untag.
      8: symF_go.
      7: symF_go.
      6: symF_go.
      5: symF_cut_sok.
       
      8-9: symF_go.
      6-7: symF_go.
      5: symF_go.
      4: symF_ob_fb.
      3: symF_ob_vb.
      2: symF_ob_pins.
      1: symF_ob_sc.
       
      7: (step_side Rk).
      6: (step_side Rk).
      5: (step_side Rk).
      4: (step_side Rk).
      3: (step_side Rk).
      2: (step_side Rk).
      1: (step_side Rk).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDPG0" G end.
      exists R'. split; [hms Hms|]. post HR Hfr.
    - pose proof (addr_slow1 p k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      step_open idiHB_C [true; true; true; false; true]
        [RVal (EVar 42%nat); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat)] k R' HR Hfr Hms.
      6: symF_cut_acc.
       
      10: symF_go.
      9: symF_untag.
      8: symF_go.
      7: symF_go.
      6: symF_go.
      5: symF_cut_sok.
       
      9: symF_go.
      8: symF_go.
      7: symF_go.
      6: symF_go.
      5: symF_go.
      4: symF_ob_fb.
      3: symF_cut_vb.
       
      17-26: symF_go.
      7-16: symF_go.
      3-6: symF_go.
      2: symF_ob_pins.
      1: symF_ob_sc.
       
      7: (step_side Rk).
      6: (step_side Rk).
      5: (step_side Rk).
      4: (step_side Rk).
      3: (step_side Rk).
      2: (step_side Rk).
      1: (step_side Rk).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDPGK" G end.
      exists R'. split; [hms Hms|]. post HR Hfr.
  Qed.

   
  Lemma idpull_out : code_bits (tab (BITSv (hold + byte * 2 ^ b) db)) <= b + 8 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw idi_H) M s6a_rom) (mkst R' (zw idi_B) M s6a_rom)
      /\ getr R' 20 = zw (hold + byte * 2 ^ b) /\ getr R' 17 = zw (p + 1) /\ getr R' 12 = zw (p + 1)
      /\ getr R' 5 = zw (h - 1) /\ getr R' 7 = zw (S + 56) /\ getr R' 14 = zw (b + 8)
      /\ getr R' 11 = zw (A + 4 * BITSv (hold + byte * 2 ^ b) db)
      /\ getr R' 16 = zw (code_bits (tab (BITSv (hold + byte * 2 ^ b) db))) /\ getr R' 28 = zw (S + 28)
      /\ (forall q, reg_in q [5; 7; 11; 12; 13; 14; 16; 17; 20; 28]%bv = false -> getr R' q = getr R q).
  Proof using H9 H5 H17 H12 H7 H14 H26 H6 H15 H25 HFA HS HA HAn Hh Hb Hdb Hhv Hby Hix HP HL HPL Hx Zp AmA ZA TAB
              Cp C472 C480 Rf FpP FpPs RA RAsh.
    intros Hout. pre. unfold idi_B.
    destruct (sh_byte s6a_segs M P L p Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - step_open idiHB_C [true; false; false; false]
        [RVal (ELit 0); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 43%nat)] 0 R' HR Hfr Hms.
      6: symF_cut_acc.
       
      11: symF_go.
      10: symF_go.
      9: symF_untag.
      8: symF_go.
      7: symF_go.
      6: symF_go.
      5: symF_cut_sok.
       
      8-9: symF_go.
      6-7: symF_go.
      5: symF_go.
      4: symF_ob_fb.
      3: symF_cut_vb.
       
      16-26: symF_go.
      5-15: symF_go.
      3-4: symF_go.
      2: symF_ob_pins.
      1: symF_ob_sc.
       
      7: (step_side Rk).
      6: (step_side Rk).
      5: (step_side Rk).
      4: (step_side Rk).
      3: (step_side Rk).
      2: (step_side Rk).
      1: (step_side Rk).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDPO0" G end.
      exists R'. split; [hms Hms|]. post HR Hfr.
    - pose proof (addr_slow1 p k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      step_open idiHB_C [true; true; true; false; false]
        [RVal (EVar 42%nat); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat);
         RVal (EVar 43%nat)] k R' HR Hfr Hms.
      6: symF_cut_acc.
       
      11: symF_go.
      10: symF_go.
      9: symF_untag.
      8: symF_go.
      7: symF_go.
      6: symF_go.
      5: symF_cut_sok.
       
      9: symF_go.
      8: symF_go.
      7: symF_go.
      6: symF_go.
      5: symF_go.
      4: symF_ob_fb.
      3: symF_cut_vb.
       
      17-26: symF_go.
      7-16: symF_go.
      3-6: symF_go.
      2: symF_ob_pins.
      1: symF_ob_sc.
       
      7: (step_side Rk).
      6: (step_side Rk).
      5: (step_side Rk).
      4: (step_side Rk).
      3: (step_side Rk).
      2: (step_side Rk).
      1: (step_side Rk).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDPOK" G end.
      exists R'. split; [hms Hms|]. post HR Hfr.
  Qed.
End Step.
End FXG.
