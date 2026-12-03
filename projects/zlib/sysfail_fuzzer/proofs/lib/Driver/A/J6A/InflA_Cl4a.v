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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import SymSplitF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflA_Cl2a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflA_Cl3a.
Import ListNotations.
Local Open Scope Z_scope.


Local Ltac acc_base A := lazymatch A with ?X + _ => acc_base X | _ => A end.
Local Ltac acc_pick :=
  lazymatch goal with
  | |- acc_in ?RNG (zw (?A / 2 ^ 3 + ?c), ?n) =>
      let X := acc_base A in
      lazymatch goal with
      | H : rng RNG (X / 2 ^ 3 + c) ?len |- _ =>
          eapply (rng_acc_litZ RNG (X / 2 ^ 3 + c) len _ n); [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
      end
  | |- acc_in ?RNG (zw ?A, ?n) =>
      let X := acc_base A in
      lazymatch goal with
      | H : rng RNG X ?len |- _ => eapply (rng_acc_litZ RNG X len _ n); [exact H | reflexivity | lia | lia]
      end
  end.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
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

 
Definition icl_B16 : Z := (addr! (AddrAS.f_inflate + 0x19c8)).
Definition icl_B17 : Z := (addr! (AddrAS.f_inflate + 0x19a4)).
Definition icl_B18 : Z := (addr! (AddrAS.f_inflate + 0x1a20)).
Definition icl_V16 : Z := (addr! (AddrAS.f_inflate + 0x4a34)).
Definition icl_V17 : Z := (addr! (AddrAS.f_inflate + 0x49a8)).

Section Pull16.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S hold bt nd have x b P L : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H11 : getr R 11 = zw x.
  Hypothesis H29 : getr R 29 = zw x.    
  Hypothesis H28 : getr R 28 = zw bt.
  Hypothesis H6 : getr R 6 = zw bt.
  Hypothesis H7 : getr R 7 = zw nd.
  Hypothesis H24 : getr R 27 = zw have.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hh : 0 <= hold < 2 ^ bt.
  Hypothesis Hbt : 0 <= bt < nd.
  Hypothesis Hnd : 0 <= nd <= 17.
  Hypothesis Hhv : 0 < have < 2 ^ 31.
  Hypothesis Hbb : 0 <= b < 256.
  Hypothesis HP : 0 <= P.
  Hypothesis HL : 0 < L.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hx : P <= x < P + L.
  Hypothesis AmP : LayoutA.amem_rng P L.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zp : shz s6a_segs M P L.
  Hypothesis Cb : cell s6a_segs M x 1 b.
  Hypothesis C448 : cell s6a_segs M (FA + 448) 8 ((S + 8) / 2 ^ 3 + 2147450880).
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpP : rng RNG P L.
  Hypothesis FpPs : rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).

  Local Ltac pre :=
    unfold SHB in H25;
    pose proof (Z.pow_le_mono_r 2 bt 17 ltac:(lia) ltac:(lia)) as P2b;
    pose proof (ia_shadow_of_range x ltac:(lia)) as Rx; rewrite shadow_of_div in Rx; unfold SHB in Rx;
    pose proof (ia_shadow_of_range (S + 8) ltac:(lia)) as R8; rewrite shadow_of_div in R8; unfold SHB in R8;
    assert (SL : zalu ALU_SLL b bt = b * 2 ^ bt) by (rewrite zalu_sll_small by nia; reflexivity).

  Lemma icl_p16_more : bt + 8 < nd ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_P16) M s6a_rom) (mkst R' (zw icl_P16) M s6a_rom)
      /\ getr R' 20 = zw (b * 2 ^ bt + hold) /\ getr R' 6 = zw (bt + 8) /\ getr R' 28 = zw (bt + 8)
      /\ getr R' 11 = zw (x + 1) /\ getr R' 27 = zw (have - 1)
      /\ getr R' 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)
      /\ getr R' 29 = zw (x + 1) /\ getr R' 31 = zw (x + 1)
      /\ (forall q, reg_in q [6; 11; 20; 27; 28; 29; 30; 31]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H11 H29 H28 H6 H7 H24 H26 HFA HS Hh Hbt Hnd Hhv Hbb HP HL HPL Hx AmP AmF Zp Cb C448 FpF FpP FpPs.
    intros Hc. pre. unfold icl_P16, icl_P16.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symF_open s6a_segs (CFG [] [] [] [icl_P16] []) 40%nat [true; false; true]
        [RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 40%nat)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (11, EVar 33%nat); (29, EVar 33%nat); (28, EVar 34%nat);
           (6, EVar 34%nat); (7, EVar 35%nat); (27, EVar 36%nat); (20, EVar 37%nat)]
        [(32%nat, 2^59); (33%nat, 2^47); (34%nat, 18); (35%nat, 18); (36%nat, 2^31); (37%nat, 2^17); (38%nat, 8);
           (39%nat, 256); (40%nat, 2^60)]
        NoRegions [FA; x; bt; nd; have; hold; 0; b; (S + 8) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAS.f_inflate + 0x18e4))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: symF_cut_sok.
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      20: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      19: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: symF_cut_pins.
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      1: symF_cut_sc.
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      all: try exact Rk. all: try symexF_acc. all: try sh_rd. all: try sh_sep. all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-icl_p16_more0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-icl_p16_more0" T end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (20%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; rewrite ?zalu_sll_small by nia; lia | match goal with |- ?G => idtac "G20-icl_p16_more0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (6%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G6-icl_p16_more0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (28%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G28-icl_p16_more0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (11%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G11-icl_p16_more0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (27%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G27-icl_p16_more0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (30%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G30-icl_p16_more0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (29%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G29-icl_p16_more0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (31%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G31-icl_p16_more0" G end; fail]|].
      fr_done Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symF_open s6a_segs (CFG [] [] [] [icl_P16] []) 40%nat [true; true; true; true]
        [RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (11, EVar 33%nat); (29, EVar 33%nat); (28, EVar 34%nat);
           (6, EVar 34%nat); (7, EVar 35%nat); (27, EVar 36%nat); (20, EVar 37%nat)]
        [(32%nat, 2^59); (33%nat, 2^47); (34%nat, 18); (35%nat, 18); (36%nat, 2^31); (37%nat, 2^17); (38%nat, 8);
           (39%nat, 256); (40%nat, 2^60)]
        NoRegions [FA; x; bt; nd; have; hold; k; b; (S + 8) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAS.f_inflate + 0x18e4))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: symF_cut_sok.
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      20: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      19: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: symF_cut_pins.
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      1: symF_cut_sc.
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      all: try exact Rk. all: try symexF_acc. all: try sh_rd. all: try sh_sep. all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-icl_p16_more1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-icl_p16_more1" T end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (20%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; rewrite ?zalu_sll_small by nia; lia | match goal with |- ?G => idtac "G20-icl_p16_more1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (6%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G6-icl_p16_more1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (28%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G28-icl_p16_more1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (11%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G11-icl_p16_more1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (27%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G27-icl_p16_more1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (30%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G30-icl_p16_more1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (29%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G29-icl_p16_more1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (31%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G31-icl_p16_more1" G end; fail]|].
      fr_done Hfr.
  Qed.

  Lemma icl_p16_done : nd <= bt + 8 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_P16) M s6a_rom) (mkst R' (zw icl_B16) M s6a_rom)
      /\ getr R' 20 = zw (b * 2 ^ bt + hold) /\ getr R' 6 = zw (bt + 8) /\ getr R' 28 = zw (bt + 8)
      /\ getr R' 11 = zw (x + 1) /\ getr R' 27 = zw (have - 1)
      /\ getr R' 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)
      /\ getr R' 29 = zw (x + 1) /\ getr R' 31 = zw (x + 1)
      /\ (forall q, reg_in q [6; 11; 20; 27; 28; 29; 30; 31]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H11 H29 H28 H6 H7 H24 H26 HFA HS Hh Hbt Hnd Hhv Hbb HP HL HPL Hx AmP AmF Zp Cb C448 FpF FpP FpPs.
    intros Hc. pre. unfold icl_P16, icl_B16.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symF_open s6a_segs (CFG [] [] [] [icl_B16] []) 40%nat [true; false; false]
        [RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 40%nat)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (11, EVar 33%nat); (29, EVar 33%nat); (28, EVar 34%nat);
           (6, EVar 34%nat); (7, EVar 35%nat); (27, EVar 36%nat); (20, EVar 37%nat)]
        [(32%nat, 2^59); (33%nat, 2^47); (34%nat, 18); (35%nat, 18); (36%nat, 2^31); (37%nat, 2^17); (38%nat, 8);
           (39%nat, 256); (40%nat, 2^60)]
        NoRegions [FA; x; bt; nd; have; hold; 0; b; (S + 8) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAS.f_inflate + 0x18e4))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: symF_cut_sok.
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      20: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      19: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: symF_cut_pins.
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      1: symF_cut_sc.
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      all: try exact Rk. all: try symexF_acc. all: try sh_rd. all: try sh_sep. all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-icl_p16_done0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-icl_p16_done0" T end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (20%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; rewrite ?zalu_sll_small by nia; lia | match goal with |- ?G => idtac "G20-icl_p16_done0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (6%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G6-icl_p16_done0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (28%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G28-icl_p16_done0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (11%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G11-icl_p16_done0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (27%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G27-icl_p16_done0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (30%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G30-icl_p16_done0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (29%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G29-icl_p16_done0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (31%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G31-icl_p16_done0" G end; fail]|].
      fr_done Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symF_open s6a_segs (CFG [] [] [] [icl_B16] []) 40%nat [true; true; true; false]
        [RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (11, EVar 33%nat); (29, EVar 33%nat); (28, EVar 34%nat);
           (6, EVar 34%nat); (7, EVar 35%nat); (27, EVar 36%nat); (20, EVar 37%nat)]
        [(32%nat, 2^59); (33%nat, 2^47); (34%nat, 18); (35%nat, 18); (36%nat, 2^31); (37%nat, 2^17); (38%nat, 8);
           (39%nat, 256); (40%nat, 2^60)]
        NoRegions [FA; x; bt; nd; have; hold; k; b; (S + 8) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAS.f_inflate + 0x18e4))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: symF_cut_sok.
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      20: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      19: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: symF_cut_pins.
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      1: symF_cut_sc.
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      all: try exact Rk. all: try symexF_acc. all: try sh_rd. all: try sh_sep. all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-icl_p16_done1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-icl_p16_done1" T end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (20%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; rewrite ?zalu_sll_small by nia; lia | match goal with |- ?G => idtac "G20-icl_p16_done1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (6%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G6-icl_p16_done1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (28%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G28-icl_p16_done1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (11%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G11-icl_p16_done1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (27%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G27-icl_p16_done1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (30%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G30-icl_p16_done1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (29%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G29-icl_p16_done1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (31%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G31-icl_p16_done1" G end; fail]|].
      fr_done Hfr.
  Qed.

End Pull16.

 
Lemma icl_p16_dry : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word),
  getr R 27 = zw 0 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw icl_P16) M s6a_rom) (mkst R' (zw icl_V16) M s6a_rom)
    /\ (forall q, reg_in q []%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R H24. unfold icl_P16, icl_V16.
  symF_open s6a_segs (CFG [] [] [] [icl_V16] []) 10%nat [false] (@nil (option expr)) [(27, ELit 0)]
    (@nil (nat * Z)) NoRegions (@nil Z) NoVals F0 F0' RNG (mkst R (zw (addr! (AddrAS.f_inflate + 0x18e4))) M s6a_rom) R' HR Hfr Hms.
  6: symF_cut_acc.
  5: symF_cut_sok.
  4: symF_cut_fb.
  3: symF_cut_vb.
  2: symF_cut_pins.
  2: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  1: symF_cut_sc.
  1: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DRY16" G end.
  exists R'. split; [symex_pc_lit; exact Hms | fr_done Hfr].
Qed.


Section Pull17.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S hold bt nd have x b P L : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H11 : getr R 11 = zw x.
  Hypothesis H28 : getr R 28 = zw bt.
  Hypothesis H6 : getr R 6 = zw bt.
  Hypothesis H7 : getr R 7 = zw nd.
  Hypothesis H24 : getr R 27 = zw have.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hh : 0 <= hold < 2 ^ bt.
  Hypothesis Hbt : 0 <= bt < nd.
  Hypothesis Hnd : 0 <= nd <= 17.
  Hypothesis Hhv : 0 < have < 2 ^ 31.
  Hypothesis Hbb : 0 <= b < 256.
  Hypothesis HP : 0 <= P.
  Hypothesis HL : 0 < L.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hx : P <= x < P + L.
  Hypothesis AmP : LayoutA.amem_rng P L.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zp : shz s6a_segs M P L.
  Hypothesis Cb : cell s6a_segs M x 1 b.
  Hypothesis C496 : cell s6a_segs M (FA + 496) 8 x.
  Hypothesis W496 : forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M y <> None.
  Hypothesis C448 : cell s6a_segs M (FA + 448) 8 ((S + 8) / 2 ^ 3 + 2147450880).
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpP : rng RNG P L.
  Hypothesis FpPs : rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).

  Local Ltac pre :=
    unfold SHB in H25;
    pose proof (Z.pow_le_mono_r 2 bt 17 ltac:(lia) ltac:(lia)) as P2b;
    pose proof (ia_shadow_of_range x ltac:(lia)) as Rx; rewrite shadow_of_div in Rx; unfold SHB in Rx;
    pose proof (ia_shadow_of_range (S + 8) ltac:(lia)) as R8; rewrite shadow_of_div in R8; unfold SHB in R8;
    assert (SL : zalu ALU_SLL b bt = b * 2 ^ bt) by (rewrite zalu_sll_small by nia; reflexivity).

  Lemma icl_p17_more : bt + 8 < nd ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_P17) M s6a_rom) (mkst R' (zw icl_P17) (icl_m496 M FA (x + 1)) s6a_rom)
      /\ getr R' 20 = zw (b * 2 ^ bt + hold) /\ getr R' 6 = zw (bt + 8) /\ getr R' 28 = zw (bt + 8)
      /\ getr R' 11 = zw (x + 1) /\ getr R' 27 = zw (have - 1)
      /\ getr R' 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)
      /\ getr R' 29 = zw (x + 1)
      /\ (forall q, reg_in q [6; 11; 20; 27; 28; 29; 30]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H11 H28 H6 H7 H24 H26 HFA HS Hh Hbt Hnd Hhv Hbb HP HL HPL Hx AmP AmF Zp Cb C496 C448 W496 FpF FpP FpPs.
    intros Hc. pre. unfold icl_P17, icl_P17, icl_m496.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symF_open s6a_segs (CFG [] [] [] [icl_P17] []) 40%nat [true; false; true]
        [RVal (ELit 0); RVal (EVar 33%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (11, EVar 33%nat); (28, EVar 34%nat); (6, EVar 34%nat);
           (7, EVar 35%nat); (27, EVar 36%nat); (20, EVar 37%nat)]
        [(32%nat, 2^59); (33%nat, 2^47); (34%nat, 18); (35%nat, 18); (36%nat, 2^31); (37%nat, 2^17); (38%nat, 8);
           (39%nat, 256); (40%nat, 2^60)]
        NoRegions [FA; x; bt; nd; have; hold; 0; b; (S + 8) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAS.f_inflate + 0x1878))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: symF_cut_sok.
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      20: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      19: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: symF_cut_pins.
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      1: symF_cut_sc.
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      all: try exact Rk. all: try symexF_acc. all: try sh_rd. all: try sh_sep. all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-icl_p17_more0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-icl_p17_more0" T end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (20%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; rewrite ?zalu_sll_small by nia; lia | match goal with |- ?G => idtac "G20-icl_p17_more0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (6%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G6-icl_p17_more0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (28%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G28-icl_p17_more0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (11%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G11-icl_p17_more0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (27%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G27-icl_p17_more0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (30%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G30-icl_p17_more0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (29%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G29-icl_p17_more0" G end; fail]|].
      fr_done Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symF_open s6a_segs (CFG [] [] [] [icl_P17] []) 40%nat [true; true; true; true]
        [RVal (EVar 38%nat); RVal (EVar 33%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (11, EVar 33%nat); (28, EVar 34%nat); (6, EVar 34%nat);
           (7, EVar 35%nat); (27, EVar 36%nat); (20, EVar 37%nat)]
        [(32%nat, 2^59); (33%nat, 2^47); (34%nat, 18); (35%nat, 18); (36%nat, 2^31); (37%nat, 2^17); (38%nat, 8);
           (39%nat, 256); (40%nat, 2^60)]
        NoRegions [FA; x; bt; nd; have; hold; k; b; (S + 8) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAS.f_inflate + 0x1878))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: symF_cut_sok.
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      20: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      19: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: symF_cut_pins.
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      1: symF_cut_sc.
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      all: try exact Rk. all: try symexF_acc. all: try sh_rd. all: try sh_sep. all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-icl_p17_more1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-icl_p17_more1" T end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (20%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; rewrite ?zalu_sll_small by nia; lia | match goal with |- ?G => idtac "G20-icl_p17_more1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (6%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G6-icl_p17_more1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (28%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G28-icl_p17_more1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (11%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G11-icl_p17_more1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (27%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G27-icl_p17_more1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (30%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G30-icl_p17_more1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (29%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G29-icl_p17_more1" G end; fail]|].
      fr_done Hfr.
  Qed.

  Lemma icl_p17_done : nd <= bt + 8 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_P17) M s6a_rom) (mkst R' (zw icl_B17) (icl_m496 M FA (x + 1)) s6a_rom)
      /\ getr R' 20 = zw (b * 2 ^ bt + hold) /\ getr R' 6 = zw (bt + 8) /\ getr R' 28 = zw (bt + 8)
      /\ getr R' 11 = zw (x + 1) /\ getr R' 27 = zw (have - 1)
      /\ getr R' 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)
      /\ getr R' 29 = zw (x + 1)
      /\ (forall q, reg_in q [6; 11; 20; 27; 28; 29; 30]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H11 H28 H6 H7 H24 H26 HFA HS Hh Hbt Hnd Hhv Hbb HP HL HPL Hx AmP AmF Zp Cb C496 C448 W496 FpF FpP FpPs.
    intros Hc. pre. unfold icl_P17, icl_B17, icl_m496.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symF_open s6a_segs (CFG [] [] [] [icl_B17] []) 40%nat [true; false; false]
        [RVal (ELit 0); RVal (EVar 33%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (11, EVar 33%nat); (28, EVar 34%nat); (6, EVar 34%nat);
           (7, EVar 35%nat); (27, EVar 36%nat); (20, EVar 37%nat)]
        [(32%nat, 2^59); (33%nat, 2^47); (34%nat, 18); (35%nat, 18); (36%nat, 2^31); (37%nat, 2^17); (38%nat, 8);
           (39%nat, 256); (40%nat, 2^60)]
        NoRegions [FA; x; bt; nd; have; hold; 0; b; (S + 8) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAS.f_inflate + 0x1878))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: symF_cut_sok.
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      20: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      19: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: symF_cut_pins.
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      1: symF_cut_sc.
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      all: try exact Rk. all: try symexF_acc. all: try sh_rd. all: try sh_sep. all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-icl_p17_done0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-icl_p17_done0" T end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (20%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; rewrite ?zalu_sll_small by nia; lia | match goal with |- ?G => idtac "G20-icl_p17_done0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (6%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G6-icl_p17_done0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (28%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G28-icl_p17_done0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (11%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G11-icl_p17_done0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (27%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G27-icl_p17_done0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (30%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G30-icl_p17_done0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (29%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G29-icl_p17_done0" G end; fail]|].
      fr_done Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symF_open s6a_segs (CFG [] [] [] [icl_B17] []) 40%nat [true; true; true; false]
        [RVal (EVar 38%nat); RVal (EVar 33%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (11, EVar 33%nat); (28, EVar 34%nat); (6, EVar 34%nat);
           (7, EVar 35%nat); (27, EVar 36%nat); (20, EVar 37%nat)]
        [(32%nat, 2^59); (33%nat, 2^47); (34%nat, 18); (35%nat, 18); (36%nat, 2^31); (37%nat, 2^17); (38%nat, 8);
           (39%nat, 256); (40%nat, 2^60)]
        NoRegions [FA; x; bt; nd; have; hold; k; b; (S + 8) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAS.f_inflate + 0x1878))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: symF_cut_sok.
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      20: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      19: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: symF_cut_pins.
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      1: symF_cut_sc.
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      all: try exact Rk. all: try symexF_acc. all: try sh_rd. all: try sh_sep. all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-icl_p17_done1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-icl_p17_done1" T end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (20%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; rewrite ?zalu_sll_small by nia; lia | match goal with |- ?G => idtac "G20-icl_p17_done1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (6%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G6-icl_p17_done1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (28%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G28-icl_p17_done1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (11%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G11-icl_p17_done1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (27%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G27-icl_p17_done1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (30%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G30-icl_p17_done1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (29%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G29-icl_p17_done1" G end; fail]|].
      fr_done Hfr.
  Qed.

End Pull17.

 
Lemma icl_p17_dry : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word),
  getr R 27 = zw 0 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw icl_P17) M s6a_rom) (mkst R' (zw icl_V17) M s6a_rom)
    /\ (forall q, reg_in q []%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R H24. unfold icl_P17, icl_V17.
  symF_open s6a_segs (CFG [] [] [] [icl_V17] []) 10%nat [false] (@nil (option expr)) [(27, ELit 0)]
    (@nil (nat * Z)) NoRegions (@nil Z) NoVals F0 F0' RNG (mkst R (zw (addr! (AddrAS.f_inflate + 0x1878))) M s6a_rom) R' HR Hfr Hms.
  6: symF_cut_acc.
  5: symF_cut_sok.
  4: symF_cut_fb.
  3: symF_cut_vb.
  2: symF_cut_pins.
  2: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  1: symF_cut_sc.
  1: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DRY17" G end.
  exists R'. split; [symex_pc_lit; exact Hms | fr_done Hfr].
Qed.


Section Pull18.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S hold bt nd have x b P L : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H11 : getr R 11 = zw x.
  Hypothesis H28 : getr R 28 = zw bt.
  Hypothesis H6 : getr R 6 = zw bt.
  Hypothesis H7 : getr R 7 = zw nd.
  Hypothesis H24 : getr R 27 = zw have.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hh : 0 <= hold < 2 ^ bt.
  Hypothesis Hbt : 0 <= bt < nd.
  Hypothesis Hnd : 0 <= nd <= 17.
  Hypothesis Hhv : 0 < have < 2 ^ 31.
  Hypothesis Hbb : 0 <= b < 256.
  Hypothesis HP : 0 <= P.
  Hypothesis HL : 0 < L.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hx : P <= x < P + L.
  Hypothesis AmP : LayoutA.amem_rng P L.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zp : shz s6a_segs M P L.
  Hypothesis Cb : cell s6a_segs M x 1 b.
  Hypothesis C496 : cell s6a_segs M (FA + 496) 8 x.
  Hypothesis W496 : forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M y <> None.
  Hypothesis C448 : cell s6a_segs M (FA + 448) 8 ((S + 8) / 2 ^ 3 + 2147450880).
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpP : rng RNG P L.
  Hypothesis FpPs : rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).

  Local Ltac pre :=
    unfold SHB in H25;
    pose proof (Z.pow_le_mono_r 2 bt 17 ltac:(lia) ltac:(lia)) as P2b;
    pose proof (ia_shadow_of_range x ltac:(lia)) as Rx; rewrite shadow_of_div in Rx; unfold SHB in Rx;
    pose proof (ia_shadow_of_range (S + 8) ltac:(lia)) as R8; rewrite shadow_of_div in R8; unfold SHB in R8;
    assert (SL : zalu ALU_SLL b bt = b * 2 ^ bt) by (rewrite zalu_sll_small by nia; reflexivity).

  Lemma icl_p18_more : bt + 8 < nd ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_P18) M s6a_rom) (mkst R' (zw icl_P18) (icl_m496 M FA (x + 1)) s6a_rom)
      /\ getr R' 20 = zw (b * 2 ^ bt + hold) /\ getr R' 6 = zw (bt + 8) /\ getr R' 28 = zw (bt + 8)
      /\ getr R' 11 = zw (x + 1) /\ getr R' 27 = zw (have - 1)
      /\ getr R' 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)
      /\ getr R' 29 = zw (x + 1)
      /\ (forall q, reg_in q [6; 11; 20; 27; 28; 29; 30]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H11 H28 H6 H7 H24 H26 HFA HS Hh Hbt Hnd Hhv Hbb HP HL HPL Hx AmP AmF Zp Cb C496 C448 W496 FpF FpP FpPs.
    intros Hc. pre. unfold icl_P18, icl_P18, icl_m496.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symF_open s6a_segs (CFG [] [] [] [icl_P18] []) 40%nat [true; false; true]
        [RVal (ELit 0); RVal (EVar 33%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (11, EVar 33%nat); (28, EVar 34%nat); (6, EVar 34%nat);
           (7, EVar 35%nat); (27, EVar 36%nat); (20, EVar 37%nat)]
        [(32%nat, 2^59); (33%nat, 2^47); (34%nat, 18); (35%nat, 18); (36%nat, 2^31); (37%nat, 2^17); (38%nat, 8);
           (39%nat, 256); (40%nat, 2^60)]
        NoRegions [FA; x; bt; nd; have; hold; 0; b; (S + 8) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAS.f_inflate + 0x1948))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: symF_cut_sok.
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      20: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      19: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: symF_cut_pins.
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      1: symF_cut_sc.
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      all: try exact Rk. all: try symexF_acc. all: try sh_rd. all: try sh_sep. all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-icl_p18_more0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-icl_p18_more0" T end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (20%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; rewrite ?zalu_sll_small by nia; lia | match goal with |- ?G => idtac "G20-icl_p18_more0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (6%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G6-icl_p18_more0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (28%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G28-icl_p18_more0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (11%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G11-icl_p18_more0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (27%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G27-icl_p18_more0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (30%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G30-icl_p18_more0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (29%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G29-icl_p18_more0" G end; fail]|].
      fr_done Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symF_open s6a_segs (CFG [] [] [] [icl_P18] []) 40%nat [true; true; true; true]
        [RVal (EVar 38%nat); RVal (EVar 33%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (11, EVar 33%nat); (28, EVar 34%nat); (6, EVar 34%nat);
           (7, EVar 35%nat); (27, EVar 36%nat); (20, EVar 37%nat)]
        [(32%nat, 2^59); (33%nat, 2^47); (34%nat, 18); (35%nat, 18); (36%nat, 2^31); (37%nat, 2^17); (38%nat, 8);
           (39%nat, 256); (40%nat, 2^60)]
        NoRegions [FA; x; bt; nd; have; hold; k; b; (S + 8) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAS.f_inflate + 0x1948))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: symF_cut_sok.
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      20: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      19: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: symF_cut_pins.
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      1: symF_cut_sc.
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      all: try exact Rk. all: try symexF_acc. all: try sh_rd. all: try sh_sep. all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-icl_p18_more1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-icl_p18_more1" T end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (20%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; rewrite ?zalu_sll_small by nia; lia | match goal with |- ?G => idtac "G20-icl_p18_more1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (6%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G6-icl_p18_more1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (28%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G28-icl_p18_more1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (11%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G11-icl_p18_more1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (27%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G27-icl_p18_more1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (30%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G30-icl_p18_more1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (29%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G29-icl_p18_more1" G end; fail]|].
      fr_done Hfr.
  Qed.

  Lemma icl_p18_done : nd <= bt + 8 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_P18) M s6a_rom) (mkst R' (zw icl_B18) (icl_m496 M FA (x + 1)) s6a_rom)
      /\ getr R' 20 = zw (b * 2 ^ bt + hold) /\ getr R' 6 = zw (bt + 8) /\ getr R' 28 = zw (bt + 8)
      /\ getr R' 11 = zw (x + 1) /\ getr R' 27 = zw (have - 1)
      /\ getr R' 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)
      /\ getr R' 29 = zw (x + 1)
      /\ (forall q, reg_in q [6; 11; 20; 27; 28; 29; 30]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H11 H28 H6 H7 H24 H26 HFA HS Hh Hbt Hnd Hhv Hbb HP HL HPL Hx AmP AmF Zp Cb C496 C448 W496 FpF FpP FpPs.
    intros Hc. pre. unfold icl_P18, icl_B18, icl_m496.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symF_open s6a_segs (CFG [] [] [] [icl_B18] []) 40%nat [true; false; false]
        [RVal (ELit 0); RVal (EVar 33%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (11, EVar 33%nat); (28, EVar 34%nat); (6, EVar 34%nat);
           (7, EVar 35%nat); (27, EVar 36%nat); (20, EVar 37%nat)]
        [(32%nat, 2^59); (33%nat, 2^47); (34%nat, 18); (35%nat, 18); (36%nat, 2^31); (37%nat, 2^17); (38%nat, 8);
           (39%nat, 256); (40%nat, 2^60)]
        NoRegions [FA; x; bt; nd; have; hold; 0; b; (S + 8) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAS.f_inflate + 0x1948))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: symF_cut_sok.
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      20: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      19: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: symF_cut_pins.
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      1: symF_cut_sc.
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      all: try exact Rk. all: try symexF_acc. all: try sh_rd. all: try sh_sep. all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-icl_p18_done0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-icl_p18_done0" T end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (20%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; rewrite ?zalu_sll_small by nia; lia | match goal with |- ?G => idtac "G20-icl_p18_done0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (6%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G6-icl_p18_done0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (28%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G28-icl_p18_done0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (11%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G11-icl_p18_done0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (27%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G27-icl_p18_done0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (30%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G30-icl_p18_done0" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (29%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G29-icl_p18_done0" G end; fail]|].
      fr_done Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symF_open s6a_segs (CFG [] [] [] [icl_B18] []) 40%nat [true; true; true; false]
        [RVal (EVar 38%nat); RVal (EVar 33%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (11, EVar 33%nat); (28, EVar 34%nat); (6, EVar 34%nat);
           (7, EVar 35%nat); (27, EVar 36%nat); (20, EVar 37%nat)]
        [(32%nat, 2^59); (33%nat, 2^47); (34%nat, 18); (35%nat, 18); (36%nat, 2^31); (37%nat, 2^17); (38%nat, 8);
           (39%nat, 256); (40%nat, 2^60)]
        NoRegions [FA; x; bt; nd; have; hold; k; b; (S + 8) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAS.f_inflate + 0x1948))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: symF_cut_sok.
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      20: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      19: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: symF_cut_pins.
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      1: symF_cut_sc.
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
      all: try exact Rk. all: try symexF_acc. all: try sh_rd. all: try sh_sep. all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-icl_p18_done1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-icl_p18_done1" T end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (20%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; rewrite ?zalu_sll_small by nia; lia | match goal with |- ?G => idtac "G20-icl_p18_done1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (6%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G6-icl_p18_done1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (28%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G28-icl_p18_done1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (11%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G11-icl_p18_done1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (27%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G27-icl_p18_done1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (30%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G30-icl_p18_done1" G end; fail]|].
      split; [let A := fresh "A" in symex_reg HR (29%bv : reg) as A; rewrite A;
              first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G29-icl_p18_done1" G end; fail]|].
      fr_done Hfr.
  Qed.

End Pull18.

 
Lemma icl_p18_dry : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word),
  getr R 27 = zw 0 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw icl_P18) M s6a_rom) (mkst R' (zw icl_V17) M s6a_rom)
    /\ (forall q, reg_in q []%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R H24. unfold icl_P18, icl_V17.
  symF_open s6a_segs (CFG [] [] [] [icl_V17] []) 10%nat [false] (@nil (option expr)) [(27, ELit 0)]
    (@nil (nat * Z)) NoRegions (@nil Z) NoVals F0 F0' RNG (mkst R (zw (addr! (AddrAS.f_inflate + 0x1948))) M s6a_rom) R' HR Hfr Hms.
  6: symF_cut_acc.
  5: symF_cut_sok.
  4: symF_cut_fb.
  3: symF_cut_vb.
  2: symF_cut_pins.
  2: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  1: symF_cut_sc.
  1: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DRY18" G end.
  exists R'. split; [symex_pc_lit; exact Hms | fr_done Hfr].
Qed.

End FXG.
