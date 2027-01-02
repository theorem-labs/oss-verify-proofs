(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflA_Lit1a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDecompStaticOutputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipOutputMemory.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InflateGarbBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6BP Require Import IbA_LenSp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflCtx6a.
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
Local Ltac regv HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q; first [reflexivity | f_equal; rewrite ?szwrap32_small, ?szwrap64_small by lia; lia].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.

Section Lit.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP P0 NO put left len retu : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H30 : getr R 29 = zw left.
  Hypothesis H28 : getr R 31 = zw (S + 108).
  Hypothesis H22 : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis H7 : getr R 1 = zw (S + 8).
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis HP : 0 < P0.
  Hypothesis HPN : P0 + NO <= 2 ^ 47.
  Hypothesis HPN' : P0 + NO < 2 ^ 63.
  Hypothesis Hput : 0 <= put.
  Hypothesis Hl : 0 <= left < 2 ^ 31.
  Hypothesis Hpl : put + left = NO.
  Hypothesis Hlen : 0 <= len < 2 ^ 32.
  Hypothesis Hret : 0 <= retu < 2 ^ 64.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 512 <= S.
  Hypothesis DPF : P0 + NO <= FA \/ FA + 512 <= P0.
  Hypothesis DPS : P0 + NO <= S \/ S + 7176 <= P0.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis ZZ : shz0 s6a_segs M ZP 112.
  Hypothesis C448 : cell s6a_segs M (FA + 424) 8 (P0 + put).
  Hypothesis C504 : cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3).
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 BAD.
  Hypothesis C296 : cell s6a_segs M (FA + 288) 8 retu.
  Hypothesis C368 : cell s6a_segs M (FA + 360) 8 (shadow_of (ZP + 24)).
  Hypothesis CL : cell s6a_segs M (S + 108) 4 len.
  Hypothesis W448 : forall x : word, FA + 424 <= bv_unsigned x < FA + 432 -> M x <> None.
  Hypothesis W8 : forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None.
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis Rz : rng RNG ZP 112.
  Hypothesis Rzsh : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

   
  Hypothesis AmP : LayoutA.amem_rng P0 NO.
  Hypothesis Zp : shz s6a_segs M P0 NO.
  Hypothesis Rp : rng RNG P0 NO.
  Hypothesis Rpsh : rng RNG (P0 / 2 ^ 3 + 2147450880) ((P0 + NO - 1) / 2 ^ 3 - P0 / 2 ^ 3 + 1).

   
  Lemma ialit_go : GzipOutputMemory.writable s6a_segs M P0 NO -> left <> 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw (pca_arm LIT)) M s6a_rom) (mkst R' (zw pca_disp) (lit_mem M FA S P0 put len) s6a_rom)
      /\ getr R' 29 = zw (left - 1) /\ (forall q, reg_in q [11; 12; 13; 14; 29]%bv = false -> getr R' q = getr R q).
  Proof using H9 H30 H28 H22 H7 H25 HFA HS HZ HP HPN Hput Hl Hpl Hlen Hret DSF DPF DPS AmF AmS AmZ ZS ZZ C448 C504
              C488 C296 C368 CL W448 W8 Rf Rs Rsh Rz Rzsh AmP Zp Rp Rpsh.
    intros WP L0.
    assert (B92 : 0 <= (S + 108) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (B8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (C504' : cell s6a_segs M (FA + 488) 8 ((S + 108) / 2 ^ 3)) by (rewrite <- Z.shiftr_div_pow2 by lia; exact C504).
    pose proof (shadow_of_range (P0 + put) ltac:(lia)) as Rx; rewrite shadow_of_div in Rx.
    destruct (sh_byte s6a_segs M P0 NO (P0 + put) Zp ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k & Hk & Hok & Rk).
    unfold SHB in H25, Rx.
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF; hide DPF; hide DPS.
    replace (pca_arm LIT) with (addr! (AddrAS.f_inflate + 0x9a4)) by (vm_compute; reflexivity).
    unfold pca_disp, lit_mem. symex_pc_lit.
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symF_open s6a_segs ialitD_C 30%nat [true; true; true; true]
        [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 40%nat); RVal (ELit 0); RVal (EVar 41%nat)]
        [(9, EVar 32%nat); (29, EVar 33%nat); (31, EVar 34%nat); (30, EAdd (EVar 35%nat) (ELit 2147450880));
         (1, EVar 36%nat); (21, ELit 2147450880)]
        [(32%nat, 2^59); (33%nat, 2^31); (34%nat, 2^48); (35%nat, 2^57); (36%nat, 2^48); (37%nat, 2^47);
         (38%nat, 2^57); (40%nat, 2^32); (41%nat, 2^15)]
        NoRegions [FA; left; S + 108; (S + 8) / 2 ^ 3; S + 8; P0 + put; (S + 108) / 2 ^ 3; 0; len; BAD]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAS.f_inflate + 0x9a4))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      15: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      14: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      13: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      12: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      11: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      5: symF_cut_sok.
      14: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      13: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      12: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      11: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      10: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      9: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      8: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      7: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      6: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      5: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      20: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      19: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      18: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      17: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      16: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      15: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      14: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      13: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      12: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      11: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      10: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      9: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      8: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      7: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      6: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      5: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      4: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      3: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      2: symF_cut_pins.
      7: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      6: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      5: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      4: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      3: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      2: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      1: symF_cut_sc.
      13: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      12: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      11: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      10: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      9: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      8: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      7: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      6: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      5: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      4: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      3: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      2: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      1: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      all: try exact Rk.
      all: try sh_rd.
      all: try sh_sep.
      all: try sh_sep1.
      all: try side.
      all: try (unfold BAD; lia).
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IALG0" G end.
      exists R'. split; [hms Hms|].
      split; [regv HR (29%bv : reg)|].
      fr_done Hfr.
    - pose proof (addr_slow1 (P0 + put) k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symF_open s6a_segs ialitD_C 30%nat [true; true; false; false; true]
        [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (ELit 0); RVal (EVar 41%nat)]
        [(9, EVar 32%nat); (29, EVar 33%nat); (31, EVar 34%nat); (30, EAdd (EVar 35%nat) (ELit 2147450880));
         (1, EVar 36%nat); (21, ELit 2147450880)]
        [(32%nat, 2^59); (33%nat, 2^31); (34%nat, 2^48); (35%nat, 2^57); (36%nat, 2^48); (37%nat, 2^47);
         (38%nat, 2^57); (39%nat, 8); (40%nat, 2^32); (41%nat, 2^15)]
        NoRegions [FA; left; S + 108; (S + 8) / 2 ^ 3; S + 8; P0 + put; (S + 108) / 2 ^ 3; k; len; BAD]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAS.f_inflate + 0x9a4))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      15: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      14: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      13: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      12: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      11: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      5: symF_cut_sok.
      14: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      13: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      12: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      11: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      10: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      9: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      8: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      7: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      6: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      5: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      22: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      21: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      20: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      19: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      18: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      17: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      16: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      15: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      14: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      13: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      12: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      11: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      10: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      9: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      8: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      7: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      6: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      5: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      4: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      3: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      2: symF_cut_pins.
      7: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      6: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      5: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      4: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      3: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      2: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      1: symF_cut_sc.
      14: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      13: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      12: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      11: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      10: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      9: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      8: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      7: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      6: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      5: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      4: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      3: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      2: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      1: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M P0 NO); [exact WP|lia|lia|lia|lia]]; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (unfold BAD; lia)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
      all: try exact Rk.
      all: try sh_rd.
      all: try sh_sep.
      all: try sh_sep1.
      all: try side.
      all: try (unfold BAD; lia).
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IALG1" G end.
      exists R'. split; [hms Hms|].
      split; [regv HR (29%bv : reg)|].
      fr_done Hfr.
  Qed.
Definition scio_literal (destination : GzipDecompStaticOutputA.inside P0 NO) :=
  ialit_go (GzipDecompStaticOutputA.writable M P0 NO destination).
End Lit.
End FXG.
