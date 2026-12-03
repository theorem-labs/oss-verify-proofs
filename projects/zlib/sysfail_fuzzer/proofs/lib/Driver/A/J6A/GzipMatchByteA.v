(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflA_Mt1a.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.
 
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.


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
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac regv HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q; first [reflexivity | f_equal; rewrite ?szwrap32_small, ?szwrap64_small by lia; lia].
 
Local Ltac regm HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q; rewrite ?szwrap32_small, ?szwrap64_small by lia; rewrite ?(Z.mod_small _ (2 ^ 32)) by lia;
  first [reflexivity | f_equal; lia].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.

Section Trip.
  Variables (M : word -> option byte) (R : bvmap 5 word) (F Q n b kF kQ : Z).
  Variable RNG : footprint.
  Hypothesis H25 : getr R 21 = zw 2147450880.
  Hypothesis H11 : getr R 11 = zw F.
  Hypothesis H14 : getr R 14 = zw F.
  Hypothesis H12 : getr R 12 = zw Q.
  Hypothesis H17 : getr R 17 = zw Q.
  Hypothesis H16 : getr R 16 = zw n.
  Hypothesis HF : 0 <= F < 2 ^ 47.
  Hypothesis HQ : 0 <= Q < 2 ^ 47.
  Hypothesis Hn : 1 <= n < 2 ^ 31.
  Hypothesis Hb : 0 <= b < 2 ^ 8.
  Hypothesis CF : cell s6a_segs M F 1 b.
  Hypothesis SF : exists bs, rdn s6a_segs M (zw (F / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = kF.
  Hypothesis OF : addr_ok F kF.
  Hypothesis KF : 0 <= kF < 8.
  Hypothesis SQ : exists bs, rdn s6a_segs M (zw (Q / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = kQ.
  Hypothesis OQ : addr_ok Q kQ.
  Hypothesis KQ : 0 <= kQ < 8.
  Hypothesis WQ : forall x : word, Q <= bv_unsigned x < Q + 1 -> wview s6a_segs M x <> None.
  Hypothesis RF1 : rng RNG F 1.
  Hypothesis RQ1 : rng RNG Q 1.
  Hypothesis RFs : rng RNG (F / 2 ^ 3 + 2147450880) 1.
  Hypothesis RQs : rng RNG (Q / 2 ^ 3 + 2147450880) 1.

   
  Lemma iamt_body :
    exists R', mstepsF s6a_segs RNG (mkst R (zw ia_MLOOP) M s6a_rom)
                 (mkst R' (zw ia_MBR) (wbytes M (zw Q) (Z_to_le_bytes 1 b)) s6a_rom)
      /\ getr R' 11 = zw (F + 1) /\ getr R' 14 = zw (F + 1) /\ getr R' 12 = zw (Q + 1) /\ getr R' 17 = zw (Q + 1)
      /\ getr R' 16 = zw (n - 1) /\ getr R' 6 = zw (Q + 1)
       
      /\ (forall q, reg_in q [5; 6; 7; 11; 12; 14; 16; 17]%bv = false -> getr R' q = getr R q).
  Proof using H25 H11 H14 H12 H17 H16 HF HQ Hn Hb CF SF OF KF SQ OQ KQ WQ RF1 RQ1 RFs RQs.
    unfold ia_MLOOP, ia_MBR. symex_pc_lit.
    destruct (Z.eq_dec kF 0) as [EF|NF]; destruct (Z.eq_dec kQ 0) as [EQ|NQ].
    - subst kF kQ.
      symF_open s6a_segs iamtB_C 24%nat [false; false]
        [RVal (ELit 0); RVal (ELit 0); RVal (EVar 35%nat)]
        [(21, ELit 2147450880); (11, EVar 32%nat); (14, EVar 32%nat); (12, EVar 33%nat); (17, EVar 33%nat);
         (16, EVar 34%nat)]
        [(32%nat, 2^47); (33%nat, 2^47); (34%nat, 2^31); (35%nat, 2^8)]
        NoRegions [F; Q; n; b]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAS.f_inflate + 0x3994))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      6-9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      5: symF_cut_sok.
      5-9: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M Q 1); [exact WQ|lia|lia|lia|lia]]; (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      4: symF_cut_fb.
      3: symF_cut_vb.
      3-10: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M Q 1); [exact WQ|lia|lia|lia|lia]]; (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      2: symF_cut_pins.
      2-7: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M Q 1); [exact WQ|lia|lia|lia|lia]]; (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      1: symF_cut_sc.
      1-5: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M Q 1); [exact WQ|lia|lia|lia|lia]]; (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      all: try solve [apply (GzipOutputMemory.store s6a_segs M Q 1); [exact WQ|lia|lia|lia|lia]].
      all: try exact SF.
      all: try exact SQ.
      all: try side.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAMB00" G end.
      exists R'. split; [exact Hms|].
      split; [regv HR (11%bv : reg)|]. split; [regv HR (14%bv : reg)|]. split; [regv HR (12%bv : reg)|].
      split; [regv HR (17%bv : reg)|]. split; [regv HR (16%bv : reg)|]. split; [regv HR (6%bv : reg)|].
      fr_done Hfr.
    - subst kF. pose proof (addr_slow1 Q kQ ltac:(lia) OQ NQ) as (Hq1 & Hq2).
      symF_open s6a_segs iamtB_C 26%nat [false; true; true]
        [RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 35%nat)]
        [(21, ELit 2147450880); (11, EVar 32%nat); (14, EVar 32%nat); (12, EVar 33%nat); (17, EVar 33%nat);
         (16, EVar 34%nat)]
        [(32%nat, 2^47); (33%nat, 2^47); (34%nat, 2^31); (35%nat, 2^8); (36%nat, 8)]
        NoRegions [F; Q; n; b; kQ]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAS.f_inflate + 0x3994))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      6-9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      5: symF_cut_sok.
      5-9: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M Q 1); [exact WQ|lia|lia|lia|lia]]; (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      4: symF_cut_fb.
      3: symF_cut_vb.
      3-12: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M Q 1); [exact WQ|lia|lia|lia|lia]]; (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      2: symF_cut_pins.
      2-7: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M Q 1); [exact WQ|lia|lia|lia|lia]]; (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      1: symF_cut_sc.
      1-6: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M Q 1); [exact WQ|lia|lia|lia|lia]]; (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      all: try solve [apply (GzipOutputMemory.store s6a_segs M Q 1); [exact WQ|lia|lia|lia|lia]].
      all: try exact SF.
      all: try exact SQ.
      all: try side.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAMB01" G end.
      exists R'. split; [exact Hms|].
      split; [regv HR (11%bv : reg)|]. split; [regv HR (14%bv : reg)|]. split; [regv HR (12%bv : reg)|].
      split; [regv HR (17%bv : reg)|]. split; [regv HR (16%bv : reg)|]. split; [regv HR (6%bv : reg)|].
      fr_done Hfr.
    - subst kQ. pose proof (addr_slow1 F kF ltac:(lia) OF NF) as (Hf1 & Hf2).
      symF_open s6a_segs iamtB_C 26%nat [true; true; false]
        [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 35%nat)]
        [(21, ELit 2147450880); (11, EVar 32%nat); (14, EVar 32%nat); (12, EVar 33%nat); (17, EVar 33%nat);
         (16, EVar 34%nat)]
        [(32%nat, 2^47); (33%nat, 2^47); (34%nat, 2^31); (35%nat, 2^8); (36%nat, 8)]
        NoRegions [F; Q; n; b; kF]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAS.f_inflate + 0x3994))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      6-9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      5: symF_cut_sok.
      5-9: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M Q 1); [exact WQ|lia|lia|lia|lia]]; (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      4: symF_cut_fb.
      3: symF_cut_vb.
      3-12: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M Q 1); [exact WQ|lia|lia|lia|lia]]; (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      2: symF_cut_pins.
      2-7: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M Q 1); [exact WQ|lia|lia|lia|lia]]; (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      1: symF_cut_sc.
      1-6: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M Q 1); [exact WQ|lia|lia|lia|lia]]; (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      all: try solve [apply (GzipOutputMemory.store s6a_segs M Q 1); [exact WQ|lia|lia|lia|lia]].
      all: try exact SF.
      all: try exact SQ.
      all: try side.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAMB10" G end.
      exists R'. split; [exact Hms|].
      split; [regv HR (11%bv : reg)|]. split; [regv HR (14%bv : reg)|]. split; [regv HR (12%bv : reg)|].
      split; [regv HR (17%bv : reg)|]. split; [regv HR (16%bv : reg)|]. split; [regv HR (6%bv : reg)|].
      fr_done Hfr.
    - pose proof (addr_slow1 F kF ltac:(lia) OF NF) as (Hf1 & Hf2).
      pose proof (addr_slow1 Q kQ ltac:(lia) OQ NQ) as (Hq1 & Hq2).
      symF_open s6a_segs iamtB_C 28%nat [true; true; true; true]
        [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 35%nat)]
        [(21, ELit 2147450880); (11, EVar 32%nat); (14, EVar 32%nat); (12, EVar 33%nat); (17, EVar 33%nat);
         (16, EVar 34%nat)]
        [(32%nat, 2^47); (33%nat, 2^47); (34%nat, 2^31); (35%nat, 2^8); (36%nat, 8); (37%nat, 8)]
        NoRegions [F; Q; n; b; kF; kQ]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAS.f_inflate + 0x3994))) M s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      6-9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      5: symF_cut_sok.
      5-9: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M Q 1); [exact WQ|lia|lia|lia|lia]]; (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      4: symF_cut_fb.
      3: symF_cut_vb.
      3-14: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M Q 1); [exact WQ|lia|lia|lia|lia]]; (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      2: symF_cut_pins.
      2-7: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M Q 1); [exact WQ|lia|lia|lia|lia]]; (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      1: symF_cut_sc.
      1-7: (symF_go; try solve [apply (GzipOutputMemory.store s6a_segs M Q 1); [exact WQ|lia|lia|lia|lia]]; (try exact SF); (try exact SQ); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
      all: try solve [apply (GzipOutputMemory.store s6a_segs M Q 1); [exact WQ|lia|lia|lia|lia]].
      all: try exact SF.
      all: try exact SQ.
      all: try side.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAMB11" G end.
      exists R'. split; [exact Hms|].
      split; [regv HR (11%bv : reg)|]. split; [regv HR (14%bv : reg)|]. split; [regv HR (12%bv : reg)|].
      split; [regv HR (17%bv : reg)|]. split; [regv HR (16%bv : reg)|]. split; [regv HR (6%bv : reg)|].
      fr_done Hfr.
  Qed.
End Trip.
End FXG.
