(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflA_Mt1a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipOutputMemory.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A Require Import SymSplitF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InflateGarbBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6BP Require Import IbA_LenSp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflCtx6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflA_Mt1aPO InflA_Mt1aW1 InflA_Mt1aW2 InflA_Mt1aW3 InflA_Mt1aW4.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Local Ltac lia_hd :=
  first [ lia
        | match goal with H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA.IbA_LenFast2a.lhd ?P |- _ => let A := fresh in assert (A : P) by exact H; lia end
        | match goal with H1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA.IbA_LenFast2a.lhd ?P1, H2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA.IbA_LenFast2a.lhd ?P2 |- _ =>
            let A := fresh in let B := fresh in assert (A : P1) by exact H1; assert (B : P2) by exact H2; lia end ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia_hd ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac regv HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q; first [reflexivity | f_equal; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap32_small, ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia; lia].
                                         
Local Ltac regm HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap32_small, ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia; rewrite ?(Z.mod_small _ (2 ^ 32)) by lia;
  first [reflexivity | f_equal; lia].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.
Local Ltac sh_sep1 :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450880 + 1 <= _ \/ _ =>
      replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia; sh_sep
  end.
                                                                                      
Local Ltac ub_null :=
  lazymatch goal with
  | |- Z.lxor (if 0 <? ?a then 1 else 0) (if ?t <? 1 then 1 else 0) <> 0 =>
      destruct (Z.ltb_spec 0 a); [| exfalso; lia];
      destruct (Z.ltb_spec t 1); [exfalso | cbn; discriminate];
      rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small in * by lia; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small in * by lia;
      rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap32_small in * by lia; rewrite ?Z.mod_small in * by lia;
      first [ lia
            | lazymatch goal with
              | Hlt : Z.lxor ?x ?y < 1 |- _ =>
                  assert (Z.lxor x y <> 0) by (let E := fresh in intro E; apply Z.lxor_eq in E; lia);
                  assert (0 <= Z.lxor x y) by (apply Z.lxor_nonneg; lia); lia
              end ]
  end.

Section Trip.
  Variables (Mb : word -> option byte) (Rb : bvmap 5 word) (fa pa n b kF kQ : Z).
  Variable RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
  Hypothesis H25 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr Rb 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 2147450880.
  Hypothesis H12 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr Rb 12 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw fa.
  Hypothesis H14 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr Rb 14 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw fa.
  Hypothesis H11 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr Rb 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw pa.
  Hypothesis H16 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr Rb 16 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw pa.
  Hypothesis H13 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr Rb 13 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw n.
  Hypothesis HF : 0 < fa < 2 ^ 47.
  Hypothesis HQ : 0 < pa < 2 ^ 47.
  Hypothesis Hn : 1 <= n < 2 ^ 31.
  Hypothesis Hb : 0 <= b < 2 ^ 8.
  Hypothesis CF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs Mb fa 1 b.
  Hypothesis SF : exists bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs Mb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (fa / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = kF.
  Hypothesis OF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.addr_ok fa kF.
  Hypothesis KF : 0 <= kF < 8.
  Hypothesis SQ : exists bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs Mb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (pa / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = kQ.
  Hypothesis OQ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.addr_ok pa kQ.
  Hypothesis KQ : 0 <= kQ < 8.
  Hypothesis WQ : forall x : word, pa <= bv_unsigned x < pa + 1 -> wview s6a_segs Mb x <> None.
  Hypothesis RF1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG fa 1.
  Hypothesis RQ1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG pa 1.
  Hypothesis RFs : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (fa / 2 ^ 3 + 2147450880) 1.
  Hypothesis RQs : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (pa / 2 ^ 3 + 2147450880) 1.

                                                                                                               
                                                                                                                    
                                                                                                                  
                                                                                                            
  Local Ltac trip_run brs rds vals :=
    let R' := fresh "R'" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
    symexF s6a_segs iamtB_C 40%nat brs rds
      [(21, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2147450880); (12, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32%nat); (14, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32%nat); (11, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33%nat); (16, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33%nat);
       (13, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34%nat)]
      [(32%nat, 2^47); (33%nat, 2^47); (34%nat, 2^31); (35%nat, 2^8); (36%nat, 8); (37%nat, 8)]
      NoRegions vals
      NoVals F0 F0' RNG
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst Rb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0x448c))) Mb OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) R' HR Hfr Hms.

  Local Ltac trip_fin HR Hfr Hms :=
    split; [first [exact Hms | hms Hms]|];
    split; [regv HR (14%bv : reg)|]; split; [regv HR (12%bv : reg)|]; split; [regv HR (11%bv : reg)|];
    split; [regv HR (16%bv : reg)|]; split; [regv HR (10%bv : reg)|]; split; [regv HR (13%bv : reg)|];
    fr_done Hfr.

                                                        
  Lemma iamt_body :
    exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst Rb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ia_MLOOP) Mb OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ia_MBR) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw pa) (Z_to_le_bytes 1 b)) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 14 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (fa + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (fa + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (pa + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 16 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (pa + 1)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (pa + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (n - 1)
      /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [5; 6; 10; 11; 12; 13; 14; 16; 17]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr Rb q).
  Proof.
    unfold ia_MLOOP, ia_MBR. symex_pc_lit.
    destruct (Z.eq_dec kF 0) as [EF|NF]; destruct (Z.eq_dec kQ 0) as [EQ|NQ].
    - subst kF kQ.
      trip_run [true; true; false; false] [RVal (ELit 0); RVal (ELit 0); RVal (EVar 35%nat)] [fa; pa; n; b].
      all: try solve [apply (GzipOutputMemory.store s6a_segs Mb pa 1); [exact WQ|lia|lia|lia|lia]].
      all: try exact SF.
      all: try exact SQ.
      all: try side.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAMB00" G end.
      exists R'. trip_fin HR Hfr Hms.
    - subst kF. pose proof (addr_slow1 pa kQ ltac:(lia) OQ NQ) as (Hq1 & Hq2).
      trip_run [true; true; false; true; true] [RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 35%nat)]
        [fa; pa; n; b; kQ].
      all: try solve [apply (GzipOutputMemory.store s6a_segs Mb pa 1); [exact WQ|lia|lia|lia|lia]].
      all: try exact SF.
      all: try exact SQ.
      all: try side.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAMB01" G end.
      exists R'. trip_fin HR Hfr Hms.
    - subst kQ. pose proof (addr_slow1 fa kF ltac:(lia) OF NF) as (Hf1 & Hf2).
      trip_run [true; true; true; true; false] [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 35%nat)]
        [fa; pa; n; b; kF].
      all: try solve [apply (GzipOutputMemory.store s6a_segs Mb pa 1); [exact WQ|lia|lia|lia|lia]].
      all: try exact SF.
      all: try exact SQ.
      all: try side.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAMB10" G end.
      exists R'. trip_fin HR Hfr Hms.
    - pose proof (addr_slow1 fa kF ltac:(lia) OF NF) as (Hf1 & Hf2).
      pose proof (addr_slow1 pa kQ ltac:(lia) OQ NQ) as (Hq1 & Hq2).
      trip_run [true; true; true; true; true; true] [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 35%nat)]
        [fa; pa; n; b; kF; kQ].
      all: try solve [apply (GzipOutputMemory.store s6a_segs Mb pa 1); [exact WQ|lia|lia|lia|lia]].
      all: try exact SF.
      all: try exact SQ.
      all: try side.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAMB11" G end.
      exists R'. trip_fin HR Hfr Hms.
  Qed.
End Trip.
End FXG.
