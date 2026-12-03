                                                                                                                   
                                                                                                                                                                                                                   
                                                                                                                   
                        
                                                                                                                                                                                                                 
                                                                                                                   
                                                                                                                    
                                                                                                                 
                                                                                                                 
                                                              
                                                                                                   
                                                                                                                
                                                                                                                    
                                                     
                                                                                                                  
                                                                                                                 
                                                                                                               
                                                         
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A Require Import SymSplitF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflDec6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP Require Import IbA_LenSp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbA_LenSym2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenS1a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Di1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Di2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenS4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenS6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac lia_hd :=
  first [ lia
        | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd ?P |- _ => let A := fresh in assert (A : P) by exact H; lia end
        | match goal with H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd ?P1, H2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd ?P2 |- _ =>
            let A := fresh in let B := fresh in assert (A : P1) by exact H1; assert (B : P2) by exact H2; lia end ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia_hd ]
  end.
Local Ltac sh_sep1 :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450880 + 1 <= _ \/ _ =>
      replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia; sh_sep
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hq]; reflexivity].
                       
Local Ltac idx2 :=
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2a.here_w_op, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2a.here_w_val, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2a.here_w_bits; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2a.here_w_op4 by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2a.here_w_bits5 by lia;
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2a.here_w_e000 by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.zalu_sll_small by lia; rewrite ?Z.mod_small by lia.
                                                         
Local Ltac regq HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q; idx2;
  first [ reflexivity
        | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.zalu_srl_small by lia; reflexivity
        | f_equal; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; lia
        | match goal with |- ?G => idtac "REGQ" r G end; fail ].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.

Definition iae2J_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS4a.ials_J] [].

                                                                                                               
                                              
Section End2.
  Variables (Mb : word -> option byte) (Rb : bvmap 5 word) (FA S t1 t2 hold b4 tb : Z).
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis H30 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t1).
  Hypothesis H29 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w t1 / 2 ^ 8).
  Hypothesis H12 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w t2).
  Hypothesis H15 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw b4.
  Hypothesis H22 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (tb + -64).
  Hypothesis H23 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold.
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis HSB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hcb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t1 <= 15.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hb4 : 0 <= b4 < 2 ^ 16.
  Hypothesis Htb : 0 <= tb < 2 ^ 8.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 544 <= S.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 544.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis ZS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb S 7176.
  Hypothesis C320 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 320) 8 ((S + 7164) / 2 ^ 3 + 2147450880).
  Hypothesis C216 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 216) 8 (S + 7164).
  Hypothesis W7148 : forall x : word, S + 7164 <= bv_unsigned x < S + 7168 -> Mb x <> None.
  Hypothesis Rf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 544.
  Hypothesis Rs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis Rsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Definition iaend2_mem : word -> option BvBase.byte :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 7164)) (Z_to_le_bytes 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t1)).

                                                                                                          
                                                                      
  Lemma iaend2 :
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS6a.ials_C2) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS4a.ials_J) iaend2_mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (b4 - (tb + -64)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op t2)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hold / 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t1)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 13; 15; 23]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    pose proof (code_bits_range t1) as Rcb. pose proof (here_w_range t1) as Rhw1. pose proof (here_w_range t2) as Rhw2.
    assert (Rhs : 0 <= here_w t1 / 2 ^ 8 < 2 ^ 24)
      by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (BBk : 0 <= (S + 7164) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    unfold SHB in HSB.
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF.
    unfold ials_C2, ials_J, iaend2_mem. symex_pc_lit.
    symF_open s6a_segs iae2J_C 30%nat [true]
      [RVal (EAdd (EVar 39%nat) (ELit 2147450880)); RVal (ELit 0); RVal (EVar 40%nat)]
      [(30, EVar 32%nat); (29, EVar 33%nat); (12, EVar 34%nat); (15, EVar 35%nat);
       (22, EAdd (EVar 36%nat) (ELit (-64))); (23, EVar 37%nat); (9, EVar 38%nat); (21, ELit 2147450880)]
      [(32%nat, 16); (33%nat, 2^24); (34%nat, 2^32); (35%nat, 2^16); (36%nat, 2^8); (37%nat, 2^64); (38%nat, 2^59);
       (39%nat, 2^57); (40%nat, 2^48)]
      NoRegions [code_bits t1; here_w t1 / 2 ^ 8; here_w t2; b4; tb; hold; FA; (S + 7164) / 2 ^ 3; S + 7164]
      NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (AddrAU.f_inflate + 0x3b0c))) Mb s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    9: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    8: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    7: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    6: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    5: symF_cut_sok.
    8: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    7: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    6: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    5: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    4: symF_cut_fb.
    3: symF_cut_vb.
    20: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    19: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    18: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    17: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    16: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    15: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    14: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    13: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    12: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    11: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    10: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    9: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    8: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    7: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    6: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    5: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    4: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    3: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    2: symF_cut_pins.
    9: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    8: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    7: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    6: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    5: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    4: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    3: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    2: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    1: symF_cut_sc.
    4: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    3: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    2: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    1: (symF_go; (try idx2); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    all: try idx2.
    all: try sh_rd.
    all: try sh_sep.
    all: try sh_sep1.
    all: try side.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAE2" G end.
    exists R'. split; [hms Hms|].
    split; [regq HR (15%bv : reg)|]. split; [regq HR (13%bv : reg)|]. split; [regq HR (23%bv : reg)|].
    fr_done Hfr.
  Qed.
End End2.
End FXG.
