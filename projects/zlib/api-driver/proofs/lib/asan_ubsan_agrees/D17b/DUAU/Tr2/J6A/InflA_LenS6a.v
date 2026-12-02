                                                                                                                   
                                                                                                                                                                                                                   
                                                                                                                   
                        
                                                                                                                                                                                                                 
                                                                                                                   
                                                                                                                    
                                                                                                            
                                                                                                                 
                                                                                                                  
                                                                                                             
                                                                                                             
                                                                                              
                                                                                                                   
                           
                                                                                                                
                                                                                                         
                                                                                                              
                                                                                                              
                  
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
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2a.here_w_e000 by lia;
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP.IbA_LenSp.ls_idx2_probe, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP.IbA_LenSp.ls_idx2_pull by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2a.idx2_plain, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2a.idx2_plain_pull by lia;
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.zalu_sll_small by lia; rewrite ?Z.mod_small by lia.
Local Ltac ls_side TAB :=
  idx2;
  lazymatch goal with
  | |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw _) 2 = Some bs /\ bytes_le_to_Z bs = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val _ =>
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.ctab_read_val OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ _ _ _ _ _ TAB); lia
  | |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw _) 2 = Some bs /\ bytes_le_to_Z bs = _ mod 65536 =>
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS1a.ctab_read_lo16 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ _ _ _ _ _ TAB); lia
  end.
                                                                                        
Local Ltac ub_null :=
  idx2;
  lazymatch goal with
  | |- Z.lxor _ (if ?t <? 1 then 1 else 0) <> 0 => destruct (Z.ltb_spec t 1); [exfalso; lia | cbn; discriminate]
  end.
Local Ltac allside TAB :=
  try idx2; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx2; symexF_acc);
  try (idx2; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS1a.here_bits_lo16; lia);
  try ub_null;
  try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
Local Ltac symF_untag := lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_todo _ ?G => change G; cbv beta iota; symex_cbn end.
                                                         
Local Ltac regq HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q; idx2; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS1a.here_bits_lo16;
  first [ reflexivity
        | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP.IbA_LenSp.ls_mask_reg by lia; reflexivity
        | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.zalu_srl_small by lia; reflexivity
        | f_equal; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; lia
        | match goal with |- ?G => idtac "REGQ" r G end; fail ].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.

Definition ials_C2 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x3b0c)).                               
Definition ials_H2 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x3a44)).                                    
Definition ialsL_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [ials_C2; ials_H2] [].

                                                                          
Section Link.
  Variables (Mb : word -> option byte) (Rb : bvmap 5 word) (FA A n i hold bits np have : Z) (tab : Z -> Z).
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis H12 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w (tab i)).
  Hypothesis H30 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i)).
  Hypothesis H29 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w (tab i) / 2 ^ 8).
  Hypothesis H23 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold.
  Hypothesis H5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits.
  Hypothesis H16 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw A.
  Hypothesis H17 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1.
  Hypothesis H28 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw np.
  Hypothesis H31 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have.
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HA : 0 < A.
  Hypothesis HAn : A + 4 * n <= 2 ^ 47.
  Hypothesis Hi : 0 <= i < n.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) <= bits < 64.
  Hypothesis Hnp : 0 <= np <= 2 ^ 47.
  Hypothesis Hhv : 0 <= have < 2 ^ 31.
  Hypothesis Hop : 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i) <= 15.
  Hypothesis Hbo : 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i) <= 15.
  Hypothesis Hix : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) hold < n.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 544.
  Hypothesis AmA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng A (4 * n).
  Hypothesis ZA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb A (4 * n).
  Hypothesis TAB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb A 4 4 n tab.
  Hypothesis DAF : A + 4 * n <= FA \/ FA + 544 <= A.
  Hypothesis W536 : forall x : word, FA + 536 <= bv_unsigned x < FA + 544 -> Mb x <> None.
  Hypothesis Rf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 544.
  Hypothesis RA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG A (4 * n).
  Hypothesis RAsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (A / 2 ^ 3 + 2147450880) ((A + 4 * n - 1) / 2 ^ 3 - A / 2 ^ 3 + 1).

  Local Ltac pre :=
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_bits_range (tab i)) as Rcb; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_val_range (tab i)) as Rcv;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_op_range (tab i)) as Rco; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2a.here_w_range (tab i)) as Rhw;
    assert (Rhs : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w (tab i) / 2 ^ 8 < 2 ^ 24)
      by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in H25; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS1a.ials_B; symex_pc_lit;
    let hide H := (let T := type of H in change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd T) in H) in hide DAF.

  Local Ltac dec_run cfg brs rds vals :=
    let R' := fresh "R'" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
    symexF s6a_segs cfg 80%nat brs rds
      [(12, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat); (30, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat); (29, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34%nat); (23, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat); (5, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36%nat);
       (16, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 37%nat); (17, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 1); (28, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 38%nat); (31, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 39%nat); (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 40%nat); (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)]
      [(32%nat, 2^32); (33%nat, 256); (34%nat, 2^24); (35%nat, 2^64); (36%nat, 64); (37%nat, 2^47); (38%nat, 2^48);
       (39%nat, 2^31); (40%nat, 2^59); (41%nat, 65536); (42%nat, 65536)]
      NoRegions vals
      NoVals F0 F0' RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x3970))) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R' HR Hfr Hms.
  Local Ltac dec_run_open cfg brs rds vals :=
    let R' := fresh "R'" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
    symF_open s6a_segs cfg 80%nat brs rds
      [(12, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat); (30, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat); (29, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34%nat); (23, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat); (5, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36%nat);
       (16, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 37%nat); (17, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 1); (28, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 38%nat); (31, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 39%nat); (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 40%nat); (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)]
      [(32%nat, 2^32); (33%nat, 256); (34%nat, 2^24); (35%nat, 2^64); (36%nat, 64); (37%nat, 2^47); (38%nat, 2^48);
       (39%nat, 2^31); (40%nat, 2^59); (41%nat, 65536); (42%nat, 65536)]
      NoRegions vals
      NoVals F0 F0' RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x3970))) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R' HR Hfr Hms.

  Definition ialk_mem : word -> option BvBase.byte := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 np).

                                                                                                                    
                                                                                                                 
                                                                                                           
                                                                                                              
                                                                                                                  
                                                                                                                 
                                                                                                              
  Lemma ialink : forall hit : bool,
    (if hit then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) hold)) <= bits
     else bits < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) hold))) ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS1a.ials_B) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if hit then ials_C2 else ials_H2)) ialk_mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) hold)))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) hold)) / 2 ^ 8)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.ones (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i)))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val (tab i))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 12; 13; 14; 19; 20; 22; 25; 26; 31]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros hit Ht. pre.
    pose proof (ls_idx2_nonneg (tab i) hold) as I0.
    pose proof (code_bits_range (tab (ls_idx2 (tab i) hold))) as Rb2.
    pose proof (code_val_range (tab (ls_idx2 (tab i) hold))) as Rv2.
    pose proof (Z.mod_pos_bound (tab (ls_idx2 (tab i) hold)) 65536 ltac:(lia)) as Rlo2.
    unfold ials_C2, ials_H2, ialk_mem, here_w. unfold ls_idx2 in *.
    pose proof (idx2_small hold (code_bits (tab i) + code_op (tab i)) (code_bits (tab i)) (code_val (tab i))
                  ltac:(lia) ltac:(lia) ltac:(lia)) as Hsm.
    destruct hit.
    - dec_run_open ialsL_C [false; true; true; true; true; false; false; true]
        [RVal (ELit 0); RVal (ELit 0); RVal (EVar 41%nat); RVal (EVar 42%nat)]
        [here_w (tab i); code_bits (tab i); here_w (tab i) / 2 ^ 8; hold; bits; A; np; have; FA;
         code_val (tab (code_val (tab i) + Z.shiftr (BITSv hold (code_bits (tab i) + code_op (tab i)))
                                             (code_bits (tab i))));
         tab (code_val (tab i) + Z.shiftr (BITSv hold (code_bits (tab i) + code_op (tab i))) (code_bits (tab i)))
           mod 65536].
      6: symF_cut_acc.
      10: first [ solve [ symF_untag; idx2; (idx2; symexF_acc) ] | (symF_go; (allside TAB)) ].
      9: first [ solve [ symF_untag; idx2; (idx2; symexF_acc) ] | (symF_go; (allside TAB)) ].
      8: first [ solve [ symF_untag; idx2; (idx2; symexF_acc) ] | (symF_go; (allside TAB)) ].
      7: first [ solve [ symF_untag; idx2; (idx2; symexF_acc) ] | (symF_go; (allside TAB)) ].
      6: (symF_go; (allside TAB)).
      5: symF_cut_sok.
      9: (symF_go; (allside TAB)).
      8: (symF_go; (allside TAB)).
      7: first [ solve [ symF_go; idx2; (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end) ] | (symF_go; (allside TAB)) ].
      6: first [ solve [ symF_go; idx2; (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end) ] | (symF_go; (allside TAB)) ].
      5: (symF_go; (allside TAB)).
      4: symF_cut_fb.
      3: symF_cut_vb.
      24: (symF_go; (allside TAB)).
      23: (symF_go; (allside TAB)).
      22: (symF_go; (allside TAB)).
      21: (symF_go; (allside TAB)).
      20: (symF_go; (allside TAB)).
      19: (symF_go; (allside TAB)).
      18: (symF_go; (allside TAB)).
      17: (symF_go; (allside TAB)).
      16: (symF_go; (allside TAB)).
      15: (symF_go; (allside TAB)).
      14: (symF_go; (allside TAB)).
      13: (symF_go; (allside TAB)).
      12: (symF_go; (allside TAB)).
      11: (symF_go; (allside TAB)).
      10: (symF_go; (allside TAB)).
      9: (symF_go; (allside TAB)).
      8: (symF_go; (allside TAB)).
      7: (symF_go; (allside TAB)).
      6: (symF_go; (allside TAB)).
      5: (symF_go; (allside TAB)).
      4: (symF_go; (allside TAB)).
      3: (symF_go; (allside TAB)).
      2: symF_cut_pins.
      12: (symF_go; (allside TAB)).
      11: (symF_go; (allside TAB)).
      10: (symF_go; (allside TAB)).
      9: (symF_go; (allside TAB)).
      8: (symF_go; (allside TAB)).
      7: (symF_go; (allside TAB)).
      6: (symF_go; (allside TAB)).
      5: (symF_go; (allside TAB)).
      4: (symF_go; (allside TAB)).
      3: (symF_go; (allside TAB)).
      2: (symF_go; (allside TAB)).
      1: symF_cut_sc.
      15: (symF_go; (allside TAB)).
      14: (symF_go; (allside TAB)).
      13: (symF_go; (allside TAB)).
      12: (symF_go; (allside TAB)).
      11: (symF_go; (allside TAB)).
      10: (symF_go; (allside TAB)).
      9: (symF_go; (allside TAB)).
      8: (symF_go; (allside TAB)).
      7: (symF_go; (allside TAB)).
      6: (symF_go; (allside TAB)).
      5: (symF_go; (allside TAB)).
      4: (symF_go; (allside TAB)).
      3: (symF_go; (allside TAB)).
      2: (symF_go; (allside TAB)).
      1: (symF_go; (allside TAB)).
      all: allside TAB.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IALH" G end.
      exists R'. split; [hms Hms|].
      split; [regq HR (12%bv : reg)|]. split; [regq HR (26%bv : reg)|]. split; [regq HR (20%bv : reg)|].
      split; [regq HR (19%bv : reg)|]. split; [regq HR (22%bv : reg)|]. split; [regq HR (25%bv : reg)|].
      split; [regq HR (14%bv : reg)|].
      fr_done Hfr.
    - dec_run_open ialsL_C [false; true; true; true; true; false; false; false]
        [RVal (ELit 0); RVal (ELit 0); RVal (EVar 41%nat); RVal (EVar 42%nat)]
        [here_w (tab i); code_bits (tab i); here_w (tab i) / 2 ^ 8; hold; bits; A; np; have; FA;
         code_val (tab (code_val (tab i) + Z.shiftr (BITSv hold (code_bits (tab i) + code_op (tab i)))
                                             (code_bits (tab i))));
         tab (code_val (tab i) + Z.shiftr (BITSv hold (code_bits (tab i) + code_op (tab i))) (code_bits (tab i)))
           mod 65536].
      6: symF_cut_acc.
      10: first [ solve [ symF_untag; idx2; (idx2; symexF_acc) ] | (symF_go; (allside TAB)) ].
      9: first [ solve [ symF_untag; idx2; (idx2; symexF_acc) ] | (symF_go; (allside TAB)) ].
      8: first [ solve [ symF_untag; idx2; (idx2; symexF_acc) ] | (symF_go; (allside TAB)) ].
      7: first [ solve [ symF_untag; idx2; (idx2; symexF_acc) ] | (symF_go; (allside TAB)) ].
      6: (symF_go; (allside TAB)).
      5: symF_cut_sok.
      9: (symF_go; (allside TAB)).
      8: (symF_go; (allside TAB)).
      7: first [ solve [ symF_go; idx2; (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end) ] | (symF_go; (allside TAB)) ].
      6: first [ solve [ symF_go; idx2; (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end) ] | (symF_go; (allside TAB)) ].
      5: (symF_go; (allside TAB)).
      4: symF_cut_fb.
      3: symF_cut_vb.
      24: (symF_go; (allside TAB)).
      23: (symF_go; (allside TAB)).
      22: (symF_go; (allside TAB)).
      21: (symF_go; (allside TAB)).
      20: (symF_go; (allside TAB)).
      19: (symF_go; (allside TAB)).
      18: (symF_go; (allside TAB)).
      17: (symF_go; (allside TAB)).
      16: (symF_go; (allside TAB)).
      15: (symF_go; (allside TAB)).
      14: (symF_go; (allside TAB)).
      13: (symF_go; (allside TAB)).
      12: (symF_go; (allside TAB)).
      11: (symF_go; (allside TAB)).
      10: (symF_go; (allside TAB)).
      9: (symF_go; (allside TAB)).
      8: (symF_go; (allside TAB)).
      7: (symF_go; (allside TAB)).
      6: (symF_go; (allside TAB)).
      5: (symF_go; (allside TAB)).
      4: (symF_go; (allside TAB)).
      3: (symF_go; (allside TAB)).
      2: symF_cut_pins.
      12: (symF_go; (allside TAB)).
      11: (symF_go; (allside TAB)).
      10: (symF_go; (allside TAB)).
      9: (symF_go; (allside TAB)).
      8: (symF_go; (allside TAB)).
      7: (symF_go; (allside TAB)).
      6: (symF_go; (allside TAB)).
      5: (symF_go; (allside TAB)).
      4: (symF_go; (allside TAB)).
      3: (symF_go; (allside TAB)).
      2: (symF_go; (allside TAB)).
      1: symF_cut_sc.
      15: (symF_go; (allside TAB)).
      14: (symF_go; (allside TAB)).
      13: (symF_go; (allside TAB)).
      12: (symF_go; (allside TAB)).
      11: (symF_go; (allside TAB)).
      10: (symF_go; (allside TAB)).
      9: (symF_go; (allside TAB)).
      8: (symF_go; (allside TAB)).
      7: (symF_go; (allside TAB)).
      6: (symF_go; (allside TAB)).
      5: (symF_go; (allside TAB)).
      4: (symF_go; (allside TAB)).
      3: (symF_go; (allside TAB)).
      2: (symF_go; (allside TAB)).
      1: (symF_go; (allside TAB)).
      all: allside TAB.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IALM" G end.
      exists R'. split; [hms Hms|].
      split; [regq HR (12%bv : reg)|]. split; [regq HR (26%bv : reg)|]. split; [regq HR (20%bv : reg)|].
      split; [regq HR (19%bv : reg)|]. split; [regq HR (22%bv : reg)|]. split; [regq HR (25%bv : reg)|].
      split; [regq HR (14%bv : reg)|].
      fr_done Hfr.
  Qed.
End Link.
End FXG.
