                                                                                                                   
                                                                                                                                                                                                                   
                                                                                                                   
                        
                                                                                                                                                                                                                  
                                                                                                                   
                                                                                                                    
                                                                                                                 
                                                                                                       
                                                                                                      
                                                                                                           
                                    
                                                                                                             
                                                                                                          
                                                                     
                                                                                                               
                                                                                                                  
                                                                                                                 
                                                                                           
                                                                                                                 
                                                                                                                 
                                                                                                                  
                                                                                                                 
                                                                                                                  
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenS6a.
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

#[local] Definition ia2Lv_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_leave] [].

                                                                                                                 
                                                    
Section Pull2.
  Variables (Mb : word -> option byte) (Rb : bvmap 5 word) (FA A n i hold b np h byte P L tb : Z) (tab : Z -> Z).
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis H14 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw h.
  Hypothesis H11 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw np.
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw b.
  Hypothesis H23 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold.
  Hypothesis H20 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.ones (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i))).
  Hypothesis H30 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i)).
  Hypothesis H22 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (tb + -64).
  Hypothesis H19 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val (tab i)).
  Hypothesis H16 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw A.
  Hypothesis H17 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1.
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis HSB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HA : 0 < A.
  Hypothesis HAn : A + 4 * n <= 2 ^ 47.
  Hypothesis Hh : 0 <= hold < 2 ^ b.
  Hypothesis Hb : 0 <= b <= 48.
  Hypothesis Hop : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i) <= 15.
  Hypothesis Hbo : 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i) <= 15.
  Hypothesis Hhv : 1 <= h < 2 ^ 31.
  Hypothesis Hby : 0 <= byte < 256.
  Hypothesis Htb : 0 <= tb < 2 ^ 8.
  Hypothesis Hix : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) (hold + byte * 2 ^ b) < n.
  Hypothesis HP : 0 < P.
  Hypothesis HL : 0 < L.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hx : P <= np < P + L.
  Hypothesis Zp : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb P L.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 544.
  Hypothesis AmA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng A (4 * n).
  Hypothesis ZA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb A (4 * n).
  Hypothesis TAB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb A 4 4 n tab.
  Hypothesis DAF : A + 4 * n <= FA \/ FA + 544 <= A.
  Hypothesis Cp : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb np 1 byte.
  Hypothesis C536 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 536) 8 np.
  Hypothesis W536 : forall x : word, FA + 536 <= bv_unsigned x < FA + 544 -> Mb x <> None.
  Hypothesis Rf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 544.
  Hypothesis FpP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG P L.
  Hypothesis FpPs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).
  Hypothesis RA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG A (4 * n).
  Hypothesis RAsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (A / 2 ^ 3 + 2147450880) ((A + 4 * n - 1) / 2 ^ 3 - A / 2 ^ 3 + 1).

  Local Ltac pre :=
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_bits_range (tab i)) as Rcb; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_val_range (tab i)) as Rcv;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_op_range (tab i)) as Rco;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2_nonneg (tab i) (hold + byte * 2 ^ b)) as I0;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_bits_range (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) (hold + byte * 2 ^ b)))) as Rb2;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_val_range (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) (hold + byte * 2 ^ b)))) as Rv2;
    pose proof (Z.mod_pos_bound (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) (hold + byte * 2 ^ b))) 65536 ltac:(lia)) as Rlo2;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2a.idx2_small (hold + byte * 2 ^ b) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i))
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val (tab i)) ltac:(lia) ltac:(lia) ltac:(lia)) as Hsm;
    assert (Hb2 : 2 ^ b <= 2 ^ 48) by (apply Z.pow_le_mono_r; lia);
    assert (Hh' : 0 <= hold + byte * 2 ^ b < 2 ^ 56) by nia;
    assert (Hbb : 0 <= byte * 2 ^ b < 2 ^ 64) by nia;
    assert (Bm : 0 <= Z.ones (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i)) < 2 ^ 16)
      by (rewrite Z.ones_equiv;
          assert (2 ^ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i)) <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia);
          assert (0 < 2 ^ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i))) by (apply Z.pow_pos_nonneg; lia); lia);
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range np ltac:(lia)) as Rx; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in Rx;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in HSB, Rx; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS6a.ials_H2; symex_pc_lit;
    let hide H := (let T := type of H in change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd T) in H) in hide DAF.

  #[local] Definition ia2_pull_mem : word -> option BvBase.byte := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 (np + 1)).

                                                                                                           
                                                                                                          
                                                                                                               
                                                                                                      
                                                                                                            
                                                                                                           
                                                                                                            
                                               
  Local Ltac pull_run brs rds kv :=
    let R' := fresh "R'" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
    symexF s6a_segs ialsL_C 90%nat brs rds
      [(14, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat); (11, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat); (25, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34%nat); (23, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat); (20, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36%nat);
       (30, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 37%nat); (22, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 38%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit (-64))); (16, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 39%nat); (17, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 1);
       (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 40%nat); (19, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 42%nat); (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)]
      [(32%nat, 2^31); (33%nat, 2^47); (34%nat, 49); (35%nat, 2^48); (36%nat, 2^16); (37%nat, 256); (38%nat, 2^8);
       (39%nat, 2^47); (40%nat, 2^59); (41%nat, 256); (42%nat, 65536); (43%nat, 65536); (44%nat, 65536);
       (45%nat, 8)]
      NoRegions [h; np; b; hold; Z.ones (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i); tb; A; FA; byte;
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val (tab i);
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val (tab i)
                                + Z.shiftr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (hold + byte * 2 ^ b) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i)))
                                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i))));
                 tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val (tab i)
                      + Z.shiftr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (hold + byte * 2 ^ b) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i)))
                                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i))) mod 65536;
                 kv]
      NoVals F0 F0' RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x3a44))) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R' HR Hfr Hms.
  Local Ltac pull_run_open brs rds kv :=
    let R' := fresh "R'" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
    symF_open s6a_segs ialsL_C 90%nat brs rds
      [(14, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat); (11, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat); (25, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34%nat); (23, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat); (20, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36%nat);
       (30, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 37%nat); (22, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 38%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit (-64))); (16, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 39%nat); (17, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 1);
       (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 40%nat); (19, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 42%nat); (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)]
      [(32%nat, 2^31); (33%nat, 2^47); (34%nat, 49); (35%nat, 2^48); (36%nat, 2^16); (37%nat, 256); (38%nat, 2^8);
       (39%nat, 2^47); (40%nat, 2^59); (41%nat, 256); (42%nat, 65536); (43%nat, 65536); (44%nat, 65536);
       (45%nat, 8)]
      NoRegions [h; np; b; hold; Z.ones (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i); tb; A; FA; byte;
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val (tab i);
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val (tab i)
                                + Z.shiftr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (hold + byte * 2 ^ b) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i)))
                                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i))));
                 tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val (tab i)
                      + Z.shiftr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (hold + byte * 2 ^ b) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i)))
                                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i))) mod 65536;
                 kv]
      NoVals F0 F0' RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x3a44))) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R' HR Hfr Hms.

  Local Ltac pull_fin HR Hfr Hms :=
    split; [hms Hms|];
    split; [regq HR (23%bv : reg)|]; split; [regq HR (25%bv : reg)|]; split; [regq HR (14%bv : reg)|];
    split; [regq HR (11%bv : reg)|]; split; [regq HR (22%bv : reg)|]; split; [regq HR (12%bv : reg)|];
    split; [regq HR (26%bv : reg)|];
    fr_done Hfr.

  Lemma ia2_pull_t0 : forall hit : bool, hit = true -> forall k : Z, 0 <= k < 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.addr_ok np k ->
    (exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (np / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = k) -> k = 0 ->
    (if hit then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) (hold + byte * 2 ^ b))) <= b + 8
     else b + 8 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) (hold + byte * 2 ^ b)))) ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS6a.ials_H2) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if hit then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS6a.ials_C2 else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS6a.ials_H2)) ia2_pull_mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hold + byte * 2 ^ b) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (b + 8) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (h - 1)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (np + 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (tb - 8 + -64)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) (hold + byte * 2 ^ b))))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) (hold + byte * 2 ^ b))) / 2 ^ 8)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 13; 14; 22; 23; 25; 26; 31]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros hit Eh k Hk Hok Rk E0 Ht. subst hit. (pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_bits_range (tab i)) as Rcb; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_val_range (tab i)) as Rcv; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_op_range (tab i)) as Rco; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2_nonneg (tab i) (hold + byte * 2 ^ b)) as I0; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_bits_range (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) (hold + byte * 2 ^ b)))) as Rb2; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_val_range (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) (hold + byte * 2 ^ b)))) as Rv2; pose proof (Z.mod_pos_bound (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) (hold + byte * 2 ^ b))) 65536 ltac:(lia)) as Rlo2; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2a.idx2_small (hold + byte * 2 ^ b) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val (tab i)) ltac:(lia) ltac:(lia) ltac:(lia)) as Hsm). (assert (Hb2 : 2 ^ b <= 2 ^ 48) by (apply Z.pow_le_mono_r; lia)). (assert (Hh' : 0 <= hold + byte * 2 ^ b < 2 ^ 56) by nia). (assert (Hbb : 0 <= byte * 2 ^ b < 2 ^ 64) by nia). (assert (Bm : 0 <= Z.ones (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i)) < 2 ^ 16) by (rewrite Z.ones_equiv; assert (2 ^ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i)) <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia); assert (0 < 2 ^ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i))) by (apply Z.pow_pos_nonneg; lia); lia); pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range np ltac:(lia)) as Rx; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in Rx; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in HSB, Rx; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS6a.ials_H2; symex_pc_lit). (let hide H := (let T := type of H in change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd T) in H) in hide DAF).
    unfold ials_C2, ia2_pull_mem, here_w. unfold ls_idx2 in *. subst k.
    pull_run_open [true; true; true; false; true; true; false; false; true]
      [RVal (ELit 0); RVal (EVar 33%nat); RVal (EVar 41%nat); RVal (ELit 0); RVal (ELit 0);
       RVal (EVar 43%nat); RVal (EVar 44%nat)] 0.
    6: symF_cut_acc.
    14: first [ solve [ symF_untag; (try exact Rk); (idx2; symexF_acc) ] | (symF_go; (try exact Rk); (allside TAB)) ].
    13: first [ solve [ symF_untag; (try exact Rk); (idx2; symexF_acc) ] | (symF_go; (try exact Rk); (allside TAB)) ].
    12: first [ solve [ symF_untag; (try exact Rk); (idx2; symexF_acc) ] | (symF_go; (try exact Rk); (allside TAB)) ].
    11: first [ solve [ symF_untag; (try exact Rk); (idx2; symexF_acc) ] | (symF_go; (try exact Rk); (allside TAB)) ].
    10: (symF_go; (try exact Rk); (allside TAB)).
    9: (symF_go; (try exact Rk); (allside TAB)).
    8: (symF_go; (try exact Rk); (allside TAB)).
    7: (symF_go; (try exact Rk); (allside TAB)).
    6: (symF_go; (try exact Rk); (allside TAB)).
    5: symF_cut_sok.
    11: (symF_go; (try exact Rk); (allside TAB)).
    10: first [ solve [ symF_untag; (try exact Rk); idx2; side ] | (symF_go; (try exact Rk); (allside TAB)) ].
    9: first [ solve [ symF_untag; (try exact Rk); idx2; (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end) ] | (symF_go; (try exact Rk); (allside TAB)) ].
    8: first [ solve [ symF_untag; (try exact Rk); idx2; (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end) ] | (symF_go; (try exact Rk); (allside TAB)) ].
    7: (symF_go; (try exact Rk); (allside TAB)).
    6: (symF_go; (try exact Rk); (allside TAB)).
    5: (symF_go; (try exact Rk); (allside TAB)).
    4: symF_cut_fb.
    3: symF_cut_vb.
    30: (symF_go; (try exact Rk); (allside TAB)).
    29: (symF_go; (try exact Rk); (allside TAB)).
    28: (symF_go; (try exact Rk); (allside TAB)).
    27: (symF_go; (try exact Rk); (allside TAB)).
    26: (symF_go; (try exact Rk); (allside TAB)).
    25: (symF_go; (try exact Rk); (allside TAB)).
    24: (symF_go; (try exact Rk); (allside TAB)).
    23: (symF_go; (try exact Rk); (allside TAB)).
    22: (symF_go; (try exact Rk); (allside TAB)).
    21: (symF_go; (try exact Rk); (allside TAB)).
    20: (symF_go; (try exact Rk); (allside TAB)).
    19: (symF_go; (try exact Rk); (allside TAB)).
    18: (symF_go; (try exact Rk); (allside TAB)).
    17: (symF_go; (try exact Rk); (allside TAB)).
    16: (symF_go; (try exact Rk); (allside TAB)).
    15: (symF_go; (try exact Rk); (allside TAB)).
    14: (symF_go; (try exact Rk); (allside TAB)).
    13: (symF_go; (try exact Rk); (allside TAB)).
    12: (symF_go; (try exact Rk); (allside TAB)).
    11: (symF_go; (try exact Rk); (allside TAB)).
    10: (symF_go; (try exact Rk); (allside TAB)).
    9: (symF_go; (try exact Rk); (allside TAB)).
    8: (symF_go; (try exact Rk); (allside TAB)).
    7: (symF_go; (try exact Rk); (allside TAB)).
    6: (symF_go; (try exact Rk); (allside TAB)).
    5: (symF_go; (try exact Rk); (allside TAB)).
    4: (symF_go; (try exact Rk); (allside TAB)).
    3: (symF_go; (try exact Rk); (allside TAB)).
    2: symF_cut_pins.
    13: (symF_go; (try exact Rk); (allside TAB)).
    12: (symF_go; (try exact Rk); (allside TAB)).
    11: (symF_go; (try exact Rk); (allside TAB)).
    10: (symF_go; (try exact Rk); (allside TAB)).
    9: (symF_go; (try exact Rk); (allside TAB)).
    8: (symF_go; (try exact Rk); (allside TAB)).
    7: (symF_go; (try exact Rk); (allside TAB)).
    6: (symF_go; (try exact Rk); (allside TAB)).
    5: (symF_go; (try exact Rk); (allside TAB)).
    4: (symF_go; (try exact Rk); (allside TAB)).
    3: (symF_go; (try exact Rk); (allside TAB)).
    2: (symF_go; (try exact Rk); (allside TAB)).
    1: symF_cut_sc.
    19: first [ solve [ symF_untag; (try exact Rk); (idx2; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS1a.here_bits_lo16; lia) ] | (symF_go; (try exact Rk); (allside TAB)) ].
    18: first [ solve [ symF_untag; (try exact Rk); (ls_side TAB) ] | (symF_go; (try exact Rk); (allside TAB)) ].
    17: first [ solve [ symF_untag; (try exact Rk); (ls_side TAB) ] | (symF_go; (try exact Rk); (allside TAB)) ].
    16: first [ solve [ symF_untag; (try exact Rk); idx2; side ] | (symF_go; (try exact Rk); (allside TAB)) ].
    15: (symF_go; (try exact Rk); (allside TAB)).
    14: first [ solve [ symF_untag; (try exact Rk); idx2; sh_rd ] | (symF_go; (try exact Rk); (allside TAB)) ].
    13: first [ solve [ symF_untag; (try exact Rk); idx2; sh_sep ] | (symF_go; (try exact Rk); (allside TAB)) ].
    12: (symF_go; (try exact Rk); (allside TAB)).
    11: first [ solve [ symF_untag; (try exact Rk); idx2; sh_rd ] | (symF_go; (try exact Rk); (allside TAB)) ].
    10: first [ solve [ symF_untag; (try exact Rk); idx2; sh_sep ] | (symF_go; (try exact Rk); (allside TAB)) ].
    9: first [ solve [ symF_untag; (try exact Rk); ub_null ] | (symF_go; (try exact Rk); (allside TAB)) ].
    8: first [ solve [ symF_untag; (try exact Rk); idx2; side ] | (symF_go; (try exact Rk); (allside TAB)) ].
    7: (symF_go; (try exact Rk); (allside TAB)).
    6: (symF_go; (try exact Rk); (allside TAB)).
    5: (symF_go; (try exact Rk); (allside TAB)).
    4: (symF_go; (try exact Rk); (allside TAB)).
    3: (symF_go; (try exact Rk); (allside TAB)).
    2: (symF_go; (try exact Rk); (allside TAB)).
    1: (symF_go; (try exact Rk); (allside TAB)).
    all: try exact Rk.
    all: allside TAB.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IA2PH0" G end.
    exists R'. pull_fin HR Hfr Hms.
  Qed.

  Lemma ia2_pull_tk : forall hit : bool, hit = true -> forall k : Z, 0 <= k < 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.addr_ok np k ->
    (exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (np / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = k) -> k <> 0 ->
    (if hit then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) (hold + byte * 2 ^ b))) <= b + 8
     else b + 8 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) (hold + byte * 2 ^ b)))) ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS6a.ials_H2) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if hit then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS6a.ials_C2 else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS6a.ials_H2)) ia2_pull_mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hold + byte * 2 ^ b) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (b + 8) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (h - 1)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (np + 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (tb - 8 + -64)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) (hold + byte * 2 ^ b))))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) (hold + byte * 2 ^ b))) / 2 ^ 8)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 13; 14; 22; 23; 25; 26; 31]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros hit Eh k Hk Hok Rk Hk0 Ht. subst hit. (pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_bits_range (tab i)) as Rcb; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_val_range (tab i)) as Rcv; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_op_range (tab i)) as Rco; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2_nonneg (tab i) (hold + byte * 2 ^ b)) as I0; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_bits_range (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) (hold + byte * 2 ^ b)))) as Rb2; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_val_range (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) (hold + byte * 2 ^ b)))) as Rv2; pose proof (Z.mod_pos_bound (tab (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 (tab i) (hold + byte * 2 ^ b))) 65536 ltac:(lia)) as Rlo2; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2a.idx2_small (hold + byte * 2 ^ b) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val (tab i)) ltac:(lia) ltac:(lia) ltac:(lia)) as Hsm). (assert (Hb2 : 2 ^ b <= 2 ^ 48) by (apply Z.pow_le_mono_r; lia)). (assert (Hh' : 0 <= hold + byte * 2 ^ b < 2 ^ 56) by nia). (assert (Hbb : 0 <= byte * 2 ^ b < 2 ^ 64) by nia). (assert (Bm : 0 <= Z.ones (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i)) < 2 ^ 16) by (rewrite Z.ones_equiv; assert (2 ^ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i)) <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia); assert (0 < 2 ^ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (tab i) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (tab i))) by (apply Z.pow_pos_nonneg; lia); lia); pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range np ltac:(lia)) as Rx; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in Rx; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in HSB, Rx; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS6a.ials_H2; symex_pc_lit). (let hide H := (let T := type of H in change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd T) in H) in hide DAF).
    unfold ials_C2, ia2_pull_mem, here_w. unfold ls_idx2 in *.
    pose proof (addr_slow1 np k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
    pull_run_open [true; true; true; true; true; true; true; false; false; true]
      [RVal (EVar 45%nat); RVal (EVar 33%nat); RVal (EVar 41%nat); RVal (ELit 0);
       RVal (ELit 0); RVal (EVar 43%nat); RVal (EVar 44%nat)] k.
    6: symF_cut_acc.
    14: first [ solve [ symF_untag; (try exact Rk); (idx2; symexF_acc) ] | (symF_go; (try exact Rk); (allside TAB)) ].
    13: first [ solve [ symF_untag; (try exact Rk); (idx2; symexF_acc) ] | (symF_go; (try exact Rk); (allside TAB)) ].
    12: first [ solve [ symF_untag; (try exact Rk); (idx2; symexF_acc) ] | (symF_go; (try exact Rk); (allside TAB)) ].
    11: first [ solve [ symF_untag; (try exact Rk); (idx2; symexF_acc) ] | (symF_go; (try exact Rk); (allside TAB)) ].
    10: (symF_go; (try exact Rk); (allside TAB)).
    9: (symF_go; (try exact Rk); (allside TAB)).
    8: (symF_go; (try exact Rk); (allside TAB)).
    7: (symF_go; (try exact Rk); (allside TAB)).
    6: (symF_go; (try exact Rk); (allside TAB)).
    5: symF_cut_sok.
    11: (symF_go; (try exact Rk); (allside TAB)).
    10: first [ solve [ symF_untag; (try exact Rk); idx2; side ] | (symF_go; (try exact Rk); (allside TAB)) ].
    9: first [ solve [ symF_untag; (try exact Rk); idx2; (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end) ] | (symF_go; (try exact Rk); (allside TAB)) ].
    8: first [ solve [ symF_untag; (try exact Rk); idx2; (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end) ] | (symF_go; (try exact Rk); (allside TAB)) ].
    7: (symF_go; (try exact Rk); (allside TAB)).
    6: (symF_go; (try exact Rk); (allside TAB)).
    5: (symF_go; (try exact Rk); (allside TAB)).
    4: symF_cut_fb.
    3: symF_cut_vb.
    30: (symF_go; (try exact Rk); (allside TAB)).
    29: (symF_go; (try exact Rk); (allside TAB)).
    28: (symF_go; (try exact Rk); (allside TAB)).
    27: (symF_go; (try exact Rk); (allside TAB)).
    26: (symF_go; (try exact Rk); (allside TAB)).
    25: (symF_go; (try exact Rk); (allside TAB)).
    24: (symF_go; (try exact Rk); (allside TAB)).
    23: (symF_go; (try exact Rk); (allside TAB)).
    22: (symF_go; (try exact Rk); (allside TAB)).
    21: (symF_go; (try exact Rk); (allside TAB)).
    20: (symF_go; (try exact Rk); (allside TAB)).
    19: (symF_go; (try exact Rk); (allside TAB)).
    18: (symF_go; (try exact Rk); (allside TAB)).
    17: (symF_go; (try exact Rk); (allside TAB)).
    16: (symF_go; (try exact Rk); (allside TAB)).
    15: (symF_go; (try exact Rk); (allside TAB)).
    14: (symF_go; (try exact Rk); (allside TAB)).
    13: (symF_go; (try exact Rk); (allside TAB)).
    12: (symF_go; (try exact Rk); (allside TAB)).
    11: (symF_go; (try exact Rk); (allside TAB)).
    10: (symF_go; (try exact Rk); (allside TAB)).
    9: (symF_go; (try exact Rk); (allside TAB)).
    8: (symF_go; (try exact Rk); (allside TAB)).
    7: (symF_go; (try exact Rk); (allside TAB)).
    6: (symF_go; (try exact Rk); (allside TAB)).
    5: (symF_go; (try exact Rk); (allside TAB)).
    4: (symF_go; (try exact Rk); (allside TAB)).
    3: (symF_go; (try exact Rk); (allside TAB)).
    2: symF_cut_pins.
    13: (symF_go; (try exact Rk); (allside TAB)).
    12: (symF_go; (try exact Rk); (allside TAB)).
    11: (symF_go; (try exact Rk); (allside TAB)).
    10: (symF_go; (try exact Rk); (allside TAB)).
    9: (symF_go; (try exact Rk); (allside TAB)).
    8: (symF_go; (try exact Rk); (allside TAB)).
    7: (symF_go; (try exact Rk); (allside TAB)).
    6: (symF_go; (try exact Rk); (allside TAB)).
    5: (symF_go; (try exact Rk); (allside TAB)).
    4: (symF_go; (try exact Rk); (allside TAB)).
    3: (symF_go; (try exact Rk); (allside TAB)).
    2: (symF_go; (try exact Rk); (allside TAB)).
    1: symF_cut_sc.
    20: first [ solve [ symF_untag; (try exact Rk); (idx2; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS1a.here_bits_lo16; lia) ] | (symF_go; (try exact Rk); (allside TAB)) ].
    19: first [ solve [ symF_untag; (try exact Rk); (ls_side TAB) ] | (symF_go; (try exact Rk); (allside TAB)) ].
    18: first [ solve [ symF_untag; (try exact Rk); (ls_side TAB) ] | (symF_go; (try exact Rk); (allside TAB)) ].
    17: first [ solve [ symF_untag; (try exact Rk); idx2; side ] | (symF_go; (try exact Rk); (allside TAB)) ].
    16: (symF_go; (try exact Rk); (allside TAB)).
    15: first [ solve [ symF_untag; (try exact Rk); idx2; sh_rd ] | (symF_go; (try exact Rk); (allside TAB)) ].
    14: first [ solve [ symF_untag; (try exact Rk); idx2; sh_sep ] | (symF_go; (try exact Rk); (allside TAB)) ].
    13: (symF_go; (try exact Rk); (allside TAB)).
    12: first [ solve [ symF_untag; (try exact Rk); idx2; sh_rd ] | (symF_go; (try exact Rk); (allside TAB)) ].
    11: first [ solve [ symF_untag; (try exact Rk); idx2; sh_sep ] | (symF_go; (try exact Rk); (allside TAB)) ].
    10: first [ solve [ symF_untag; (try exact Rk); ub_null ] | (symF_go; (try exact Rk); (allside TAB)) ].
    9: first [ solve [ symF_untag; (try exact Rk); idx2; side ] | (symF_go; (try exact Rk); (allside TAB)) ].
    8: (symF_go; (try exact Rk); (allside TAB)).
    7: (symF_go; (try exact Rk); (allside TAB)).
    6: (symF_go; (try exact Rk); (allside TAB)).
    5: (symF_go; (try exact Rk); (allside TAB)).
    4: (symF_go; (try exact Rk); (allside TAB)).
    3: (symF_go; (try exact Rk); (allside TAB)).
    2: (symF_go; (try exact Rk); (allside TAB)).
    1: (symF_go; (try exact Rk); (allside TAB)).
    all: try exact Rk.
    all: allside TAB.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IA2PHK" G end.
    exists R'. pull_fin HR Hfr Hms.
  Qed.

End Pull2.
End FXG.
