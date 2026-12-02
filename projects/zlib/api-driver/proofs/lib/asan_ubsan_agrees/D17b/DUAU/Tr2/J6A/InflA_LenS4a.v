                                                                                                                   
                                                                                                                                                                                                                   
                                                                                                                   
                        
                                                                                                                                                                                                                 
                                                                                                                   
                                                                                                                    
                                                              
                                                                                                          
                                                                                                    
                                                                                                 
                                                                                                                   
                                                                                                                 
                                                                                                     
                                                                                                                
                                                                                                                   
                                                                                                                 
                                                                                                                 
                                                                                            
                                                                                                             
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP Require Import IbA_LenSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbA_LenSym2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenS1a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Di1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Di2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Di3a.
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
                       
Local Ltac hwn :=
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2a.here_w_op, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2a.here_w_val, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2a.here_w_bits; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di3a.here_w_c0 by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di3a.here_w_bits6 by lia.
                                                         
Local Ltac regq HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q; hwn;
  first [ reflexivity
        | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di3a.idt_srl_mod, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di3a.here_w_bits6 by lia; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.zalu_srl_small by lia; reflexivity
        | f_equal; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; lia
        | match goal with |- ?G => idtac "REGQ" r G end; fail ].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.

Definition ials_J : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x3b34)).                        
Definition ials_E : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x3bac)).                        
Definition ialsJ_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [ials_J] [].
Definition ialsE_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [ials_E] [].

                                               
Section Term.
  Variables (Mb : word -> option byte) (Rb : bvmap 5 word) (FA t np have : Z).
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis H12 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w t).
  Hypothesis H29 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w t / 2 ^ 8).
  Hypothesis H28 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw np.
  Hypothesis H31 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have.
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis Hnp : 0 <= np <= 2 ^ 47.
  Hypothesis Hhv : 0 <= have < 2 ^ 31.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 544.
  Hypothesis W536 : forall x : word, FA + 536 <= bv_unsigned x < FA + 544 -> Mb x <> None.
  Hypothesis Rf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 544.

  Definition iat_mem : word -> option BvBase.byte := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 np).

                                                                                                             
                  
                                                                                                        
  Lemma iadec_term : (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op t = 0 \/ 16 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op t) ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS1a.ials_B) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ials_J) iat_mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w t / 2 ^ 8) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op t)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 13; 14; 19; 26]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros Hop.
    pose proof (code_op_range t) as Rco. pose proof (here_w_range t) as Rhw.
    assert (Rhs : 0 <= here_w t / 2 ^ 8 < 2 ^ 24)
      by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    unfold ials_B, ials_J, iat_mem. symex_pc_lit.
    symF_open s6a_segs ialsJ_C 20%nat [true] (@nil (option expr))
      [(12, EVar 32%nat); (29, EVar 33%nat); (28, EVar 34%nat); (31, EVar 35%nat); (9, EVar 36%nat)]
      [(32%nat, 2^32); (33%nat, 2^24); (34%nat, 2^48); (35%nat, 2^31); (36%nat, 2^59)]
      NoRegions [here_w t; here_w t / 2 ^ 8; np; have; FA]
      NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (AddrAU.f_inflate + 0x3970))) Mb s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    6: (symF_go; (try hwn); (try (apply ls_opm1_term; lia)); (try sh_rd); (try sh_sep); (try side)).
    5: symF_cut_sok.
    6: (symF_go; (try hwn); (try (apply ls_opm1_term; lia)); (try sh_rd); (try sh_sep); (try side)).
    5: (symF_go; (try hwn); (try (apply ls_opm1_term; lia)); (try sh_rd); (try sh_sep); (try side)).
    4: symF_cut_fb.
    3: symF_cut_vb.
    12: (symF_go; (try hwn); (try (apply ls_opm1_term; lia)); (try sh_rd); (try sh_sep); (try side)).
    11: (symF_go; (try hwn); (try (apply ls_opm1_term; lia)); (try sh_rd); (try sh_sep); (try side)).
    10: (symF_go; (try hwn); (try (apply ls_opm1_term; lia)); (try sh_rd); (try sh_sep); (try side)).
    9: (symF_go; (try hwn); (try (apply ls_opm1_term; lia)); (try sh_rd); (try sh_sep); (try side)).
    8: (symF_go; (try hwn); (try (apply ls_opm1_term; lia)); (try sh_rd); (try sh_sep); (try side)).
    7: (symF_go; (try hwn); (try (apply ls_opm1_term; lia)); (try sh_rd); (try sh_sep); (try side)).
    6: (symF_go; (try hwn); (try (apply ls_opm1_term; lia)); (try sh_rd); (try sh_sep); (try side)).
    5: (symF_go; (try hwn); (try (apply ls_opm1_term; lia)); (try sh_rd); (try sh_sep); (try side)).
    4: (symF_go; (try hwn); (try (apply ls_opm1_term; lia)); (try sh_rd); (try sh_sep); (try side)).
    3: (symF_go; (try hwn); (try (apply ls_opm1_term; lia)); (try sh_rd); (try sh_sep); (try side)).
    2: symF_cut_pins.
    6: (symF_go; (try hwn); (try (apply ls_opm1_term; lia)); (try sh_rd); (try sh_sep); (try side)).
    5: (symF_go; (try hwn); (try (apply ls_opm1_term; lia)); (try sh_rd); (try sh_sep); (try side)).
    4: (symF_go; (try hwn); (try (apply ls_opm1_term; lia)); (try sh_rd); (try sh_sep); (try side)).
    3: (symF_go; (try hwn); (try (apply ls_opm1_term; lia)); (try sh_rd); (try sh_sep); (try side)).
    2: (symF_go; (try hwn); (try (apply ls_opm1_term; lia)); (try sh_rd); (try sh_sep); (try side)).
    1: symF_cut_sc.
    1: (symF_go; (try hwn); (try (apply ls_opm1_term; lia)); (try sh_rd); (try sh_sep); (try side)).
    all: try hwn.
    all: try (apply ls_opm1_term; lia).
    all: try sh_rd.
    all: try sh_sep.
    all: try side.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IADT" G end.
    exists R'. split; [hms Hms|].
    split; [regq HR (26%bv : reg)|]. split; [regq HR (14%bv : reg)|]. split; [regq HR (13%bv : reg)|].
    fr_done Hfr.
  Qed.
End Term.

                                         
Section Join.
  Variables (Mb : word -> option byte) (Rb : bvmap 5 word) (FA S t hold bc have bku : Z).
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis H26 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w t / 2 ^ 8).
  Hypothesis H12 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w t).
  Hypothesis H15 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bc.
  Hypothesis H14 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have.
  Hypothesis H23 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold.
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H21 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t <= bc /\ bc < 64.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hhv : 0 <= have < 2 ^ 31.
  Hypothesis Hback : 0 <= bku < 2 ^ 32.
                                                            
  Hypothesis Hbk : - 2 ^ 31 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 bku + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t < 2 ^ 31.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 544 <= S.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 544.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis ZS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb S 7176.
  Hypothesis C320 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 320) 8 ((S + 7164) / 2 ^ 3 + 2147450880).
  Hypothesis C216 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 216) 8 (S + 7164).
  Hypothesis C512 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 (Z.shiftr (S + 108) 3).
  Hypothesis C520 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 520) 8 (S + 108).
  Hypothesis CBK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 7164) 4 bku.
  Hypothesis W7148 : forall x : word, S + 7164 <= bv_unsigned x < S + 7168 -> Mb x <> None.
  Hypothesis W92 : forall x : word, S + 108 <= bv_unsigned x < S + 112 -> Mb x <> None.
  Hypothesis Rf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 544.
  Hypothesis Rs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis Rsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Definition iajn_mem : word -> option BvBase.byte :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 7164)) (Z_to_le_bytes 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 bku + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 108))
           (Z_to_le_bytes 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val t)).

                                                                                                                  
                                                                                                                     
                                                                                                                
                                                                                                               
                
                                                                                                             
                                                                    
  Lemma iajoin :
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ials_J) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ials_E) iajn_mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hold / 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bc - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val t) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 7164) / 2 ^ 3 + 2147450880)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 6; 10; 11; 12; 16; 17; 23]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    pose proof (code_bits_range t) as Rcb. pose proof (code_val_range t) as Rcv. pose proof (here_w_range t) as Rhw.
    assert (Rhs : 0 <= here_w t / 2 ^ 8 < 2 ^ 24)
      by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (BB : 0 <= (S + 7164) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (B92 : 0 <= (S + 108) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (C512' : cell s6a_segs Mb (FA + 512) 8 ((S + 108) / 2 ^ 3))
      by (rewrite <- Z.shiftr_div_pow2 by lia; exact C512).
    unfold SHB in H21.
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF.
    unfold ials_J, ials_E, iajn_mem. symex_pc_lit.
    symF_open s6a_segs ialsE_C 40%nat [true; true; true; true; true]
      [RVal (EAdd (EVar 38%nat) (ELit 2147450880)); RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 40%nat);
       RVal (EVar 41%nat); RVal (ELit 0); RVal (EVar 42%nat)]
      [(26, EVar 32%nat); (12, EVar 33%nat); (15, EVar 34%nat); (14, EVar 35%nat); (23, EVar 36%nat);
       (9, EVar 37%nat); (21, ELit 2147450880)]
      [(32%nat, 2^24); (33%nat, 2^32); (34%nat, 64); (35%nat, 2^31); (36%nat, 2^64); (37%nat, 2^59);
       (38%nat, 2^57); (39%nat, 2^48); (40%nat, 2^32); (41%nat, 2^57); (42%nat, 2^48)]
      NoRegions [here_w t / 2 ^ 8; here_w t; bc; have; hold; FA; (S + 7164) / 2 ^ 3; S + 7164; bku;
                 (S + 108) / 2 ^ 3; S + 108]
      NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (AddrAU.f_inflate + 0x3b34))) Mb s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    16: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    15: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    14: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    13: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    12: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    11: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    10: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    9: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    8: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    7: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    6: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    5: symF_cut_sok.
    11: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    10: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    9: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    8: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    7: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    6: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    5: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    4: symF_cut_fb.
    3: symF_cut_vb.
    24: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    23: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    22: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    21: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    20: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    19: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    18: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    17: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    16: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    15: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    14: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    13: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    12: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    11: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    10: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    9: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    8: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    7: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    6: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    5: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    4: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    3: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    2: symF_cut_pins.
    8: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    7: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    6: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    5: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    4: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    3: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    2: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    1: symF_cut_sc.
    14: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    13: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    12: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    11: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    10: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    9: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    8: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    7: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    6: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    5: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    4: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    3: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    2: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    1: (symF_go; (try hwn); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try (rewrite szwrap32_add_small by lia; reflexivity)); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end))).
    all: try hwn.
    all: try sh_rd.
    all: try sh_sep.
    all: try sh_sep1.
    all: try side.
    all: try (rewrite szwrap32_add_small by lia; reflexivity).
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAJN" G end.
    rewrite ?here_w_val in Hms. rewrite ?here_w_bits6 in Hms by lia.
    exists R'. split; [hms Hms|].
    split; [regq HR (23%bv : reg)|]. split; [regq HR (5%bv : reg)|]. split; [regq HR (17%bv : reg)|].
    split; [regq HR (12%bv : reg)|]. split; [regq HR (11%bv : reg)|]. split; [regq HR (6%bv : reg)|].
    fr_done Hfr.
  Qed.
End Join.
End FXG.
