                                                                                                                   
                                                                                                                                                                                                                   
                                                                                                                   
                        
                                                                                                                   
                                                                                                                    
                                                                                                             
                                   
                                                                                                            
                                                                                                            
                   
                                                                                                                 
                                                                                  
                                                                                                       
                                                                                                                 
                                      
                                                                                                                  
                                    
                                                                                                                   
                                                                                                                 
                                                                                                               
                      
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenS4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Lx1a.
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
                                                         
Local Ltac regq HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q;
  first [ reflexivity
        | f_equal; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; lia
        | match goal with |- ?G => idtac "REGQ" r G end; fail ].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.

Definition IA_MSG_LL : Z := AddrAU.d_inflate____str__14.                                               
Definition iaexD_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_disp] [].
Definition iaexX_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lx1a.ilx_X; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lx1a.ilx_Z] [].

Section Exit.
  Variables (Mb : word -> option byte) (Rb : bvmap 5 word) (FA S ZP op have fk : Z).
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H13 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw op.
  Hypothesis H14 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have.
  Hypothesis H6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 7164) / 2 ^ 3 + 2147450880).
  Hypothesis H21 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis Hop : 0 <= op < 256.
  Hypothesis Hhv : 0 <= have < 2 ^ 31.
  Hypothesis Hfk : 0 <= fk < 2 ^ 64.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 544 <= S.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 544 <= ZP.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 544.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis AmZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ZP 112.
  Hypothesis ZS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb S 7176.
  Hypothesis ZZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb ZP 112.
  Hypothesis C504 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 504) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 8)).
  Hypothesis C488 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 488) 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD.
  Hypothesis C480 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 480) 8 (S + 8).
  Hypothesis C216 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 216) 8 (S + 7164).
  Hypothesis C224 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 224) 8 (ZP + 48).
  Hypothesis C168 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 168) 8 (S + 116).
  Hypothesis C408 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 408) 8 fk.
  Hypothesis W8 : forall x : word, S + 8 <= bv_unsigned x < S + 12 -> Mb x <> None.
  Hypothesis W7148 : forall x : word, S + 7164 <= bv_unsigned x < S + 7168 -> Mb x <> None.
  Hypothesis W100 : forall x : word, S + 116 <= bv_unsigned x < S + 120 -> Mb x <> None.
  Hypothesis W48 : forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> Mb x <> None.
  Hypothesis Rf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 544.
  Hypothesis Rs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis Rsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis Rz : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG ZP 112.
  Hypothesis Rzsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Local Ltac pre :=
    assert (B8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (BB : 0 <= (S + 7164) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (C504' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 504) 8 ((S + 8) / 2 ^ 3 + 2147450880))
      by (rewrite <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div; exact C504);
    assert (L32 : 0 <= Z.land op 32) by (apply Z.land_nonneg; lia);
    assert (L64 : 0 <= Z.land op 64) by (apply Z.land_nonneg; lia);
    pose proof (Z.mod_pos_bound op (2 ^ 4) ltac:(lia)) as M15;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in H21;
    let hide H := (let T := type of H in change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd T) in H) in hide DSF; hide DZF; hide DZS;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS4a.ials_E; symex_pc_lit.

  Local Ltac exit_run cfg brs rds :=
    let R' := fresh "R'" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
    symexF s6a_segs cfg 60%nat brs rds
      [(9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat); (13, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat); (14, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34%nat); (6, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880));
       (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 256); (34%nat, 2^31); (35%nat, 2^57); (36%nat, 2^57); (37%nat, 2^15);
       (38%nat, 2^48); (39%nat, 2^48); (40%nat, 2^48); (41%nat, 2^48); (42%nat, 2^64)]
      NoRegions [FA; op; have; (S + 7164) / 2 ^ 3; (S + 8) / 2 ^ 3; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD; S + 8; S + 7164; ZP + 48; S + 116; fk]
      NoVals F0 F0' RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x3bac))) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R' HR Hfr Hms;
    try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD; lia);
    try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
  Local Ltac exit_run_open cfg brs rds :=
    let R' := fresh "R'" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
    symF_open s6a_segs cfg 60%nat brs rds
      [(9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat); (13, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat); (14, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34%nat); (6, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880));
       (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 256); (34%nat, 2^31); (35%nat, 2^57); (36%nat, 2^57); (37%nat, 2^15);
       (38%nat, 2^48); (39%nat, 2^48); (40%nat, 2^48); (41%nat, 2^48); (42%nat, 2^64)]
      NoRegions [FA; op; have; (S + 7164) / 2 ^ 3; (S + 8) / 2 ^ 3; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD; S + 8; S + 7164; ZP + 48; S + 116; fk]
      NoVals F0 F0' RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x3bac))) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R' HR Hfr Hms.
  Local Ltac exit_run_post :=
    try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD; lia);
    try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).

  Definition iaex_lit_mem : word -> option BvBase.byte := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD + -4)).
  Definition iaex_type_mem : word -> option BvBase.byte :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 7164)) (Z_to_le_bytes 4 (-1))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD + -18)).
  Definition iaex_bad_mem : word -> option BvBase.byte :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (ZP + 48)) (Z_to_le_bytes 8 IA_MSG_LL)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD).
  Definition iaex_lenext_mem : word -> option BvBase.byte :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 116)) (Z_to_le_bytes 4 (op mod 2 ^ 4))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD + -8)).

                                                                                                             
                                                                                                  
                                       
  Lemma iaex_lit : op = 0 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS4a.ials_E) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_disp) iaex_lit_mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8) /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros E0. pre. unfold pca_disp, iaex_lit_mem.
    exit_run_open iaexD_C [true; false]
      [RVal (EAdd (EVar 36%nat) (ELit 2147450880)); RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 38%nat)].
    6: symF_cut_acc.
    10: (symF_go; (exit_run_post)).
    9: (symF_go; (exit_run_post)).
    8: (symF_go; (exit_run_post)).
    7: (symF_go; (exit_run_post)).
    6: (symF_go; (exit_run_post)).
    5: symF_cut_sok.
    8: (symF_go; (exit_run_post)).
    7: (symF_go; (exit_run_post)).
    6: (symF_go; (exit_run_post)).
    5: (symF_go; (exit_run_post)).
    4: symF_cut_fb.
    3: symF_cut_vb.
    24: (symF_go; (exit_run_post)).
    23: (symF_go; (exit_run_post)).
    22: (symF_go; (exit_run_post)).
    21: (symF_go; (exit_run_post)).
    20: (symF_go; (exit_run_post)).
    19: (symF_go; (exit_run_post)).
    18: (symF_go; (exit_run_post)).
    17: (symF_go; (exit_run_post)).
    16: (symF_go; (exit_run_post)).
    15: (symF_go; (exit_run_post)).
    14: (symF_go; (exit_run_post)).
    13: (symF_go; (exit_run_post)).
    12: (symF_go; (exit_run_post)).
    11: (symF_go; (exit_run_post)).
    10: (symF_go; (exit_run_post)).
    9: (symF_go; (exit_run_post)).
    8: (symF_go; (exit_run_post)).
    7: (symF_go; (exit_run_post)).
    6: (symF_go; (exit_run_post)).
    5: (symF_go; (exit_run_post)).
    4: (symF_go; (exit_run_post)).
    3: (symF_go; (exit_run_post)).
    2: symF_cut_pins.
    6: (symF_go; (exit_run_post)).
    5: (symF_go; (exit_run_post)).
    4: (symF_go; (exit_run_post)).
    3: (symF_go; (exit_run_post)).
    2: (symF_go; (exit_run_post)).
    1: symF_cut_sc.
    6: (symF_go; (exit_run_post)).
    5: (symF_go; (exit_run_post)).
    4: (symF_go; (exit_run_post)).
    3: (symF_go; (exit_run_post)).
    2: (symF_go; (exit_run_post)).
    1: (symF_go; (exit_run_post)).
    all: exit_run_post.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAXL" G end.
    exists R'. split; [hms Hms|].
    split; [regq HR (15%bv : reg)|].
    fr_done Hfr.
  Qed.

                                                                                                           
                                                                                                              
                                                                                                                  
                                                                
  Lemma iaex_type : op <> 0 -> Z.land op 32 <> 0 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS4a.ials_E) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_disp) iaex_type_mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8) /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros N0 N32. pre. unfold pca_disp, iaex_type_mem.
    exit_run_open iaexD_C [false; true; false; false]
      [RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EAdd (EVar 36%nat) (ELit 2147450880));
       RVal (ELit 0); RVal (EVar 37%nat)].
    6: symF_cut_acc.
    13: (symF_go; (exit_run_post)).
    12: (symF_go; (exit_run_post)).
    11: (symF_go; (exit_run_post)).
    10: (symF_go; (exit_run_post)).
    9: (symF_go; (exit_run_post)).
    8: (symF_go; (exit_run_post)).
    7: (symF_go; (exit_run_post)).
    6: (symF_go; (exit_run_post)).
    5: symF_cut_sok.
    11: (symF_go; (exit_run_post)).
    10: (symF_go; (exit_run_post)).
    9: (symF_go; (exit_run_post)).
    8: (symF_go; (exit_run_post)).
    7: (symF_go; (exit_run_post)).
    6: (symF_go; (exit_run_post)).
    5: (symF_go; (exit_run_post)).
    4: symF_cut_fb.
    3: symF_cut_vb.
    24: (symF_go; (exit_run_post)).
    23: (symF_go; (exit_run_post)).
    22: (symF_go; (exit_run_post)).
    21: (symF_go; (exit_run_post)).
    20: (symF_go; (exit_run_post)).
    19: (symF_go; (exit_run_post)).
    18: (symF_go; (exit_run_post)).
    17: (symF_go; (exit_run_post)).
    16: (symF_go; (exit_run_post)).
    15: (symF_go; (exit_run_post)).
    14: (symF_go; (exit_run_post)).
    13: (symF_go; (exit_run_post)).
    12: (symF_go; (exit_run_post)).
    11: (symF_go; (exit_run_post)).
    10: (symF_go; (exit_run_post)).
    9: (symF_go; (exit_run_post)).
    8: (symF_go; (exit_run_post)).
    7: (symF_go; (exit_run_post)).
    6: (symF_go; (exit_run_post)).
    5: (symF_go; (exit_run_post)).
    4: (symF_go; (exit_run_post)).
    3: (symF_go; (exit_run_post)).
    2: symF_cut_pins.
    6: (symF_go; (exit_run_post)).
    5: (symF_go; (exit_run_post)).
    4: (symF_go; (exit_run_post)).
    3: (symF_go; (exit_run_post)).
    2: (symF_go; (exit_run_post)).
    1: symF_cut_sc.
    12: (symF_go; (exit_run_post)).
    11: (symF_go; (exit_run_post)).
    10: (symF_go; (exit_run_post)).
    9: (symF_go; (exit_run_post)).
    8: (symF_go; (exit_run_post)).
    7: (symF_go; (exit_run_post)).
    6: (symF_go; (exit_run_post)).
    5: (symF_go; (exit_run_post)).
    4: (symF_go; (exit_run_post)).
    3: (symF_go; (exit_run_post)).
    2: (symF_go; (exit_run_post)).
    1: (symF_go; (exit_run_post)).
    all: exit_run_post.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAXT" G end.
    exists R'. split; [hms Hms|].
    split; [regq HR (15%bv : reg)|].
    fr_done Hfr.
  Qed.

                                                                                                      
                                                                                             
                                                                                                        
                                                                                      
                                                          
  Lemma iaex_bad : op <> 0 -> Z.land op 32 = 0 -> Z.land op 64 <> 0 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS4a.ials_E) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_disp) iaex_bad_mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw fk /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [1; 10; 11; 15; 17]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros N0 Z32 N64. pre. unfold pca_disp, iaex_bad_mem, IA_MSG_LL.
    exit_run_open iaexD_C [false; false; true; true; false]
      [RVal (EVar 40%nat); RVal (ELit 0); RVal (EAdd (EVar 36%nat) (ELit 2147450880)); RVal (ELit 0);
       RVal (EVar 38%nat); RVal (EVar 37%nat); RVal (EVar 42%nat)].
    6: symF_cut_acc.
    14: (symF_go; (exit_run_post)).
    13: (symF_go; (exit_run_post)).
    12: (symF_go; (exit_run_post)).
    11: (symF_go; (exit_run_post)).
    10: (symF_go; (exit_run_post)).
    9: (symF_go; (exit_run_post)).
    8: (symF_go; (exit_run_post)).
    7: (symF_go; (exit_run_post)).
    6: (symF_go; (exit_run_post)).
    5: symF_cut_sok.
    11: (symF_go; (exit_run_post)).
    10: (symF_go; (exit_run_post)).
    9: (symF_go; (exit_run_post)).
    8: (symF_go; (exit_run_post)).
    7: (symF_go; (exit_run_post)).
    6: (symF_go; (exit_run_post)).
    5: (symF_go; (exit_run_post)).
    4: symF_cut_fb.
    3: symF_cut_vb.
    24: (symF_go; (exit_run_post)).
    23: (symF_go; (exit_run_post)).
    22: (symF_go; (exit_run_post)).
    21: (symF_go; (exit_run_post)).
    20: (symF_go; (exit_run_post)).
    19: (symF_go; (exit_run_post)).
    18: (symF_go; (exit_run_post)).
    17: (symF_go; (exit_run_post)).
    16: (symF_go; (exit_run_post)).
    15: (symF_go; (exit_run_post)).
    14: (symF_go; (exit_run_post)).
    13: (symF_go; (exit_run_post)).
    12: (symF_go; (exit_run_post)).
    11: (symF_go; (exit_run_post)).
    10: (symF_go; (exit_run_post)).
    9: (symF_go; (exit_run_post)).
    8: (symF_go; (exit_run_post)).
    7: (symF_go; (exit_run_post)).
    6: (symF_go; (exit_run_post)).
    5: (symF_go; (exit_run_post)).
    4: (symF_go; (exit_run_post)).
    3: (symF_go; (exit_run_post)).
    2: symF_cut_pins.
    6: (symF_go; (exit_run_post)).
    5: (symF_go; (exit_run_post)).
    4: (symF_go; (exit_run_post)).
    3: (symF_go; (exit_run_post)).
    2: (symF_go; (exit_run_post)).
    1: symF_cut_sc.
    15: (symF_go; (exit_run_post)).
    14: (symF_go; (exit_run_post)).
    13: (symF_go; (exit_run_post)).
    12: (symF_go; (exit_run_post)).
    11: (symF_go; (exit_run_post)).
    10: (symF_go; (exit_run_post)).
    9: (symF_go; (exit_run_post)).
    8: (symF_go; (exit_run_post)).
    7: (symF_go; (exit_run_post)).
    6: (symF_go; (exit_run_post)).
    5: (symF_go; (exit_run_post)).
    4: (symF_go; (exit_run_post)).
    3: (symF_go; (exit_run_post)).
    2: (symF_go; (exit_run_post)).
    1: (symF_go; (exit_run_post)).
    all: exit_run_post.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAXB" G end.
    exists R'. split; [hms Hms|].
    split; [regq HR (15%bv : reg)|]. split; [regq HR (1%bv : reg)|]. split; [regq HR (17%bv : reg)|].
    fr_done Hfr.
  Qed.

                                                                                                              
                                                                                                        
                                                                                                           
                                                                        
                                                                                              
  Lemma iaex_lenext : op <> 0 -> Z.land op 32 = 0 -> Z.land op 64 = 0 -> op mod 2 ^ 4 <> 0 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS4a.ials_E) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lx1a.ilx_X) iaex_lenext_mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (op mod 2 ^ 4) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw fk /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [1; 10; 11; 12; 13; 15; 17]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros N0 Z32 Z64 N15. pre. unfold ilx_X, iaex_lenext_mem.
    exit_run_open iaexX_C [false; false; false; true; true; false]
      [RVal (EVar 41%nat); RVal (ELit 0); RVal (EAdd (EVar 36%nat) (ELit 2147450880)); RVal (ELit 0);
       RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 42%nat)].
    6: symF_cut_acc.
    14: (symF_go; (exit_run_post)).
    13: (symF_go; (exit_run_post)).
    12: (symF_go; (exit_run_post)).
    11: (symF_go; (exit_run_post)).
    10: (symF_go; (exit_run_post)).
    9: (symF_go; (exit_run_post)).
    8: (symF_go; (exit_run_post)).
    7: (symF_go; (exit_run_post)).
    6: (symF_go; (exit_run_post)).
    5: symF_cut_sok.
    11: (symF_go; (exit_run_post)).
    10: (symF_go; (exit_run_post)).
    9: (symF_go; (exit_run_post)).
    8: (symF_go; (exit_run_post)).
    7: (symF_go; (exit_run_post)).
    6: (symF_go; (exit_run_post)).
    5: (symF_go; (exit_run_post)).
    4: symF_cut_fb.
    3: symF_cut_vb.
    24: (symF_go; (exit_run_post)).
    23: (symF_go; (exit_run_post)).
    22: (symF_go; (exit_run_post)).
    21: (symF_go; (exit_run_post)).
    20: (symF_go; (exit_run_post)).
    19: (symF_go; (exit_run_post)).
    18: (symF_go; (exit_run_post)).
    17: (symF_go; (exit_run_post)).
    16: (symF_go; (exit_run_post)).
    15: (symF_go; (exit_run_post)).
    14: (symF_go; (exit_run_post)).
    13: (symF_go; (exit_run_post)).
    12: (symF_go; (exit_run_post)).
    11: (symF_go; (exit_run_post)).
    10: (symF_go; (exit_run_post)).
    9: (symF_go; (exit_run_post)).
    8: (symF_go; (exit_run_post)).
    7: (symF_go; (exit_run_post)).
    6: (symF_go; (exit_run_post)).
    5: (symF_go; (exit_run_post)).
    4: (symF_go; (exit_run_post)).
    3: (symF_go; (exit_run_post)).
    2: symF_cut_pins.
    6: (symF_go; (exit_run_post)).
    5: (symF_go; (exit_run_post)).
    4: (symF_go; (exit_run_post)).
    3: (symF_go; (exit_run_post)).
    2: (symF_go; (exit_run_post)).
    1: symF_cut_sc.
    16: (symF_go; (exit_run_post)).
    15: (symF_go; (exit_run_post)).
    14: (symF_go; (exit_run_post)).
    13: (symF_go; (exit_run_post)).
    12: (symF_go; (exit_run_post)).
    11: (symF_go; (exit_run_post)).
    10: (symF_go; (exit_run_post)).
    9: (symF_go; (exit_run_post)).
    8: (symF_go; (exit_run_post)).
    7: (symF_go; (exit_run_post)).
    6: (symF_go; (exit_run_post)).
    5: (symF_go; (exit_run_post)).
    4: (symF_go; (exit_run_post)).
    3: (symF_go; (exit_run_post)).
    2: (symF_go; (exit_run_post)).
    1: (symF_go; (exit_run_post)).
    all: exit_run_post.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAXX" G end.
    exists R'. split; [hms Hms|].
    split; [regq HR (13%bv : reg)|]. split; [regq HR (15%bv : reg)|]. split; [regq HR (1%bv : reg)|].
    split; [regq HR (17%bv : reg)|].
    fr_done Hfr.
  Qed.

                                                                                       
  Lemma iaex_lenext0 : op <> 0 -> Z.land op 32 = 0 -> Z.land op 64 = 0 -> op mod 2 ^ 4 = 0 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS4a.ials_E) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lx1a.ilx_Z) iaex_lenext_mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw fk /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [1; 10; 11; 12; 13; 15; 17]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros N0 Z32 Z64 Z15. pre. unfold ilx_Z, iaex_lenext_mem.
    exit_run_open iaexX_C [false; false; false; true; true; true]
      [RVal (EVar 41%nat); RVal (ELit 0); RVal (EAdd (EVar 36%nat) (ELit 2147450880)); RVal (ELit 0);
       RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 42%nat)].
    6: symF_cut_acc.
    14: (symF_go; (exit_run_post)).
    13: (symF_go; (exit_run_post)).
    12: (symF_go; (exit_run_post)).
    11: (symF_go; (exit_run_post)).
    10: (symF_go; (exit_run_post)).
    9: (symF_go; (exit_run_post)).
    8: (symF_go; (exit_run_post)).
    7: (symF_go; (exit_run_post)).
    6: (symF_go; (exit_run_post)).
    5: symF_cut_sok.
    11: (symF_go; (exit_run_post)).
    10: (symF_go; (exit_run_post)).
    9: (symF_go; (exit_run_post)).
    8: (symF_go; (exit_run_post)).
    7: (symF_go; (exit_run_post)).
    6: (symF_go; (exit_run_post)).
    5: (symF_go; (exit_run_post)).
    4: symF_cut_fb.
    3: symF_cut_vb.
    24: (symF_go; (exit_run_post)).
    23: (symF_go; (exit_run_post)).
    22: (symF_go; (exit_run_post)).
    21: (symF_go; (exit_run_post)).
    20: (symF_go; (exit_run_post)).
    19: (symF_go; (exit_run_post)).
    18: (symF_go; (exit_run_post)).
    17: (symF_go; (exit_run_post)).
    16: (symF_go; (exit_run_post)).
    15: (symF_go; (exit_run_post)).
    14: (symF_go; (exit_run_post)).
    13: (symF_go; (exit_run_post)).
    12: (symF_go; (exit_run_post)).
    11: (symF_go; (exit_run_post)).
    10: (symF_go; (exit_run_post)).
    9: (symF_go; (exit_run_post)).
    8: (symF_go; (exit_run_post)).
    7: (symF_go; (exit_run_post)).
    6: (symF_go; (exit_run_post)).
    5: (symF_go; (exit_run_post)).
    4: (symF_go; (exit_run_post)).
    3: (symF_go; (exit_run_post)).
    2: symF_cut_pins.
    6: (symF_go; (exit_run_post)).
    5: (symF_go; (exit_run_post)).
    4: (symF_go; (exit_run_post)).
    3: (symF_go; (exit_run_post)).
    2: (symF_go; (exit_run_post)).
    1: symF_cut_sc.
    16: (symF_go; (exit_run_post)).
    15: (symF_go; (exit_run_post)).
    14: (symF_go; (exit_run_post)).
    13: (symF_go; (exit_run_post)).
    12: (symF_go; (exit_run_post)).
    11: (symF_go; (exit_run_post)).
    10: (symF_go; (exit_run_post)).
    9: (symF_go; (exit_run_post)).
    8: (symF_go; (exit_run_post)).
    7: (symF_go; (exit_run_post)).
    6: (symF_go; (exit_run_post)).
    5: (symF_go; (exit_run_post)).
    4: (symF_go; (exit_run_post)).
    3: (symF_go; (exit_run_post)).
    2: (symF_go; (exit_run_post)).
    1: (symF_go; (exit_run_post)).
    all: exit_run_post.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAX0" G end.
    exists R'. split; [hms Hms|].
    split; [symex_reg HR (13%bv : reg) as Q; rewrite Q, ?Z15; reflexivity|].
    split; [regq HR (15%bv : reg)|]. split; [regq HR (1%bv : reg)|]. split; [regq HR (17%bv : reg)|].
    fr_done Hfr.
  Qed.
End Exit.
End FXG.
