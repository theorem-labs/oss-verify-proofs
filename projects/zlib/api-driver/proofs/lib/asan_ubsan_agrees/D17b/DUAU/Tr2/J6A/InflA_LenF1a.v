                                                                                                                   
                                                                                                                                                                                                                   
                                                                                                                   
                        
                                                                                                                   
                                                                                                                    
                                                                                                                 
                                                                                                          
                                                                                                                   
                                                                                                             
                                                                                 
                                                                                                                   
                                                                                                                  
                                                                   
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a.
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
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hq]; reflexivity].

                                  
Definition iaf_A : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x36e0)).
Definition iafF_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast] [].

                                                                                                           
                                                                                                
Definition LFREGSA (ZP S : Z) (Rb : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ZP /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 96).

Section Pre.
  Variables (Mb : word -> option byte) (Rb : bvmap 5 word) (FA ZP S have hold bits left PUT nx out : Z).
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H17 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have.
  Hypothesis H23 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold.
  Hypothesis H5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits.
  Hypothesis H18 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ZP.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HZP : 0 < ZP < 2 ^ 47.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hhv : 6 <= have < 2 ^ 31.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hb : 0 <= bits < 8.
  Hypothesis Hl : 258 <= left < 2 ^ 31.
  Hypothesis Hp : 0 <= PUT < 2 ^ 63.
  Hypothesis Hnx : 0 <= nx < 2 ^ 63.
  Hypothesis Ho : 0 <= out < 2 ^ 31.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 544 <= ZP.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 544 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 544.
  Hypothesis AmZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ZP 112.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis ZZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb ZP 112.
  Hypothesis ZS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb S 7176.
                                                                                                                
  Hypothesis C496 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 496) 8 left.
  Hypothesis C416 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 416) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ZP + 24)).
  Hypothesis C312 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 312) 8 (ZP + 24).
  Hypothesis C464 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 464) 8 PUT.
  Hypothesis C280 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 280) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ZP + 32)).
  Hypothesis C304 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 304) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of ZP).
  Hypothesis C536 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 536) 8 nx.
  Hypothesis C288 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 288) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ZP + 8)).
  Hypothesis C392 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 392) 8 (ZP + 8).
  Hypothesis C296 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 296) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 96)).
  Hypothesis C256 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 256) 8 (S + 96).
  Hypothesis C376 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 104)).
  Hypothesis C384 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 384) 8 (S + 104).
  Hypothesis C424 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 424) 8 out.
  Hypothesis WZ : forall x : word, ZP <= bv_unsigned x < ZP + 112 -> Mb x <> None.
  Hypothesis WS : forall x : word, S <= bv_unsigned x < S + 7176 -> Mb x <> None.
  Hypothesis Rf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 544.
  Hypothesis Rz : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG ZP 112.
  Hypothesis Rs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis Rzsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ZP / 2 ^ 3 + 2147450880) 14.
  Hypothesis Rsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shz0_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb ZP 112 (ZP + 24) ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as Sh24;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shz0_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb ZP 112 (ZP + 32) ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as Sh32;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shz0_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb ZP 112 ZP ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as Sh0;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shz0_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb ZP 112 (ZP + 8) ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as Sh8;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shz0_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb S 7176 (S + 96) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh80;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shz0_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb S 7176 (S + 104) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh88;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (ZP + 24) ltac:(lia)) as R24; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (ZP + 32) ltac:(lia)) as R32;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range ZP ltac:(lia)) as R0; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (ZP + 8) ltac:(lia)) as R8;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (S + 96) ltac:(lia)) as R80; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (S + 104) ltac:(lia)) as R88;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in R24, R32, R0, R8, R80, R88;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or ZP 112 ZP 112 (ZP + 32) AmZ AmZ ltac:(lia)) as A32Z;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or ZP 112 ZP 112 ZP AmZ AmZ ltac:(lia)) as A0Z;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or ZP 112 ZP 112 (ZP + 8) AmZ AmZ ltac:(lia)) as A8Z;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or S 7176 ZP 112 (S + 96) AmS AmZ ltac:(lia)) as A80Z;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or S 7176 ZP 112 (S + 104) AmS AmZ ltac:(lia)) as A88Z;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or S 7176 S 7176 (S + 104) AmS AmS ltac:(lia)) as A88S;
    let hide H := (let T := type of H in change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd T) in H) in
    hide DZF; hide DSF; hide DZS; hide A32Z; hide A0Z; hide A8Z; hide A80Z; hide A88Z; hide A88S;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lf_mem1, iaf_A.

                                                                                                       
                                                                                                                  
                                                                                                                   
                                                                                                        
                                                                                                        
                                                                                                            
                        
                                                                  
  Lemma iaf_pre :
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LEN)) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lf_mem1 Mb ZP S nx have PUT left hold bits) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw iaf_A /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ZP /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw out /\ LFREGSA ZP S R'
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [1; 10; 11; 19]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    (pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shz0_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb ZP 112 (ZP + 24) ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as Sh24; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shz0_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb ZP 112 (ZP + 32) ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as Sh32). (pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shz0_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb ZP 112 ZP ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as Sh0; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shz0_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb ZP 112 (ZP + 8) ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as Sh8). (pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shz0_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb S 7176 (S + 96) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh80; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shz0_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb S 7176 (S + 104) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh88). (pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (ZP + 24) ltac:(lia)) as R24; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (ZP + 32) ltac:(lia)) as R32; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range ZP ltac:(lia)) as R0; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (ZP + 8) ltac:(lia)) as R8; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (S + 96) ltac:(lia)) as R80; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (S + 104) ltac:(lia)) as R88; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in R24, R32, R0, R8, R80, R88; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or ZP 112 ZP 112 (ZP + 32) AmZ AmZ ltac:(lia)) as A32Z; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or ZP 112 ZP 112 ZP AmZ AmZ ltac:(lia)) as A0Z). (pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or ZP 112 ZP 112 (ZP + 8) AmZ AmZ ltac:(lia)) as A8Z; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or S 7176 ZP 112 (S + 96) AmS AmZ ltac:(lia)) as A80Z; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or S 7176 ZP 112 (S + 104) AmS AmZ ltac:(lia)) as A88Z; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or S 7176 S 7176 (S + 104) AmS AmS ltac:(lia)) as A88S). (let hide H := (let T := type of H in change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd T) in H) in hide DZF; hide DSF; hide DZS; hide A32Z; hide A0Z; hide A8Z; hide A80Z; hide A88Z; hide A88S; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lf_mem1, iaf_A).
    replace (pca_arm LEN) with (addr! (AddrAU.f_inflate + 0x3624)) by (vm_compute; reflexivity).
    symex_pc_lit.
    symF_open s6a_segs iafF_C 70%nat [false; false; false; true; true; true; true; true; true]
      [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 40%nat);
       RVal (EVar 41%nat); RVal (ELit 0); RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat);
       RVal (EVar 44%nat); RVal (ELit 0); RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (ELit 0);
       RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (ELit 0); RVal (EVar 49%nat); RVal (EVar 50%nat)]
      [(9, EVar 32%nat); (17, EVar 33%nat); (23, EVar 34%nat); (5, EVar 35%nat); (18, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 2^31); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^48); (37%nat, 2^31);
       (38%nat, 2^60); (39%nat, 2^60); (40%nat, 2^63); (41%nat, 2^60); (42%nat, 2^60); (43%nat, 2^63);
       (44%nat, 2^60); (45%nat, 2^60); (46%nat, 2^60); (47%nat, 2^60); (48%nat, 2^60); (49%nat, 2^60);
       (50%nat, 2^31)]
      NoRegions [FA; have; hold; bits; ZP; left; shadow_of (ZP + 24); ZP + 24; PUT; shadow_of (ZP + 32);
                 shadow_of ZP; nx; shadow_of (ZP + 8); ZP + 8; shadow_of (S + 96); S + 96; shadow_of (S + 104);
                 S + 104; out]
      NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (AddrAU.f_inflate + 0x3624))) Mb s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    32: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    31: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    30: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    29: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    28: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    27: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    26: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    25: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    24: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    23: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    22: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    21: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    20: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    19: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    18: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    17: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    16: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    15: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    14: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    13: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    12: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    11: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    10: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    9: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    8: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    7: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    6: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    5: symF_cut_sok.
    22: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    21: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    20: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    19: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    18: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    17: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    16: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    15: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    14: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    13: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    12: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    11: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    10: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    9: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    8: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    7: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    6: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    5: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    4: symF_cut_fb.
    3: symF_cut_vb.
    40: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    39: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    38: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    37: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    36: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    35: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    34: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    33: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    32: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    31: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    30: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    29: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    28: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    27: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    26: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    25: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    24: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    23: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    22: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    21: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    20: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    19: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    18: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    17: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    16: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    15: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    14: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    13: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    12: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    11: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    10: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    9: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    8: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    7: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    6: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    5: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    4: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    3: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    2: symF_cut_pins.
    6: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    5: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    4: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    3: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    2: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    1: symF_cut_sc.
    46: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    45: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    44: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    43: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    42: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    41: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    40: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    39: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    38: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    37: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    36: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    35: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    34: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    33: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    32: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    31: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    30: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    29: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    28: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    27: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    26: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    25: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    24: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    23: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    22: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    21: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    20: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    19: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    18: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    17: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    16: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    15: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    14: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    13: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    12: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    11: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    10: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    9: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    8: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    7: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    6: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    5: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    4: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    3: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    2: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    1: (symF_go; (try sh_rd); (try sh_sep); (try side)).
    all: try sh_rd.
    all: try sh_sep.
    all: try side.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAFPRE" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-IAFPRE" T end; fail]|].
    split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    split.
    { unfold LFREGSA.
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
      symex_reg HR (19%bv : reg) as A; rewrite A; reflexivity. }
    fr_done Hfr.
  Qed.
End Pre.
End FXG.
