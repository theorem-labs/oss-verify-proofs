                                                                                                                   
                                                                                                                                                                                                               
                                                                                                                   
                        
                                                                                                                        
                                                                                                
                                                                                                       
                                                                                                                    
                                                                                                                  
                                                                                                                   
                                                                                                                    
                                                                                                                    
                                                                                                                      
                                                                                                                      
                                                                     
                                                                                                                   
                                                                                                                    
                                                                                                                    
                                                                                     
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Ll1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Ll2a.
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
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac sh_sep1 :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450880 + 1 <= _ \/ _ =>
      replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia; sh_sep
  end.
                                                                                                       
Local Ltac ub_side :=
  try (lazymatch goal with
       | |- context [Z.lxor ?a (-1)] => rewrite Z.lxor_m1_r; unfold Z.lnot; Z.div_mod_to_equations; lia
       end).
Local Ltac gv := first [reflexivity | f_equal; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; rewrite ?Z.mod_small by lia; lia
                       | match goal with |- ?G => idtac "GV" G end; fail].

                                                                                                  
Definition izf_H : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x15e8)).
Definition izf_E : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x1670)).
Definition izf_C : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x168c)).
Definition izfHC_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [izf_H; izf_C] [].
Definition izfHE_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [izf_H; izf_E] [].
Definition izfC_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [izf_C] [].

Section Go.
  Variables (Mb : word -> option byte) (Rb : bvmap 5 word) (FA S bits i : Z).
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis H10 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 156).
  Hypothesis H12 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Ll1a.IA_ORD.
  Hypothesis H5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hbits : 0 <= bits < 2 ^ 64.
  Hypothesis Hi : 0 <= i < 2 ^ 31.
  Hypothesis DS : S + 7176 <= FA \/ FA + 544 <= S.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 544.
  Hypothesis Zs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb S 7176.
  Hypothesis Chv : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 156) 4 i.
                                                                                                 
  Hypothesis C208 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 208) 8 (S + 128).
  Hypothesis C88 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 88) 8 (S + 1384).
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FpF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 544.
  Hypothesis FpS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis FpSs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in H25; pose proof AmS as AmS';
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 156) ltac:(lia)) as R140;
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in R140; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in R140.

                                                                                                            
                                          
  Lemma izf_go : i < 19 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Ll1a.ill_Z) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw izf_H) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (2 * i) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Ll1a.IA_ORD + 2 * i) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Ll1a.IA_ORD + 2 * i)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (i + 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 156) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 1384)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 10; 13; 14; 16; 19; 22]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros Hlt. pre. unfold ill_Z, izf_H, IA_ORD.
    symF_open s6a_segs izfHC_C 30%nat [true; false]
      [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 36%nat); RVal (EVar 37%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (10, EVar 33%nat); (12, ELit AddrAU.d_inflate__order); (5, EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 19); (35%nat, 2^64); (36%nat, 2^48); (37%nat, 2^48)]
      NoRegions [FA; S + 156; i; bits; S + 128; S + 1384] NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (AddrAU.f_inflate + 0x15ac))) Mb s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    5: symF_cut_sok.
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    2: symF_cut_pins.
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    1: symF_cut_sc.
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-ZGO" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-ZGO" T end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (13%bv : reg) as A; rewrite A;
            first [gv | f_equal; rewrite ?zalu_sll_small by nia; lia]|].
    split; [let A := fresh "A" in symex_reg HR (10%bv : reg) as A; rewrite A;
            first [gv | f_equal; rewrite ?zalu_sll_small by nia; lia]|].
    split; [let A := fresh "A" in symex_reg HR (14%bv : reg) as A; rewrite A;
            first [gv | f_equal; rewrite ?zalu_sll_small by nia; lia]|].
    split; [let A := fresh "A" in symex_reg HR (16%bv : reg) as A; rewrite A; gv|].
    split; [let A := fresh "A" in symex_reg HR (19%bv : reg) as A; rewrite A; gv|].
    split; [let A := fresh "A" in symex_reg HR (22%bv : reg) as A; rewrite A; gv|].
    split; [let A := fresh "A" in symex_reg HR (5%bv : reg) as A; rewrite A; gv|].
    fr_done Hfr.
  Qed.

                                                                                            
  Lemma izf_skip : 19 <= i ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Ll1a.ill_Z) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw izf_C) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 128) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 1384) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 156) / 2 ^ 3 + 2147450880)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 10; 13; 14; 16; 19; 22]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros Hge. pre. unfold ill_Z, izf_C.
    symF_open s6a_segs izfHC_C 30%nat [true; true]
      [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 36%nat); RVal (EVar 37%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (10, EVar 33%nat); (12, ELit AddrAU.d_inflate__order); (5, EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^31); (35%nat, 2^64); (36%nat, 2^48); (37%nat, 2^48)]
      NoRegions [FA; S + 156; i; bits; S + 128; S + 1384] NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (AddrAU.f_inflate + 0x15ac))) Mb s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    5: symF_cut_sok.
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    2: symF_cut_pins.
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    1: symF_cut_sc.
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-ZSK" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-ZSK" T end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (14%bv : reg) as A; rewrite A; gv|].
    split; [let A := fresh "A" in symex_reg HR (5%bv : reg) as A; rewrite A; gv|].
    split; [let A := fresh "A" in symex_reg HR (22%bv : reg) as A; rewrite A; gv|].
    split; [let A := fresh "A" in symex_reg HR (19%bv : reg) as A; rewrite A; gv|].
    fr_done Hfr.
  Qed.
End Go.

                         
Section Trip.
  Variables (Mb : word -> option byte) (Rb : bvmap 5 word) (FA S i : Z).
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis H13 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (2 * i).
  Hypothesis H10 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Ll1a.IA_ORD + 2 * i).
  Hypothesis H14 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Ll1a.IA_ORD + 2 * i).
  Hypothesis H16 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (i + 1).
  Hypothesis H12 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Ll1a.IA_ORD.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HSi : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= S.
  Hypothesis Hi : 0 <= i < 19.
  Hypothesis DS : S + 7176 <= FA \/ FA + 544 <= S.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 544.
  Hypothesis AmO : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Ll1a.IA_ORD 38.
  Hypothesis Zs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb S 7176.
  Hypothesis Zo : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Ll1a.IA_ORD 38.
  Hypothesis RC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.roda_clear Mb.
                                                                                 
  Hypothesis C456 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 456) 8 (- (S + 168) - 1).
  Hypothesis C472 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 472) 8 (S + 168).
  Hypothesis WL : forall x : word, S + 168 <= bv_unsigned x < S + 206 -> Mb x <> None.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FpF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 544.
  Hypothesis FpS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis FpSs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpO : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.d_inflate__order 38.
  Hypothesis FpOs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (AddrAU.d_inflate__order / 2 ^ 3 + 2147450880) 5.

  Local Ltac pre :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in H25; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Ll1a.IA_ORD in *; pose proof AmS as AmS';
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (AddrAU.d_inflate__order + 2 * i) ltac:(lia)) as RO;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 168 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.order_a i * 2 ^ 1)
                  ltac:(pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Ll1a.ia_order_range i Hi); lia)) as RL;
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in RO, RL; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in RO, RL;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Ll1a.ia_order_range i Hi) as Hov;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.cell_neg8 Mb _ (S + 169) ltac:(replace (- (S + 169)) with (- (S + 168) - 1) by lia; exact C456)
                  ltac:(lia)) as C456'.

  Local Ltac order_rd :=
    match goal with
    | |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) 2 = Some bs /\ _ = _ =>
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Ll2a.ia_order_read Mb a i _ RC); [lia | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Ll1a.IA_ORD; lia | reflexivity]
    end.

  Lemma ia_order_shadow_i : exists k, 0 <= k < 8 /\ (k = 0 \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Ll1a.IA_ORD + 2 * i) mod 2 ^ 3 + 1 < k)
    /\ exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Ll1a.IA_ORD + 2 * i) / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = k.
  Proof.
    pose proof (iaorder_gran i Hi) as (G1 & G2).
    destruct (sh_byte s6a_segs Mb IA_ORD 38 (IA_ORD + 2 * i + 1) Zo ltac:(unfold IA_ORD; lia) ltac:(lia)
                ltac:(unfold IA_ORD; lia) ltac:(lia)) as (k & Hk & Hok & Rk).
    exists k. split; [exact Hk|]. split.
    - destruct Hok as [H0|(_ & H1)]; [left; exact H0| right]. change (2 ^ 3) with 8 in G2 |- *. lia.
    - rewrite <- G1. exact Rk.
  Qed.

  Local Ltac post HR Hfr :=
    split; [let A := fresh "A" in symex_reg HR (13%bv : reg) as A; rewrite A; f_equal; lia|];
    split; [let A := fresh "A" in symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; lia|];
    split; [let A := fresh "A" in symex_reg HR (14%bv : reg) as A; rewrite A; f_equal; lia|];
    split; [let A := fresh "A" in symex_reg HR (16%bv : reg) as A; rewrite A; f_equal; lia| fr_done Hfr].

  Lemma izf_trip : forall (cont : bool), cont = negb (i + 1 =? 19) ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw izf_H) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if cont then izf_H else izf_E))
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 168 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.order_a i * 2 ^ 1)) (Z_to_le_bytes 2 0)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (2 * (i + 1)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Ll1a.IA_ORD + 2 * (i + 1))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Ll1a.IA_ORD + 2 * (i + 1)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (i + 2)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 13; 14; 15; 16; 17]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros cont Hc. destruct ia_order_shadow_i as (k & Hk & Hok & Rk'). pre. unfold izf_H, izf_E.
    destruct (Z.eq_dec k 0) as [-> | Hk0]; [| destruct Hok as [Hk00 | Hslow]; [contradiction|]];
      [| unfold IA_ORD in Hslow, Rk';
         assert (Hland : Z.land (AddrAU.d_inflate__order + 2 * i) 7 + 1 < k) by (rewrite land7_mod by lia; exact Hslow)];
      destruct cont;
      [ assert (Hn : i + 1 <> 19) by (destruct (Z.eqb_spec (i + 1) 19); [discriminate Hc | exact n])
      | assert (Hn : i + 1 = 19) by (destruct (Z.eqb_spec (i + 1) 19); [exact e | discriminate Hc])
      | assert (Hn : i + 1 <> 19) by (destruct (Z.eqb_spec (i + 1) 19); [discriminate Hc | exact n])
      | assert (Hn : i + 1 = 19) by (destruct (Z.eqb_spec (i + 1) 19); [exact e | discriminate Hc]) ].
    - symF_open s6a_segs izfHE_C 50%nat [true; false; true; false; true]
        [RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (13, EVar 33%nat); (10, EVar 34%nat); (14, EVar 34%nat);
         (16, EVar 35%nat); (12, ELit AddrAU.d_inflate__order)]
        [(32%nat, 2^59); (33%nat, 38); (34%nat, 2^48); (35%nat, 20); (36%nat, 19); (37%nat, 2^64); (38%nat, 2^48)]
        NoRegions [FA; 2 * i; AddrAU.d_inflate__order + 2 * i; i + 1; arr_get order_a i; 2 ^ 64 - (S + 169); S + 168; 0] NoVals F0 F0' RNG
        (mkst Rb (zw (addr! (AddrAU.f_inflate + 0x15e8))) Mb s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      11: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      5: symF_cut_sok.
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      2: symF_cut_pins.
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      1: symF_cut_sc.
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      all: try exact Rk'. all: try order_rd. all: try sh_rd. all: try sh_sep. all: try sh_sep1. all: try side.
      all: try symexF_acc. all: ub_side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-ZT00" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-ZT00" T end; fail]|].
      post HR Hfr.
    - symF_open s6a_segs izfHE_C 50%nat [true; false; true; false; false]
        [RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (13, EVar 33%nat); (10, EVar 34%nat); (14, EVar 34%nat);
         (16, EVar 35%nat); (12, ELit AddrAU.d_inflate__order)]
        [(32%nat, 2^59); (33%nat, 38); (34%nat, 2^48); (35%nat, 20); (36%nat, 19); (37%nat, 2^64); (38%nat, 2^48)]
        NoRegions [FA; 2 * i; AddrAU.d_inflate__order + 2 * i; i + 1; arr_get order_a i; 2 ^ 64 - (S + 169); S + 168; 0] NoVals F0 F0' RNG
        (mkst Rb (zw (addr! (AddrAU.f_inflate + 0x15e8))) Mb s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      11: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      5: symF_cut_sok.
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      2: symF_cut_pins.
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      1: symF_cut_sc.
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      all: try exact Rk'. all: try order_rd. all: try sh_rd. all: try sh_sep. all: try sh_sep1. all: try side.
      all: try symexF_acc. all: ub_side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-ZT01" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-ZT01" T end; fail]|].
      post HR Hfr.
    - symF_open s6a_segs izfHE_C 50%nat [true; true; true; true; false; true]
        [RVal (EVar 39%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (13, EVar 33%nat); (10, EVar 34%nat); (14, EVar 34%nat);
         (16, EVar 35%nat); (12, ELit AddrAU.d_inflate__order)]
        [(32%nat, 2^59); (33%nat, 38); (34%nat, 2^48); (35%nat, 20); (36%nat, 19); (37%nat, 2^64); (38%nat, 2^48);
         (39%nat, 8)]
        NoRegions [FA; 2 * i; AddrAU.d_inflate__order + 2 * i; i + 1; arr_get order_a i; 2 ^ 64 - (S + 169); S + 168; k] NoVals F0 F0' RNG
        (mkst Rb (zw (addr! (AddrAU.f_inflate + 0x15e8))) Mb s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      11: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      5: symF_cut_sok.
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      2: symF_cut_pins.
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      1: symF_cut_sc.
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      all: try exact Rk'. all: try order_rd. all: try sh_rd. all: try sh_sep. all: try sh_sep1. all: try side.
      all: try symexF_acc. all: ub_side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-ZT10" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-ZT10" T end; fail]|].
      post HR Hfr.
    - symF_open s6a_segs izfHE_C 50%nat [true; true; true; true; false; false]
        [RVal (EVar 39%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (13, EVar 33%nat); (10, EVar 34%nat); (14, EVar 34%nat);
         (16, EVar 35%nat); (12, ELit AddrAU.d_inflate__order)]
        [(32%nat, 2^59); (33%nat, 38); (34%nat, 2^48); (35%nat, 20); (36%nat, 19); (37%nat, 2^64); (38%nat, 2^48);
         (39%nat, 8)]
        NoRegions [FA; 2 * i; AddrAU.d_inflate__order + 2 * i; i + 1; arr_get order_a i; 2 ^ 64 - (S + 169); S + 168; k] NoVals F0 F0' RNG
        (mkst Rb (zw (addr! (AddrAU.f_inflate + 0x15e8))) Mb s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      11: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      5: symF_cut_sok.
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      2: symF_cut_pins.
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      1: symF_cut_sc.
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk'); (try order_rd); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc); (ub_side) end).
      all: try exact Rk'. all: try order_rd. all: try sh_rd. all: try sh_sep. all: try sh_sep1. all: try side.
      all: try symexF_acc. all: ub_side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-ZT11" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-ZT11" T end; fail]|].
      post HR Hfr.
  Qed.
End Trip.

                                                                                                                         
Lemma izf_end : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (Mb : word -> option byte) (Rb : bvmap 5 word) (FA S : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 156) / 2 ^ 3 + 2147450880) ->
  0 < FA < 2 ^ 59 -> 0 < S < 2 ^ 47 -> S mod 16 = 0 -> (S + 7176 <= FA \/ FA + 544 <= S) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb S 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 432) 8 (S + 156) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 208) 8 (S + 128) ->
  (forall x : word, S + 156 <= bv_unsigned x < S + 160 -> Mb x <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 544 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw izf_E) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw izf_C) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 156)) (Z_to_le_bytes 4 19)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 128)
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 14]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
Proof.
  intros RNG Mb Rb FA S H9 H19 HFA HS HSa DS AmS Zs C432 C208 WS FpF FpS FpSs. unfold izf_E, izf_C.
  pose proof (ia_shadow_of_range (S + 156) ltac:(lia)) as R140. rewrite shadow_of_div in R140. unfold SHB in R140.
  symF_open s6a_segs izfC_C 20%nat [true] [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat)]
    [(9, EVar 32%nat); (19, EVar 33%nat)]
    [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^48); (35%nat, 2^48)]
    NoRegions [FA; (S + 156) / 2 ^ 3 + 2147450880; S + 156; S + 128] NoVals F0 F0' RNG
    (mkst Rb (zw (addr! (AddrAU.f_inflate + 0x1670))) Mb s6a_rom) R' HR Hfr Hms.
  6: symF_cut_acc.
  9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc) end).
  8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc) end).
  7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc) end).
  6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc) end).
  5: symF_cut_sok.
  8: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc) end).
  7: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc) end).
  6: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc) end).
  5: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc) end).
  4: symF_cut_fb.
  3: symF_cut_vb.
  10: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc) end).
  9: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc) end).
  8: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc) end).
  7: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc) end).
  6: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc) end).
  5: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc) end).
  4: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc) end).
  3: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc) end).
  2: symF_cut_pins.
  3: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc) end).
  2: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc) end).
  1: symF_cut_sc.
  5: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc) end).
  4: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc) end).
  3: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc) end).
  2: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc) end).
  1: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try symexF_acc) end).
  all: try sh_rd. all: try sh_sep. all: try sh_sep1. all: try side. all: try symexF_acc.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-ZEND" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-ZEND" T end; fail]|].
  split; [let A := fresh "A" in symex_reg HR (14%bv : reg) as A; rewrite A; reflexivity | fr_done Hfr].
Qed.
End FXG.
