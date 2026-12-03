                                                                                                                   
                                                                                                                                                                                                               
                                                                                                                   
                        
                                                                                                               
                                                                                                                    
                                                                                         
                                                                                                                  
                                                                                                                        
                                         
                                                                                                                       
                                                                                                                  
                                                                                                                    
                                                                            
                                                                                                                   
                                                                                                                  
                        
                                                                                                                  
                                                                                                                    
                                                                                                                                                                     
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Cl1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Cl2a.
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

                                                                                     
Lemma icl_cent_val : forall v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl2a.icl_cent v / 2 ^ 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val v.
Proof.
  intros v. unfold icl_cent. rewrite code_val_eq. apply Z.bits_inj'. intros n Hn. change 65536 with (2 ^ 16).
  change 4294967296 with (2 ^ 32).
  rewrite Z.div_pow2_bits by lia.
  destruct (Z_lt_le_dec n 16) as [L|G].
  - rewrite !Z.mod_pow2_bits_low, Z.div_pow2_bits by lia. reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.
Lemma icl_cent_bits48 : forall v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl2a.icl_cent v * 2 ^ 48 mod 2 ^ 64 / 2 ^ 56 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits v.
Proof.
  intros v. rewrite <- icl_cent_bits. pose proof (icl_cent_range v) as Rv.
  apply Z.bits_inj'. intros n Hn. rewrite Z.div_pow2_bits by lia.
  destruct (Z_lt_le_dec (n + 56) 64) as [L|G].
  - rewrite Z.mod_pow2_bits_low by lia. rewrite Z.mul_pow2_bits by lia. rewrite Z.mod_pow2_bits_low by lia.
    rewrite Z.div_pow2_bits by lia. f_equal. lia.
  - rewrite Z.mod_pow2_bits_high by lia. rewrite Z.mod_pow2_bits_high by lia. reflexivity.
Qed.
                                                                                         
Lemma icl_srl_mod : forall a b, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zalu ALU_SRL a b = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zalu ALU_SRL a (b mod 2 ^ 6).
Proof. intros a b. unfold zalu. rewrite !zw_srl. change (2 ^ 6) with 64. rewrite Z.mod_mod by lia. reflexivity. Qed.
Lemma icl_cent_bits16 : forall v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl2a.icl_cent v mod 2 ^ 16 / 2 ^ 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits v.
Proof.
  intros v. rewrite <- icl_cent_bits. generalize (icl_cent v). intros c.
  change (2 ^ 16) with 65536. change (2 ^ 8) with 256. Z.div_mod_to_equations. lia.
Qed.

Definition iclHE2_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl1a.icl_H; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl1a.icl_E] [].
                                        
Definition icl_R16 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x1c08)).
Definition icl_P16 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x1ae8)).
Definition icl_R17 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x1bd4)).
Definition icl_P17 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x1a6c)).
Definition icl_R18 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x1c88)).
Definition icl_P18 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x1b64)).

Section Val.
  Variables (Mb : word -> option byte) (Rb : bvmap 5 word) (FA S hold bits here i nn hve x : Z).
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis H13 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl2a.icl_cent here).
  Hypothesis H14 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here).
  Hypothesis H20 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl2a.icl_cent here / 2 ^ 8).
  Hypothesis H31 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits.
  Hypothesis H25n : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (- bits).
  Hypothesis H26 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hve.
  Hypothesis H16 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw i.
  Hypothesis H17 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw nn.
  Hypothesis H15 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 156) / 2 ^ 3 + 2147450880).
  Hypothesis H23 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hcb : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here <= bits.
  Hypothesis Hb64 : bits < 64.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hi : 0 <= i < nn.
  Hypothesis Hnn : nn <= 316.
  Hypothesis Hhve : 0 <= hve < 2 ^ 31.
  Hypothesis Hx : 0 <= x < 2 ^ 64.
  Hypothesis DS : S + 7176 <= FA \/ FA + 544 <= S.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 544.
  Hypothesis Zs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb S 7176.
                                                                                                   
  Hypothesis C432 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 432) 8 (S + 156).
  Hypothesis C456 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 456) 8 (- (S + 168) - 1).
  Hypothesis C472 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 472) 8 (S + 168).
  Hypothesis C536 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 536) 8 x.
  Hypothesis WS : forall y : word, S + 156 <= bv_unsigned y < S + 808 -> Mb y <> None.
  Hypothesis W320 : forall y : word, FA + 320 <= bv_unsigned y < FA + 328 -> Mb y <> None.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FpF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 544.
  Hypothesis FpS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis FpSs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in H25; pose proof AmS as AmS';
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 156) ltac:(lia)) as R140;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 168 + i * 2 ^ 1) ltac:(lia)) as RL;
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in R140, RL; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in R140, RL;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_val_range here) as Rv; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_bits_range here) as Rcb;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl2a.icl_cent_range here) as Rc;
    pose proof (icl_cent_val here) as CV;
    assert (C8 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl2a.icl_cent here / 2 ^ 8 < 2 ^ 24)
      by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia);
    assert (V20 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl2a.icl_cent here / 2 ^ 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val here / 2 ^ 4)
      by (rewrite <- CV, Z.div_div by lia; reflexivity);
    assert (B20 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val here / 2 ^ 4 < 2 ^ 12)
      by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia);
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.cell_neg8 Mb _ (S + 169) ltac:(replace (- (S + 169)) with (- (S + 168) - 1) by lia; exact C456)
                  ltac:(lia)) as C456'.

  Local Ltac walk C dirs rds :=
    let R' := fresh "R'" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
    symexF s6a_segs C 40%nat dirs rds
      [(9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat); (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880); (13, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat); (14, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34%nat); (20, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat);
       (31, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36%nat); (25, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ESub (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36%nat)); (26, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 37%nat); (16, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 38%nat); (17, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 39%nat);
       (15, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 40%nat); (23, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 41%nat)]
      [(32%nat, 2^59); (33%nat, 2^32); (34%nat, 64); (35%nat, 2^24); (36%nat, 64); (37%nat, 2^31); (38%nat, 316);
       (39%nat, 317); (40%nat, 2^60); (41%nat, 2^64); (42%nat, 2^48); (43%nat, 2^64); (44%nat, 2^48);
       (45%nat, 2^64)]
      NoRegions [FA; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl2a.icl_cent here; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl2a.icl_cent here / 2 ^ 8; bits; hve; i; nn;
                 (S + 156) / 2 ^ 3 + 2147450880; hold; S + 156; 2 ^ 64 - (S + 169); S + 168; x] NoVals F0 F0' RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x19bc))) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R' HR Hfr Hms.
  Local Ltac walk_open C dirs rds :=
    let R' := fresh "R'" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
    symF_open s6a_segs C 40%nat dirs rds
      [(9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat); (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880); (13, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat); (14, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34%nat); (20, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat);
       (31, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36%nat); (25, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ESub (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36%nat)); (26, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 37%nat); (16, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 38%nat); (17, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 39%nat);
       (15, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 40%nat); (23, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 41%nat)]
      [(32%nat, 2^59); (33%nat, 2^32); (34%nat, 64); (35%nat, 2^24); (36%nat, 64); (37%nat, 2^31); (38%nat, 316);
       (39%nat, 317); (40%nat, 2^60); (41%nat, 2^64); (42%nat, 2^48); (43%nat, 2^64); (44%nat, 2^48);
       (45%nat, 2^64)]
      NoRegions [FA; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl2a.icl_cent here; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl2a.icl_cent here / 2 ^ 8; bits; hve; i; nn;
                 (S + 156) / 2 ^ 3 + 2147450880; hold; S + 156; 2 ^ 64 - (S + 169); S + 168; x] NoVals F0 F0' RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x19bc))) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R' HR Hfr Hms.

  Local Ltac rv HR r :=
    let A := fresh "A" in symex_reg HR r as A; rewrite A;
    first [reflexivity | f_equal; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia; lia
          | f_equal; rewrite ?icl_cent_val, ?icl_cent_bits48; reflexivity
          | match goal with |- ?G => idtac "GRV" r G end; fail].

  Local Ltac hmsv Hms :=
    symex_pc_lit; rewrite ?icl_cent_bits16, ?Z.sub_0_l, ?Z.opp_involutive in Hms;
    rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small in Hms by lia; rewrite ?icl_cent_val, ?icl_cent_bits48 in Hms;
    lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.

  Definition icl_lit_mem : word -> option byte :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 156)) (Z_to_le_bytes 4 (i + 1)))
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 320)) (Z_to_le_bytes 8 (bits - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here)))
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 168 + i * 2 ^ 1)) (Z_to_le_bytes 2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val here)).

                                                                                                            
  Lemma icl_lit : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val here < 16 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl1a.icl_D) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if i + 1 <? nn then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl1a.icl_H else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl1a.icl_E)) icl_lit_mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hold / 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (i + 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (i + 1)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hve /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw x
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 13; 14; 16; 19; 23; 28]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros Hv. pre. unfold icl_D, icl_lit_mem.
    assert (V0 : code_val here / 2 ^ 4 = 0) by (apply Z.div_small; lia).
    assert (Sh : (icl_cent here / 2 ^ 8) mod 2 ^ 6 = code_bits here).
    { pose proof (icl_cent_bits here) as E. change (2 ^ 6) with 64. change (2 ^ 8) with 256 in E |- *.
      revert E. generalize (icl_cent here / 256). intros y E. clear - E Hcb Hb64.
      Z.div_mod_to_equations. lia. }
    destruct (Z.ltb_spec (i + 1) nn) as [Hlt | Hge]; unfold icl_H, icl_E.
    - walk_open iclHE2_C [false; true; false; true; true; false; true]
        [RVal (ELit 0); RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (ELit 0); RVal (EVar 45%nat)].
      6: symF_cut_acc.
      14: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      13: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      12: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      11: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      5: symF_cut_sok.
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      30: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      29: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      28: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      27: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      26: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      25: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      24: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      23: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      22: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      21: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      20: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      19: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      2: symF_cut_pins.
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      1: symF_cut_sc.
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      all: try symexF_acc. all: try sh_rd. all: try sh_sep. all: try sh_sep1. all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LIT0" G end.
      exists R'. split; [hmsv Hms|].
      split; [let A := fresh "A" in symex_reg HR (23%bv : reg) as A; rewrite A;
              first [reflexivity | rewrite icl_srl_mod, Sh, zalu_srl_small by lia; reflexivity
                    | match goal with |- ?G => idtac "G23-LIT0" G end; fail]|].
      split; [rv HR (16%bv : reg)|]. split; [rv HR (14%bv : reg)|]. split; [rv HR (19%bv : reg)|].
      split; [rv HR (28%bv : reg)|].
      fr_done Hfr.
    - walk_open iclHE2_C [false; true; false; true; true; false; false]
        [RVal (ELit 0); RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (ELit 0); RVal (EVar 45%nat)].
      6: symF_cut_acc.
      14: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      13: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      12: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      11: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      5: symF_cut_sok.
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      30: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      29: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      28: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      27: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      26: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      25: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      24: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      23: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      22: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      21: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      20: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      19: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      2: symF_cut_pins.
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      1: symF_cut_sc.
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try sh_sep1); (try side) end).
      all: try symexF_acc. all: try sh_rd. all: try sh_sep. all: try sh_sep1. all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LIT1" G end.
      exists R'. split; [hmsv Hms|].
      split; [let A := fresh "A" in symex_reg HR (23%bv : reg) as A; rewrite A;
              first [reflexivity | rewrite icl_srl_mod, Sh, zalu_srl_small by lia; reflexivity
                    | match goal with |- ?G => idtac "G23-LIT1" G end; fail]|].
      split; [rv HR (16%bv : reg)|]. split; [rv HR (14%bv : reg)|]. split; [rv HR (19%bv : reg)|].
      split; [rv HR (28%bv : reg)|].
      fr_done Hfr.
  Qed.

                                                                       
  Lemma icl_r16_go : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val here = 16 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here + 2 <= bits ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl1a.icl_D) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw icl_R16) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here + 2) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val here)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 13; 19; 28]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros Hv Hk. pre. assert (V1 : 1 <= code_val here / 2 ^ 4) by (apply Z.div_le_lower_bound; lia). unfold icl_D, icl_R16.
    walk_open (CFG [] [] [] [icl_R16] []) [true; true; true] (@nil (option expr)).
    6: symF_cut_acc.
    5: symF_cut_sok.
    4: symF_cut_fb.
    3: symF_cut_vb.
    30: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    29: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    28: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    27: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    26: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    25: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    24: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    23: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    22: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    21: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    20: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    19: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    18: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    17: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    2: symF_cut_pins.
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    1: symF_cut_sc.
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    all: try symexF_acc. all: try sh_rd. all: try sh_sep. all: try side.
    all: try (rewrite ?icl_cent_val; lia).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-icl_r16_go" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-icl_r16_go" T end; fail]|].
    split; [rv HR (19%bv : reg)|]. split; [rv HR (13%bv : reg)|]. split; [rv HR (28%bv : reg)|]. fr_done Hfr.
  Qed.

                                                                              
  Lemma icl_r16_pull : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val here = 16 -> bits < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here + 2 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl1a.icl_D) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw icl_P16) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here + 2) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw x /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val here)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 13; 19; 28]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros Hv Hk. pre. assert (V1 : 1 <= code_val here / 2 ^ 4) by (apply Z.div_le_lower_bound; lia). unfold icl_D, icl_P16.
    walk_open (CFG [] [] [] [icl_P16] []) [true; true; false] [RVal (EVar 45%nat)].
    6: symF_cut_acc.
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    5: symF_cut_sok.
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    30: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    29: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    28: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    27: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    26: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    25: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    24: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    23: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    22: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    21: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    20: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    19: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    18: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    17: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    2: symF_cut_pins.
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    1: symF_cut_sc.
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    all: try symexF_acc. all: try sh_rd. all: try sh_sep. all: try side.
    all: try (rewrite ?icl_cent_val; lia).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-icl_r16_pull" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-icl_r16_pull" T end; fail]|].
    split; [rv HR (19%bv : reg)|]. split; [rv HR (13%bv : reg)|]. split; [rv HR (28%bv : reg)|]. fr_done Hfr.
  Qed.

                                                           
  Lemma icl_r17_go : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val here = 17 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here + 3 <= bits ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl1a.icl_D) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw icl_R17) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here + 3) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val here)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 13; 19; 28]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros Hv Hk. pre. assert (V1 : 1 <= code_val here / 2 ^ 4) by (apply Z.div_le_lower_bound; lia). unfold icl_D, icl_R17.
    walk_open (CFG [] [] [] [icl_R17] []) [true; false; false; true] (@nil (option expr)).
    6: symF_cut_acc.
    5: symF_cut_sok.
    4: symF_cut_fb.
    3: symF_cut_vb.
    30: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    29: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    28: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    27: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    26: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    25: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    24: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    23: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    22: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    21: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    20: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    19: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    18: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    17: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    2: symF_cut_pins.
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    1: symF_cut_sc.
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    all: try symexF_acc. all: try sh_rd. all: try sh_sep. all: try side.
    all: try (rewrite ?icl_cent_val; lia).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-icl_r17_go" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-icl_r17_go" T end; fail]|].
    split; [rv HR (19%bv : reg)|]. split; [rv HR (13%bv : reg)|]. split; [rv HR (28%bv : reg)|]. fr_done Hfr.
  Qed.

                                                                              
  Lemma icl_r17_pull : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val here = 17 -> bits < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here + 3 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl1a.icl_D) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw icl_P17) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here + 3) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw x /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val here)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 13; 19; 28]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros Hv Hk. pre. assert (V1 : 1 <= code_val here / 2 ^ 4) by (apply Z.div_le_lower_bound; lia). unfold icl_D, icl_P17.
    walk_open (CFG [] [] [] [icl_P17] []) [true; false; false; false] [RVal (EVar 45%nat)].
    6: symF_cut_acc.
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    5: symF_cut_sok.
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    30: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    29: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    28: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    27: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    26: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    25: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    24: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    23: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    22: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    21: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    20: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    19: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    18: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    17: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    2: symF_cut_pins.
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    1: symF_cut_sc.
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    all: try symexF_acc. all: try sh_rd. all: try sh_sep. all: try side.
    all: try (rewrite ?icl_cent_val; lia).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-icl_r17_pull" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-icl_r17_pull" T end; fail]|].
    split; [rv HR (19%bv : reg)|]. split; [rv HR (13%bv : reg)|]. split; [rv HR (28%bv : reg)|]. fr_done Hfr.
  Qed.

                                                           
  Lemma icl_r18_go : 18 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val here -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here + 7 <= bits ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl1a.icl_D) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw icl_R18) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here + 7) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val here)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 13; 19; 28]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros Hv Hk. pre. assert (V1 : 1 <= code_val here / 2 ^ 4) by (apply Z.div_le_lower_bound; lia). unfold icl_D, icl_R18.
    walk_open (CFG [] [] [] [icl_R18] []) [true; false; true; true] (@nil (option expr)).
    6: symF_cut_acc.
    5: symF_cut_sok.
    4: symF_cut_fb.
    3: symF_cut_vb.
    30: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    29: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    28: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    27: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    26: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    25: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    24: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    23: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    22: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    21: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    20: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    19: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    18: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    17: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    2: symF_cut_pins.
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    1: symF_cut_sc.
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    all: try symexF_acc. all: try sh_rd. all: try sh_sep. all: try side.
    all: try (rewrite ?icl_cent_val; lia).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-icl_r18_go" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-icl_r18_go" T end; fail]|].
    split; [rv HR (19%bv : reg)|]. split; [rv HR (13%bv : reg)|]. split; [rv HR (28%bv : reg)|]. fr_done Hfr.
  Qed.

                                                                              
  Lemma icl_r18_pull : 18 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val here -> bits < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here + 7 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl1a.icl_D) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw icl_P18) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here + 7) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw x /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val here)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 13; 19; 28]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros Hv Hk. pre. assert (V1 : 1 <= code_val here / 2 ^ 4) by (apply Z.div_le_lower_bound; lia). unfold icl_D, icl_P18.
    walk_open (CFG [] [] [] [icl_P18] []) [true; false; true; false] [RVal (EVar 45%nat)].
    6: symF_cut_acc.
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    5: symF_cut_sok.
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    30: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    29: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    28: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    27: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    26: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    25: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    24: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    23: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    22: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    21: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    20: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    19: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    18: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    17: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    2: symF_cut_pins.
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    1: symF_cut_sc.
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side); (try (rewrite ?icl_cent_val; lia)) end).
    all: try symexF_acc. all: try sh_rd. all: try sh_sep. all: try side.
    all: try (rewrite ?icl_cent_val; lia).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-icl_r18_pull" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-icl_r18_pull" T end; fail]|].
    split; [rv HR (19%bv : reg)|]. split; [rv HR (13%bv : reg)|]. split; [rv HR (28%bv : reg)|]. fr_done Hfr.
  Qed.

End Val.
End FXG.
