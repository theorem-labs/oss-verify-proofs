                                                                                                                   
                                                                                                                                                                                                               
                                                                                                                   
                        
                                                                                                               
                                                                                               
                                                                                                                      
                                                                                      
                                                                                                                        
                                                                                                                       
                                                                                                                         
                                                                                                                       
                                                                                                                        
                                                                                                                     
                                                                                                                     
                                                               
                                                                                                                     
                                                                                                                      
                                                                                                                
                                                                                                                                                                     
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Cl1a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_Cl2aH.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_Cl2aI.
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
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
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
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.

                                                                                                                  
Definition icl_clo (v : Z) : Z := v mod 65536.
Definition icl_cent (v : Z) : Z := v mod 4294967296.
Lemma icl_clo_range : forall v, 0 <= icl_clo v < 65536.
Proof. intros v. unfold icl_clo. apply Z.mod_pos_bound. lia. Qed.
Lemma icl_cent_range : forall v, 0 <= icl_cent v < 4294967296.
Proof. intros v. unfold icl_cent. apply Z.mod_pos_bound. lia. Qed.
Lemma icl_cent_reasm : forall v, Z.lor (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val v * 2 ^ 16) (icl_clo v) = icl_cent v.
Proof.
  intros v. unfold icl_clo, icl_cent. rewrite code_val_eq.
  assert (D : Z.land (v / 65536 mod 65536 * 2 ^ 16) (v mod 65536) = 0).
  { apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0.
    destruct (Z_lt_le_dec n 16) as [L|G].
    - rewrite Z.mul_pow2_bits_low by lia. reflexivity.
    - change 65536 with (2 ^ 16) at 3. rewrite (Z.mod_pow2_bits_high v 16 n) by lia. apply andb_false_r. }
  rewrite <- Z.lxor_lor by exact D. rewrite <- Z.add_nocarry_lxor by exact D.
  change 4294967296 with (65536 * 65536). rewrite Z.rem_mul_r by lia.
  change (2 ^ 16) with 65536. lia.
Qed.
Lemma icl_cent_bits : forall v, (icl_cent v / 2 ^ 8) mod 2 ^ 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits v.
Proof.
  intros v. unfold icl_cent. rewrite code_bits_eq. apply Z.bits_inj'. intros n Hn.
  change 256 with (2 ^ 8). change 4294967296 with (2 ^ 32).
  destruct (Z_lt_le_dec n 8) as [L|G].
  - rewrite !Z.mod_pow2_bits_low, !Z.div_pow2_bits by lia. rewrite Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.
Lemma icl_code_read_lo16 : forall segs m (A : Z) v,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell segs m A 4 v -> exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn segs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw A) 2 = Some bs /\ bytes_le_to_Z bs = icl_clo v.
Proof.
  intros segs m A v Hc. unfold cell in Hc.
  exists (firstn 2 (Z_to_le_bytes 4 v)). split.
  - exact (rdn_firstn segs m 4 (zw A) _ 2 Hc ltac:(lia)).
  - rewrite firstn_Z_to_le_bytes by lia. rewrite bytes_le_to_Z_of_Z. reflexivity.
Qed.
Lemma icl_ctab_read_lo16 : forall segs m A n f i a,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells segs m A 4 4 n f -> 0 <= i < n -> a = A + 4 * i ->
  exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn segs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) 2 = Some bs /\ bytes_le_to_Z bs = icl_clo (f i).
Proof. intros segs m A n f i a Hc Hi ->. apply icl_code_read_lo16. exact (Hc i Hi). Qed.

                                                                                                              
                                           
Local Ltac dec_side :=
  try (rewrite icl_cent_reasm, icl_cent_bits; lia);
  try (lazymatch goal with
       | |- Z.lxor _ _ <> 0 =>
                                                                   
           repeat first [ rewrite (proj2 (Z.ltb_lt _ _)) by lia | rewrite (proj2 (Z.ltb_ge _ _)) by lia ];
           first [ lia | (cbn; lia) | (let E := fresh "E" in intro E; vm_compute in E; discriminate) ]
       end).

Definition iclD_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl1a.icl_D] [].
Definition iclP_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl1a.icl_P] [].

                                     
Definition icl_m536 (Mb : word -> option byte) (FA v : Z) : word -> option byte :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 v).

Section Dec.
  Variables (Mb : word -> option byte) (Rb : bvmap 5 word) (FA S hold bits lb hve x : Z) (codes : Z -> Z).
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis H5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 1384).
  Hypothesis H7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (2 ^ lb - 1).
  Hypothesis H12 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lb.
  Hypothesis H23 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold.
  Hypothesis H19 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hve.
  Hypothesis H28 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw x.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hlb : 1 <= lb <= 10.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hb : 0 <= bits < 64.
  Hypothesis Hhve : 0 <= hve < 2 ^ 31.
  Hypothesis Hx : 0 <= x < 2 ^ 64.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 544.
  Hypothesis DS : S + 7176 <= FA \/ FA + 544 <= S.
  Hypothesis Zs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb S 7176.
  Hypothesis TAB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 1384) 4 4 1444 codes.
  Hypothesis C320 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 320) 8 bits.
  Hypothesis W536 : forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> Mb y <> None.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FpF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 544.
  Hypothesis FpS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis FpSs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in H25;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateGarbBase.BITSv_bound hold lb ltac:(lia)) as Bi;
    assert (Bi7 : 2 ^ lb <= 2 ^ 10) by (apply Z.pow_le_mono_r; lia);
    assert (B128 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv hold lb < 1024) by (change 1024 with (2 ^ 10); lia);
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 1384 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv hold lb * 2 ^ 2) ltac:(lia)) as RE0;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 1384 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv hold lb * 2 ^ 2 + 3) ltac:(lia)) as RE3;
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in RE0, RE3; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in RE0, RE3;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_bits_range (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv hold lb))) as Rcbr;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_val_range (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv hold lb))) as Rv;
    pose proof (icl_clo_range (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv hold lb))) as Rl;
    assert (P2 : 2 <= 2 ^ lb <= 1024) by (split; [change 2 with (2 ^ 1); apply Z.pow_le_mono_r; lia | lia]).

  Local Ltac cl_side :=
    lazymatch goal with
    | |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw _) 2 = Some bs /\ bytes_le_to_Z bs = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val _ =>
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.ctab_read_val OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ _ _ _ _ _ TAB); rewrite ?Z.mod_small by lia; lia
    | |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw _) 2 = Some bs /\ bytes_le_to_Z bs = icl_clo _ =>
        apply (icl_ctab_read_lo16 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ _ _ _ _ _ TAB); rewrite ?Z.mod_small by lia; lia
    end.

  Local Ltac idx := rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl1a.imask_land by lia.

                                                                                  
  Local Ltac rgv HR r :=
    let A := fresh "A" in symex_reg HR r as A; rewrite A; idx;
    first [ reflexivity
          | rewrite icl_cent_reasm; reflexivity
          | f_equal; rewrite ?icl_cent_reasm, ?icl_cent_bits; reflexivity
          | f_equal; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; rewrite ?Z.mod_small by lia; lia
          | rewrite (proj2 (Z.ltb_lt _ _)) by lia; reflexivity
          | apply bv_eq; rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.u_zw; Z.div_mod_to_equations; lia
          | match goal with |- ?G => idtac "GRV" r G end; fail ].

  Local Ltac post HR Hfr :=
    split; [rgv HR (13%bv : reg)|]; split; [rgv HR (14%bv : reg)|]; split; [rgv HR (20%bv : reg)|];
    split; [rgv HR (31%bv : reg)|]; split; [rgv HR (29%bv : reg)|]; split; [rgv HR (25%bv : reg)|];
    split; [rgv HR (30%bv : reg)|]; split; [rgv HR (26%bv : reg)|]; split; [rgv HR (11%bv : reg)|];
    split; [rgv HR (22%bv : reg)|];
                                                                                                            
    split; [rgv HR (6%bv : reg) | fr_done Hfr].

                                   
  Lemma icl_dec_hit : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv hold lb)) <= bits ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl1a.icl_H) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl1a.icl_D) (icl_m536 Mb FA x) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (icl_cent (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv hold lb))) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv hold lb)))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (icl_cent (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv hold lb)) / 2 ^ 8)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (- bits)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hve /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hve /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw x /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hve * 2 ^ 32)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [6; 10; 11; 13; 14; 20; 22; 25; 26; 29; 30; 31]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl2aI.icl_dec_hit; eassumption. Qed.

                                             
  Lemma icl_dec_short : bits < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv hold lb)) ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl1a.icl_H) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl1a.icl_P) (icl_m536 Mb FA x) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (icl_cent (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv hold lb))) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv hold lb)))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (icl_cent (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv hold lb)) / 2 ^ 8)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (- bits)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hve /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hve /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw x /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hve * 2 ^ 32)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [6; 10; 11; 13; 14; 20; 22; 25; 26; 29; 30; 31]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl2aI.icl_dec_short; eassumption. Qed.
End Dec.

                                                          
Lemma icl_pull_dry : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (Mb : word -> option byte) (Rb : bvmap 5 word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 ->
  exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl1a.icl_P) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl1a.icl_V) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q []%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
Proof.
  intros RNG Mb Rb H26. unfold icl_P, icl_V.
  symF_open s6a_segs iclV_C 10%nat [false] (@nil (option expr)) [(26, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' RNG
    (mkst Rb (zw (addr! (AddrAU.f_inflate + 0x190c))) Mb s6a_rom) R' HR Hfr Hms.
  6: symF_cut_acc.
  5: symF_cut_sok.
  4: symF_cut_fb.
  3: symF_cut_vb.
  2: symF_cut_pins.
  2: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  1: symF_cut_sc.
  1: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-PDRY" G end.
  exists R'. split; [symex_pc_lit; exact Hms | fr_done Hfr].
Qed.

                                                                                                                    
                                                                                
Local Ltac sh_sepSF :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= ?b \/ ?c <= ?x / 2 ^ 3 + 2147450880 =>
      match goal with
      | Ha : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ?a 7176, Hb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ?b' 544 |- _ =>
          apply (sh_apart_sub a 7176 b' 544 x b c Ha Hb); lia
      end
  end.
Section Pull.
  Variables (Mb : word -> option byte) (Rb : bvmap 5 word) (FA S hold bt lb have x b P L : Z) (codes : Z -> Z).
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis H5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 1384).
  Hypothesis H7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (2 ^ lb - 1).
  Hypothesis H23 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold.
  Hypothesis H11 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw x.
  Hypothesis H31 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt.
  Hypothesis H29 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt.
  Hypothesis H25n : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (- bt).
  Hypothesis H30 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have.
  Hypothesis H26 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have.
  Hypothesis H22 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hlb : 1 <= lb <= 10.
  Hypothesis Hh : 0 <= hold < 2 ^ bt.
  Hypothesis Hbt : 0 <= bt < 10.
  Hypothesis Hhv : 0 < have < 2 ^ 31.
  Hypothesis Hbb : 0 <= b < 256.
  Hypothesis HP : 0 < P.
  Hypothesis HL : 0 < L.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hx : P <= x < P + L.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis AmP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng P L.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 544.
  Hypothesis DS : S + 7176 <= FA \/ FA + 544 <= S.
  Hypothesis Zs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb S 7176.
  Hypothesis Zp : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb P L.
  Hypothesis Cb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb x 1 b.
  Hypothesis C536 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 536) 8 x.
  Hypothesis TAB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 1384) 4 4 1444 codes.
  Hypothesis W536 : forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> Mb y <> None.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FpF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 544.
  Hypothesis FpS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis FpSs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG P L.
  Hypothesis FpPs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).

  Local Ltac pre1 :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in H25;
    pose proof (Z.pow_le_mono_r 2 bt 9 ltac:(lia) ltac:(lia)) as P2b;
    assert (Hh' : 0 <= (b * 2 ^ bt + hold) < 2 ^ 17) by (nia);
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateGarbBase.BITSv_bound (b * 2 ^ bt + hold) lb ltac:(lia)) as Bi;
    assert (Bi7 : 2 ^ lb <= 2 ^ 10) by (apply Z.pow_le_mono_r; lia);
    assert (B128 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (b * 2 ^ bt + hold) lb < 1024) by (change 1024 with (2 ^ 10); lia).
  Local Ltac pre2 :=
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 1384 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (b * 2 ^ bt + hold) lb * 2 ^ 2) ltac:(lia)) as RE0;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 1384 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (b * 2 ^ bt + hold) lb * 2 ^ 2 + 3) ltac:(lia)) as RE3;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range x ltac:(lia)) as Rx;
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in RE0, RE3, Rx; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in RE0, RE3, Rx;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_bits_range (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (b * 2 ^ bt + hold) lb))) as Rcbr;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_val_range (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (b * 2 ^ bt + hold) lb))) as Rv;
    pose proof (icl_clo_range (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (b * 2 ^ bt + hold) lb))) as Rl;
    assert (P2 : 2 <= 2 ^ lb <= 1024) by (split; [change 2 with (2 ^ 1); apply Z.pow_le_mono_r; lia | lia]);
    assert (SL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zalu ALU_SLL b bt = b * 2 ^ bt) by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.zalu_sll_small by nia; reflexivity).

  Local Ltac cl_side :=
    lazymatch goal with
    | |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw _) 2 = Some bs /\ bytes_le_to_Z bs = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val _ =>
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.ctab_read_val OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ _ _ _ _ _ TAB); rewrite ?Z.mod_small by lia; lia
    | |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw _) 2 = Some bs /\ bytes_le_to_Z bs = icl_clo _ =>
        apply (icl_ctab_read_lo16 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ _ _ _ _ _ TAB); rewrite ?Z.mod_small by lia; lia
    end.

  Local Ltac idx := rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.zalu_sll_small by nia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl1a.imask_land by (lia).

                                                                                  
  Local Ltac rgvp HR r :=
    let A := fresh "A" in symex_reg HR r as A; rewrite A; idx;
    first [ reflexivity
          | rewrite icl_cent_reasm; reflexivity
          | f_equal; rewrite ?icl_cent_reasm, ?icl_cent_bits; reflexivity
          | f_equal; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; rewrite ?Z.mod_small by lia; lia
          | f_equal; idx; lia
          | apply bv_eq; rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.u_zw; Z.div_mod_to_equations; lia
          | match goal with |- ?G => idtac "GRVP" r G end; fail ].

  Local Ltac finish R' HR Hfr Hms :=
    exists R'; split; [hms Hms|];
    split; [rgvp HR (23%bv : reg)|]; split; [rgvp HR (13%bv : reg)|]; split; [rgvp HR (14%bv : reg)|];
    split; [rgvp HR (20%bv : reg)|]; split; [rgvp HR (31%bv : reg)|]; split; [rgvp HR (29%bv : reg)|];
    split; [rgvp HR (25%bv : reg)|]; split; [rgvp HR (30%bv : reg)|]; split; [rgvp HR (26%bv : reg)|];
    split; [rgvp HR (11%bv : reg) | fr_done Hfr].

                                                                                  
  Lemma icl_pull_more : bt + 8 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (b * 2 ^ bt + hold) lb)) ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl1a.icl_P) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl1a.icl_P) (icl_m536 Mb FA (x + 1)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (b * 2 ^ bt + hold)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (icl_cent (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (b * 2 ^ bt + hold) lb)))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (b * 2 ^ bt + hold) lb)))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (icl_cent (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (b * 2 ^ bt + hold) lb)) / 2 ^ 8)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bt + 8) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bt + 8) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (- (bt + 8))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (have - 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (have - 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (x + 1)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 13; 14; 20; 23; 25; 26; 29; 30; 31]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros Hcb. pre1. pre2. unfold icl_P, icl_m536.
    destruct (sh_byte s6a_segs Mb P L x Zp ltac:(lia) HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symF_open s6a_segs iclP_C 60%nat [true; true; true; false; true; true; false; false; false]
        [RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 40%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 41%nat);
         RVal (EVar 42%nat)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (5, EVar 33%nat); (7, EVar 34%nat); (23, EVar 35%nat);
         (11, EVar 36%nat); (31, EVar 37%nat); (29, EVar 37%nat); (25, ESub (ELit 0) (EVar 37%nat));
         (30, EVar 38%nat); (26, EVar 38%nat); (22, ELit 1)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 1025); (35%nat, 2^9); (36%nat, 2^47); (37%nat, 10);
         (38%nat, 2^31); (40%nat, 256); (41%nat, 65536); (42%nat, 65536)]
        NoRegions [FA; S + 1384; 2 ^ lb - 1; hold; x; bt; have; 0; b;
                   code_val (codes (BITSv (b * 2 ^ bt + hold) lb)); icl_clo (codes (BITSv (b * 2 ^ bt + hold) lb))]
        NoVals F0 F0' RNG
        (mkst Rb (zw (addr! (AddrAU.f_inflate + 0x190c))) Mb s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      14: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [(idx; acc_pick) | acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      13: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [(idx; acc_pick) | acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      12: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; try symexF_acc); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      11: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; try symexF_acc); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      5: symF_cut_sok.
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      22: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      21: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      20: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      19: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      2: symF_cut_pins.
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      1: symF_cut_sc.
      19: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      all: try exact Rk. all: try idx. all: try symexF_acc. all: try cl_side. all: try sh_rd. all: try sh_sep.
      all: try sh_sep1. all: try side. all: try dec_side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-PM0" G end.
      finish R' HR Hfr Hms.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symF_open s6a_segs iclP_C 60%nat [true; true; true; true; true; true; true; false; false; false]
        [RVal (EVar 39%nat); RVal (EVar 36%nat); RVal (EVar 40%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 41%nat);
         RVal (EVar 42%nat)]
        [(9, EVar 32%nat); (21, ELit 2147450880); (5, EVar 33%nat); (7, EVar 34%nat); (23, EVar 35%nat);
         (11, EVar 36%nat); (31, EVar 37%nat); (29, EVar 37%nat); (25, ESub (ELit 0) (EVar 37%nat));
         (30, EVar 38%nat); (26, EVar 38%nat); (22, ELit 1)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 1025); (35%nat, 2^9); (36%nat, 2^47); (37%nat, 10);
         (38%nat, 2^31); (39%nat, 8); (40%nat, 256); (41%nat, 65536); (42%nat, 65536)]
        NoRegions [FA; S + 1384; 2 ^ lb - 1; hold; x; bt; have; k; b;
                   code_val (codes (BITSv (b * 2 ^ bt + hold) lb)); icl_clo (codes (BITSv (b * 2 ^ bt + hold) lb))]
        NoVals F0 F0' RNG
        (mkst Rb (zw (addr! (AddrAU.f_inflate + 0x190c))) Mb s6a_rom) R' HR Hfr Hms.
      6: symF_cut_acc.
      14: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [(idx; acc_pick) | acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      13: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [(idx; acc_pick) | acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      12: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; try symexF_acc); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      11: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; try symexF_acc); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      10: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      5: symF_cut_sok.
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      10: (lazymatch goal with |- symF_todo _ ?G => change G end; try (split; [lia|]); try (split; [lia|])).
      10: (symex_auto; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      9: (lazymatch goal with |- symF_todo _ ?G => change G end; try (split; [lia|]); try (split; [lia|])).
      9: (symex_auto; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      8: (lazymatch goal with |- symF_todo _ ?G => change G end; try (split; [lia|]); try (split; [lia|])).
      8: (symex_auto; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      24: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      23: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      22: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      21: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      20: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      19: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      2: symF_cut_pins.
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      1: symF_cut_sc.
      20: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try dec_side); (try side) end).
      19: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      18: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      17: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sepSF); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sepSF); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); try symF_tag 7%nat end).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try idx); (try symexF_acc); (try cl_side); (try sh_rd); (try sh_sep); (try sh_sep1); (try side); (try dec_side) end).
      all: try exact Rk. all: try idx. all: try symexF_acc. all: try cl_side. all: try sh_rd. all: try sh_sep.
      all: try sh_sep1. all: try side. all: try dec_side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-PM1" G end.
      finish R' HR Hfr Hms.
  Qed.

                                                     
  Lemma icl_pull_done : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (b * 2 ^ bt + hold) lb)) <= bt + 8 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl1a.icl_P) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl1a.icl_D) (icl_m536 Mb FA (x + 1)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (b * 2 ^ bt + hold)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (icl_cent (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (b * 2 ^ bt + hold) lb)))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (b * 2 ^ bt + hold) lb)))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (icl_cent (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (b * 2 ^ bt + hold) lb)) / 2 ^ 8)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bt + 8) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bt + 8) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (- (bt + 8))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (have - 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (have - 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (x + 1)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 13; 14; 20; 23; 25; 26; 29; 30; 31]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    eapply (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl2aH.icl_pull_done fx Mb Rb FA S hold bt lb have x b P L codes); assumption.
  Qed.
End Pull.
End FXG.
