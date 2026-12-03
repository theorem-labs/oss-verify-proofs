                                                                                                                   
                                                                                                                                                                                                                 
                                                                                                                   
                        
                                                                                                            
                                                                                                                               
                                                                                
                                                                                                                 
                                                                
                                                                                                              
                                                                                                        
                                                                                                                
                              
                                                                                                             
                                
                                                                                                                                                                                                    
                                                                                                                    
                                                                                                                    
                                                                                                                    
                                                                                                                 
                                                                                                                
                                                                                                       
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4La.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6A Require Import InflA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Cl1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Cl2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Cl3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR8a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma cells_ext : forall segs (M : word -> option byte) P st (w : nat) n f g,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells segs M P st w n f -> (forall i, 0 <= i < n -> f i = g i) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells segs M P st w n g.
Proof. intros segs M P st w n f g H E i Hi. rewrite <- (E i Hi). exact (H i Hi). Qed.

Lemma shiftr_lt : forall h b c, 0 <= c <= b -> 0 <= h < 2 ^ b -> 0 <= Z.shiftr h c < 2 ^ (b - c).
Proof.
  intros h b c Hc Hh. rewrite Z.shiftr_div_pow2 by lia. pose proof (Z.pow_pos_nonneg 2 c ltac:(lia) ltac:(lia)).
  split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|].
  rewrite <- Z.pow_add_r by lia. replace (c + (b - c)) with b by lia. lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Sto.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v). Local Abbreviation WB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WB v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v).
  Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).

                                                                                                                     
                                                                                                                    
                                                                
                                                                                                               
                                                                                                                  
  Definition iclE (w0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M0 : word -> option byte) (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    let s := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w in let r := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w in
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 512) 8 (Z.shiftr (S + 108) 3)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.MFRAMEA0 v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r) M0 M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v w /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.RGA v w /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.clkeep w0 w /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.LFIXc v R
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 320) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 8) 8 ((S + 152) / 2 ^ 3 + 2147450880)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 16) 8 ((S + 148) / 2 ^ 3 + 2147450880)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 232) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_nlen s)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.CODELENS /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6A.InflA_ClMa.ia_clinv s /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_nlen s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_ndist s <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have s.

                                                          
  Lemma mfa0_S : forall p M0 M a bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.MFRAMEA0 v p p M0 M -> S <= a -> a + Z.of_nat (length bs) <= S + 7176 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.MFRAMEA0 v p p M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs).
  Proof using C.
    intros p M0 M a bs (Hp & HG & HE) H1 H2. pose proof (ia_S v C) as (CS1 & CS2 & CS3).
    split; [exact Hp|]. split; [intros x Hx; apply wbytes_grows, HG, Hx|].
    intros x A1 A2 A3 A4 A5 A6 A7. rewrite wbytes_inside; [exact (HE x A1 A2 A3 A4 A5 A6 A7) | lia | lia |].
    intros Hx. apply A5. lia.
  Qed.

                                                                                  
  Lemma mfa0_F : forall p M0 M a bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.MFRAMEA0 v p p M0 M -> FA <= a -> a + Z.of_nat (length bs) <= sp ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.MFRAMEA0 v p p M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs).
  Proof using C.
    intros p M0 M a bs (Hp & HG & HE) H1 H2.
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    unfold IA_SAVE in *.
    split; [exact Hp|]. split; [intros x Hx; apply wbytes_grows, HG, Hx|].
    intros x A1 A2 A3 A4 A5 A6 A7. rewrite wbytes_inside; [exact (HE x A1 A2 A3 A4 A5 A6 A7) | lia | lia |].
    intros Hx. apply A1. lia.
  Qed.

  Lemma mfa0_trans : forall p M0 M1 M2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.MFRAMEA0 v p p M0 M1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.MFRAMEA0 v p p M1 M2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.MFRAMEA0 v p p M0 M2.
  Proof using.
    intros p M0 M1 M2 (Hp & G1 & E1) (_ & G2 & E2). split; [exact Hp|]. split; [intros x Hx; apply G2, G1, Hx|].
    intros x A1 A2 A3 A4 A5 A6 A7. rewrite (E2 x A1 A2 A3 A4 A5 A6 A7). exact (E1 x A1 A2 A3 A4 A5 A6 A7).
  Qed.

  Lemma mfa0_refl : forall p M, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.MFRAMEA0 v p p M M.
  Proof using. intros p M. split; [lia|]. split; [intros x Hx; exact Hx | intros; reflexivity]. Qed.

                                   
  Lemma lmemA_lens : forall (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M : word -> option byte) (i x : Z), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w M -> 0 <= i < 320 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lens (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w)) = 320 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) <= NO ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.wset_s w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_lens (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lens (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w)) i x)))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 168 + i * 2 ^ 1)) (Z_to_le_bytes 2 x)).
  Proof using C.
    intros w M i x HM Hi AL Hput.
    pose proof (ia_S v C) as (CS1 & CS2 & CS3).
    pose proof (ia_lay v C) as (_ & _ & _ & _ & _ & S47 & _).
    replace (S + 168 + i * 2 ^ 1) with (S + 168 + 2 * i) by lia.
    apply (lmemA_sw v w _ M _ _ C HM);
      [lia | rewrite length_Z_to_le_bytes'; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | | | | | intros _; reflexivity
      | exact Hput].
    - exact (isl_scalars_lens_cell s6a_segs IA_LENFIX IA_DISTFIX M S (ISP ZP WB) (iset_head (w_s w) (ca_hd v)) i x
               (la_sc _ _ _ HM) ltac:(lia) ltac:(unfold isl_SIZE; lia) Hi).
    - pose proof (cells_write_cell s6a_segs M (S + 168) 2 2 320 _ i x (la_lens _ _ _ HM)
                    ltac:(cbn; lia) Hi ltac:(lia) ltac:(lia)) as H.
      apply (cells_ext _ _ _ _ _ _ _ _ H). intros j Hj. cbn [iset_lens is_lens wset_r w_s].
      destruct (Z.eq_dec j i) as [E|Hne].
      + subst j. rewrite Z.eqb_refl. rewrite arr_get_set_same by lia. reflexivity.
      + rewrite (proj2 (Z.eqb_neq j i) Hne). rewrite arr_get_set_other by lia. reflexivity.
    - apply cells_write_other;
        [exact (la_work _ _ _ HM) | cbn; lia | lia | lia | lia | rewrite length_Z_to_le_bytes'; cbn; lia
        | rewrite length_Z_to_le_bytes'; cbn; lia].
    - apply cells_write_other;
        [exact (la_codes _ _ _ HM) | cbn; lia | lia | lia | lia | rewrite length_Z_to_le_bytes'; cbn; lia
        | rewrite length_Z_to_le_bytes'; cbn; lia].
  Qed.
End Sto.

Section Lit.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v). Local Abbreviation WB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WB v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v).
  Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).

                                                                       
  Lemma litw_eq : forall here w, 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val here < 16 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) < 2 ^ 31 ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) < 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClMa.litw here w
    = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.wset_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.wset_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.wset_s w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) + 1)))
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_lens (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) + 1))
                                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lens (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val here))))
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) (Z.shiftr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here)))
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here)).
  Proof using.
    intros here w Hv Hh Hb Hb64. unfold litw, dropw. destruct w as [s c r]. cbn [w_s w_r w_c wset_r wset_s] in *.
    rewrite (wrap16_id (code_val here)) by lia. rewrite (wrap32_id (ir_bits r - code_bits here)) by lia.
    cbn [is_have iset_lens]. rewrite (wrap32_id (is_have s + 1)) by lia. reflexivity.
  Qed.

                                                                                                                  
                                                                     
  Lemma iclc_lit : forall (w0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M0 : word -> option byte) (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (R : bvmap 5 word) (M : word -> option byte)
                          (here : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.iclc v w0 M0 w R M here -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val here < 16 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6A.InflA_ClMa.ia_clinv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClMa.litw here w)) ->
    exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl1a.icl_D) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClMa.litw here w)) <? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_nlen (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_ndist (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w)
                                  then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl1a.icl_H else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl1a.icl_E)) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClMa.litw here w)) <? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_nlen (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_ndist (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w)
          then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.iclr v w0 M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClMa.litw here w) R' M' else iclE v w0 M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClMa.litw here w) R' M').
  Proof using C FP.
    intros w0 M0 w R M here HC Hv CI'.
    destruct HC as (HM & C512 & MF & HX & RG & KP & HF & G23 & G31 & G29 & G25 & G26 & G30 & G11 & G17 & G16 & G5
                    & G7 & G12 & G15 & C8 & C16 & C232 & Hm & CI & Hlt & (ix & Bix & Eix) & G13 & G14 & G20 & Rh & Hcb
                    & Hcbb).
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS6 & AmF6 & AmS & HZ & HZa & Z47 & DZS & DZF
                                & AmZ & HI0 & I47 & HNI & AmI).
    assert (DS : S + 7176 <= FA \/ FA + 544 <= S) by lia.
    assert (AmF : LayoutA.amem_rng FA 544) by (unfold LayoutA.amem_rng, SHB in *; lia).
    assert (FpF : rng RNG FA 544) by (apply (rng_sub RNG FA 672); [exact (ia_fpF v RNG FP C) | lia | lia]).
    pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (la_sh _ _ _ HM) as (Zs & _).
    pose proof (la_nextc _ _ _ HM) as C536.
    pose proof (ia_fs v _ M 432 _ HM ltac:(unfold ia_fslots; ia_inl)) as C432.
    pose proof (ia_fs v _ M 456 _ HM ltac:(unfold ia_fslots; ia_inl)) as C456.
    pose proof (ia_fs v _ M 472 _ HM ltac:(unfold ia_fslots; ia_inl)) as C472.
    assert (WS : forall y : word, S + 156 <= bv_unsigned y < S + 808 -> M y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia).
    assert (W320 : forall y : word, FA + 320 <= bv_unsigned y < FA + 328 -> M y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia).
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F3 & F4 & F1).
    pose proof RG as (Rn & Rh0 & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    pose proof CI as (CnL & CnD & CH & Cok & Crep & Clb & CL15 & AL & AW & AC & AR).
    pose proof (code_val_bound here) as Rv.
    assert (G13' : getr R 13 = zw (icl_cent here)) by (unfold icl_cent; rewrite Z.mod_small by lia; exact G13).
    assert (G20' : getr R 20 = zw (icl_cent here / 2 ^ 8)) by (unfold icl_cent; rewrite Z.mod_small by lia; exact G20).
    assert (H64 : 0 <= ir_hold (w_r w) < 2 ^ 64).
    { split; [lia|]. eapply Z.lt_le_trans; [apply Rhold|]. apply Z.pow_le_mono_r; lia. }
    assert (Hx64 : 0 <= I0 + ir_next (w_r w) < 2 ^ 64) by lia.
    pose proof (icl_lit M R FA S (ir_hold (w_r w)) (ir_bits (w_r w)) here (is_have (w_s w))
                  (is_nlen (w_s w) + is_ndist (w_s w)) (ir_have (w_r w)) (I0 + ir_next (w_r w))) as W.
    iaA_feedq W.
    destruct W as (R' & MS & R'_23 & R'_16 & R'_14 & R'_19 & R'_28 & FR').
    unfold icl_lit_mem in MS.
    rewrite (litw_eq here w ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) in CI' |- *.
    cbn [wset_r wset_s w_s w_r w_c is_have iset_lens iset_have is_nlen is_ndist] in CI' |- *.
    set (cb := code_bits here) in *.
    exists R', (wbytes (wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (is_have (w_s w) + 1)))
                               (zw (FA + 320)) (Z_to_le_bytes 8 (ir_bits (w_r w) - cb)))
                       (zw (S + 168 + is_have (w_s w) * 2 ^ 1)) (Z_to_le_bytes 2 (code_val here))).
    split; [exact MS|].
    set (s1 := iset_have (w_s w) (is_have (w_s w) + 1)) in *.
    assert (HM1 : LMEMA v (wset_s w s1) (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (is_have (w_s w) + 1))))
      by (exact (lmemA_upd_have v w M _ C HM Rput)).
    pose proof (lmemA_tmp v C (wset_s w s1) _ 320 (ir_bits (w_r w) - cb) HM1 ltac:(lia) ltac:(lia) Rput) as HM1b.
    pose proof (lmemA_lens v C (wset_s w s1) _ (is_have (w_s w)) (code_val here) HM1b ltac:(lia) AL Rput) as HM2.
    cbn [wset_s w_s w_r] in HM2.
    set (Mn := wbytes (wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (is_have (w_s w) + 1)))
                              (zw (FA + 320)) (Z_to_le_bytes 8 (ir_bits (w_r w) - cb)))
                      (zw (S + 168 + is_have (w_s w) * 2 ^ 1)) (Z_to_le_bytes 2 (code_val here))) in *.
    assert (HM3 : forall r', ir_next r' = ir_next (w_r w) -> ir_put r' = ir_put (w_r w) -> ir_out r' = ir_out (w_r w) ->
              ir_ret r' = ir_ret (w_r w) -> ir_left r' = ir_left (w_r w) ->
              LMEMA v (wset_r (wset_s (wset_s w s1) (iset_lens s1 (arr_set (is_lens (w_s w)) (is_have (w_s w))
                                                                          (code_val here)))) r') Mn)
      by (intros r' E0 E1 E2 E3 E4; exact (lmemA_rset v _ r' _ HM2 E0 E1 E2 E3 E4)).
    assert (MF2 : MFRAMEA0 v (ir_put (w_r w)) (ir_put (w_r w)) M0 Mn).
    { unfold Mn. apply mfa0_S; [exact C | | lia | rewrite length_Z_to_le_bytes'; cbn; lia].
      apply mfa0_F; [exact C | | lia | rewrite length_Z_to_le_bytes'; cbn; lia].
      apply mfa0_S; [exact C | exact MF | lia | rewrite length_Z_to_le_bytes'; cbn; lia]. }
    assert (Wo : forall a n y, 0 <= a -> a + Z.of_nat n <= 2 ^ 64 -> (a + Z.of_nat n <= S \/ S + 7176 <= a) ->
                   (a + Z.of_nat n <= FA + 320 \/ FA + 328 <= a) -> cell s6a_segs M a n y -> cell s6a_segs Mn a n y).
    { intros a n y Ha0 Ha1 Ha Hf Cy. unfold Mn.
      apply cell_write_other; [apply cell_write_other; [apply cell_write_other; [exact Cy | ..] | ..] | ..];
        rewrite ?length_Z_to_le_bytes'; cbn; lia. }
    assert (C320 : cell s6a_segs Mn (FA + 320) 8 (ir_bits (w_r w) - cb)).
    { unfold Mn. apply cell_write_other; [apply cell_write_same; [lia | cbn; lia] | ..];
        rewrite ?length_Z_to_le_bytes'; cbn; lia. }
    assert (RG' : RGA v (wset_r (wset_s (wset_s w s1) (iset_lens s1 (arr_set (is_lens (w_s w)) (is_have (w_s w))
                                                                         (code_val here))))
                                (irset_bits (irset_hold (w_r w) (Z.shiftr (ir_hold (w_r w)) cb))
                                            (ir_bits (w_r w) - cb)))).
    { unfold RGA. cbn [wset_r wset_s w_s w_r w_c irset_bits irset_hold ir_next ir_have ir_bits ir_hold ir_left ir_put].
      pose proof (shiftr_lt (ir_hold (w_r w)) (ir_bits (w_r w)) cb ltac:(lia) Rhold).
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ Rin))))))); lia. }
    assert (HF' : LFIXc v R') by (unfold LFIXc, LFIXcp; iaA_keepr; exact HF).
    assert (G23' : getr R' 23 = zw (Z.shiftr (ir_hold (w_r w)) cb)).
    { rewrite R'_23. f_equal. rewrite Z.shiftr_div_pow2 by lia. reflexivity. }
    destruct (Z.ltb_spec (is_have (w_s w) + 1) (is_nlen (w_s w) + is_ndist (w_s w))) as [Hl1|Hg1].
    -                              
      unfold iclr. cbv zeta. cbn [wset_r wset_s w_s w_r w_c irset_bits irset_hold ir_next ir_have ir_bits ir_hold
                                    ir_left ir_put is_mode is_nlen is_ndist is_have is_lenbits iset_lens iset_have].
      split; [apply HM3; reflexivity|]. split; [apply Wo; [lia | cbn; lia | cbn; lia | cbn; lia | exact C512]|].
      split; [exact MF2|]. split; [exact HX|]. split; [exact RG'|].
      split; [exact KP|]. split; [exact HF'|].
      split; [exact G23'|]. split; [exact C320|].
      split; [exact R'_19|]. split; [iaA_keepr; exact G26|]. split; [exact R'_28|].
      split; [iaA_keepr; exact G17|]. split; [exact R'_16|]. split; [iaA_keepr; exact G5|].
      split; [iaA_keepr; exact G7|]. split; [iaA_keepr; exact G12|]. split; [iaA_keepr; exact G15|].
      split; [apply Wo; [lia | cbn; lia | cbn; lia | cbn; lia | exact C8]|].
      split; [apply Wo; [lia | cbn; lia | cbn; lia | cbn; lia | exact C16]|].
      split; [apply Wo; [lia | cbn; lia | cbn; lia | cbn; lia | exact C232]|].
      split; [exact Hm | exact CI'].
    -                     
      unfold iclE. cbv zeta. cbn [wset_r wset_s w_s w_r w_c irset_bits irset_hold ir_next ir_have ir_bits ir_hold
                                    ir_left ir_put is_mode is_nlen is_ndist is_have is_lenbits iset_lens iset_have].
      split; [apply HM3; reflexivity|]. split; [apply Wo; [lia | cbn; lia | cbn; lia | cbn; lia | exact C512]|].
      split; [exact MF2|]. split; [exact HX|]. split; [exact RG'|].
      split; [exact KP|]. split; [exact HF'|].
      split; [exact G23'|]. split; [exact C320|]. split; [iaA_keepr; exact G26|].
      split; [apply Wo; [lia | cbn; lia | cbn; lia | cbn; lia | exact C8]|].
      split; [apply Wo; [lia | cbn; lia | cbn; lia | cbn; lia | exact C16]|].
      split; [apply Wo; [lia | cbn; lia | cbn; lia | cbn; lia | exact C232]|].
      split; [exact Hm|]. split; [exact CI' | unfold s1; cbn [is_have is_nlen is_ndist iset_have]; lia].
  Qed.
End Lit.
End FXG.
