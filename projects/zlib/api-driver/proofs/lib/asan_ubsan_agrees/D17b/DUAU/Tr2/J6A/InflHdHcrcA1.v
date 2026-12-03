                                                                                                                   
                                                                                                                                                                                                                   
                                                                                                                   
                        
                                                                                                                                                                                                                  
                                                                                                                       
                                                                                                                     
                                                                                                                         
                                                                                                                   
                
                                                                                                 
                                                                                                                   
                                                                                                         
                                                                                                                   
              
                                                                                                                   
                                                                                                               
                                                                                                 
                                                                                                                      
                                                                                                                      
                  
                                                                                                                       
                                                                                                                      
                                                                                                         
                                                                        
                                                                                                                       
                         
                                                                                                    
                                                                 
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
Require Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.SeqExec
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdFrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdLoopA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHcrcA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHcrcA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHcrcA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHcrcA4.
                                                                                              
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzLibA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflArmN6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflArmLib6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflGzHcrc3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHdS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHdHcrcM. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflCallC.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac hide_disj17 := repeat match goal with H : ?A \/ ?B |- _ => change (@id Prop (A \/ B)) in H end.
Local Ltac lia_h17 := first [ (hide_disj17; first [ lia | match goal with H : @id Prop (?A \/ ?B) |- _ => change (A \/ B) in H; lia end ]) | lia ].
Local Ltac feed_arith :=
  lazymatch goal with
  | |- _ <= _ => idtac | |- _ < _ => idtac | |- _ <= _ < _ => idtac | |- _ <= _ <= _ => idtac | |- _ < _ <= _ => idtac
  | |- _ < _ < _ => idtac | |- @eq Z _ _ => idtac | |- ~ (@eq Z _ _) => idtac | |- _ \/ _ => idtac
  end; first [ (hide_disj17; lia) | lia ].
Local Ltac feed1 W :=
  match type of W with
  | forall _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint, _ =>
      match goal with R_ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint |- _ => specialize (W R_) end
  | ?P -> _ => let H := fresh "Hfeed" in
               assert (H : P) by first [iaA_sa | (iaA_keepr; iaA_sa) | feed_arith | (iaA_keepr; feed_arith)
                                       | eassumption | lia | (iaA_keepr; eassumption) | (iaA_keepr; lia)];
               specialize (W H); clear H
  end.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section HR.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v). Local Abbreviation WB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WB v).
  Local Abbreviation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v). Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).
  Local Abbreviation CS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK).
  Local Abbreviation H := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v).

                                                                  
  Lemma ia_rd_hrec : forall hb g, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= H -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng H 80 ->
    forall a n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflMem6a.ia_rd v a n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges [(H, 80)] a n.
  Proof using C.
    intros hb g HC Himg Ham a n Hrd x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
    destruct HC as (HD & _).
    destruct (HD x ltac:(left; lia_h17)) as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9 & N10).
    idtac.
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    unfold ia_rd in Hrd.
    destruct Hrd as [R1|[R1|[R1|[R1|[R1|[R1|[R1|[R1|R1]]]]]]]].
    - lia_h17.
    - apply N1. unfold ia_frd in R1. lia_h17.
    - apply N5. lia_h17.
    - apply N4. lia_h17.
    - apply N6. lia_h17.
    - apply N7. lia_h17.
    - apply N8. lia_h17.
    - destruct R1 as (P & len & HinP & HL & -> & ->).
      exact (client_not_shadow P len H 80 x (ia_shz_am v C P len HinP HL) Ham HL ltac:(lia_h17) Hx).
    - destruct R1 as [-> ->].
      exact (client_not_shadow NF IA_NFR H 80 x Am_N Ham ltac:(unfold IA_NFR; lia_h17) ltac:(lia_h17)
               ltac:(rewrite (ia_nfr8 v C); exact Hx)).
  Qed.

                                              
  Lemma lmemA_hrec : forall (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) hb g (Mb : word -> option byte) (o : Z) (bs : list byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= H -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng H 80 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped Mb H 80 -> 0 <= o -> o + Z.of_nat (length bs) <= 80 ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) <= NO ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (H + o)) bs).
  Proof using C.
    intros w hb g Mb o bs HM HC Himg Ham Hmap Ho Hb Hput.
    pose proof Ham as Ham0. unfold amem_rng, SHB, HIGHMEM_LO in Ham0.
    pose proof (ia_am v C) as (Am_C & _).
    assert (HA : agree_out [(H, 80)] Mb (wbytes Mb (zw (H + o)) bs)).
    { apply agree_out_wbytes; [apply agree_out_refl | lia_h17 | lia_h17 |]. intros y Hy. cbn [in_franges]. lia_h17. }
    apply (lmemA_agree v w Mb _ [(H, 80)] C HM HA (fun x Hx => wbytes_grows _ _ _ x Hx)); [| exact (ia_rd_hrec hb g HC Himg Ham)
                                                                                  | | exact Hput].
    - apply mem_inv_wbytes; [exact (la_inv _ _ _ HM) | lia_h17 | lia_h17 |].
      intros y Hy. apply Hmap. lia_h17.
    - pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      eapply stk_shz0_agree; [exact HA | | exact Stk].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      exact (client_not_shadow CS IA_CSTK H 80 y Am_C Ham ltac:(unfold IA_CSTK; lia_h17) Hin Hy).
  Qed.

                                                        
  Lemma hctxA_hcrc : forall hb g b d, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_set_done (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_set_hcrc g b) d).
  Proof using. intros hb g b d HC. destruct g. exact HC. Qed.

                                                       
  Lemma mfah_rec : forall hb g p (M0 Mb : word -> option byte) (o : Z) (bs : list byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb g p p M0 Mb -> 0 <= o -> o + Z.of_nat (length bs) <= 80 -> 0 <= H -> H + 80 <= 2 ^ 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb g p p M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (H + o)) bs).
  Proof using.
    intros hb g p M0 Mb o bs (Hp & HG & HE) Ho Hb HH0 HH1.
    split; [exact Hp|]. split; [intros x Hx; apply wbytes_grows, HG, Hx|].
    intros x A1 A2 A3 A4 A5 A6 A7 A8 A9. rewrite wbytes_inside; [exact (HE x A1 A2 A3 A4 A5 A6 A7 A8 A9) | lia_h17 | lia_h17 |].
    intros Hx. apply A8. left. lia_h17.
  Qed.

                                                             
  Lemma hrepA6_hcst : forall hb g (Mb : word -> option byte) (b : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 Mb H hb g -> 0 <= b < 2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (H + 68)) (Z_to_le_bytes 4 b)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (H + 72)) (Z_to_le_bytes 4 1)) H hb
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_set_done (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_set_hcrc g b) 1).
  Proof using.
    intros hb g Mb b HC HR Hb.
    destruct HC as (_ & Sx & Sn & Sc & _).
    destruct g as [gt gtm gxf gos gx gxl gxm gn gnm gc gcm gh gd].
    cbn [gzh_set_done gzh_set_hcrc] in *.
    destruct HR as (Hh0 & Hhal & Hh80 & Himg & Ham & Hmap & Hshz & Ctext & Ctime & Cxfl & Cos & Cext & Cxl & Cxm & Cnm
                    & Cnmm & Ccm & Ccmm & Chcrc & Cdone & Rtime & Rxl & Rxm & Rnmm & Rcmm & Rtext & Rxfl & Ros & Rhcrc
                    & Rdone & Bx & Bn & Bc).
    cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max gzh_comment
         gzh_comm_max gzh_hcrc gzh_done] in *.
    pose proof Ham as Ham'. unfold amem_rng, SHB, HIGHMEM_LO in Ham'.
    set (M' := wbytes (wbytes Mb (zw (H + 68)) (Z_to_le_bytes 4 b)) (zw (H + 72)) (Z_to_le_bytes 4 1)).
    assert (HA : agree_out [(H + 68, 8)] Mb M').
    { unfold M'. apply agree_out_wbytes; [| lia_h17 | rewrite length_Z_to_le_bytes'; cbn; lia_h17 |].
      - apply agree_out_wbytes; [apply agree_out_refl | lia_h17 | rewrite length_Z_to_le_bytes'; cbn; lia_h17 |].
        intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia_h17.
      - intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia_h17. }
    assert (Hg : forall x, Mb x <> None -> M' x <> None) by (intros x Hx; unfold M'; apply wbytes_grows, wbytes_grows, Hx).
    assert (DS : forall a n, H <= a -> a + n <= H + 68 -> disj_franges [(H + 68, 8)] a n).
    { intros a n A1 A2 x Hx Hin. cbn [in_franges] in Hin. lia_h17. }
    assert (DB : forall p o, sep H 80 (match o with Some l => p | None => H end)
                                      (match o with Some l => zlength l | None => 0 end) ->
                 forall x, in_franges [(H + 68, 8)] x -> ~ obuf_inA p o x).
    { intros p [l|] Hs x Hx Hin; cbn [in_franges obuf_inA] in *; [unfold sep in Hs; lia_h17 | exact Hin]. }
    unfold hrepA6. cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max
                         gzh_comment gzh_comm_max gzh_hcrc gzh_done].
    split; [exact Hh0|]. split; [exact Hhal|]. split; [exact Hh80|]. split; [exact Himg|]. split; [exact Ham|].
    split; [intros x Hx; apply Hg, Hmap, Hx|].
    split.
    { apply (shz0_agree s6a_segs [(H + 68, 8)] Mb M' H 80 HA); [| exact Hshz].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      exact (client_not_shadow H 80 H 80 y Ham Ham ltac:(lia_h17) ltac:(lia_h17) Hy). }
    split; [eapply (cell_agree_out _ _ Mb M'); [exact HA | apply DS; cbn; lia_h17 | lia_h17 | cbn; lia_h17 | exact Ctext]|].
    split; [eapply (cell_agree_out _ _ Mb M'); [exact HA | apply DS; cbn; lia_h17 | lia_h17 | cbn; lia_h17 | exact Ctime]|].
    split; [eapply (cell_agree_out _ _ Mb M'); [exact HA | apply DS; cbn; lia_h17 | lia_h17 | cbn; lia_h17 | exact Cxfl]|].
    split; [eapply (cell_agree_out _ _ Mb M'); [exact HA | apply DS; cbn; lia_h17 | lia_h17 | cbn; lia_h17 | exact Cos]|].
    split; [eapply (cell_agree_out _ _ Mb M'); [exact HA | apply DS; cbn; lia_h17 | lia_h17 | cbn; lia_h17 | exact Cext]|].
    split; [eapply (cell_agree_out _ _ Mb M'); [exact HA | apply DS; cbn; lia_h17 | lia_h17 | cbn; lia_h17 | exact Cxl]|].
    split; [eapply (cell_agree_out _ _ Mb M'); [exact HA | apply DS; cbn; lia_h17 | lia_h17 | cbn; lia_h17 | exact Cxm]|].
    split; [eapply (cell_agree_out _ _ Mb M'); [exact HA | apply DS; cbn; lia_h17 | lia_h17 | cbn; lia_h17 | exact Cnm]|].
    split; [eapply (cell_agree_out _ _ Mb M'); [exact HA | apply DS; cbn; lia_h17 | lia_h17 | cbn; lia_h17 | exact Cnmm]|].
    split; [eapply (cell_agree_out _ _ Mb M'); [exact HA | apply DS; cbn; lia_h17 | lia_h17 | cbn; lia_h17 | exact Ccm]|].
    split; [eapply (cell_agree_out _ _ Mb M'); [exact HA | apply DS; cbn; lia_h17 | lia_h17 | cbn; lia_h17 | exact Ccmm]|].
    split.
    { unfold M'. apply cell_write_other; [apply cell_write_same; [lia_h17 | cbn; lia_h17] | lia_h17 | cbn; lia_h17 | lia_h17
                                         | rewrite length_Z_to_le_bytes'; cbn; lia_h17 | rewrite length_Z_to_le_bytes'; cbn; lia_h17]. }
    split; [unfold M'; apply cell_write_same; [lia_h17 | cbn; lia_h17]|].
    cbn [gzh_set_done gzh_set_hcrc gzh_hcrc gzh_done gzh_extra gzh_name gzh_comment].
    repeat match goal with |- (_ <= _ < _) /\ _ => split; [first [assumption | lia_h17]|] end.
                                                                                        
    assert (FC : forall y, in_franges [(H + 68, 8)] y -> exists a n, amem_rng a n /\ a <= y < a + n).
    { intros y Hy. exists H, 80. cbn [in_franges] in Hy. split; [exact Ham | lia_h17]. }
    split; [| split].
    - eapply obufA_agree; [exact Bx | exact HA | exact Hg | exact (DB _ _ Sx) | exact (obuf_shA0_client _ Mb _ _ Bx FC)].
    - eapply obufA_agree; [exact Bn | exact HA | exact Hg | exact (DB _ _ Sn) | exact (obuf_shA0_client _ Mb _ _ Bn FC)].
    - eapply obufA_agree; [exact Bc | exact HA | exact Hg | exact (DB _ _ Sc) | exact (obuf_shA0_client _ Mb _ _ Bc FC)].
  Qed.

                                                                
  Lemma hc_apart : forall a n b e, 0 < n -> b < e -> (forall x, a <= x < a + n -> ~ (b <= x < e)) ->
    a + n <= b \/ e <= a.
  Proof using.
    intros a n b e Hn Hbe Hx. destruct (Z_le_gt_dec (a + n) b) as [L|L]; [left; exact L|].
    destruct (Z_le_gt_dec e a) as [L'|L']; [right; exact L'|]. exfalso. apply (Hx (Z.max a b)); lia_h17.
  Qed.

                                                  
  Lemma hcbit : forall x, (x mod 2 ^ 32) mod 2 ^ 10 / 2 ^ 9 = Z.land (Z.shiftr x 9) 1.
  Proof using.
    intros x. change 1 with (Z.ones 1). rewrite Z.land_ones by lia_h17. rewrite Z.shiftr_div_pow2 by lia_h17.
    rewrite (Z.mod_mod_divide x (2 ^ 32) (2 ^ 10)) by (exists (2 ^ 22); reflexivity).
    change (2 ^ 1) with 2. Z.div_mod_to_equations. lia_h17.
  Qed.

  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG.

                                                                                                                 
                                                                                           
  Lemma hcrc_tailRh : forall (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) (Rb : bvmap 5 word)
                             (Mb : word -> option byte) hb g,
    H <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 Mb H hb g ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.RGA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.HCRC ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.LFIXcp v Rb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LVARSA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Rb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.shiftr (S + 56) 3) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_flags s mod 2 ^ 32) ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r <= NO -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r <= NI ->
    exists R' M',
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHcrcA2.ihc_T2) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TYPE)) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ENTRYA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_check s OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icrc32_init) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TYPE) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icset_adler c OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icrc32_init) r) R' M'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb g (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r) Mb M'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 M' H hb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdHcrcM.hcrc_g s g).
  Proof using C FP.
    intros s c r Rb Mb hb g HH0 HC HR HM HX RG Hm HF HV G29 H12 Hput Hnx.
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F3 & F4 & F1).
    pose proof HV as (V17 & V23 & V5). cbn [w_r] in V17, V23, V5.
    pose proof RG as (Rn & Rh & Rnh & Rb' & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb', Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    pose proof HR as (Hh0 & Hhal & Hh80 & Himg & Ham & Hmap & Hshz & _).
    pose proof Ham as Ham'. unfold amem_rng, SHB, HIGHMEM_LO in Ham'.
    pose proof HC as (HD & _ & _ & _ & _ & _ & _ & _ & _ & _ & RH & RHs & _).
    assert (DHF : H + 80 <= FA \/ FA + 672 <= H).
    { pose proof (hc_apart H 80 FA sp ltac:(lia_h17) ltac:(lia_h17)
                    (fun x Hx => proj1 (HD x ltac:(left; lia_h17)))) as X. lia_h17. }
    assert (DHS : H + 80 <= S \/ S + 7176 <= H).
    { exact (hc_apart H 80 S (S + 7176) ltac:(lia_h17) ltac:(lia_h17)
               (fun x Hx => proj1 (proj2 (proj2 (proj2 (HD x ltac:(left; lia_h17))))))). }
    assert (RHs' : rng RNG (H / 2 ^ 3 + 2147450880) 10).
    { rewrite (nshz8S H 80 ltac:(lia_h17) Hhal ltac:(lia_h17) ltac:(reflexivity)) in RHs. rewrite ShadowSym.shadow_of_div in RHs.
      exact RHs. }
                                                                                                   
    pose proof (isl_head _ _ _ _ _ _ _ (la_sc _ _ _ HM)) as C48. cbn [iset_head is_head w_s] in C48.
    assert (G29' : getr Rb 29 = zw ((S + 56) / 2 ^ 3)) by (rewrite <- Z.shiftr_div_pow2 by lia_h17; exact G29).
    pose proof (ia_fs v _ _ 528 _ HM ltac:(unfold ia_fslots; ia_inl)) as C528.
    pose proof (ia_fs v _ _ 488 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488. unfold BAD in C488.
    assert (WS8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> Mb y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia_h17).
    assert (WH68 : forall y : word, H + 68 <= bv_unsigned y < H + 76 -> Mb y <> None) by (intros y Hy; apply Hmap; lia_h17).
    pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
    assert (Hfl32 : 0 <= is_flags s mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia_h17).
    assert (HH0' : 0 < H) by lia_h17.
    pose proof (ihc_tailh Mb Rb FA S ZP) as W. repeat (feed1 W).
    specialize (W (ir_bits r) (ir_have r) (is_flags s mod 2 ^ 32) H). repeat (feed1 W).
    destruct W as (R2 & MS2 & B1 & B10 & B11 & B12 & B20 & B19 & Fr2).
    set (hc := (is_flags s mod 2 ^ 32) mod 2 ^ 10 / 2 ^ 9) in *.
    assert (Hhc : 0 <= hc < 2) by (unfold hc; Z.div_mod_to_equations; lia_h17).
                                                              
    pose proof (lmemA_hrec (mkW s c r) hb g Mb 68 (Z_to_le_bytes 4 hc) HM HC Himg Ham Hmap ltac:(lia_h17)
                  ltac:(rewrite length_Z_to_le_bytes'; cbn; lia_h17) ltac:(cbn [w_r]; lia_h17)) as HM2a.
    pose proof (lmemA_hrec (mkW s c r) hb g _ 72 (Z_to_le_bytes 4 1) HM2a HC Himg Ham
                  ltac:(intros y Hy; apply wbytes_grows, Hmap, Hy) ltac:(lia_h17)
                  ltac:(rewrite length_Z_to_le_bytes'; cbn; lia_h17) ltac:(cbn [w_r]; lia_h17)) as HM1.
    pose proof (hrepA6_hcst hb g Mb hc HC HR Hhc) as HR1.
    replace (gzh_set_done (gzh_set_hcrc g hc) 1) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdHcrcM.hcrc_g s g) in HR1
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdHcrcM.hcrc_g, hc; rewrite hcbit; reflexivity).
                                                               
    destruct (hcrc_crcR v C RNG FP s c r Rb R2 _ HM1 HX RG Hm HF V23 Fr2 B1 B11 B20 B19 Hput Hnx)
      as (R5 & M5 & MS5 & HE5 & MF5).
    exists R5, M5. split; [eapply mstepsF_trans; [exact MS2 | exact MS5]|].
    split; [exact HE5|].
    split.
    - apply (MFRAMEAH_trans v hb g (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdHcrcM.hcrc_g s g) _ (ir_put r) _ _
               (wbytes (wbytes Mb (zw (H + 68)) (Z_to_le_bytes 4 hc)) (zw (H + 72)) (Z_to_le_bytes 4 1)));
        [| exact (MFRAMEAH_of v hb _ _ _ _ _ MF5) | intros x Hx; destruct g; exact Hx].
      apply (mfah_rec hb g _ Mb); [| lia_h17 | rewrite length_Z_to_le_bytes'; cbn; lia_h17 | lia_h17 | lia_h17].
      apply (mfah_rec hb g _ Mb); [exact (MFRAMEAH_of v hb g _ _ _ _ (MFRAMEA_refl v (ir_put r) Mb)) | lia_h17
                                  | rewrite length_Z_to_le_bytes'; cbn; lia_h17 | lia_h17 | lia_h17].
    - exact (hrepA6_mframeA v C RNG hb _ (ir_put r) (ir_put r) _ M5 (hctxA_hcrc hb g _ _ HC) HR1 ltac:(lia_h17) ltac:(lia_h17) MF5).
  Qed.
  Lemma hc_whd0 : forall w h, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_head (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd w h) 0 = w.
  Proof using. intros [[] c r] h E; cbn in E |- *; subst; reflexivity. Qed.

  Lemma hc_noclr : forall g g', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra g' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_name g' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_name g ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_comment g' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_comment g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdS.NOCLR g g'.
  Proof using. intros g g' E1 E2 E3. split; [| split]; intros X; congruence. Qed.

                                                                                                                  
                                            
  Lemma hcrc_coreAh : forall (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) (Rb : bvmap 5 word)
                             (Mb : word -> option byte) hb g,
    H <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 Mb H hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.HCRC ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v Rb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LVARSA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Rb ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.shiftr (S + 56) 3) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.RGA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_check s < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_head s = 0 ->
    exists R' M' pc', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.HCRC)) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.harm_postA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) hb g Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.harm_HCRC (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_head s H) c r, g)) R' M' pc'.
  Proof using C FP.
    intros s c r Rb Mb hb g HH0 HC HR Hm HM HX HF HV G29 RG Hck Hhd0.
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
    pose proof HV as (V17 & V23 & V5). cbn [w_r] in V17, V23, V5.
    pose proof RG as (Rn & Rh & Rnh & Rb' & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb', Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
    pose proof HX as X. unfold LXA in X. cbn [w_s w_c w_r] in X.
    destruct X as (Xwrap & _ & _ & _ & _ & Xret & Xmsg & _).
    assert (Hw : 0 <= is_wrap s < 8) by (clear - Xwrap; lia_h17).
    pose proof (la_sc _ _ _ HM) as Sc.
    pose proof (isl_flags _ _ _ _ _ _ _ Sc) as CF. cbn [iset_head is_flags] in CF.
    assert (CF32 : cell s6a_segs Mb (S + 28) 4 (is_flags s mod 2 ^ 32)).
    { apply (cell_mod s6a_segs Mb _ 4 (is_flags s)); [exact CF|].
      change (8 * Z.of_nat 4) with 32. apply Z.mod_mod. lia_h17. }
    assert (Hfl : 0 <= is_flags s mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia_h17).
    pose proof (hcA_land_mod32 (is_flags s) 512 ltac:(lia_h17)) as EF.
    pose proof (ia_fs v _ _ 448 _ HM ltac:(unfold ia_fslots; ia_inl)) as C448.
    pose proof (la_nextc _ _ _ HM) as C536. cbn [w_r] in C536.
    replace (pca_arm HCRC) with ihc_A by (vm_compute; reflexivity).
    assert (NC : forall g', gzh_extra g' = gzh_extra g -> gzh_name g' = gzh_name g -> gzh_comment g' = gzh_comment g ->
                 forall M', CLRSA hb g g' M') by (intros g' E1 E2 E3 M'; apply CLRSA_noclr, hc_noclr; assumption).
    destruct (Z.eq_dec (Z.land (is_flags s) 512) 0) as [Hf0|Hf1].
    {                                    
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdHcrcM.harm_HCRC_skip_h s c r g H HH0 Hf0).
      assert (FL0 : Z.land (is_flags s mod 2 ^ 32) 512 = 0) by (rewrite EF; exact Hf0).
      pose proof (ihc_nofl Mb Rb FA S (is_flags s mod 2 ^ 32) (ir_bits r) (I0 + ir_next r) (ir_have r)) as W.
      repeat (feed1 W).
      destruct W as (R1 & MS1 & B12 & Fr1).
      destruct (hcrc_tailRh s c r R1 Mb hb g HH0 HC HR HM HX RG Hm
                  ltac:(unfold LFIXcp; iaA_keepr; repeat split; assumption)
                  ltac:(unfold LVARSA; cbn [w_r]; iaA_keepr; repeat split; assumption)
                  ltac:(iaA_keepr; exact G29) B12 Rput ltac:(lia_h17))
        as (R2 & M2 & MS2 & HE2 & MF2 & HR2).
      exists R2, M2, (pca_arm TYPE). split; [eapply mstepsF_trans; [exact MS1 | exact MS2]|].
      cbn [harm_postA]. rewrite hc_whd0 by (cbn; exact Hhd0). unfold whd. cbn [w_s w_c w_r].
      split; [reflexivity|]. split; [exact HE2|].
      split; [apply same_blocksA_head; split; [reflexivity | split; reflexivity]|].
      split; [exact MF2|]. split; [apply is_head_set|]. split; [exact HR2|].
      apply NC; destruct g; reflexivity. }
                                                                                                   
    assert (MFw : forall x, MFRAMEA v (ir_put r) (ir_put r) Mb (wbytes Mb (zw (FA + 536)) (Z_to_le_bytes 8 x))).
    { intros x. assert (L8 : Z.of_nat (length (Z_to_le_bytes 8 x)) = 8) by reflexivity.
      apply MFRAMEA_w; [lia_h17 | rewrite L8; lia_h17 | intros y Hy; rewrite L8 in Hy; left; lia_h17]. }
                                                   
    destruct (hcrc_nb v C RNG FP s c r Rb Mb (is_flags s mod 2 ^ 32) HM HF HV RG G29 CF32 Hfl
                ltac:(rewrite EF; exact Hf1))
      as (R1 & r1 & [(EN & MS1 & HE1) | (EN & MS1 & LR1 & LM1)] & Ep & Eo & Er & Ei & El).
    2: {                                                      
      set (M1 := wbytes Mb (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r1))) in *.
      pose proof (MFw (I0 + ir_next r1)) as MF1. fold M1 in MF1.
      pose proof (hrepA6_mframeA v C RNG hb g (ir_put r) (ir_put r) Mb M1 HC HR ltac:(lia_h17) ltac:(lia_h17) MF1) as HRm1.
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdHcrcM.harm_HCRC_leave_h s c r g H _ Hf1 EN).
      exists R1, M1, pca_leave. split; [exact MS1|].
      cbn [harm_postA]. rewrite hc_whd0 by (cbn; exact Hhd0). split; [reflexivity|].
      split.
      { unfold loop_postA.
        split; [exists (ir_ret r1); cbn [InflCallC.lfix w_r];
                assert (Eta : forall r', LMEMA v (mkW s c r') M1 -> LMEMA v (mkW s c (irset_ret r' (ir_ret r'))) M1)
                  by (intros [] K; exact K);
                exact (Eta r1 LM1)|].
        split; [exact (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El)|].
        split; [apply sbA_refl | exact LR1]. }
      split; [unfold whd; cbn [w_r]; rewrite Ep; exact (MFRAMEAH_of v hb g _ _ _ _ MF1)|].
      split; [unfold whd; cbn [w_s]; apply is_head_set|]. split; [exact HRm1|].
      apply NC; reflexivity. }
    set (M1 := wbytes Mb (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r1))) in *.
    pose proof (MFw (I0 + ir_next r1)) as MF1. fold M1 in MF1.
    pose proof (hrepA6_mframeA v C RNG hb g (ir_put r) (ir_put r) Mb M1 HC HR ltac:(lia_h17) ltac:(lia_h17) MF1) as HRm1.
    pose proof HE1 as (HF1 & G15 & G13 & G23 & G14 & G12 & G29a & RG1 & Hb16).
    pose proof HF1 as (F2a & F8a & F9a & F18a & F21a & F27a & F24a & F3a & F4a & F1a).
    cbn [w_r] in G15, G13, G23, G14, Hb16.
    pose proof RG1 as (Rn1 & Rh1 & Rnh1 & Rb1 & Rhold1 & Rlf1 & Rput1 & Rin1).
    cbn [w_s w_c w_r] in Rn1, Rh1, Rnh1, Rb1, Rhold1, Rlf1, Rput1, Rin1.
    assert (Hh1 : 0 <= ir_hold r1 < 2 ^ 64).
    { pose proof (Z.pow_le_mono_r 2 (ir_bits r1) 64 ltac:(lia_h17) ltac:(lia_h17)). lia_h17. }
    assert (Hw256 : 0 <= is_wrap s < 256) by lia_h17.
    pose proof (cell_lo Mb (S + 16) 4 1 _ (isl_wrap _ _ _ _ _ _ _ Sc) ltac:(lia_h17)) as CW.
    cbn [iset_head is_wrap] in CW. rewrite Z.mod_small in CW by (cbn; lia_h17).
    pose proof (ia_fs v _ _ 400 _ HM ltac:(unfold ia_fslots; ia_inl)) as C400.
    assert (W536 : forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> Mb y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia_h17).
    set (r2 := irset_bits (irset_hold r1 0) 0).
    assert (RG2 : RGA v (mkW s c r2)).
    { unfold r2, RGA. cbn [w_r w_c irset_bits irset_hold ir_next ir_have ir_bits ir_hold ir_left ir_put].
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ Rin1))))))); cbn; lia_h17. }
    assert (HM2 : LMEMA v (mkW s c r2) M1).
    { exact (lmemA_next v (mkW s c r) r2 Mb C HM Ep Eo Er El ltac:(cbn [w_r]; lia_h17)). }
    assert (HX2 : LXA v (mkW s c r2)).
    { exact (LXA_rset v (mkW s c r) r2 HX Ei Er Eo El). }
    assert (OKpost : forall R2 M2,
               ENTRYA v (mkW (iset_mode (iset_check s icrc32_init) TYPE) (icset_adler c icrc32_init) r2) R2 M2 ->
               MFRAMEAH v hb g (ir_put r2) (ir_put r2) M1 M2 -> hrepA6 M2 H hb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdHcrcM.hcrc_g s g) ->
               harm_postA v (mkW s c r) hb g Mb
                 (HRun tt (whd (mkW (iset_mode (iset_check s icrc32_init) TYPE) (icset_adler c icrc32_init) r2) H,
                           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdHcrcM.hcrc_g s g)) R2 M2 (pca_arm TYPE)).
    { intros R2 M2 HE2 MF2 HR2. cbn [harm_postA]. rewrite hc_whd0 by (cbn; exact Hhd0). unfold whd. cbn [w_s w_c w_r].
      split; [reflexivity|]. split; [exact HE2|].
      split; [apply same_blocksA_head; split; [reflexivity | split; reflexivity]|].
      split.
      { change (ir_put r2) with (ir_put r1) in MF2 |- *. rewrite Ep in MF2 |- *.
        apply (MFRAMEAH_trans v hb g g _ (ir_put r) _ _ M1);
          [exact (MFRAMEAH_of v hb g _ _ _ _ MF1) | exact MF2 | intros x Hx; exact Hx]. }
      split; [apply is_head_set|]. split; [exact HR2|].
      apply NC; destruct g; reflexivity. }
    assert (Hx15 : 0 <= I0 + ir_next r1 < 2 ^ 64) by lia_h17.
    assert (Hhv1 : 0 <= ir_have r1 < 2 ^ 64) by lia_h17.
    destruct (Z.eq_dec (Z.land (is_wrap s) 4) 0) as [W0|W1];
      [| destruct (Z.eq_dec (ir_hold r1) (Z.land (is_check s) 65535)) as [K0|K1]].
    -                                 
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdHcrcM.harm_HCRC_ok_h s c r g H HH0 r1 Hf1 EN (or_introl W0)). fold r2.
      pose proof (ihc_chk_off Mb R1 FA S (ir_hold r1) (is_wrap s)) as W. repeat (feed1 W).
      specialize (W (I0 + ir_next r1) (ir_have r1)). repeat (feed1 W).
      destruct W as (R2 & MS2 & B23 & B5 & B17 & Fr2).
      fold M1 in MS2.
      destruct (hcrc_tailRh s c r2 R2 M1 hb g HH0 HC HRm1 HM2 HX2 RG2 Hm
                  ltac:(unfold LFIXcp; iaA_keepr; repeat split; assumption)
                  ltac:(unfold LVARSA; cbn [w_r r2 irset_bits irset_hold ir_next ir_have ir_hold ir_bits ir_left];
                        repeat split; assumption)
                  ltac:(iaA_keepr; exact G29a) ltac:(iaA_keepr; exact G12)
                  ltac:(unfold r2; cbn [ir_put ir_next irset_bits irset_hold]; lia_h17)
                  ltac:(unfold r2; cbn [ir_put ir_next irset_bits irset_hold]; lia_h17))
        as (R3 & M3 & MS3 & HE3 & MF3 & HR3).
      exists R3, M3, (pca_arm TYPE).
      split; [eapply mstepsF_trans; [exact MS1|]; eapply mstepsF_trans; [exact MS2 | exact MS3]|].
      apply OKpost; [exact HE3 | exact MF3 | exact HR3].
    -                                          
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdHcrcM.harm_HCRC_ok_h s c r g H HH0 r1 Hf1 EN (or_intror K0)). fold r2.
      pose proof (cell_lo Mb (S + 40) 8 2 _ (isl_check _ _ _ _ _ _ _ Sc) ltac:(lia_h17)) as CK.
      cbn [iset_head is_check] in CK. change (8 * Z.of_nat 2) with 16 in CK.
      assert (EK : Z.land (is_check s) 65535 = is_check s mod 2 ^ 16).
      { change 65535 with (Z.ones 16). apply Z.land_ones. lia_h17. }
      rewrite EK in K0.
      assert (Hc16 : 0 <= is_check s mod 2 ^ 16 < 2 ^ 16) by (apply Z.mod_pos_bound; lia_h17).
      pose proof (ia_fs v _ _ 352 _ HM ltac:(unfold ia_fslots; ia_inl)) as C352.
      pose proof (ihc_chk_eq Mb R1 FA S (ir_hold r1) (is_wrap s)) as W. repeat (feed1 W).
      specialize (W (is_check s mod 2 ^ 16)). repeat (feed1 W).
      specialize (W (I0 + ir_next r1) (ir_have r1)). repeat (feed1 W).
      destruct W as (R2 & MS2 & B23 & B5 & B17 & Fr2).
      fold M1 in MS2.
      destruct (hcrc_tailRh s c r2 R2 M1 hb g HH0 HC HRm1 HM2 HX2 RG2 Hm
                  ltac:(unfold LFIXcp; iaA_keepr; repeat split; assumption)
                  ltac:(unfold LVARSA; cbn [w_r r2 irset_bits irset_hold ir_next ir_have ir_hold ir_bits ir_left];
                        repeat split; assumption)
                  ltac:(iaA_keepr; exact G29a) ltac:(iaA_keepr; exact G12)
                  ltac:(unfold r2; cbn [ir_put ir_next irset_bits irset_hold]; lia_h17)
                  ltac:(unfold r2; cbn [ir_put ir_next irset_bits irset_hold]; lia_h17))
        as (R3 & M3 & MS3 & HE3 & MF3 & HR3).
      exists R3, M3, (pca_arm TYPE).
      split; [eapply mstepsF_trans; [exact MS1|]; eapply mstepsF_trans; [exact MS2 | exact MS3]|].
      apply OKpost; [exact HE3 | exact MF3 | exact HR3].
    -                                              
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdHcrcM.harm_HCRC_bad_h s c r g H r1 Hf1 EN W1 K1).
      destruct (hcrc_badR v C RNG FP (is_flags s mod 2 ^ 32) s c r r1 R1 Mb HM HX Hm Hck HE1 Ep Eo Er Ei El W1 K1)
        as (R2 & M2 & MS2 & HE2 & MF2).
      exists R2, M2, (pca_arm BAD).
      split; [eapply mstepsF_trans; [exact MS1 | exact MS2]|].
      cbn [harm_postA]. rewrite hc_whd0 by (cbn; exact Hhd0). unfold whd. cbn [w_s w_c w_r].
      split; [reflexivity|]. split; [exact HE2|].
      split; [apply same_blocksA_head; split; [reflexivity | split; reflexivity]|].
      split; [exact (MFRAMEAH_of v hb g _ _ _ _ MF2)|]. split; [apply is_head_set|].
      split; [exact (hrepA6_mframeA v C RNG hb g (ir_put r) (ir_put r1) Mb M2 HC HR ltac:(lia_h17) ltac:(lia_h17) MF2)|].
      apply NC; reflexivity.
  Qed.
End HR.

Lemma dispatch_h_HCRC : forall flush s c r g H, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.HCRC ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.dispatch_h OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 flush (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) H, g) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.harm_HCRC (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_head s H) c r, g).
Proof.
  intros flush s c r g H Hm. unfold dispatch_h, hbind, hgs. unfold whd. cbn [fst w_s].
  replace (is_mode (iset_head s H)) with HCRC by (destruct s; cbn in *; symmetry; exact Hm).
  reflexivity.
Qed.

                                                                 
Theorem harm_HCRC_simA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.harm_stmtA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.HCRC.
Proof.
  intros v RNG w Rb Mb hb g C FP HH0 HC Hm HE HP HR. destruct w as [s c r]. cbn [w_s] in Hm.
  rewrite (dispatch_h_HCRC (ca_flush v) s c r g (ca_hd v) Hm).
  destruct HE as (HM & HX & (HF & HV & _) & _ & H29).
                                                                                                 
  pose proof (InflArmN6a.NPA_of_pinvc _ _ _ _ _ HP) as N4. unfold InflArmN6a.NPA in N4. cbn [w_r] in N4.
  pose proof (InflA_LlLib.RGA_of_pinvc v _ HP N4) as RG. OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.open_pinv HP.
  assert (Hhd0 : is_head s = 0) by (clear - SR; unfold SRNGq in SR; tauto).
  exact (hcrc_coreAh v C RNG FP s c r Rb Mb hb g HH0 HC HR Hm HM HX HF HV H29 RG
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzHcrc3.hc_sr_check s SR) Hhd0).
Qed.
End FXG.
