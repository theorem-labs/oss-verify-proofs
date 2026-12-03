                                                                                                                   
                                                                                                                                                                                                                 
                                                                                                                   
                        
                                                                                                                                                                                                                
                                                                                                                                                                                                                                                                                                                                                         
                                                                                                             
                                                                                                                       
                                                                                                                      
                                                                                                                      
                                                                                                        
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHdS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHd2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflLoop6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdFrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdLoopA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdHcrcA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzRecA1.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section RI.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v).
  Local Abbreviation H := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v).

  Definition RECINV (hb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hbufsA) (g0 g : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gz_header) (M : word -> option byte) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiHdKept.hrel g0 g /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 M H hb g /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.CLRSA hb g0 g M
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_name g = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_name g0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_comment g = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_comment g0
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra g = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra g0 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra g = None).

  Lemma recinv_init : forall hb g M, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 M H hb g -> RECINV hb g g M.
  Proof using.
    intros hb g M HC HR. split; [exact HC|]. split; [apply ZiHdKept.hrel_refl|]. split; [exact HR|].
    split; [exact (CLRSA_noclr hb g g M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdS.NOCLR_refl g))|]. split; [reflexivity|]. split; [reflexivity|].
    left; reflexivity.
  Qed.

                                               
  Lemma recinv_mf : forall hb g0 g M M' p, RECINV hb g0 g M -> 0 <= p <= NO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.MFRAMEA v p p M M' ->
    RECINV hb g0 g M'.
  Proof using C.
    intros hb g0 g M M' p (HC0 & HK & HR & HCL & En & Ec & Ex) Hp MF.
    pose proof (hctxA_hrel v RNG hb g0 g M HC0 HK HR) as HCg.
    pose proof (hrepA6_mframeA v C RNG hb g p p M M' HCg HR ltac:(lia) ltac:(lia) MF) as HR'.
    split; [exact HC0|]. split; [exact HK|]. split; [exact HR'|].
    split; [| split; [exact En|]; split; [exact Ec | exact Ex]].
    refine (CLRSA_step v C RNG hb g0 g g M M' p p HC0 HK HR ltac:(lia) ltac:(lia) (MFRAMEAH_of v hb g _ _ M M' MF) HCL
              (CLRSA_noclr hb g g M' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdS.NOCLR_refl g)) _ _ _);
      intros N1 N2; exfalso; exact (N1 N2).
  Qed.

                                                                      
  Lemma recinv_rec : forall hb g0 g g' M (o : Z) (bs : list byte) p, RECINV hb g0 g M ->
    0 <= o -> o + Z.of_nat (length bs) <= 80 -> 0 <= p <= NO ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (H + o)) bs) H hb g' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra g' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_name g' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_name g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_comment g' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_comment g ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra_max g' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra_max g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_name_max g' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_name_max g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_comm_max g' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_comm_max g ->
    RECINV hb g0 g' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (H + o)) bs).
  Proof using C.
    intros hb g0 g g' M o bs p (HC0 & HK & HR & HCL & En & Ec & Ex) Ho Hb Hp HR' E1 E2 E3 E4 E5 E6.
    pose proof HR as (Hh0 & _ & Hh80 & _).
    assert (HK' : ZiHdKept.hrel g0 g')
      by exact (ZiHdKept.hrel_trans g0 g g' HK (ZiHdKept.hrel_set_scalar g g' E1 E2 E3 E4 E5 E6)).
    split; [exact HC0|]. split; [exact HK'|]. split; [exact HR'|].
    split; [| split; [rewrite E2; exact En|]; split; [rewrite E3; exact Ec | rewrite E1; exact Ex]].
    refine (CLRSA_step v C RNG hb g0 g g' M _ p p HC0 HK HR ltac:(lia) ltac:(lia)
              (mfah_rec v hb g p M M o bs ltac:(apply MFRAMEAH_of; apply MFRAMEA_refl) Ho Hb ltac:(lia) ltac:(lia)) HCL
              (CLRSA_noclr hb g g' _ _) _ _ _).
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdS.NOCLR. rewrite E1, E2, E3. split; [|split]; intros N; exact N.
    - intros N1 N2. rewrite E1 in N2. exfalso. exact (N1 N2).
    - intros N1 N2. rewrite E2 in N2. exfalso. exact (N1 N2).
    - intros N1 N2. rewrite E3 in N2. exfalso. exact (N1 N2).
  Qed.

                            
  Lemma recinv_xnull : forall hb g0 g M p, RECINV hb g0 g M -> 0 <= p <= NO ->
    RECINV hb g0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_set_extra g None) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (H + 24)) (Z_to_le_bytes 8 0)).
  Proof using C.
    intros hb g0 g M p (HC0 & HK & HR & HCL & En & Ec & Ex) Hp.
    pose proof HR as (Hh0 & _ & Hh80 & _).
    pose proof (hctxA_hrel v RNG hb g0 g M HC0 HK HR) as HCg.
    pose proof (hrepA6_xnull v RNG hb g M HCg HR) as HR'.
    assert (HK' : ZiHdKept.hrel g0 (gzh_set_extra g None))
      by exact (ZiHdKept.hrel_trans g0 g _ HK (hrel_xnull g)).
    split; [exact HC0|]. split; [exact HK'|]. split; [exact HR'|].
    split; [| split; [destruct g; exact En|]; split; [destruct g; exact Ec | right; destruct g; reflexivity]].
    refine (CLRSA_step v C RNG hb g0 g _ M _ p p HC0 HK HR ltac:(lia) ltac:(lia)
              (mfah_rec v hb g p M M 24 (Z_to_le_bytes 8 0) ltac:(apply MFRAMEAH_of; apply MFRAMEA_refl) ltac:(lia) ltac:(cbn; lia)
                 ltac:(lia) ltac:(lia)) HCL _ _ _ _).
    -                                                                              
      pose proof HCg as (_ & Sx & _).
      pose proof (hrepA6_obufs M H hb g HR) as (Bx & Bn & Bc).
      pose proof HR as (_ & _ & _ & _ & Ham & _).
      unfold CLRSA, oclrA. destruct g as [gt gtm gxf gos gx gxl gxm gn gnm gc gcm gh gd].
      cbn [gzh_set_extra gzh_extra gzh_name gzh_comment] in *.
      split; [| split; [destruct gn; exact I | destruct gc; exact I]].
      destruct gx as [l|]; [| exact I]. cbn in Sx.
      assert (HA : agree_out [(H + 24, 8)] M (wbytes M (zw (H + 24)) (Z_to_le_bytes 8 0))).
      { apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
        intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia. }
      eapply obufA_agree; [exact Bx | exact HA | intros x Hx; apply wbytes_grows, Hx | |].
      + intros x Hx Hin. cbn [in_franges obuf_inA] in *. unfold sep in Sx. lia.
      + apply (obuf_shA0_client _ M _ _ Bx). intros y Hy. exists H, 80. cbn [in_franges] in Hy. split; [exact Ham | lia].
    - intros N1 _. destruct Ex as [Ex|Ex]; [exact Ex | exfalso; exact (N1 Ex)].
    - intros N1 N2. destruct g as [gt gtm gxf gos gx gxl gxm gn gnm gc gcm gh gd]; cbn [gzh_set_extra gzh_name] in N2. exfalso. exact (N1 N2).
    - intros N1 N2. destruct g as [gt gtm gxf gos gx gxl gxm gn gnm gc gcm gh gd]; cbn [gzh_set_extra gzh_comment] in N2. exfalso. exact (N1 N2).
  Qed.

                                                                
  Lemma mfah_step : forall hb g0 p0 p (M0 M M' : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb g0 p0 p M0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.MFRAMEA v p p M M' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb g0 p0 p M0 M'.
  Proof using.
    intros hb g0 p0 p M0 M M' MF MF'.
    exact (MFRAMEAH_trans v hb g0 g0 p0 p p M0 M M' MF (MFRAMEAH_of v hb g0 _ _ M M' MF') (fun x Hx => Hx)).
  Qed.

                                                                               
  Lemma harm_leave_post : forall (w0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) hb g0 g (M0 M : word -> option byte) (w1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (R1 : bvmap 5 word),
    RECINV hb g0 g M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.loop_postA v w0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.SLeave w1 R1 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb g0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w1)) M0 M ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_head (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w1) = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.harm_postA v w0 hb g0 M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.HLeave (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd w1 H, g)) R1 M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_leave.
  Proof using.
    intros w0 hb g0 g M0 M w1 R1 (HC0 & HK & HR & HCL & _) LP MF E0.
    cbn [harm_postA]. rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHd2.whd_whd0 w1 H E0), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHd2.ir_put_whd.
    split; [reflexivity|]. split; [exact LP|]. split; [exact MF|].
    split; [unfold whd; cbn [w_s]; apply is_head_set | split; [exact HR | exact HCL]].
  Qed.
End RI.
End FXG.
