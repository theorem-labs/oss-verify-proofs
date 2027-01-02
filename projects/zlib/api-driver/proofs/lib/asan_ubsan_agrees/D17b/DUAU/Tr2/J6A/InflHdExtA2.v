                                                                                                                   
                                                                                                                                                                                                                 
                                                                                                                   
                        
                                                                                                                                                                                                                
                                                                                                                                                                                                                                                                                                                                                         
                                                                                                                   
                                                                                                 
                                                                                                                  
                                                       
                                                                                                          
                                                                                                  
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC GzHeader InflateHead InflatePHead ZChkAdl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdFrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdLoopA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdComA1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHdExt3.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac hide_disj17 := repeat match goal with H : ?A \/ ?B |- _ => change (@id Prop (A \/ B)) in H end.
Local Ltac lia_h17 := first [ (hide_disj17; first [ lia | match goal with H : @id Prop (?A \/ ?B) |- _ => change (A \/ B) in H; lia end ]) | lia ].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

                                                       
Lemma obufA_memcpy : forall M p l k (bs : list byte),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obufA M p (Some l) -> 0 <= k -> k + Z.of_nat (length bs) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength l ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obufA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (p + k)) bs) p (Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.buf_upd l k (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZChkAdl.bZ bs))).
Proof.
  intros M p l k bs HB Hk Hn. cbn [obufA] in *. destruct HB as (P0 & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
  assert (Lb : length (bZ bs) = length bs) by (unfold bZ; apply length_map).
  assert (Hk' : (Z.to_nat k + length (bZ bs) <= length l)%nat) by (unfold zlength in *; lia_h17).
  assert (Hlen : length (buf_upd l k (bZ bs)) = length l)
    by (unfold buf_upd; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdExt3.exh_upd_len; exact Hk').
  assert (Zl : zlength (buf_upd l k (bZ bs)) = zlength l) by (unfold zlength; rewrite Hlen; reflexivity).
  rewrite Zl.
  set (M1 := wbytes M (zw (p + k)) bs).
  assert (Hag : agree_out [(p + k, Z.of_nat (length bs))] M M1).
  { subst M1. apply agree_out_wbytes; [apply agree_out_refl | lia_h17 | unfold zlength in *; lia_h17 |].
    intros a Ha; cbn in Ha |- *; lia_h17. }
  assert (Hg : forall x, M x <> None -> M1 x <> None) by (intros x Hx; subst M1; apply wbytes_grows, Hx).
  split; [exact P0|]. split; [exact P1|]. split; [exact P2|]. split; [exact P3|]. split; [exact P4|].
  split.
  { unfold buf_upd. apply Forall_app. split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdExt3.exh_Forall_firstn; exact P5|].
    apply Forall_app. split; [| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdExt3.exh_Forall_skipn; exact P5].
    apply Forall_forall. intros b Hb. unfold bZ in Hb. apply in_map_iff in Hb. destruct Hb as (y & <- & _).
    pose proof (bv_unsigned_in_range _ y) as Ry. unfold bv_modulus in Ry. change (2 ^ Z.of_N 8) with 256 in Ry. exact Ry. }
  split.
  { intros i Hi. unfold buf_upd. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdExt3.exh_nth_upd by exact Hk'. rewrite Lb.
    destruct (Nat.ltb_spec (Z.to_nat i) (Z.to_nat k)) as [I1 | I1];
      [| destruct (Nat.ltb_spec (Z.to_nat i) (Z.to_nat k + length bs)) as [I2 | I2]].
    - subst M1. apply cell_write_other; [exact (P6 i Hi) | lia_h17 | cbn; lia_h17 | lia_h17 | lia_h17 | cbn; lia_h17].
    - pose proof (memcpy_dst_cells s6a_segs M (p + k) bs ltac:(lia_h17) ltac:(unfold zlength in *; lia_h17) (i - k) ltac:(lia_h17))
        as Hc.
      replace (p + k + 1 * (i - k)) with (p + 1 * i) in Hc by lia_h17.
      replace (Z.to_nat i - Z.to_nat k)%nat with (Z.to_nat (i - k)) by lia_h17.
      unfold bZ. rewrite (nth_indep _ 0 (bv_unsigned (Z_to_bv 8 0))) by (rewrite length_map; lia_h17).
      rewrite map_nth. exact Hc.
    - subst M1. apply cell_write_other; [exact (P6 i Hi) | lia_h17 | cbn; lia_h17 | lia_h17 | lia_h17 | cbn; lia_h17]. }
  split; [intros x Hx; apply Hg, P7, Hx|].
  split; [intros Hl0; exact (asan_win_grow M M1 p (zlength l) (P8 Hl0) Hg)|].
  intros Hl0. apply (shz_agree s6a_segs [(p + k, Z.of_nat (length bs))] M M1 p (zlength l) ltac:(lia_h17) Hl0 Hag);
    [| exact (P9 Hl0)].
  intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
  assert (Am1 : amem_rng (p + k) (Z.of_nat (length bs))) by (unfold amem_rng in *; unfold zlength in *; lia_h17).
  destruct (Z.eq_dec (Z.of_nat (length bs)) 0) as [E0|E0]; [lia_h17|].
  exact (client_not_shadow p (zlength l) (p + k) (Z.of_nat (length bs)) y P4 Am1 Hl0 Hin Hy).
Qed.

Section HX.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Local Abbreviation H := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v).

                                                        
  Lemma hrepA6_memcpy : forall hb g (M : word -> option byte) l k (bs : list byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 M H hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra g = Some l -> 0 <= k -> k + Z.of_nat (length bs) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength l ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hba_x hb + k)) bs) H hb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_set_extra g (Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.buf_upd l k (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZChkAdl.bZ bs)))).
  Proof using.
    intros hb g M l k bs HC HR Ex Hk Hn.
    destruct HC as (_ & Sx & Sn & Sc & _ & _ & _ & P1 & P2 & P3 & _).
    destruct g as [gt gtm gxf gos gx gxl gxm gn gnm gc gcm gh gd]. cbn [gzh_extra gzh_set_extra] in *. subst gx.
    cbn [gzh_extra gzh_name gzh_comment] in Sx, Sn, Sc, P1, P2, P3.
    destruct HR as (Hh0 & Hhal & Hh80 & Himg & Ham & Hmap & Hshz & Ctext & Ctime & Cxfl & Cos & Cext & Cxl & Cxm & Cnm
                    & Cnmm & Ccm & Ccmm & Chcrc & Cdone & Rtime & Rxl & Rxm & Rnmm & Rcmm & Rtext & Rxfl & Ros & Rhcrc
                    & Rdone & Bx & Bn & Bc).
    cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max gzh_comment
         gzh_comm_max gzh_hcrc gzh_done optrA] in *.
    pose proof Bx as Bx0. cbn [obufA] in Bx0. destruct Bx0 as (P0' & P1' & P2' & P3' & P4' & _).
    set (M1 := wbytes M (zw (hba_x hb + k)) bs).
    assert (HA : agree_out [(hba_x hb + k, Z.of_nat (length bs))] M M1).
    { subst M1. apply agree_out_wbytes; [apply agree_out_refl | lia_h17 | unfold zlength in *; lia_h17 |].
      intros a Ha; cbn in Ha |- *; lia_h17. }
    assert (Hg : forall x, M x <> None -> M1 x <> None) by (intros x Hx; subst M1; apply wbytes_grows, Hx).
    unfold sep in Sx.
    assert (DS : forall a n, H <= a -> a + n <= H + 80 -> disj_franges [(hba_x hb + k, Z.of_nat (length bs))] a n).
    { intros a n A1 A2 y Hy Hin. cbn in Hin. unfold zlength in *. lia_h17. }
    assert (FC : forall y, in_franges [(hba_x hb + k, Z.of_nat (length bs))] y -> exists a n, amem_rng a n /\ a <= y < a + n).
    { intros y Hy. exists (hba_x hb), (zlength l). cbn [in_franges] in Hy. split; [exact P4' | lia_h17]. }
    unfold hrepA6. cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max
                         gzh_comment gzh_comm_max gzh_hcrc gzh_done optrA].
    split; [exact Hh0|]. split; [exact Hhal|]. split; [exact Hh80|]. split; [exact Himg|]. split; [exact Ham|].
    split; [intros x Hx; apply Hg, Hmap, Hx|].
    split.
    { apply (shz0_agree s6a_segs [(hba_x hb + k, Z.of_nat (length bs))] M M1 H 80 HA); [| exact Hshz].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      destruct (Z.eq_dec (Z.of_nat (length bs)) 0) as [E0|E0]; [lia_h17|].
      assert (Am1 : amem_rng (hba_x hb + k) (Z.of_nat (length bs))) by (unfold amem_rng in *; unfold zlength in *; lia_h17).
      exact (client_not_shadow H 80 (hba_x hb + k) (Z.of_nat (length bs)) y Ham Am1 ltac:(lia_h17) Hin Hy). }
    repeat match goal with
           | |- cell _ _ _ _ _ /\ _ =>
               split; [eapply (cell_agree_out _ _ M M1); [exact HA | apply DS; cbn; lia_h17 | lia_h17 | cbn; lia_h17 | eassumption]|]
           | |- (_ <= _ < _) /\ _ => split; [assumption|]
           end.
    split; [| split].
    - exact (obufA_memcpy M (hba_x hb) l k bs Bx Hk Hn).
    - eapply obufA_agree; [exact Bn | exact HA | exact Hg | | exact (obuf_shA0_client _ M _ _ Bn FC)].
      intros a Hin Hbn. cbn in Hin. destruct gn as [ln|]; cbn in Hbn, P1; [| contradiction]. unfold sep, zlength in *. lia_h17.
    - eapply obufA_agree; [exact Bc | exact HA | exact Hg | | exact (obuf_shA0_client _ M _ _ Bc FC)].
      intros a Hin Hbc. cbn in Hin. destruct gc as [lc|]; cbn in Hbc, P2; [| contradiction]. unfold sep, zlength in *. lia_h17.
  Qed.

                                                                       
  Lemma hctxA_setx : forall hb g l l', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra g = Some l -> length l' = length l -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_set_extra g (Some l')).
  Proof using.
    intros hb g l l' Ex El HC. apply (hctxA_kept3 v RNG hb g _); [| exact HC].
    unfold ZiHdKept.hbufs_kept. destruct g as [gt gtm gxf gos gx gxl gxm gn gnm gc gcm gh gd].
    cbn [gzh_set_extra gzh_extra gzh_name gzh_comment gzh_extra_max gzh_name_max gzh_comm_max] in *. subst gx.
    split; [exists l; split; [reflexivity | exact El]|].
    split; [destruct gn as [ln|]; cbn; [exists ln; split; reflexivity | exact I]|].
    split; [destruct gc as [lc|]; cbn; [exists lc; split; reflexivity | exact I]|]. split; [reflexivity|]. split; reflexivity.
  Qed.
End HX.
End FXG.
