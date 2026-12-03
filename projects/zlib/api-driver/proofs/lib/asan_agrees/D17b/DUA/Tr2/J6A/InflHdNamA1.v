(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (H3, inflate() on ASan, NAME with the header record,           ): the record's facts across NAME's stores
   into the name buffer, InflHdComA1's comment lemmas on the name (the generic ones, lmemA_hfp / mfah_wb / hrepA6_S /
   obufA_st1, are InflHdComA1's):
   - hrepA6_stn: the record after name[i] := b; hctxA_setn: hctxA with the name kept or cleared. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdFrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdLoopA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdComA1.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Lemma gzh_set_name_twice : forall g a b, gzh_set_name (gzh_set_name g a) b = gzh_set_name g b.
Proof. intros [] a b; reflexivity. Qed.

Section HN.
  Variable v : icvA.
  Variable RNG : footprint.
  Local Abbreviation H := (ca_hd v).

  (** the record after name[i] := b *)
  Lemma hrepA6_stn : forall hb g (M : word -> option byte) l i b,
    hctxA v RNG hb g -> hrepA6 M H hb g -> gzh_name g = Some l -> 0 <= i < zlength l -> 0 <= b < 256 ->
    hrepA6 (wbytes M (zw (hba_n hb + i)) (Z_to_le_bytes 1 b)) H hb (gzh_set_name g (Some (buf_upd l i [b]))).
  Proof using.
    intros hb g M l i b HC HR En Hi Hb.
    destruct HC as (_ & Sx & Sn & Sc & _ & _ & _ & P1 & P2 & P3 & _).
    destruct g as [gt gtm gxf gos gx gxl gxm gn gnm gc gcm gh gd]. cbn [gzh_name gzh_set_name] in *. subst gn.
    cbn [gzh_extra gzh_name gzh_comment] in Sx, Sn, Sc, P1, P2, P3.
    destruct HR as (Hh0 & Hhal & Hh80 & Himg & Ham & Hmap & Hshz & Ctext & Ctime & Cxfl & Cos & Cext & Cxl & Cxm & Cnm
                    & Cnmm & Ccm & Ccmm & Chcrc & Cdone & Rtime & Rxl & Rxm & Rnmm & Rcmm & Rtext & Rxfl & Ros & Rhcrc
                    & Rdone & Bx & Bn & Bc).
    cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max gzh_comment
         gzh_comm_max gzh_hcrc gzh_done optrA] in *.
    pose proof Bn as Bn0. cbn [obufA] in Bn0. destruct Bn0 as (P0' & P1' & P2' & P3' & P4' & _).
    set (M1 := wbytes M (zw (hba_n hb + i)) (Z_to_le_bytes 1 b)).
    assert (HA : agree_out [(hba_n hb + i, 1)] M M1).
    { subst M1. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
      intros a Ha; rewrite ?length_Z_to_le_bytes' in Ha; cbn in Ha |- *; lia. }
    assert (Hg : forall x, M x <> None -> M1 x <> None) by (intros x Hx; subst M1; apply wbytes_grows, Hx).
    unfold sep in Sn.
    assert (DS : forall a n, H <= a -> a + n <= H + 80 -> disj_franges [(hba_n hb + i, 1)] a n).
    { intros a n A1 A2 y Hy Hin. cbn in Hin. unfold zlength in *. lia. }
    assert (FC : forall y, in_franges [(hba_n hb + i, 1)] y -> exists a n, amem_rng a n /\ a <= y < a + n).
    { intros y Hy. exists (hba_n hb), (zlength l). cbn [in_franges] in Hy. split; [exact P4' | lia]. }
    unfold hrepA6. cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max
                         gzh_comment gzh_comm_max gzh_hcrc gzh_done optrA].
    split; [exact Hh0|]. split; [exact Hhal|]. split; [exact Hh80|]. split; [exact Himg|]. split; [exact Ham|].
    split; [intros x Hx; apply Hg, Hmap, Hx|].
    split.
    { apply (shz0_agree s6a_segs [(hba_n hb + i, 1)] M M1 H 80 HA); [| exact Hshz].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      assert (Am1 : amem_rng (hba_n hb + i) 1) by (unfold amem_rng in *; unfold zlength in *; lia).
      exact (client_not_shadow H 80 (hba_n hb + i) 1 y Ham Am1 ltac:(lia) Hin Hy). }
    repeat match goal with
           | |- cell _ _ _ _ _ /\ _ =>
               split; [eapply (cell_agree_out _ _ M M1); [exact HA | apply DS; cbn; lia | lia | cbn; lia | eassumption]|]
           | |- (_ <= _ < _) /\ _ => split; [assumption|]
           end.
    split; [| split].
    - eapply obufA_agree; [exact Bx | exact HA | exact Hg | | exact (obuf_shA0_client _ M _ _ Bx FC)].
      intros a Hin Hbx. cbn in Hin. destruct gx as [lx|]; cbn in Hbx, P1; [| contradiction]. unfold sep, zlength in *. lia.
    - exact (obufA_st1 M (hba_n hb) l i b Bn Hi Hb).
    - eapply obufA_agree; [exact Bc | exact HA | exact Hg | | exact (obuf_shA0_client _ M _ _ Bc FC)].
      intros a Hin Hbc. cbn in Hin. destruct gc as [lc|]; cbn in Hbc, P3; [| contradiction]. unfold sep, zlength in *. lia.
  Qed.

  (** hctxA with the name kept *)
  Lemma hctxA_setn : forall hb g o, hctxA v RNG hb g -> ZiHdKept.hbuf_kept (gzh_name g) o ->
    hctxA v RNG hb (gzh_set_name g o).
  Proof using.
    intros hb g o HC K. apply (hctxA_kept3 v RNG hb g _); [| exact HC].
    unfold ZiHdKept.hbufs_kept. destruct g as [gt gtm gxf gos gx gxl gxm gn gnm gc gcm gh gd].
    cbn [gzh_set_name gzh_extra gzh_name gzh_comment gzh_extra_max gzh_name_max gzh_comm_max] in *.
    split; [destruct gx as [lx|]; cbn; [exists lx; split; reflexivity | exact I]|].
    split; [exact K|].
    split; [destruct gc as [lc|]; cbn; [exists lc; split; reflexivity | exact I]|]. split; [reflexivity|]. split; reflexivity.
  Qed.
End HN.
End FXG.
