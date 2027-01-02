(*         P2-E13: J6U/InflHdName2.v ported to the plain image by renames (                  ), then P's loop
   (                      + 0x11bc / + 0x11f4 / + 0x1208, the byte in s3,        's CMLx with a3 = k + 1 at the cut). *)
(* E13 remainder (          ): NAME's byte loop with a gz_header, the whole scan: InflHdCom2 for the name buffer
   (head->name at H + 40, name_max at H + 48; the loop at + 0x17f4, cut at + 0x1848, exit + 0x185c). ss_step and the
   state lemmas are InflHdCom2's. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvKit InflateInvRun GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import IS6hp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflArmLib6bp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflNeed6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflA_Check1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzCom1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd0p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd4p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdCom1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdCom2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdName1p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section NameScanH.
  Variable v : icv.
  Hypothesis C : ictx v.

  (** a storing trip keeps the invariant *)
  Lemma nmh_st_facts : forall s c r M M0 hb g l i b,
    hctx6 v hb g -> obuf_kept (gzh_name g) (Some l) ->
    LMEM v (mkW (iset_length s i) c r) M -> RETC v (mkW s c r) M -> hrep6 M (cv_hd v) hb (gzh_set_name g (Some l)) ->
    MFRAMEH v hb g (ir_put r) (ir_put r) M0 M -> 0 <= ir_put r <= cv_NO v ->
    0 <= i < gzh_name_max g -> 0 <= b < 256 ->
    LMEM v (mkW (iset_length s (i + 1)) c r)
      (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 (i + 1))) (zw (hb_n hb + i)) (Z_to_le_bytes 1 b))
    /\ RETC v (mkW s c r) (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 (i + 1))) (zw (hb_n hb + i)) (Z_to_le_bytes 1 b))
    /\ hrep6 (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 (i + 1))) (zw (hb_n hb + i)) (Z_to_le_bytes 1 b)) (cv_hd v) hb
             (gzh_set_name g (Some (buf_upd l i [b])))
    /\ MFRAMEH v hb g (ir_put r) (ir_put r) M0
         (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 (i + 1))) (zw (hb_n hb + i)) (Z_to_le_bytes 1 b)).
  Proof.
    intros s c r M M0 hb g l i b HC K HM HRC HR HMF Hput Hi Hb.
    pose proof (hctx6_name_kept v hb g (Some l) K HC) as HC'.
    pose proof HC' as HC1. destruct HC1 as (HF & _ & S3 & _ & _ & F3 & _ & Px & _ & Pn).
    cbn [gzh_name gzh_set_name gzh_name_max gzh_extra gzh_name obuf_fit] in S3, F3, Px, Pn.
    pose proof HR as HR1. open_hrep6 HR1. cbn [gzh_name gzh_set_name obuf6] in Bn.
    destruct Bn as (Bp0 & Bp1 & Bp2 & Bpoff & Bpf & Bpc & Bpm).
    pose proof C as C0. open_ictx C0.
    assert (Hil : 0 <= i < zlength l) by lia.
    assert (Hin : forall x, hb_n hb + i <= x < hb_n hb + i + 1 -> hfp6 (cv_hd v) hb (gzh_set_name g (Some l)) x).
    { intros x Hx. unfold hfp6. right; right; left. cbn [gzh_name gzh_set_name obuf_in]. lia. }
    set (M1 := wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 (i + 1))).
    set (M2 := wbytes M1 (zw (hb_n hb + i)) (Z_to_le_bytes 1 b)).
    (* the length store *)
    assert (HM1 : LMEM v (mkW (iset_length s (i + 1)) c r) M1).
    { apply (LMEM_store_scalar v C (iset_length s i) c r _ M 108 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      rewrite <- (iset_length_twice s i (i + 1)).
      apply (is6p_upd_length_h M (cv_S v) _ (iset_length s i) (i + 1) (lm_sc _ _ _ HM)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HRC1 : RETC v (mkW s c r) M1).
    { apply (RETC_other v C (mkW s c r) M (cv_S v + 108) _ HRC); [lia | rewrite length_Z_to_le_bytes; cbn; lia |].
      rewrite length_Z_to_le_bytes. unfold sep, INF_FRAME, INF_SCRATCH in *. cbn. lia. }
    assert (Hag1 : agree_out [(cv_S v + 108, 4)] M M1).
    { subst M1. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
      intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
    assert (HR1' : hrep6 M1 (cv_hd v) hb (gzh_set_name g (Some l))).
    { apply (hrep6_agree _ M M1 _ hb _ HR Hag1); [intros a Ha; subst M1; apply wbytes_grows, Ha|].
      intros x Hx Hfp. destruct (HF x Hfp) as (_ & N2 & _). cbn in Hx. lia. }
    assert (HMF1 : MFRAMEH v hb g (ir_put r) (ir_put r) M0 M1).
    { apply MFRAMEH_wb; [exact HMF | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
      intros x Hx. left. rewrite length_Z_to_le_bytes in Hx. cbn in Hx. lia. }
    (* the byte store *)
    assert (Hag2 : agree_out [(hb_n hb + i, 1)] M1 M2).
    { subst M2. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
      intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
    assert (Hg2 : forall a, M1 a <> None -> M2 a <> None) by (intros a Ha; subst M2; apply wbytes_grows, Ha).
    assert (Hfar : far6 v [(hb_n hb + i, 1)]).
    { apply (far6_hfp v hb _ M1 _ HC' HR1').
      - intros x Hx. cbn in Hx. apply Hin. lia.
      - intros x Hx. cbn in Hx. unfold offimg in *. lia. }
    split; [exact (LMEM_agree_far v C _ _ c r M1 M2 HM1 Hput Hfar Hag2 Hg2)|].
    split; [exact (RETC_agree_far v C _ _ M1 M2 HRC1 Hfar Hag2)|].
    split.
    { rewrite <- (gzh_set_name_twice g (Some l)).
      apply (hrep6_st_name1 M1 (cv_hd v) hb (gzh_set_name g (Some l)) l i b HR1' eq_refl Hil Hb S3);
        cbn [gzh_name gzh_set_name gzh_extra gzh_name]; assumption. }
    apply MFRAMEH_wb; [exact HMF1 | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
    intros x Hx. right. rewrite length_Z_to_le_bytes in Hx. cbn in Hx.
    apply (hfp6_name_kept _ hb g (Some l) x K). apply Hin. lia.
  Qed.

  (** part A of trip k, the buffer cases joined: the model's (length, buffer) update and the invariant after it *)
  Lemma nmh_A : forall s c r k len buf R M M0 hb g,
    cv_hd v <> 0 -> hctx6 v hb g -> obuf_kept (gzh_name g) buf -> 0 <= len < 2 ^ 32 ->
    LMEM v (mkW (iset_length s len) c r) M -> RETC v (mkW s c r) M -> hrep6 M (cv_hd v) hb (gzh_set_name g buf) ->
    MFRAMEH v hb g (ir_put r) (ir_put r) M0 M ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c -> 0 <= k < ir_have r -> CML v r k R ->
    exists R1 M1 len1 buf1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x11b4))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x11ec))) M1 s6p_rom)
      /\ CMLx v r k R1 /\ getr R1 13 = zw (k + 1) /\ getr R1 20 = zw (arr_get (ic_input c) (ir_next r + k))
      /\ LMEM v (mkW (iset_length s len1) c r) M1 /\ RETC v (mkW s c r) M1 /\ hrep6 M1 (cv_hd v) hb (gzh_set_name g buf1)
      /\ MFRAMEH v hb g (ir_put r) (ir_put r) M0 M1 /\ obuf_kept (gzh_name g) buf1 /\ 0 <= len1 < 2 ^ 32
      /\ (match buf with
          | Some l => if len <? gzh_name_max g
                      then (wrap32 (len + 1), Some (buf_upd l len [arr_get (ic_input c) (ir_next r + k)])) else (len, buf)
          | None => (len, buf)
          end) = (len1, buf1).
  Proof.
    intros s c r k len buf R M M0 hb g Hhd HC K Hlr HM HRC HR HMF RI CI Hk HL.
    pose proof RI as RI0. open_rinv RI0. pose proof CI as CI1. open_cinv CI1.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r + k) < 256) by (apply Cinb; clear - Hk Rnx0 Rhv0 Rnh; lia).
    pose proof (hctx6_name_kept v hb g buf K HC) as HC'.
    pose proof HC' as HC1. destruct HC1 as (_ & _ & _ & _ & _ & F3 & _).
    cbn [gzh_name gzh_set_name gzh_name_max] in F3.
    pose proof HR as HR1. destruct HR1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                         & Rcmm & _). cbn [gzh_name_max gzh_set_name] in Rcmm.
    destruct buf as [l|].
    - cbn [obuf_fit] in F3.
      destruct (Z.ltb_spec len (gzh_name_max g)) as [Lt | Ge].
      + destruct (nmh_A2 v C (iset_length s len) c r k R M hb (gzh_set_name g (Some l)) l HM Hhd HR eq_refl
                    ltac:(rewrite is_length_set; cbn [gzh_name_max gzh_set_name]; lia)
                    ltac:(cbn [gzh_name_max gzh_set_name]; exact F3) RI CI Hk HL) as (R1 & Hms & HL1 & H13 & H23).
        rewrite is_length_set in Hms.
        destruct (nmh_st_facts s c r M M0 hb g l len (arr_get (ic_input c) (ir_next r + k)) HC K HM HRC HR HMF Hput
                    ltac:(lia) Hby) as (HM1 & HRC1 & HR1 & HMF1).
        exists R1, (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 (len + 1))) (zw (hb_n hb + len)) (Z_to_le_bytes 1 (arr_get (ic_input c) (ir_next r + k)))), (len + 1), (Some (buf_upd l len [arr_get (ic_input c) (ir_next r + k)])). split; [exact Hms|]. split; [exact HL1|]. split; [exact H13|]. split; [exact H23|].
        split; [exact HM1|]. split; [exact HRC1|]. split; [exact HR1|]. split; [exact HMF1|].
        split; [apply (obuf_kept_trans _ (Some l)); [exact K | apply obuf_kept_upd1; lia]|]. split; [lia|].
        rewrite wrap32_id by lia. reflexivity.
      + destruct (nmh_A1 v C (iset_length s len) c r k R M hb (gzh_set_name g (Some l)) l HM Hhd HR eq_refl
                    ltac:(rewrite is_length_set; exact Hlr) ltac:(rewrite is_length_set; cbn [gzh_name_max gzh_set_name]; lia)
                    ltac:(cbn [gzh_name_max gzh_set_name]; exact F3) RI CI Hk HL) as (R1 & Hms & HL1 & H13 & H23).
        exists R1, M, len, (Some l). split; [exact Hms|]. split; [exact HL1|]. split; [exact H13|]. split; [exact H23|].
        split; [exact HM|]. split; [exact HRC|]. split; [exact HR|]. split; [exact HMF|]. split; [exact K|]. split; [exact Hlr|].
        reflexivity.
    - destruct (nmh_A0 v C (iset_length s len) c r k R M hb (gzh_set_name g None) HM Hhd HR eq_refl RI CI Hk HL)
        as (R1 & Hms & HL1 & H13 & H23).
      exists R1, M, len, None. split; [exact Hms|]. split; [exact HL1|]. split; [exact H13|]. split; [exact H23|].
      split; [exact HM|]. split; [exact HRC|]. split; [exact HR|]. split; [exact HMF|]. split; [exact K|]. split; [exact Hlr|].
      reflexivity.
  Qed.

  (** the whole scan from trip k *)
  Lemma nmh_loop : forall n s c r k x len buf R M M0 hb g cp lb ln bf,
    cv_hd v <> 0 -> hctx6 v hb g -> obuf_kept (gzh_name g) buf -> 0 <= len < 2 ^ 32 ->
    LMEM v (mkW (iset_length s len) c r) M -> RETC v (mkW s c r) M -> hrep6 M (cv_hd v) hb (gzh_set_name g buf) ->
    MFRAMEH v hb g (ir_put r) (ir_put r) M0 M ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    0 <= k < ir_have r -> (Z.to_nat (ir_have r - k) <= n)%nat -> CML v r k R ->
    loopZ (ir_have r - k) (ss_step (ic_input c) (ir_next r) (ir_have r) (gzh_name_max g)) (k, x, len, buf) = (cp, lb, ln, bf) ->
    exists R1 M1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x11b4))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1200))) M1 s6p_rom)
      /\ CMLx v r cp R1 /\ getr R1 20 = zw lb
      /\ LMEM v (mkW (iset_length s ln) c r) M1 /\ RETC v (mkW s c r) M1 /\ hrep6 M1 (cv_hd v) hb (gzh_set_name g bf)
      /\ MFRAMEH v hb g (ir_put r) (ir_put r) M0 M1 /\ obuf_kept (gzh_name g) bf /\ 0 <= ln < 2 ^ 32
      /\ k < cp <= ir_have r /\ 0 <= lb < 256.
  Proof.
    induction n as [|n IH]; intros s c r k x len buf R M M0 hb g cp lb ln bf Hhd HC K Hlr HM HRC HR HMF RI CI Hk Hn HL Hlp; [lia|].
    pose proof (ic_I0 _ C) as CI0. pose proof RI as RI0. open_rinv RI0. pose proof CI as CI1. open_cinv CI1.
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r + k) < 256) by (apply Cinb; clear - Hk Rnx0 Rhv0 Rnh; lia).
    destruct (nmh_A s c r k len buf R M M0 hb g Hhd HC K Hlr HM HRC HR HMF RI CI Hk HL)
      as (R1 & M1 & len1 & buf1 & Hms1 & HL1 & H13 & H23 & HM1 & HRC1 & HR1 & HMF1 & K1 & Hlr1 & Eup).
    destruct (nmh_B v C (iset_length s len1) c r k (arr_get (ic_input c) (ir_next r + k)) R1 M1 HM1 RI CI Hk Hby HL1 H13 H23)
      as (R2 & Hms2 & HL2 & H14 & H23').
    rewrite loopZ_step in Hlp by lia. unfold ss_step at 1 in Hlp. rewrite Eup in Hlp. cbv beta iota in Hlp.
    rewrite (wrap32_id (k + 1)) in Hlp by lia.
    destruct (negb (arr_get (ic_input c) (ir_next r + k) =? 0) && (k + 1 <? ir_have r)) eqn:CT; try rewrite CT in Hms2.
    - specialize (H14 eq_refl).
      apply andb_prop in CT. destruct CT as [_ C2]. apply Z.ltb_lt in C2.
      replace (ir_have r - k - 1) with (ir_have r - (k + 1)) in Hlp by lia.
      destruct (IH s c r (k + 1) (arr_get (ic_input c) (ir_next r + k)) len1 buf1 R2 M1 M0 hb g cp lb ln bf Hhd HC K1 Hlr1
                  HM1 HRC1 HR1 HMF1 RI CI ltac:(lia) ltac:(lia) (conj HL2 H14) Hlp)
        as (R3 & M3 & Hms3 & HL3 & H33 & HM3 & HRC3 & HR3 & HMF3 & K3 & Hlr3 & Hcp & Hlb).
      exists R3, M3. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
      repeat (split; [eassumption|]). split; [lia | exact Hlb].
    - injection Hlp as <- <- <- <-.
      exists R2, M1. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HL2|]. split; [exact H23'|]. split; [exact HM1|]. split; [exact HRC1|]. split; [exact HR1|].
      split; [exact HMF1|]. split; [exact K1|]. split; [exact Hlr1|]. split; [lia | exact Hby].
  Qed.
End NameScanH.
End FXG.
