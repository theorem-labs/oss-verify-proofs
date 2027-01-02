(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzReadM GzReadRun GzReadRunPf GzReadFuel
  StrError GzErrorS GzRunFacts GzReadUiPf GzReadTurnPf GzReadF2Keep GzReadWfKeep GzRdErrno GzReadFuelSPf GzReadCP0
  GzReadCarPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDcL0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Theorem decomp_post_run : forall (tgt : GzReadM.gz_target) (n : Z) (g : gzst) (d : DS) (f : nat),
  GzReadM.gz_rhinv g -> GzReadRun.gz_msgok g -> GzReadRun.gz_rdW g -> gz_how g = GZIP ->
  SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  (SysState.desc_of (DslZlibS.zt_sys (DState.d_t d)) (gz_fd g) <> None ->
   SysState.s_size (DslZlibS.zt_sys (DState.d_t d)) <= GzReadM.GZ_RD_FILE_MAX) ->
  - 2 ^ 31 <= DslZlibS.zt_errno (DState.d_t d) < 2 ^ 31 ->
  0 <= n < 2 ^ 32 ->
  exists a1 t1 s1 e1 l1,
    GzReadFuel.rd_decomp StrError.strerror_m f (ZHooksS.hooksS ZHooksD.G0) g tgt n (ZHooksS.gs0 d)
      = Prog.MRet (a1, ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l1)
    /\ (SysState.desc_of s1 (gz_fd (snd a1)) <> None -> SysState.s_size s1 <= GzReadM.GZ_RD_FILE_MAX)
    /\ SysState.sys_wf s1 /\ - 2 ^ 31 <= e1 < 2 ^ 31.
Proof.
  intros tgt n g d f RH MO RW HG W F2 ER HN.
  pose proof (GzReadTurnPf.dinv_entry g RH MO RW HG) as D.
   
  destruct (GzReadRunPf.decomp_loop_runL GzReadUiPf.gz_inflate_hm_ui ZHooksD.G0 f n g D ltac:(lia) ltac:(lia)
              (ZHooksS.gs0 d) W) as (r & gh' & es & E & _ & S & C & _).
  cbv beta in E.
  destruct (GzDcL0.dtail_pure tgt r) as (a1 & P).
  assert (RUN : GzReadFuel.rd_decomp StrError.strerror_m f (ZHooksS.hooksS ZHooksD.G0) g tgt n (ZHooksS.gs0 d)
                = Prog.MRet (a1, gh')).
  { rewrite GzDcL0.ddecomp_eq. unfold ZIface.sbind. rewrite E. cbn [Prog.mbind fst snd]. exact (P gh'). }
  pose proof (GzReadF2Keep.decomp_f2 ZHooksD.G0 f g tgt n (ZHooksS.gs0 d) a1 gh' F2 RUN) as F2'.
  pose proof (GzReadWfKeep.decomp_wf ZHooksD.G0 f g tgt n (ZHooksS.gs0 d) a1 gh' RH W RUN) as W'.
  pose proof (GzRdErrno.rd_decomp_errno ZHooksD.G0 f g tgt n (ZHooksS.gs0 d) a1 gh' ER RUN) as E'.
  destruct gh' as [t1 sch1 cfg1 s1 e1 l1].
  cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs0] in S, C. subst sch1 cfg1.
  exists a1, t1, s1, e1, l1. split; [exact RUN|]. split; [exact F2'|]. split; [exact W'| exact E'].
Qed.

 
Definition kf (g : gzst) := (gz_pos g, gz_skip g, gz_size g, gz_out g).

Lemma kf_eq : forall g g', kf g' = kf g ->
  gz_pos g' = gz_pos g /\ gz_skip g' = gz_skip g /\ gz_size g' = gz_size g /\ gz_out g' = gz_out g.
Proof. intros g g' H. unfold kf in H. injection H as E1 E2 E3 E4. repeat split; assumption. Qed.

Lemma error_m_kf : forall g e m a, kf (gz_error_m g e m a) = kf g.
Proof.
  intros g e m a. unfold gz_error_m. destruct m as [s|]; [|reflexivity].
  match goal with |- context [if ?c then _ else _] => destruct c end; [reflexivity|]. destruct a; reflexivity.
Qed.

Section XF.
  Variable garb : Z -> Z -> Z.
  #[local] Abbreviation hk := (ZHooksS.hooksS garb).
  #[local] Abbreviation err := (@GzErrorS.gz_error_h).

  Lemma error_h_kf : forall g e m gh g' gh', GzErrorS.gz_error_h hk g e m gh = Prog.MRet (g', gh') -> kf g' = kf g.
  Proof.
    intros g e m gh g' gh' H. destruct (GzReadFuelSPf.gz_error_h_shape hk g e m gh g' gh' H) as (a & ->).
    apply error_m_kf.
  Qed.

  Lemma load_kf : forall g len gh r gh', GzReadM.gz_load_m StrError.strerror_m err hk g len gh = Prog.MRet (r, gh') ->
    kf (snd r) = kf g.
  Proof.
    intros g len gh r gh' H. unfold GzReadM.gz_load_m in H.
    apply GzReadCP0.sbind_mret in H as (u & gh1 & _ & H).
    apply GzReadCP0.sbind_mret in H as ([ret bytes] & gh2 & _ & H).
    destruct (ret <? 0).
    - apply GzReadCP0.sbind_mret in H as (e & gh3 & _ & H).
      repeat match type of H with context [if ?c then _ else _] => destruct c end;
        first [ apply GzReadCP0.sret_mret in H as (-> & _); reflexivity
              | apply GzReadCP0.sbind_mret in H as (g2 & gh4 & E4 & H); apply GzReadCP0.sret_mret in H as (-> & _);
                cbn [snd]; exact (error_h_kf _ _ _ _ _ _ E4) ].
    - destruct (ret =? 0); apply GzReadCP0.sret_mret in H as (-> & _); reflexivity.
  Qed.

  Lemma avail_kf : forall g gh r gh', GzReadM.gz_avail_m StrError.strerror_m err hk g gh = Prog.MRet (r, gh') ->
    kf (snd r) = kf g.
  Proof.
    intros g gh r gh' H. unfold GzReadM.gz_avail_m in H.
    repeat match type of H with context [if negb ?c then _ else _] => destruct (negb c);
      [apply GzReadCP0.sret_mret in H as (-> & _); reflexivity|] end.
    destruct (gz_in g) as [[bi ii]|]; [|apply GzReadCP0.sret_mret in H as (-> & _); reflexivity].
    apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & gh1 & E1 & H).
    pose proof (load_kf _ _ _ _ _ E1) as K. cbn [snd] in K.
    destruct (rc =? -1); apply GzReadCP0.sret_mret in H as (-> & _); (transitivity (kf g1); [reflexivity | exact K]).
  Qed.

   
  Lemma dl_xf : forall n g gh had ret acc r gh',
    GzReadRunPf.dinv g -> SysState.sys_wf (ZHooksS.gs_sys gh) -> Z.of_nat (length acc) <= had -> had < 2 ^ 32 ->
    Forall (fun c => 0 <= c < 256) acc ->
    GzReadM.gz_decomp_loop StrError.strerror_m err hk n had ret acc g gh = Prog.MRet (r, gh') ->
    Forall (fun c => 0 <= c < 256) (snd (fst r)) /\ kf (snd r) = kf g.
  Proof.
    induction n as [|n IH]; intros g gh had ret acc r gh' D W HA HH BA H; cbn [GzReadM.gz_decomp_loop] in H.
    { apply GzReadCP0.sret_mret in H as (-> & ->). split; [exact BA | reflexivity]. }
    destruct (GzReadFuelSPf.runLd_ex _ _ _ _ _ _ gh (GzReadRunPf.refill_run garb g (gz_blks g) D (Permutation_refl _)) W)
      as ([rc g1] & gh1 & E1 & W1 & K1 & RF).
    rewrite (GzReadFuelSPf.sbind_ret _ _ gh _ _ E1) in H. cbv beta iota in H.
    destruct RF as (D1 & _).
    assert (KF1 : kf g1 = kf g).
    { cbv beta in E1. destruct (gz_avail_in g =? 0).
      - exact (avail_kf _ _ _ _ E1).
      - apply GzReadCP0.sret_mret in E1 as (E1 & _). injection E1 as _ <-. reflexivity. }
    destruct (rc =? -1) eqn:RC.
    { apply GzReadCP0.sret_mret in H as (-> & ->). cbn [fst snd]. split; [exact BA | exact KF1]. }
    apply Z.eqb_neq in RC.
    destruct (gz_avail_in g1 =? 0) eqn:A1.
    { apply GzReadCP0.sbind_mret in H as (g2 & gh2 & E2 & H). apply GzReadCP0.sret_mret in H as (-> & ->).
      cbn [fst snd]. split; [exact BA|].
      destruct (gz_again g1 =? 0).
      - rewrite (error_h_kf _ _ _ _ _ _ E2). exact KF1.
      - apply GzReadCP0.sret_mret in E2 as (-> & _). exact KF1. }
    apply Z.eqb_neq in A1.
    destruct (gz_strm g1) as [| |z st] eqn:HS.
    1, 2: (apply GzReadCP0.sret_mret in H as (-> & ->); cbn [fst snd]; split; [exact BA | exact KF1]).
    set (zc := ZIface.mkZCall (GzReadM.gz_in_bytes g1) (had - Z.of_nat (length acc)) z) in H.
    destruct (GzReadFuelSPf.turn_zc g1 z st (had - Z.of_nat (length acc)) D1 HS A1 ltac:(lia)) as (ZC & LEN' & LEN & C4 & UI).
    destruct (GzReadFuelSPf.runLd_ex _ _ _ _ _ _ gh1
                (GzReadRunPf.gz_runLd_hm garb st zc ZIface.Z_NO_FLUSH GzHeader.gz_header_zero K1
                   (GzReadFuelSPf.dinv_fuel_wbits g1 z st D1 HS)) W1)
      as ([[st' zr] hd'] & gh2 & E2 & W2 & _).
    rewrite (GzReadFuelSPf.sbind_ret _ _ gh1 _ _ E2) in H. cbv beta iota zeta in H.
    pose proof (GzReadCarPf.hm_res _ _ _ _ _ _ _ _ _ _ _ C4 LEN' ZC E2) as RES.
    destruct RES as (_ & _ & _ & _ & _ & _ & _ & BY). cbn [fst snd] in BY.
    assert (BA2 : Forall (fun c => 0 <= c < 256) (acc ++ ZIface.zr_output zr)) by (apply Forall_app; split; [exact BA | exact BY]).
    set (q := match gz_next_in g1 with GpBuf q => q | GpAt _ => 0 end) in H.
    set (g2c := gz_set_strm (GzInf (ZIface.zr_strm zr) st')
                  (gz_set_avail_in (gz_avail_in g1 - ZIface.zr_consumed zr) (gz_set_next_in (GpBuf (q + ZIface.zr_consumed zr)) g1))) in H.
    set (b0 := 0 <? Z.of_nat (length (acc ++ ZIface.zr_output zr))) in H.
    set (g2 := if b0 then gz_set_junk 0 g2c else g2c) in H.
    assert (KJ : forall b : bool, kf (if b then gz_set_junk 0 g2c else g2c) = kf g1) by (intros []; reflexivity).
    pose proof (KJ b0) as KF2. fold g2 in KF2. rewrite KF1 in KF2.
     
    assert (ERR : forall e m rr,
              ZIface.sbind (GzErrorS.gz_error_h hk g2 e m) (fun g3 => ZIface.sret (rr, acc ++ ZIface.zr_output zr, g3)) gh2
              = Prog.MRet (r, gh') -> Forall (fun c => 0 <= c < 256) (snd (fst r)) /\ kf (snd r) = kf g).
    { intros e m rr E3. apply GzReadCP0.sbind_mret in E3 as (g3 & gh3 & E3 & E4).
      apply GzReadCP0.sret_mret in E4 as (-> & ->). cbn [fst snd]. split; [exact BA2|].
      rewrite (error_h_kf _ _ _ _ _ _ E3). exact KF2. }
    destruct ((ZIface.zr_rc zr =? ZIface.Z_STREAM_ERROR) || (ZIface.zr_rc zr =? ZIface.Z_NEED_DICT)) eqn:C1.
    { exact (ERR _ _ _ H). }
    destruct (ZIface.zr_rc zr =? ZIface.Z_MEM_ERROR) eqn:C2.
    { exact (ERR _ _ _ H). }
    destruct (ZIface.zr_rc zr =? ZIface.Z_DATA_ERROR) eqn:C3.
    { destruct (gz_junk g2 =? 1).
      - apply GzReadCP0.sret_mret in H as (-> & ->). cbn [fst snd]. split; [exact BA2|]. rewrite <- KF2. reflexivity.
      - exact (ERR _ _ _ H). }
    destruct ((had - Z.of_nat (length (acc ++ ZIface.zr_output zr)) =? 0) || (ZIface.zr_rc zr =? ZIface.Z_STREAM_END)) eqn:C4'.
    { apply GzReadCP0.sret_mret in H as (-> & ->). cbn [fst snd]. split; [exact BA2 | exact KF2]. }
    apply orb_false_iff in C1 as (C1a & C1b). apply orb_false_iff in C4' as (C4a & C4b).
    apply Z.eqb_neq in C1a, C1b, C2, C3, C4a, C4b.
    pose proof (GzReadTurnPf.decomp_turn garb g (gz_blks g) gh had acc rc g1 gh1 z st st' zr hd' gh2
                  D (Permutation_refl _) W HA HH E1 RC A1 HS E2 C1a C1b C2 C3 C4b C4a) as T.
    cbv zeta in T. destruct T as (_ & D2 & HA2 & W2').
    destruct (IH g2 gh2 had _ _ r gh' D2 W2' HA2 HH BA2 H) as (B3 & K3).
    split; [exact B3 | rewrite K3; exact KF2].
  Qed.
End XF.

 
Lemma dtail_out_kf : forall ret bytes g1 a gh gh',
  GzDcL0.dtail GzReadM.GzToOut (ret, bytes, g1) gh = Prog.MRet (a, gh') ->
  snd (fst a) = bytes /\ gz_pos (snd a) = gz_pos g1 /\ gz_skip (snd a) = gz_skip g1 /\ gz_size (snd a) = gz_size g1
  /\ (forall bo oo, gz_out g1 = Some (bo, oo) -> gz_out (snd a) = Some (bo, GzReadM.write_at oo 0 bytes)).
Proof.
  intros ret bytes g1 a gh gh' H. unfold GzDcL0.dtail in H. cbv beta iota zeta in H.
  destruct (gz_out g1) as [[bo1 oo1]|] eqn:EO;
    (destruct (ret =? ZIface.Z_STREAM_END); apply GzReadCP0.sret_mret in H as (-> & _));
    (split; [reflexivity|]); (split; [reflexivity|]); (split; [reflexivity|]); (split; [reflexivity|]);
    intros bo oo E; first [injection E as <- <-; reflexivity | discriminate E].
Qed.

 
Theorem decomp_out_xf : forall (g : gzst) (d : DS) (f : nat) a1 gh,
  GzReadM.gz_rhinv g -> GzReadRun.gz_msgok g -> GzReadRun.gz_rdW g -> gz_how g = GZIP ->
  SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  GzReadFuel.rd_decomp StrError.strerror_m f (ZHooksS.hooksS ZHooksD.G0) g GzReadM.GzToOut (2 * gz_size g) (ZHooksS.gs0 d)
    = Prog.MRet (a1, gh) ->
  Forall (fun c => 0 <= c < 256) (snd (fst a1))
  /\ (gz_pos (snd a1) = gz_pos g /\ gz_skip (snd a1) = gz_skip g)
  /\ gz_size (snd a1) = gz_size g
  /\ (forall bo oo, gz_out g = Some (bo, oo) -> exists oo', gz_out (snd a1) = Some (bo, oo'))
  /\ Z.of_nat (length (snd (fst a1))) <= 2 * gz_size g.
Proof.
  intros g d f a1 gh RH MO RW HG W RUN.
  pose proof (GzReadTurnPf.dinv_entry g RH MO RW HG) as D.
  pose proof (GzReadFuelSPf.size_bound g RH) as SB. unfold GzReadM.GZ_RD_BUF_MAX in SB.
  rewrite GzDcL0.ddecomp_eq in RUN.
  apply GzReadCP0.sbind_mret in RUN as ([[ret bytes] g1] & gh1 & E1 & RUN).
  destruct (dl_xf ZHooksD.G0 f g (ZHooksS.gs0 d) (2 * gz_size g) ZIface.Z_OK [] _ gh1 D W ltac:(cbn; lia) ltac:(lia)
              (Forall_nil _) E1) as (BY & KF).
  pose proof (GzReadFuelSPf.dl_len ZHooksD.G0 f g (ZHooksS.gs0 d) (2 * gz_size g) ZIface.Z_OK [] _ gh1 D W
                ltac:(cbn; lia) ltac:(lia) E1) as LEN.
  cbn [fst snd] in BY, KF, LEN.
  destruct (kf_eq g g1 KF) as (P1 & S1 & Z1 & O1).
  destruct (dtail_out_kf ret bytes g1 a1 gh1 gh RUN) as (B2 & P2 & S2 & Z2 & O2).
  rewrite B2.
  split; [exact BY|]. split; [split; congruence|]. split; [congruence|].
  split; [| exact LEN].
  intros bo oo E. rewrite <- O1 in E. exists (GzReadM.write_at oo 0 bytes). exact (O2 bo oo E).
Qed.
