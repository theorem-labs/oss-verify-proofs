(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem RunConst FP Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzStateS GzWrite_m GzErrorS GzRunFacts
  GzWriteRun StrError GzWokC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS DPSImg GzWriteS GzOpenS TrampSysStmt TrampSysStmtS
  StrErrorStmt GzCallP GzStateP GzDpostSeqP ZliftSKitP GzDeflCallS GzBmapLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzWalkKitP GzCompWalkP gz_comp_proofP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
Import ListNotations.
Open Scope Z_scope.

Module GW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteS.
Module GO := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzOpenS.
Module TS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.
Module SE := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.StrErrorStmt.
Module AP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.
Module DI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.
Module GC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallP.
Module GSP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.
Module GS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.
Module WM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWrite_m.
Module WR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWriteRun.
Module WC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWokC.
Module ZH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.
Module ZK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ZliftSKitP.
Module KIT := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzWalkKitP.
Module CW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzCompWalkP.
Module G := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.
Module FR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.
Module LM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
Local Notation wz z := (Z_to_bv 64 z).

 
Lemma g1_normAt : forall g ext a k v, GS.gz_next_in g = GS.GpAt a ->
  GS.gz_set_again v (fst (WM.in_adv (GS.gz_set_again 0 g) ext k))
  = GS.gz_set_avail_in (GS.gz_avail_in g - k) (GS.gz_set_next_in (GS.GpAt (a + k)) (GS.gz_set_again v g))
  /\ fst (WM.in_adv (GS.gz_set_again 0 g) ext k)
  = GS.gz_set_avail_in (GS.gz_avail_in g - k) (GS.gz_set_next_in (GS.GpAt (a + k)) (GS.gz_set_again 0 g)).
Proof. intros g ext a k v E. destruct g. cbn in E |- *. subst gz_next_in. split; reflexivity. Qed.

 
Lemma wokc_setAt : forall g n a' v, WC.gz_wokc g -> GS.gz_size g <> 0 -> (v = 0 \/ v = 1) ->
  WC.gz_wokc (GS.gz_set_avail_in n (GS.gz_set_next_in (GS.GpAt a') (GS.gz_set_again v g))).
Proof.
  intros g n a' v W SZ V. unfold WC.gz_wokc in *.
  destruct g. cbn in *.
  destruct W as (HM & HW & HW2 & HD & HS & HA & HR & HF & H0 & H1).
  refine (conj HM (conj HW (conj HW2 (conj HD (conj HS (conj V (conj HR (conj HF (conj (fun Hs => False_ind _ (SZ Hs)) _))))))))).
  intros _. destruct (H1 SZ) as (HSZ & HIN & HP & HDR & HDF).
  split; [exact HSZ|]. split; [exact HIN|]. split; [| split; [exact HDR| exact HDF]].
  left. exists a'. reflexivity.
Qed.

 
Lemma wokc_dir_stepAt : forall g a k v, WC.gz_wokc g -> GS.gz_size g <> 0 -> (v = 0 \/ v = 1) ->
  WC.gz_wokc (GS.gz_set_avail_in (GS.gz_avail_in g - k) (GS.gz_set_next_in (GS.GpAt (a + k)) (GS.gz_set_again v g))).
Proof. intros g a k v W SZ V. exact (wokc_setAt g _ (a + k) v W SZ V). Qed.

 
Lemma wokc_dirdoneAt : forall g a, WC.gz_wokc g -> GS.gz_size g <> 0 ->
  WC.gz_wokc (GS.gz_set_avail_in 0 (GS.gz_set_next_in (GS.GpAt (a + GS.gz_avail_in g)) (GS.gz_set_again 0 g))).
Proof. intros g a W SZ. exact (wokc_setAt g 0 (a + GS.gz_avail_in g) 0 W SZ (or_introl eq_refl)). Qed.

 
Lemma wokw_noAt : forall g a, WR.gz_wokw g -> GS.gz_size g <> 0 -> GS.gz_next_in g = GS.GpAt a -> GS.gz_avail_in g = 0.
Proof.
  intros g a (W & _) SZ NI.
  destruct W as (M & W1 & W2 & DR & SK & AG & RS & FN & S0 & SN).
  destruct (SN SZ) as (_ & _ & NIC & _).
  destruct NIC as [(A0 & _)|(q & Hq & _)]; [exact A0| rewrite NI in Hq; discriminate Hq].
Qed.

Lemma forall_firstn_at {A : Type} (P : A -> Prop) : forall (n : nat) (l : list A), Forall P l -> Forall P (firstn n l).
Proof.
  induction n as [|n IH]; intros l H; [constructor|].
  destruct l as [|x l]; [constructor|].
  inversion H as [|y l' Hx Hl]; subst. cbn. constructor; [exact Hx| exact (IH l Hl)].
Qed.

 
Lemma comp_srcAt : forall (segs : list Segment) (m : mem) (g : GS.gzst) (ext : list Z) (a : Z),
  GS.gz_next_in g = GS.GpAt a -> 0 <= GS.gz_avail_in g -> GS.gz_avail_in g <= Z.of_nat (length ext) ->
  WM.byte_list ext -> LM.bytes_at segs m a (GSP.zbytes ext) ->
  LM.bytes_at segs m a (map (Z_to_bv 8) (WM.in_src g ext))
  /\ length (WM.in_src g ext) = Z.to_nat (GS.gz_avail_in g)
  /\ Forall (fun b => 0 <= b < 256) (WM.in_src g ext).
Proof.
  intros segs m g ext a NI A0 AL BL BA.
  assert (SRC : WM.in_src g ext = firstn (Z.to_nat (GS.gz_avail_in g)) ext)
    by (unfold WM.in_src, WM.zfirst; rewrite NI; reflexivity).
  rewrite SRC. split; [| split].
  - pose proof (firstn_skipn (Z.to_nat (GS.gz_avail_in g)) ext) as E.
    unfold GSP.zbytes in BA. rewrite <- E, map_app in BA.
    exact (proj1 (proj1 (LM.bytes_at_app segs m a _ _) BA)).
  - rewrite length_firstn. lia.
  - exact (forall_firstn_at _ _ _ BL).
Qed.

 
Lemma comp_at_apart : forall (X : Z -> Prop) (p a n : Z),
  (forall x, p <= x < p + 248 -> X x) -> (forall x, a <= x < a + n -> ~ X x) -> 0 < n ->
  a + n <= p \/ p + 248 <= a.
Proof.
  intros X p a n HX HA HN.
  destruct (Z_le_gt_dec (a + n) p) as [H|H]; [left; exact H|].
  destruct (Z_le_gt_dec (p + 248) a) as [H'|H']; [right; exact H'|].
  exfalso. apply (HA (Z.max a p)); [lia|]. apply HX. lia.
Qed.

Section GzCompDirAtP.
  Context {rc : runConstT}.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.

  #[local] Notation Lof d LBL := (bmapS (DState.d_blocks d) LBL).

  

  Lemma comp_gzrep_dirAt : forall (m m' : mem) (L : N -> option block) (p a k v X136 : Z) (n : GS.gzptr) (g : GS.gzst),
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m L p g -> FR.wmono DI.psegsS m m' ->
    GS.gz_strm g = GS.GzNoStrm -> GS.gz_out g = None ->
    GS.gz_next_in g = GS.GpAt a -> n = GS.GpAt (a + k) -> 0 <= k <= GS.gz_avail_in g -> GS.gz_s32 v ->
    (GS.gz_avail_in g - k <> 0 -> X136 = a + k) ->
    (forall x, GSP.gzfp L p g x -> ~ (p + 76 <= x < p + 80) -> ~ (p + 136 <= x < p + 148) -> m' (wa x) = m (wa x)) ->
    rw_cells DI.psegsS m' (p + 76) [C4 (wz v)] -> rw_cells DI.psegsS m' (p + 136) [C8 (wz X136)] ->
    rw_cells DI.psegsS m' (p + 144) [C4 (wz (GS.gz_avail_in g - k))] ->
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m' L p
      (GS.gz_set_avail_in (GS.gz_avail_in g - k) (GS.gz_set_next_in n (GS.gz_set_again v g))).
  Proof.
    intros m m' L p a k v X136 n g REP WM SN ON NIA NE KR HV HX AG C76 C136 C144. subst n.
    destruct REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & APT).
    assert (AGS : forall x, p <= x < p + 248 -> ~ (p + 76 <= x < p + 80) -> ~ (p + 136 <= x < p + 148) ->
                    m' (wa x) = m (wa x)) by (intros x Hx; apply AG; left; exact Hx).
    assert (AGO : forall b k0 x, In b (GSP.gz_owned g) -> L b = Some k0 -> blk_addr k0 <= x < blk_addr k0 + blk_size k0 ->
                    m' (wa x) = m (wa x)).
    { intros b k0 x Hb Hk Hx. pose proof (APT b k0 Hb Hk) as Hap.
      apply AG; [| clear - Hx Hap; lia| clear - Hx Hap; lia].
      right. exists b, k0. split; [| split; [exact (GSP.owned_not_self _ _ _ _ APT BS Hb)| split; [exact Hk| exact Hx]]].
      unfold GSP.gz_owned in Hb. destruct (GS.gz_blks g); [destruct Hb| right; exact Hb]. }
    destruct RS as (Hpb & Hpc & Hmsg & Hbuf & Hs).
    set (g' := GS.gz_set_avail_in (GS.gz_avail_in g - k) (GS.gz_set_next_in (GS.GpAt (a + k)) (GS.gz_set_again v g))).
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, X136, no, ao, pad1, pad2, zr1, zr2.
    split; [exact BS|]. split.
    { match type of CL with rw_cells _ _ _ ?cs => set (cs0 := cs) in CL end.
      assert (E1 : cs0 = firstn 14 cs0 ++ nth 14 cs0 (CB 0 []) :: firstn 11 (skipn 15 cs0) ++ nth 26 cs0 (CB 0 [])
                         :: nth 27 cs0 (CB 0 []) :: skipn 28 cs0) by reflexivity.
      rewrite E1 in CL.
      assert (CX : GSP.c8 (if GS.gz_avail_in g' =? 0 then X136 else GSP.gz_ptr_val ia (GS.gz_next_in g')) = C8 (wz X136)).
      { unfold g'. cbn [GS.gz_avail_in GS.gz_next_in GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again GSP.c8].
        destruct (Z.eqb_spec (GS.gz_avail_in g - k) 0) as [Z0|Z0]; [reflexivity|].
        cbn [GSP.gz_ptr_val]. rewrite (HX Z0). reflexivity. }
      match goal with |- rw_cells _ _ _ ?cs =>
        replace cs with (firstn 14 cs0 ++ C4 (wz v) :: firstn 11 (skipn 15 cs0)
                         ++ GSP.c8 (if GS.gz_avail_in g' =? 0 then X136 else GSP.gz_ptr_val ia (GS.gz_next_in g'))
                         :: C4 (wz (GS.gz_avail_in g - k)) :: skipn 28 cs0) by reflexivity end.
      rewrite CX.
      apply (G.cells_upd3 DI.psegsS m m' p 76 136 148 _ _ _ _ _ _ (C4 (wz v)) (C8 (wz X136)) (C4 (wz (GS.gz_avail_in g - k)))
               CL WM eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
      - intros x Hx. apply AGS; clear - Hx; lia.
      - intros x Hx. change (Z.of_nat (csize (nth 14 cs0 (CB 0 [])))) with 4 in Hx. apply AGS; clear - Hx; lia.
      - intros x Hx. change (Z.of_nat (cells_size (skipn 28 cs0))) with 100 in Hx. apply AGS; clear - Hx; lia.
      - exact C76.
      - exact C136.
      - change (Z.of_nat (csize (nth 26 cs0 (CB 0 [])))) with 8. replace (p + 136 + 8) with (p + 144) by lia. exact C144. }
    subst g'.
    split; [exact LP1|]. split; [exact LP2|]. split; [exact LZ1|]. split; [exact LZ2|].
    split; [exact (G.ranges_dir g (GS.GpAt (a + k)) v (GS.gz_avail_in g - k) HV ltac:(clear - KR; lia) RG)|].
    split.
    { split; [exact Hpb|]. split.
      { destruct Hpb as (k0 & Hk & HA & Hn). apply (GSP.rw_cells_agree DI.psegsS m m' pa _ Hpc WM).
        intros x Hx. cbn [cells_size csize] in Hx. apply (AGO _ k0 x (GSP.in_owned_path g) Hk). lia. }
      split.
      { unfold GSP.msg_ok in *. cbn [GS.gz_msg GS.gz_err GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again].
        destruct (GS.gz_msg g) as [|mb ms] eqn:EM; [exact Hmsg|].
        destruct Hmsg as (HE & HB & HC). split; [exact HE|]. split; [exact HB|].
        destruct HB as (k0 & Hk & HA & Hn). apply (GSP.rw_cells_agree DI.psegsS m m' ma _ HC WM).
        intros x Hx. cbn [cells_size csize] in Hx. apply (AGO mb k0 x (GSP.in_owned_msg g mb ms EM) Hk). lia. }
      split.
      { intros HB. destruct (Hbuf HB) as (BI & BO).
        assert (IL : GS.gz_in_live (GS.gz_set_avail_in (GS.gz_avail_in g - k) (GS.gz_set_next_in (GS.GpAt (a + k))
                                      (GS.gz_set_again v g))) = (0, 0)) by reflexivity.
        rewrite IL. cbn [fst snd]. split.
        - apply (GSP.buf_ok_agree DI.psegsS m m' L _ ia 0 0 (GSP.buf_ok_empty DI.psegsS m L _ ia _ _ BI) WM).
          intros b s k0 x Eo Hk Hx. exact (AGO b k0 x (GSP.in_owned_in g b s Eo) Hk Hx).
        - cbn [GS.gz_out GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again]. rewrite ON. exact I. }
      unfold GSP.gz_strm_ok. cbn [GS.gz_strm GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again]. rewrite SN.
      exact I. }
    split; [exact BF|]. split; [exact MD| exact APT].
  Qed.

  Hypothesis GZ_RHEAP_BELOW : @GC.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis FDH : GSP.GZ_DEFREP_HEAP_FRAME DI.psegsS gz_defrep.
  Hypothesis FIH : GSP.GZ_INFREP_HEAP_FRAME DI.psegsS gz_infrep.
  Hypothesis GZ_RHEAP_FRAME : @GC.GZ_RHEAP_FRAME rc DI.psegsS RHEAP.
  Hypothesis GZ_RAUXV_FRAME : @GC.GZ_RAUXV_FRAME rc DI.psegsS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GC.GZ_SCHED_FRAME DI.psegsS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GC.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_RPRES_STK : @GC.GZ_RPRES_STK rc DI.psegsS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis BMAP_IN : GC.BMAP_IN bmapS.
  Hypothesis GZ_PRELRO_FRAME : @GC.GZ_PRELRO_FRAME rc DI.psegsS prelro0S.
  Hypothesis TLSB0 : @GC.GZ_TLS_BELOW rc RATPS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_RPRES_CLIENT : GC.GZ_RPRES_CLIENT DI.psegsS rpresS rclientS.
  Hypothesis GZ_RCLIENT_ABOVE : GC.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis GZ_PRELRO_RPRES : GC.GZ_PRELRO_RPRES SYS_B RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_TLS_CLIENT : GC.GZ_TLS_CLIENT SYS_B sched_fp RATPS rclientS.
  Hypothesis GZ_RPRES_BLK : GC.GZ_RPRES_BLK DI.psegsS rpresS.
  Hypothesis GZ_HEAP_APART_XSYS : GC.GZ_HEAP_APART_XSYS SYS_B RHEAP sched_fp RATPS.
  Hypothesis GZ_RHEAP_DISJ : @GC.GZ_RHEAP_DISJ RHEAP.
  Hypothesis GZ_RHEAP_TLS0 : GC.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis GZ_RHEAP_TSYS : GC.GZ_RHEAP_TSYS DI.psegsS SYS_B RHEAP RATPS.
  Hypothesis GZ_RAUXV_TSYS : GC.GZ_RAUXV_TSYS DI.psegsS SYS_B RHEAP rauxv_okS RATPS.
  Hypothesis GZ_RPRES_X : @GC.GZ_RPRES_X rc DI.psegsS rpresS.
  Hypothesis GZ_SCHED_APART_TSYS : GC.GZ_SCHED_APART_TSYS SYS_B sched_fp RATPS.
  Hypothesis GZ_SCHED_DSTATE : GC.GZ_SCHED_DSTATE sched_rep.
  Hypothesis GZ_TSYS_BELOW : @GC.GZ_TSYS_BELOW rc SYS_B RATPS.
  Hypothesis GZ_RHEAP_POS : GC.GZ_RHEAP_POS RHEAP.
  Hypothesis H_WRITE : TS.tramp_sys_write_stmt DI.psegsS SYS_B AP.f_tramp_sys_write.
  Hypothesis H_STRERR : SE.strerror_stmt.

  #[local] Abbreviation cpre := (@GC.gz_call_pre rc DI.psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).
  #[local] Abbreviation cpost := (GC.gz_call_post DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).

  Variables CD CT : Z.
  Hypothesis CD_GE : 16480 <= CD.
  Hypothesis CT_GE : 1 <= CT.

  Variable str_out : Z -> Z -> Prop.
  Variable GZERROR_STACK_S : Z.
  Hypothesis GZERR_DEPTH : 0 <= GZERROR_STACK_S /\ GZERROR_STACK_S + 96 <= CD.
  Hypothesis GZ_STR_OUT_RO : forall a n, 0 <= n ->
    (forall x, a <= x < a + n -> LM.ro_addr DI.psegsS (Z_to_bv 64 x) = true) -> str_out a n.
  Hypothesis GZ_RHEAP_NOT_RO : forall (st : PState) (LB : list block) (m : mem) (a : Z),
    RHEAP st LB m -> GC.gz_in_blks LB a -> LM.ro_addr DI.psegsS (Z_to_bv 64 a) = false.
  Hypothesis GZ_BMAP_KEEP : GC.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis GZ_BMAP_LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Hypothesis GZ_RHEAP_NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis H_ERR : @GO.gz_error_spec_s_stmtD rc DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
    str_out RATPS prelro0S rclientS AP.f_gz_error bmapS gz_defrep gz_infrep GZERROR_STACK_S.
  Hypothesis GZ_RCLIENT_IMG : forall (LB : list block) (sp a : Z), rclientS LB sp a ->
    sp <= a \/ (AP.img_lo < a < AP.img_hi) \/ GC.gz_in_blks LB a.

   
  Local Notation CPOST5 := (G.comp_c_post5 SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS gz_defrep gz_infrep).
  Local Notation FIELDS := (G.comp_fields gz_defrep gz_infrep).
  Local Notation GZFP_BELOW_R := (@G.comp_gzfp_below_r rc RHEAP gz_defrep gz_infrep GZ_RHEAP_BELOW).
  Local Notation GZFP_LISTED_R := (G.comp_gzfp_listed_r gz_defrep gz_infrep).
  Local Notation FRAMEKEEP := (@G.comp_frame_keep rc).
  Local Notation CLIENTRUN := (@G.comp_client_run rc RHEAP rclientS GZ_RHEAP_BELOW GZ_RCLIENT_IMG).
  Local Notation DIRDONE := (G.comp_gzrep_dirdone gz_defrep gz_infrep).
  Local Notation NOTIN_STATE := (G.comp_notin_state gz_defrep gz_infrep).
  Local Notation XOWN_FP := (G.comp_xown_fp gz_defrep gz_infrep).
  Local Notation ERR_RES := (G.comp_err_res bmapS gz_defrep gz_infrep).
  Local Notation ERR_MSG := (G.comp_err_msg SYS_B RHEAP sched_fp rclientS gz_defrep gz_infrep str_out GZ_STR_OUT_RO GZ_RHEAP_NOT_RO).
  Local Notation DLOOP := (@G.comp_dloop rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
    GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK GZ_RPRES_WEAKEN GZ_PRELRO_FRAME TLSB0
    GZ_RPRES_TRANS GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_RPRES_BLK GZ_HEAP_APART_XSYS
    GZ_RHEAP_TLS0 GZ_RHEAP_TSYS GZ_RAUXV_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW H_WRITE CD CT CD_GE CT_GE).
  Local Notation WERR_PRE := (@G.comp_werr_pre rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
    GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_TRANS GZ_RPRES_CLIENT
    GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_HEAP_APART_XSYS GZ_RHEAP_TLS0 GZ_RHEAP_TSYS GZ_RAUXV_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS
    GZ_SCHED_DSTATE GZ_TSYS_BELOW H_STRERR CD CT CD_GE CT_GE).
  Local Notation ERR_TAIL := (@G.comp_err_tail rc SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S
    rclientS gz_defrep gz_infrep GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
    GZ_RPRES_WEAKEN GZ_PRELRO_FRAME TLSB0 GZ_RPRES_TRANS GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT
    GZ_RPRES_BLK GZ_HEAP_APART_XSYS GZ_RHEAP_DISJ GZ_RHEAP_TLS0 CD CT CD_GE CT_GE str_out GZERROR_STACK_S GZERR_DEPTH GZ_BMAP_KEEP
    GZ_BMAP_LOOKUP GZ_RHEAP_NODUP H_ERR).

  

  Lemma comp_body_dirAtOK :
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m m1 : mem) (j : list byte) (st : PState) (d : DS) (LB LBL : list block)
           (p : Z) (g : GS.gzst) (flush : Z) (ext : list Z) (lo B a : Z) (gf : GS.gzst) (ef : list Z) (gh' : ZH.zgS),
      GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre CD CT m st d LB LBL ra sp tp fc lo B ->
      GS.gz_size g <> 0 -> GS.gz_direct g <> 0 -> GS.gz_avail_in g <> 0 -> GS.gz_next_in g = GS.GpAt a ->
      0 < a -> bytes_at DI.psegsS m a (GSP.zbytes ext) -> WM.byte_list ext ->
      GS.gz_avail_in g <= Z.of_nat (length ext) -> GS.gz_avail_in g < 2^31 -> a + GS.gz_avail_in g < 2^63 ->
      GC.gz_str_kept SYS_B sched_fp rclientS LB sp tp a (Z.of_nat (length ext)) ->
      (forall x, a <= x < a + Z.of_nat (length ext) -> ~ GSP.gzfp (Lof d LBL) p g x) ->
      WM.wr_direct (ZH.hooksS ZHooksD.G0) (S (Z.to_nat (GS.gz_avail_in g))) g ext (G.ghost_of d)
        = Prog.MRet ((true, gf, ef), gh') ->
      FR.munch [(bv_unsigned sp + -96, bv_unsigned sp)] m m1 -> FR.wmono DI.psegsS m m1 -> mem_inv DI.psegsS m1 ->
      stk DI.psegsS m1 lo (bv_unsigned sp + -96) ->
      rw_cells DI.psegsS m1 (bv_unsigned sp + -96)
        [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
      implM DI.psegsS (GW.gz_comp_z g ext flush d) st
        (CPOST5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR rx (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz flush) a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6
                 r7 r8 r9 s10 s11 t3 t4 t5 t6)
            F (wz CW.COMP_50) fc None m1 (seg_rom DI.psegsS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9
           t3 t4 t5 t6 F fc m m1 j st d LB LBL p g flush ext lo B a gf ef gh' WH PRE SZ DR AVN NIA
           APOS BAx BLx ALx A31 A63 SKx OFx WD MU1 WM1 MI1 ST1 FR1.
    destruct (G.wr_direct_mret (S (Z.to_nat (GS.gz_avail_in g))) g ext (G.ghost_of d)) as (ok2 & g2 & e2 & gh2 & WD2 & LG).
    rewrite WD in WD2. injection WD2 as <- <- <- <-.
    unfold GW.gz_comp_z.
    eapply (KIT.gzk_zlift_nolog raw_malloc raw_free DI.psegsS _ ZHooksD.G0 _ d (0, gf, ef) gh').
    { unfold WM.gz_comp_x.
      destruct (Z.eqb_spec (GS.gz_size g) 0) as [E|_]; [contradiction|].
      cbn -[WM.wr_direct WM.gz_comp_tail ZH.hooksS ZH.gs0].
      destruct (Z.eqb_spec (GS.gz_direct g) 0) as [E|_]; [contradiction|].
      cbn -[WM.wr_direct WM.gz_comp_tail ZH.hooksS ZH.gs0].
      unfold ZIface.sbind. cbv beta. change (ZH.gs0 d) with (G.ghost_of d). rewrite WD. reflexivity. }
    { exact LG. }
     
    pose proof WH as (MD & REP & HV & (WK & NI) & HIN).
    destruct (FIELDS m _ p g REP) as (C40 & C64 & C144 & RG).
    pose proof WK as ((MDW & W2 & W8 & DIR & _ & _ & _ & _ & S0 & SN) & WX).
    destruct (SN SZ) as (SZW & (bi & bsi & GIN & LBI & BLI) & NIC & DR1C & _).
    assert (DR1 : GS.gz_direct g = 1) by (destruct DIR as [H|H]; [contradiction| exact H]).
    clear DIR.
    destruct (DR1C DR1) as (GON & GSN).
    destruct (NI SZ) as (b & s & k & Ein & Lk & C136).
    rewrite GIN in Ein. injection Ein as <- <-.
    rewrite NIA in C136. cbn [GSP.gz_ptr_val GSP.c8] in C136.
    pose proof REP as (pa & ma & iaw & oa & nx & stw & jk & hw & efw & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & BS & CL & _ & _ & _ & _ & _ & (Hpb & Hpc & Hmsg & Hbuf & Hs) & _ & _ & APT).
    pose proof (KIT.gzk_cells_nth DI.psegsS m p _ 5 CL ltac:(cbn; lia)) as C28.
    pose proof (KIT.gzk_cells_nth DI.psegsS m p _ 14 CL ltac:(cbn; lia)) as C76.
    cbn [GSP.gz_cells firstn nth cells_size csize GSP.c4 GSP.c8] in C28, C76. cbn [Nat.add] in C28, C76.
    pose proof PRE as ((HR & _ & _ & _ & HSPB & (SC & ST & LOD & MI & SAP & TPR) & _ & _ & HATOP & _) & (HTP & _)).
    pose proof (@ATOP_lo rc) as HA. pose proof (@ATOP_hi rc) as HAH.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (bv_unsigned_in_range _ tp) as TPRg. unfold bv_modulus in TPRg.
    apply (G.cd_lower _ _ _ CD_GE) in LOD.
    assert (PB : 0 <= p /\ p + 248 <= ATOP).
    { assert (H0 := GZFP_BELOW_R st m _ LB LBL p g p HR REP HIN ltac:(left; clear; lia)).
      assert (H1 := GZFP_BELOW_R st m _ LB LBL p g (p + 247) HR REP HIN ltac:(left; clear; lia)). clear - H0 H1. lia. }
     
    pose proof RG as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RAV & _).
    unfold GS.gz_u32 in RAV.
    assert (AV0 : 0 < GS.gz_avail_in g) by (clear - RAV AVN; lia).
    destruct (comp_srcAt DI.psegsS m g ext a NIA ltac:(clear - AV0; lia) ALx BLx BAx) as (BAm & LBS & BYT).
     
    assert (SK1 : forall x, a <= x < a + GS.gz_avail_in g -> rclientS LB (bv_unsigned sp) x /\ ~ GC.gz_xsys SYS_B sched_fp tp x)
      by (intros x Hx; apply SKx; clear - Hx ALx; lia).
    assert (POS : a + GS.gz_avail_in g <= lo \/ bv_unsigned sp <= a).
    { destruct (CLIENTRUN st (LB ++ LBL) LB m (bv_unsigned sp) a (GS.gz_avail_in g) HR
                  ltac:(intros k' Hk'; apply in_or_app; left; exact Hk') ltac:(intros x Hx; exact (proj1 (SK1 x Hx)))
                  AV0 ltac:(clear - LOD HATOP; lia)) as [H|H]; [right; exact H| left; clear - H HATOP; lia]. }
    assert (NIAP : a + GS.gz_avail_in g <= p \/ p + 248 <= a).
    { apply (comp_at_apart (GSP.gzfp (Lof d LBL) p g) p a (GS.gz_avail_in g)); [| | exact AV0].
      - intros x Hx. left. exact Hx.
      - intros x Hx. apply OFx. clear - Hx ALx; lia. }
     
    assert (KP := FRAMEKEEP m m1 (bv_unsigned sp) lo HATOP ltac:(clear - LOD; lia) MU1).
    assert (KPC : forall A cs, rw_cells DI.psegsS m A cs -> 0 <= A -> A + Z.of_nat (cells_size cs) <= ATOP ->
                    rw_cells DI.psegsS m1 A cs).
    { intros A cs C H0 H1. apply (GSP.rw_cells_agree DI.psegsS m m1 _ _ C WM1). intros x Hx. apply KP.
      clear - H0 H1 Hx. lia. }
    pose proof (KPC _ _ C64 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C64'.
    pose proof (KPC _ _ C144 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C144'.
    pose proof (KPC _ _ C136 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C136'.
    pose proof (KPC _ _ C28 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C28'.
    pose proof (KPC _ _ C76 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C76'.
    assert (CIN1 : bytes_at DI.psegsS m1 (G.in_addr 0 g) (map (Z_to_bv 8) (WM.in_src g ext))).
    { unfold G.in_addr. rewrite NIA. apply (G.bytes_at_agree DI.psegsS m m1 _ _ BAm). intros x Hx.
      rewrite length_map, LBS, Z2Nat.id in Hx by (clear - AV0; lia).
      apply (G.munch1_agree _ _ m m1 MU1); [clear - Hx APOS A63; lia|].
      clear - Hx POS LOD SPR; lia. }
    rewrite DR1 in C64'.
    apply G.evt_wz_tp.
    apply (CW.comp_dirA1 _ p 1 (GS.gz_avail_in g) (bv_unsigned tp) (wz a) m1 F fc);
      [clear - PB; lia| clear - PB HAH; lia| clear; lia| clear; lia|
       clear - AV0 A31; lia| exact AVN|
       clear - TPR TPRg; lia| exact C64'| exact C144'| exact C136'|].
    apply G.evt_unwz_tp.
    pose proof (KIT.gzk_inv_init DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                  GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
                  CD CT 96 m st d LB LBL ra sp tp fc lo B m1
                  ltac:(pose proof CD_GE; lia) PRE) as INIT.
    assert (STF1 : stk DI.psegsS m1 lo (bv_unsigned sp)).
    { pose proof (FR.stk_of_rw_cells DI.psegsS m1 _ _ FR1) as SK. cbn [cells_size csize] in SK.
      replace (bv_unsigned sp + -96 + Z.of_nat 96) with (bv_unsigned sp) in SK by lia.
      exact (FR.stk_merge DI.psegsS m1 lo (bv_unsigned sp + -96) (bv_unsigned sp) ST1 SK ltac:(lia)). }
    replace (bv_unsigned sp + -96) with (bv_unsigned sp - 96) in MU1 by lia.
    specialize (INIT MU1 WM1 MI1 STF1).
    replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) in MU1 by lia.
    set (X := GSP.gzfp (Lof d LBL) p g).
    assert (RP1 : cpost sp tp LB LBL X lo m st d m1 LBL fc B).
    { apply (KIT.gzk_cpost_weaken DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
               sp tp LB LBL (fun _ => False) X lo m st d m1 LBL fc B INIT). intros x []. }
    assert (XIN : forall x, X x -> GC.gz_in_blks (LB ++ LBL) x)
      by (intros x Hx; exact (GZFP_LISTED_R m _ LB LBL p g x REP HIN Hx)).
    assert (XSB : forall x, p <= x < p + 248 -> X x) by (intros x Hx; left; exact Hx).
    destruct RG as (_ & _ & _ & RFD & _).
    replace a with (G.in_addr 0 g) by (unfold G.in_addr; rewrite NIA; reflexivity).
    eapply (DLOOP (S (Z.to_nat (GS.gz_avail_in g))) _ ra sp gp tp fc m st d LB LBL lo B X p 0 (GS.gz_fd g)
              [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] F ext g m1 d
              (wz (GS.gz_again g)));
      [exact PRE| exact XIN| exact XSB| clear - PB; lia| clear - PB; lia| exact RFD| reflexivity| reflexivity|
       rewrite NIA; cbn; clear; lia| unfold G.in_addr; rewrite NIA; exact APOS| | | | clear - AV0 A31; lia|
       clear; lia| exact LBS| exact BYT| exact RP1|
       reflexivity| reflexivity| reflexivity| symmetry; exact (ZK.zexit_gs0 d)| exact FR1| exact ST1|
       unfold G.in_addr; rewrite NIA; exact C136'| exact C144'| exact C28'| exact C76'| exact CIN1| | ].
    -  
      intros x Hx. unfold G.in_addr in Hx. rewrite NIA in Hx. exact (proj2 (SK1 x Hx)).
    - unfold G.in_addr. rewrite NIA. exact POS.
    - unfold G.in_addr. rewrite NIA. exact NIAP.
    -  
      intros gh2 m3 d3 y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 EQ GH DKE3 RP3 DS3 DC3 DA3 FR3 ST3 MI3
             WMK3 C136f C144f C76f AG3.
      rewrite WD in EQ. injection EQ as EG EE EH.
      eapply (CW.comp_epi _ (bv_unsigned sp) lo j); [exact MI3| exact ST3| clear - LOD; lia| exact FR3|].
      intros STF. rewrite G.wz_unsigned.
      apply evt_done.
      assert (DD : ZK.zexit gh' d = d3) by (rewrite EH, GH; symmetry; exact DKE3).
      rewrite <- DD in RP3.
      rewrite EG, NIA. cbn [WM.ptr_add].
      replace (GS.gz_avail_in g - GS.gz_avail_in g) with 0 by ring.
      unfold G.in_addr in C136f. rewrite NIA in C136f.
      assert (WMm3 : FR.wmono DI.psegsS m m3) by exact (FR.wmono_trans DI.psegsS _ _ _ WM1 WMK3).
      assert (AGm : forall x, GSP.gzfp (Lof d LBL) p g x -> ~ (p + 76 <= x < p + 80) -> ~ (p + 136 <= x < p + 148) ->
                      m3 (wa x) = m (wa x)).
      { intros x Hx H76 H136.
        pose proof (GZFP_BELOW_R st m _ LB LBL p g x HR REP HIN Hx) as Hb.
        rewrite (AG3 x ltac:(clear - Hb HAH; lia) (XIN x Hx) H76 H136). exact (KP x Hb). }
      assert (REP3 : GSP.gzrep DI.psegsS gz_defrep gz_infrep m3 (Lof d LBL) p
                       (GS.gz_set_avail_in 0 (GS.gz_set_next_in (GS.GpAt (a + GS.gz_avail_in g)) (GS.gz_set_again 0 g))))
        by exact (DIRDONE m m3 (Lof d LBL) p (a + GS.gz_avail_in g) (GS.GpAt (a + GS.gz_avail_in g)) g REP WMm3 GSN GON AGm
                    C76f C136f C144f).
      assert (CELL : GS.gz_size (GS.gz_set_avail_in 0 (GS.gz_set_next_in (GS.GpAt (a + GS.gz_avail_in g))
                       (GS.gz_set_again 0 g))) <> 0 ->
                exists b s k0, GS.gz_in (GS.gz_set_avail_in 0 (GS.gz_set_next_in (GS.GpAt (a + GS.gz_avail_in g))
                                 (GS.gz_set_again 0 g))) = Some (b, s)
                  /\ Lof d LBL b = Some k0
                  /\ rw_cells DI.psegsS m3 (p + 136) [GSP.c8 (GSP.gz_ptr_val (blk_addr k0) (GS.gz_next_in
                       (GS.gz_set_avail_in 0 (GS.gz_set_next_in (GS.GpAt (a + GS.gz_avail_in g)) (GS.gz_set_again 0 g)))))]).
      { intros _. exists bi, bsi, k. split; [exact GIN|]. split; [exact Lk|].
        cbn [GSP.gz_ptr_val GSP.c8 GS.gz_next_in GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again]. exact C136f. }
      unfold G.comp_c_post5, GW.gz_w_post.
      do 14 eexists. exists F, fc, m3, LBL.
      split; [reflexivity|].
      split; [exact RP3|].
      split; [intros x e H; left; exact H|].
      split; [intros x e k0 H1 H2 H3; exact (BMAP_IN _ _ _ _ H3)|].
      split.
      { split; [exact MDW|]. split; [exact REP3|]. split; [exact HV|]. split; [| exact HIN].
        split; [split; [exact (wokc_dirdoneAt g a (proj1 WK) SZ)| exact WX]| exact CELL]. }
      split; [split; intros b0 s0' E0; exists s0'; split; [exact E0| reflexivity| exact E0| reflexivity]|].
      split.
      { intros (_ & _ & _ & (WKs & _) & _). exfalso. exact (AVN (wokw_noAt g a WKs SZ NIA)). }
      split; [cbn [GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again GS.gz_avail_in]; clear - AV0; lia|].
      split; [intros q2 E2 _; rewrite NIA in E2; discriminate E2|].
       
      intros b5 sv5 k5 x E5 L5 H5.
      assert (NP : ~ (p <= x < p + 248))
        by (intros Hp; exact (NOTIN_STATE m _ p g x REP Hp b5 sv5 k5 E5 L5 H5)).
      exact (AGm x (XOWN_FP m _ p g REP b5 k5 x (GSP.in_owned_in g b5 sv5 E5) L5 H5) ltac:(clear - NP; lia)
               ltac:(clear - NP; lia)).
    -  
      intros k0 r gh2 m2 d2 y1 y5 y6 y7 y11 y13 y14 y15 y16 y17 y28 y29 y30 y31 K0 EQ.
      rewrite WD in EQ. discriminate EQ.
  Qed.

  

  Lemma comp_body_dirAtErr :
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m m1 : mem) (j : list byte) (st : PState) (d : DS) (LB LBL : list block)
           (p : Z) (g : GS.gzst) (flush : Z) (ext : list Z) (lo B a : Z) (gf : GS.gzst) (ef : list Z) (gh' : ZH.zgS),
      GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre CD CT m st d LB LBL ra sp tp fc lo B ->
      GS.gz_size g <> 0 -> GS.gz_direct g <> 0 -> GS.gz_avail_in g <> 0 -> GS.gz_next_in g = GS.GpAt a ->
      0 < a -> bytes_at DI.psegsS m a (GSP.zbytes ext) -> WM.byte_list ext ->
      GS.gz_avail_in g <= Z.of_nat (length ext) -> GS.gz_avail_in g < 2^31 -> a + GS.gz_avail_in g < 2^63 ->
      GC.gz_str_kept SYS_B sched_fp rclientS LB sp tp a (Z.of_nat (length ext)) ->
      (forall x, a <= x < a + Z.of_nat (length ext) -> ~ GSP.gzfp (Lof d LBL) p g x) ->
      WM.wr_direct (ZH.hooksS ZHooksD.G0) (S (Z.to_nat (GS.gz_avail_in g))) g ext (G.ghost_of d)
        = Prog.MRet ((false, gf, ef), gh') ->
      FR.munch [(bv_unsigned sp + -96, bv_unsigned sp)] m m1 -> FR.wmono DI.psegsS m m1 -> mem_inv DI.psegsS m1 ->
      stk DI.psegsS m1 lo (bv_unsigned sp + -96) ->
      rw_cells DI.psegsS m1 (bv_unsigned sp + -96)
        [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
      implM DI.psegsS (GW.gz_comp_z g ext flush d) st
        (CPOST5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR rx (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz flush) a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6
                 r7 r8 r9 s10 s11 t3 t4 t5 t6)
            F (wz CW.COMP_50) fc None m1 (seg_rom DI.psegsS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9
           t3 t4 t5 t6 F fc m m1 j st d LB LBL p g flush ext lo B a gf ef gh' WH PRE SZ DR AVN NIA
           APOS BAx BLx ALx A31 A63 SKx OFx WD MU1 WM1 MI1 ST1 FR1.
    destruct (G.wr_direct_ghost _ _ _ _ _ _ _ _ WD) as (LG1 & SG1 & CG1 & ER1).
    specialize (ER1 eq_refl).
    destruct gh' as [tk1 sc1 cf1 sy1 er1 lg1]. cbn [ZH.gs_log ZH.gs_sched32 ZH.gs_cfg ZH.gs_errno G.ghost_of] in LG1, SG1, CG1, ER1.
    subst lg1 sc1 cf1.
    pose (GH1 := ZH.mkGS tk1 (DState.d_sched32 d) (DState.d_cfg d) sy1 er1 []).
    pose (G1 := if er1 =? WM.EAGAIN_W then GS.gz_set_again 1 gf else gf).
    pose (ME := fun (_ : unit) (hk : ZH.gzhooks ZH.zgS) =>
                  ZIface.sbind (GzErrorS.gz_error_h hk G1 WM.ZW_ERRNO (Some (StrError.strerror_m er1)))
                    (fun g2 => ZIface.sret (-1, g2, ef))).
    unfold GW.gz_comp_z.
    rewrite (G.zliftS_ext_gs0 _ (fun hk => ZIface.sbind ((fun _ _ => Prog.MRet (tt, GH1)) hk) (fun a => ME a hk)) d).
    2: { cbv beta. rewrite (G.comp_x_direrr g ext flush d gf ef _ SZ DR WD). reflexivity. }
    destruct (G.gz_error_ret_run G1 WM.ZW_ERRNO (Some (StrError.strerror_m er1)) (fun g2 => (-1, g2, ef)) GH1)
      as (a2' & gh2 & E2 & S2 & C2).
    destruct gh2 as [tk2 sc2 cf2 sy2 er2 lg2]. cbn [ZH.gs_sched32 ZH.gs_cfg] in S2, C2. unfold GH1 in S2, C2.
    cbn [ZH.gs_sched32 ZH.gs_cfg] in S2, C2. subst sc2 cf2.
    match goal with |- implM _ _ _ ?POST ?MS0 =>
      refine (ZK.zliftS_seq raw_malloc raw_free DI.psegsS _ _ ZHooksD.G0 (fun _ _ => Prog.MRet (tt, GH1)) ME d tt tk1 sy1
                er1 [] a2' tk2 sy2 er2 lg2 st
                (fun r s ms => implM DI.psegsS (ZH.zliftS raw_malloc raw_free ZHooksD.G0 (ME (fst r)) (snd r)) s POST ms)
                POST MS0 eq_refl _ _ (fun d1 s1 ms1 H => H))
    end.
    { intros l. exact (G.lfr_gz_error_ret G1 WM.ZW_ERRNO (Some (StrError.strerror_m er1)) (fun g2 => (-1, g2, ef)) _ _ _ E2 l). }
    eapply (KIT.gzk_zlift_nolog raw_malloc raw_free DI.psegsS _ ZHooksD.G0 _ d tt GH1); [reflexivity| reflexivity|].
     
    pose proof WH as (MD & REP & HV & (WK & NI) & HIN).
    destruct (FIELDS m _ p g REP) as (C40 & C64 & C144 & RG).
    pose proof WK as ((MDW & W2 & W8 & DIR & _ & _ & _ & _ & S0 & SN) & WX).
    destruct (SN SZ) as (SZW & (bi & bsi & GIN & LBI & BLI) & NIC & DR1C & _).
    assert (DR1 : GS.gz_direct g = 1) by (destruct DIR as [H|H]; [contradiction| exact H]).
    clear DIR.
    destruct (DR1C DR1) as (GON & GSN).
    destruct (NI SZ) as (b & s & k & Ein & Lk & C136).
    rewrite GIN in Ein. injection Ein as <- <-.
    rewrite NIA in C136. cbn [GSP.gz_ptr_val GSP.c8] in C136.
    pose proof REP as (pa & ma & iaw & oa & nx & stw & jk & hw & efw & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & BS & CL & _ & _ & _ & _ & _ & (Hpb & Hpc & Hmsg & Hbuf & Hs) & _ & _ & APT).
    pose proof (KIT.gzk_cells_nth DI.psegsS m p _ 5 CL ltac:(cbn; lia)) as C28.
    pose proof (KIT.gzk_cells_nth DI.psegsS m p _ 14 CL ltac:(cbn; lia)) as C76.
    cbn [GSP.gz_cells firstn nth cells_size csize GSP.c4 GSP.c8] in C28, C76. cbn [Nat.add] in C28, C76.
    pose proof PRE as ((HR & _ & _ & _ & HSPB & (SC & ST & LOD & MI & SAP & TPR) & _ & _ & HATOP & _) & (HTP & _)).
    pose proof (@ATOP_lo rc) as HA. pose proof (@ATOP_hi rc) as HAH.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (bv_unsigned_in_range _ tp) as TPRg. unfold bv_modulus in TPRg.
    apply (G.cd_lower _ _ _ CD_GE) in LOD.
    assert (PB : 0 <= p /\ p + 248 <= ATOP).
    { assert (H0 := GZFP_BELOW_R st m _ LB LBL p g p HR REP HIN ltac:(left; clear; lia)).
      assert (H1 := GZFP_BELOW_R st m _ LB LBL p g (p + 247) HR REP HIN ltac:(left; clear; lia)). clear - H0 H1. lia. }
    pose proof RG as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RAV & _).
    unfold GS.gz_u32 in RAV.
    assert (AV0 : 0 < GS.gz_avail_in g) by (clear - RAV AVN; lia).
    destruct (comp_srcAt DI.psegsS m g ext a NIA ltac:(clear - AV0; lia) ALx BLx BAx) as (BAm & LBS & BYT).
    assert (SK1 : forall x, a <= x < a + GS.gz_avail_in g -> rclientS LB (bv_unsigned sp) x /\ ~ GC.gz_xsys SYS_B sched_fp tp x)
      by (intros x Hx; apply SKx; clear - Hx ALx; lia).
    assert (POS : a + GS.gz_avail_in g <= lo \/ bv_unsigned sp <= a).
    { destruct (CLIENTRUN st (LB ++ LBL) LB m (bv_unsigned sp) a (GS.gz_avail_in g) HR
                  ltac:(intros k' Hk'; apply in_or_app; left; exact Hk') ltac:(intros x Hx; exact (proj1 (SK1 x Hx)))
                  AV0 ltac:(clear - LOD HATOP; lia)) as [H|H]; [right; exact H| left; clear - H HATOP; lia]. }
    assert (NIAP : a + GS.gz_avail_in g <= p \/ p + 248 <= a).
    { apply (comp_at_apart (GSP.gzfp (Lof d LBL) p g) p a (GS.gz_avail_in g)); [| | exact AV0].
      - intros x Hx. left. exact Hx.
      - intros x Hx. apply OFx. clear - Hx ALx; lia. }
     
    assert (KP := FRAMEKEEP m m1 (bv_unsigned sp) lo HATOP ltac:(clear - LOD; lia) MU1).
    assert (KPC : forall A cs, rw_cells DI.psegsS m A cs -> 0 <= A -> A + Z.of_nat (cells_size cs) <= ATOP ->
                    rw_cells DI.psegsS m1 A cs).
    { intros A cs C H0 H1. apply (GSP.rw_cells_agree DI.psegsS m m1 _ _ C WM1). intros x Hx. apply KP.
      clear - H0 H1 Hx. lia. }
    pose proof (KPC _ _ C64 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C64'.
    pose proof (KPC _ _ C144 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C144'.
    pose proof (KPC _ _ C136 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C136'.
    pose proof (KPC _ _ C28 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C28'.
    pose proof (KPC _ _ C76 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C76'.
    assert (CIN1 : bytes_at DI.psegsS m1 (G.in_addr 0 g) (map (Z_to_bv 8) (WM.in_src g ext))).
    { unfold G.in_addr. rewrite NIA. apply (G.bytes_at_agree DI.psegsS m m1 _ _ BAm). intros x Hx.
      rewrite length_map, LBS, Z2Nat.id in Hx by (clear - AV0; lia).
      apply (G.munch1_agree _ _ m m1 MU1); [clear - Hx APOS A63; lia|].
      clear - Hx POS LOD SPR; lia. }
    rewrite DR1 in C64'.
    apply G.evt_wz_tp.
    apply (CW.comp_dirA1 _ p 1 (GS.gz_avail_in g) (bv_unsigned tp) (wz a) m1 F fc);
      [clear - PB; lia| clear - PB HAH; lia| clear; lia| clear; lia|
       clear - AV0 A31; lia| exact AVN|
       clear - TPR TPRg; lia| exact C64'| exact C144'| exact C136'|].
    apply G.evt_unwz_tp.
     
    pose proof (KIT.gzk_inv_init DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                  GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
                  CD CT 96 m st d LB LBL ra sp tp fc lo B m1
                  ltac:(pose proof CD_GE; lia) PRE) as INIT.
    assert (STF1 : stk DI.psegsS m1 lo (bv_unsigned sp)).
    { pose proof (FR.stk_of_rw_cells DI.psegsS m1 _ _ FR1) as SK. cbn [cells_size csize] in SK.
      replace (bv_unsigned sp + -96 + Z.of_nat 96) with (bv_unsigned sp) in SK by lia.
      exact (FR.stk_merge DI.psegsS m1 lo (bv_unsigned sp + -96) (bv_unsigned sp) ST1 SK ltac:(lia)). }
    replace (bv_unsigned sp + -96) with (bv_unsigned sp - 96) in MU1 by lia.
    specialize (INIT MU1 WM1 MI1 STF1).
    replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) in MU1 by lia.
    set (X := GSP.gzfp (Lof d LBL) p g).
    assert (RP1 : cpost sp tp LB LBL X lo m st d m1 LBL fc B).
    { apply (KIT.gzk_cpost_weaken DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
               sp tp LB LBL (fun _ => False) X lo m st d m1 LBL fc B INIT). intros x []. }
    assert (XIN : forall x, X x -> GC.gz_in_blks (LB ++ LBL) x)
      by (intros x Hx; exact (GZFP_LISTED_R m _ LB LBL p g x REP HIN Hx)).
    assert (XSB : forall x, p <= x < p + 248 -> X x) by (intros x Hx; left; exact Hx).
    destruct RG as (_ & _ & _ & RFD & _).
    replace a with (G.in_addr 0 g) by (unfold G.in_addr; rewrite NIA; reflexivity).
    eapply (DLOOP (S (Z.to_nat (GS.gz_avail_in g))) _ ra sp gp tp fc m st d LB LBL lo B X p 0 (GS.gz_fd g)
              [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] F ext g m1 d
              (wz (GS.gz_again g)));
      [exact PRE| exact XIN| exact XSB| clear - PB; lia| clear - PB; lia| exact RFD| reflexivity| reflexivity|
       rewrite NIA; cbn; clear; lia| unfold G.in_addr; rewrite NIA; exact APOS| | | | clear - AV0 A31; lia|
       clear; lia| exact LBS| exact BYT| exact RP1|
       reflexivity| reflexivity| reflexivity| symmetry; exact (ZK.zexit_gs0 d)| exact FR1| exact ST1|
       unfold G.in_addr; rewrite NIA; exact C136'| exact C144'| exact C28'| exact C76'| exact CIN1| | ].
    -  
      intros x Hx. unfold G.in_addr in Hx. rewrite NIA in Hx. exact (proj2 (SK1 x Hx)).
    - unfold G.in_addr. rewrite NIA. exact POS.
    - unfold G.in_addr. rewrite NIA. exact NIAP.
    -  
      intros gh2 m3 d3 y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 EQ.
      rewrite WD in EQ. discriminate EQ.
    -  
      intros k0 r gh2 m2 d2 y1 y5 y6 y7 y11 y13 y14 y15 y16 y17 y28 y29 y30 y31 K0 EQ GH DKE2 R0 RP2 DS2 DC2 DA2 FR2 ST2
             MI2 WMK2 C136e C144e C76e AG2.
      rewrite WD in EQ. injection EQ as EG EE EH.
      rewrite <- EH in GH.
      assert (ED2 : ZK.zexit GH1 d = d2) by (unfold GH1; rewrite GH; symmetry; exact DKE2).
      assert (EER : er1 = DslZlibS.zt_errno (DState.d_t d2)) by (apply (f_equal ZH.gs_errno) in GH; exact GH).
      assert (DB2 : DState.d_blocks d2 = DState.d_blocks d).
      { rewrite DKE2. unfold ZK.zexit. destruct d. reflexivity. }
      set (v := if er1 =? WM.EAGAIN_W then 1 else 0).
      assert (V01 : v = 0 \/ v = 1) by (unfold v; destruct (er1 =? WM.EAGAIN_W); [right| left]; reflexivity).
      assert (G1E : G1 = GS.gz_set_avail_in (GS.gz_avail_in g - k0)
                           (GS.gz_set_next_in (GS.GpAt (a + k0)) (GS.gz_set_again v g))).
      { unfold G1, v. rewrite EG. destruct (er1 =? WM.EAGAIN_W).
        - exact (proj1 (g1_normAt g ext a k0 1 NIA)).
        - exact (proj2 (g1_normAt g ext a k0 0 NIA)). }
      eapply (WERR_PRE _ ra sp gp tp fc m st d LB LBL lo B X p r
                [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] m2 d2 F);
        [exact PRE| exact RP2| exact XIN| exact XSB| exact DS2| exact DC2| exact DA2| clear - PB; lia| clear - PB; lia|
         exact FR2| reflexivity| exact ST2| exact MI2| exact C76e| rewrite <- EER; exact ER1|].
      intros m3 b0 MU3 WM3 MI3 RP3 FR3 ST3 C763 B1 B2 BA.
      apply CW.comp_ecall288.
      apply evt_done. cbv beta. cbn [fst snd]. rewrite ED2. unfold ME. cbv beta.
      rewrite G1E. rewrite <- EER in B2, BA.
      unfold G.in_addr in C136e. rewrite NIA in C136e.
      assert (AG3 : forall x, 0 <= x < 2^64 -> ~ (p + 76 <= x < p + 80) -> m3 (wa x) = m2 (wa x))
        by exact (G.munch1_agree _ _ m2 m3 MU3).
      assert (WMm3 : FR.wmono DI.psegsS m m3)
        by exact (FR.wmono_trans DI.psegsS _ _ _ (FR.wmono_trans DI.psegsS _ _ _ WM1 WMK2) WM3).
      assert (C136f : rw_cells DI.psegsS m3 (p + 136) [C8 (wz (a + k0))]).
      { apply (GSP.rw_cells_agree DI.psegsS m2 m3 _ _ C136e WM3). intros x Hx. cbn [cells_size csize] in Hx.
        apply AG3; clear - Hx PB HAH; lia. }
      assert (C144f : rw_cells DI.psegsS m3 (p + 144) [C4 (wz (GS.gz_avail_in g - k0))]).
      { apply (GSP.rw_cells_agree DI.psegsS m2 m3 _ _ C144e WM3). intros x Hx. cbn [cells_size csize] in Hx.
        apply AG3; clear - Hx PB HAH; lia. }
      assert (C76f : rw_cells DI.psegsS m3 (p + 76) [C4 (wz v)]).
      { revert C763. unfold v. rewrite <- EER. change WM.EAGAIN_W with 11.
        destruct (er1 =? 11); intros C; exact C. }
      assert (AGm : forall x, GSP.gzfp (Lof d LBL) p g x -> ~ (p + 76 <= x < p + 80) -> ~ (p + 136 <= x < p + 148) ->
                      m3 (wa x) = m (wa x)).
      { intros x Hx H76 H136.
        pose proof (GZFP_BELOW_R st m _ LB LBL p g x HR REP HIN Hx) as Hb.
        rewrite (AG3 x ltac:(clear - Hb HAH; lia) H76).
        rewrite (AG2 x ltac:(clear - Hb HAH; lia) (XIN x Hx) H76 H136). exact (KP x Hb). }
      assert (REP3 : GSP.gzrep DI.psegsS gz_defrep gz_infrep m3 (Lof d LBL) p
                       (GS.gz_set_avail_in (GS.gz_avail_in g - k0) (GS.gz_set_next_in (GS.GpAt (a + k0))
                          (GS.gz_set_again v g)))).
      { refine (comp_gzrep_dirAt m m3 (Lof d LBL) p a k0 v (a + k0) (GS.GpAt (a + k0)) g REP WMm3
                  GSN GON NIA eq_refl ltac:(clear - K0; lia) _ _ AGm C76f C136f C144f).
        - unfold GS.gz_s32, v. destruct (er1 =? WM.EAGAIN_W); lia.
        - intros _. reflexivity. }
       
      assert (IBK3 : G.comp_ibk (Lof d LBL) g m m3).
      { intros b5 sv5 k5 x E5 L5 H5.
        assert (NP : ~ (p <= x < p + 248))
          by (intros Hp; exact (NOTIN_STATE m _ p g x REP Hp b5 sv5 k5 E5 L5 H5)).
        exact (AGm x (XOWN_FP m _ p g REP b5 k5 x (GSP.in_owned_in g b5 sv5 E5) L5 H5) ltac:(clear - NP; lia)
                 ltac:(clear - NP; lia)). }
      eapply (ERR_TAIL false WM.ZW_ERRNO (StrError.strerror_m er1) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc
                fc m st d LB LBL lo B p g _ ef j m3 d2 F b0 _ _ _ _ _ _ _ _ _ (wz 0));
        [exact PRE| exact WH| clear - PB; lia| clear - PB; lia| intros HE; vm_compute in HE; discriminate HE|
         unfold GS.gz_s32, WM.ZW_ERRNO; clear; lia| vm_compute; reflexivity| |
         intros b5 s5' E5; rewrite GON in E5; discriminate E5| | | | exact RP3| exact DS2| exact DC2| exact DA2| exact DB2|
         exact FR3| exact ST3| exact MI3| exact REP3|
         intros FBL; exact (ERR_MSG st m m3 LB LBL (Z_to_bv 64 (bv_unsigned sp - 96)) tp _ p _ b0 er1 HR MI3 REP3 FBL
                              B1 B2 BA)| exact IBK3].
      +  
        unfold G.gz_samexo. cbn [GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again GS.gz_mode GS.gz_have GS.gz_size
          GS.gz_in GS.gz_msg GS.gz_err GS.gz_blks GS.gz_self]. repeat split; reflexivity.
      +  
        apply ERR_RES.
        * intros HE; vm_compute in HE; discriminate HE.
        * split; [exact (wokc_dir_stepAt g a k0 v (proj1 WK) SZ V01)| exact WX].
        * intros (_ & _ & _ & (WKs & _) & _). destruct WKs as (WKs & WXs).
          exfalso. exact (AVN (wokw_noAt g a (conj WKs WXs) SZ NIA)).
        * cbn [GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again GS.gz_avail_in]. clear - K0; lia.
      + intros q2 NQ2 _. rewrite NIA in NQ2. discriminate NQ2.
      + intros _. exists bi, bsi, k. split; [exact GIN|]. split; [exact Lk|].
        cbn [GSP.gz_ptr_val GSP.c8 GS.gz_next_in GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again].
        exact C136f.
  Qed.

End GzCompDirAtP.
