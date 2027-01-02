(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzWriteDSU.
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzWrite_m GzWriteRun GzWokC SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzDpostSeqP GzWriteS GzWriteDS GzRpresFreshP GzBmapLawsP GzKeepSeqP GzLkeepSeqP GzFpResultInstP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require WriteStateU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem InitMem Cells.
Import ListNotations.
Open Scope Z_scope.

Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.WriteStateU.Hnd.
Module GK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzWalkKitP.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Lemma gzw_depths : H.gzw_depths_stmt.
Proof. unfold H.gzw_depths_stmt. repeat split; apply Z.leb_le; vm_compute; reflexivity. Qed.

Lemma gzw_ra_even : H.gzw_ra_even_stmt.
Proof.
  unfold H.gzw_ra_even_stmt. intros o Ho.
  repeat (destruct Ho as [<-|Ho]; [vm_compute; reflexivity|]). destruct Ho.
Qed.

Lemma gzw_bytes_skip : H.gzw_bytes_skip_stmt.
Proof.
  unfold H.gzw_bytes_skip_stmt. intros m a bs j (A0 & A1 & A2) Hj. red.
  rewrite length_skipn. split; [lia|]. split; [lia|].
  intros i Hi. rewrite nth_error_skipn. rewrite <- A2 by lia. f_equal. f_equal. lia.
Qed.

Lemma nodup_app_disj : forall (l1 l2 : list N) x, List.NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  induction l1 as [|y l1 IH]; intros l2 x ND H1 H2; [destruct H1|].
  cbn [app] in ND. inversion ND as [|y0 l0 NI ND1]; subst.
  destruct H1 as [<-|H1]; [apply NI; apply in_or_app; right; exact H2| exact (IH l2 x ND1 H1 H2)].
Qed.

Section GzWriteHandleProofPc.
  Context {rc : runConstT}.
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
  #[local] Abbreviation whandle := (GzWriteS.gz_whandle psegsUS bmapS gz_defrep gz_infrep).
  #[local] Abbreviation whandle_c := (GzWriteS.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep).
  #[local] Abbreviation cpre := (GzCallP.gz_call_pre psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).
  #[local] Abbreviation cpost := (GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                                    rauxv_okS).
  #[local] Abbreviation INV := (H.INVW RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS).
  #[local] Abbreviation ENT := (H.gzw_entry RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).
  #[local] Notation DEPTH := GzWriteDSU.GZWRITE_DEPTH_U.
  #[local] Notation xsys := (GzCallP.gz_xsys AddrUS.d_fabsent sched_fp).

  Lemma gzw_comp_pre_strict : H.gzw_comp_pre_strict_stmt bmapS sched_fp rclientS gz_defrep gz_infrep.
  Proof.
    unfold H.gzw_comp_pre_strict_stmt. intros m d LBL p g LB sp tp HW.
    split; [exact (GzWriteS.gz_whandle_whandle_c psegsUS bmapS gz_defrep gz_infrep m d LBL p g HW)|].
    intros a Ea Hav. exfalso.
    destruct HW as (_ & _ & _ & ((W & _) & _) & _).
    destruct W as (_ & _ & _ & _ & _ & _ & _ & _ & H0 & H1).
    destruct (Z.eq_dec (gz_size g) 0) as [E|E].
    - destruct (H0 E) as (_ & _ & _ & A0). lia.
    - destruct (H1 E) as (_ & _ & [(A0 & _)|(q & Eq & _)] & _); [lia|]. rewrite Ea in Eq. discriminate.
  Qed.

  Lemma cpre_mem : forall D T m st d LB LBL ra sp tp fc lo B,
    cpre D T m st d LB LBL ra sp tp fc lo B ->
    mem_inv psegsUS m /\ stk psegsUS m lo (bv_unsigned sp) /\ lo <= bv_unsigned sp - D.
  Proof.
    intros D T m st d LB LBL ra sp tp fc lo B [DP _].
    destruct DP as (_ & _ & _ & _ & _ & SY & _).
    destruct SY as (_ & ST & LO & MI & _). auto.
  Qed.

  Section Laws.
  Hypothesis LAWS : H.GZW_LAWS RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS gz_defrep
                      gz_infrep.
  Lemma L_RHEAP_FRAME : @GzCallP.GZ_RHEAP_FRAME rc psegsUS RHEAP.
  Proof using LAWS. destruct LAWS as (X & _). exact X. Qed.
  Lemma L_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Proof using LAWS. destruct LAWS as (_ & X & _). exact X. Qed.
  Lemma L_RAUXV_FRAME : @GzCallP.GZ_RAUXV_FRAME rc psegsUS rauxv_okS.
  Proof using LAWS. destruct LAWS as (_ & _ & X & _). exact X. Qed.
  Lemma L_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME psegsUS sched_rep sched_fp.
  Proof using LAWS. destruct LAWS as (_ & _ & _ & X & _). exact X. Qed.
  Lemma L_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Proof using LAWS. destruct LAWS as (_ & _ & _ & _ & X & _). exact X. Qed.
  Lemma L_RPRES_STK : @GzCallP.GZ_RPRES_STK rc psegsUS rpresS.
  Proof using LAWS. destruct LAWS as (_ & _ & _ & _ & _ & X & _). exact X. Qed.
  Lemma L_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Proof using LAWS. destruct LAWS as (_ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
  Lemma L_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Proof using LAWS. destruct LAWS as (_ & _ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
  Lemma L_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Proof using LAWS. destruct LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
  Lemma L_RPRES_CLIENT : GzCallP.GZ_RPRES_CLIENT psegsUS rpresS rclientS.
  Proof using LAWS. destruct LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
  Lemma L_RCLIENT_ABOVE : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Proof using LAWS. destruct LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
  Lemma L_RCLIENT_MONO : GzCallP.GZ_RCLIENT_MONO rclientS.
  Proof using LAWS. destruct LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
  Lemma L_RCLIENT_SPLIT : @GzCallP.GZ_RCLIENT_SPLIT rc rclientS.
  Proof using LAWS. destruct LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
  Lemma L_PRELRO_FRAME : @GzCallP.GZ_PRELRO_FRAME rc psegsUS prelro0S.
  Proof using LAWS. destruct LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
  Lemma L_TLS_BELOW : @GzCallP.GZ_TLS_BELOW rc RATPS.
  Proof using LAWS. destruct LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
  Lemma L_PRELRO_RPRES : GzCallP.GZ_PRELRO_RPRES AddrUS.d_fabsent RHEAP rpresS sched_fp RATPS prelro0S.
  Proof using LAWS. destruct LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
  Lemma L_TLS_CLIENT : GzCallP.GZ_TLS_CLIENT AddrUS.d_fabsent sched_fp RATPS rclientS.
  Proof using LAWS. destruct LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
  Lemma L_RHEAP_TLS : GzCallP.GZ_RHEAP_TLS RHEAP RATPS.
  Proof using LAWS. destruct LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
  Lemma L_RHEAP_HSTORE : @GzCallP.GZ_RHEAP_HSTORE rc psegsUS RHEAP.
  Proof using LAWS. destruct LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
  Lemma L_RAUXV_HSTORE : @GzCallP.GZ_RAUXV_HSTORE rc psegsUS RHEAP rauxv_okS.
  Proof using LAWS. destruct LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
  Lemma L_RPRES_X : @GzCallP.GZ_RPRES_X rc psegsUS rpresS.
  Proof using LAWS. destruct LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
  Lemma L_HEAP_APART_XSYS : GzCallP.GZ_HEAP_APART_XSYS AddrUS.d_fabsent RHEAP sched_fp RATPS.
  Proof using LAWS. destruct LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
  Lemma L_RPRES_SHIFT : @GzCallP.GZ_RPRES_SHIFT rc rpresS.
  Proof using LAWS. destruct LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
  Lemma L_RPRES_RESTRICT : GzRpresFreshP.GZ_RPRES_RESTRICT rpresS rclientS.
  Proof using LAWS. destruct LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
  Lemma L_RCLIENT_FRESH : GzRpresFreshP.GZ_RCLIENT_FRESH RHEAP rclientS.
  Proof using LAWS. destruct LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
  Lemma L_BMAP_IN : GzCallP.BMAP_IN bmapS.
  Proof using LAWS. destruct LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
  Lemma L_BMAP_KEEP : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Proof using LAWS. destruct LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
  Lemma L_BMAP_LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Proof using LAWS. destruct LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
  Lemma L_RHEAP_NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Proof using LAWS. destruct LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
  Lemma L_RHEAP_DISJ : GzCallP.GZ_RHEAP_DISJ RHEAP.
  Proof using LAWS. destruct LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
  Lemma L_RHEAP_POS : GzCallP.GZ_RHEAP_POS RHEAP.
  Proof using LAWS. destruct LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
  Lemma L_DEFREP_HF : GZ_DEFREP_HEAP_FRAME psegsUS gz_defrep.
  Proof using LAWS. destruct LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
  Lemma L_INFREP_HF : GZ_INFREP_HEAP_FRAME psegsUS gz_infrep.
  Proof using LAWS. destruct LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
  Lemma L_FP_KEEP : H.GZW_FP_KEEP_S RHEAP lbl_relS bmapS.
  Proof using LAWS. destruct LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X). exact X. Qed.

  Lemma cpost_refl : forall D T m st d LB LBL ra sp tp fc lo B X,
    cpre D T m st d LB LBL ra sp tp fc lo B -> 0 <= D -> cpost sp tp LB LBL X lo m st d m LBL fc B.
  Proof using LAWS.
    intros D T m st d LB LBL ra sp tp fc lo B X HC HD.
    destruct (cpre_mem D T m st d LB LBL ra sp tp fc lo B HC) as (MI & ST & LO).
    eapply (GzDpostSeqP.gz_call_post_frame psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
              RATPS prelro0S L_RHEAP_FRAME L_RHEAP_BELOW L_RPRES_STK L_RAUXV_FRAME L_SCHED_FRAME L_SCHED_BELOW
              D T m st d LB LBL ra sp tp fc lo B (bv_unsigned sp) m X HC).
    - lia.
    - apply munch_refl.
    - apply wmono_refl.
    - exact MI.
    - exact ST.
  Qed.

  Lemma cpost_stores : forall D T m st d LB LBL ra sp tp fc lo B X m1 st1 d1 LBL1 fc1 m2,
    cpre D T m st d LB LBL ra sp tp fc lo B -> 0 <= D ->
    cpost sp tp LB LBL X lo m st1 d1 m1 LBL1 fc1 B ->
    (forall x : word, ~ (X (bv_unsigned x) /\ GzCallP.gz_in_blks (LB ++ LBL1) (bv_unsigned x)) -> m2 x = m1 x) ->
    Frame.wmono psegsUS m1 m2 -> mem_inv psegsUS m2 ->
    cpost sp tp LB LBL X lo m st1 d1 m2 LBL1 fc1 B.
  Proof using LAWS.
    intros D T m st d LB LBL ra sp tp fc lo B X m1 st1 d1 LBL1 fc1 m2 HC HD HP HA WM MI.
    eapply (GzDpostSeqP.gz_call_post_seq_w psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
              RATPS prelro0S L_RHEAP_HSTORE L_RHEAP_BELOW L_RPRES_X L_RAUXV_HSTORE L_SCHED_FRAME L_SCHED_BELOW
              L_HEAP_APART_XSYS L_RPRES_TRANS L_RPRES_WEAKEN
              D T m st d LB LBL ra sp sp tp fc fc1 lo B m m1 m2 X X st1 d1 LBL1 HC).
    - lia.
    - intros x _ _. reflexivity.
    - apply wmono_refl.
    - exact HP.
    - intros x _ HX. exact (HA x HX).
    - exact WM.
    - exact MI.
    - apply (stk_empty psegsUS m2 (bv_unsigned sp)).
      pose proof (bv_unsigned_in_range 64 sp) as R. change (bv_modulus 64) with (2 ^ 64) in R. lia.
    - intros a Ha. exact Ha.
  Qed.

  Lemma cpost_trans : forall (sp tp : word) (LB LBL LBL1 LBL2 : list block) (X1 X2 : Z -> Prop) (lo B : Z)
      (m m1 m2 : mem) (st1 st2 : PState) (d1 d2 : DS) (fc1 fc2 : bv 32),
    cpost sp tp LB LBL X1 lo m st1 d1 m1 LBL1 fc1 B ->
    cpost sp tp LB LBL1 X2 lo m1 st2 d2 m2 LBL2 fc2 B ->
    cpost sp tp LB LBL (fun a => X1 a \/ X2 a) lo m st2 d2 m2 LBL2 fc2 B.
  Proof using LAWS.
    intros sp tp LB LBL LBL1 LBL2 X1 X2 lo B m m1 m2 st1 st2 d1 d2 fc1 fc2 [D1 _] [D2 [XP2 [ND2 ID2]]].
    split; [| split; [exact XP2| split; [exact ND2| exact ID2]]].
    pose proof D1 as D1'. destruct D1' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & LV1).
    exact (GzDpostSeqP.gz_dpost_trans psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
             L_RPRES_TRANS L_RPRES_WEAKEN L_RPRES_LIST sp tp LB LBL LBL1 LBL2 X1 X2 lo B m m1 m2 st1 st2 d1 d2 D1 D2 LV1).
  Qed.

  Lemma cpost_shrink : forall (sp tp : word) (LB LBL LBL' : list block) (X Y : Z -> Prop) (lo B : Z) (m m' : mem)
      (st' : PState) (d' : DS) (fc' : bv 32),
    cpost sp tp LB LBL (fun a => X a \/ Y a) lo m st' d' m' LBL' fc' B ->
    (forall a, Y a -> X a \/ (~ rclientS (LB ++ LBL) (bv_unsigned sp) a /\ ~ GzCallP.gz_in_blks LBL a)) ->
    cpost sp tp LB LBL X lo m st' d' m' LBL' fc' B.
  Proof using LAWS.
    intros sp tp LB LBL LBL' X Y lo B m m' st' d' fc' [D XP] HY.
    split; [| exact XP].
    destruct D as (MI & STK & AUX & RH & LR & RP & SC & ER & SCH & LV).
    refine (conj MI (conj STK (conj AUX (conj RH (conj LR (conj _ (conj SC (conj ER (conj SCH _))))))))).
    - apply (L_RPRES_RESTRICT _ _ _ _ m m' RP).
      intros a [[H1|H1]|H1] HC; [left; exact H1| | right; exact H1].
      destruct (HY a H1) as [H2|[H2 _]]; [left; exact H2| exact (False_ind _ (H2 HC))].
    - intros k Hk. destruct (LV k Hk) as [HL|HA]; [left; exact HL| right].
      intros a Ha. destruct (HA a Ha) as [H1|H1]; [exact H1|].
      destruct (HY a H1) as [H2|[_ H2]]; [exact H2|].
      exfalso. apply H2. exists k. split; [exact Hk| exact Ha].
  Qed.

  Lemma tls_off : forall (st : PState) (LB : list block) (m : mem) (X : Z -> Prop) (tp : word),
    RHEAP st LB m -> tp = Z_to_bv 64 RATPS -> (forall a, X a -> GzCallP.gz_in_blks LB a) ->
    forall i, 0 <= i < 8 -> ~ X (bv_unsigned tp - 48 + i).
  Proof using LAWS.
    intros st LB m X tp RH -> HX.
    exact (GzDpostSeqP.gz_tls_off_X RHEAP RATPS L_RHEAP_TLS st LB m X RH HX).
  Qed.

  Lemma pre_next : forall (D T D2 T2 : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra ra2 sp tp : word)
      (fc : bv 32) (lo B : Z) (X : Z -> Prop) (st' : PState) (d' : DS) (m' : mem) (LBL' : list block) (fc' : bv 32),
    cpre D T m st d LB LBL ra sp tp fc lo B ->
    cpost sp tp LB LBL X lo m st' d' m' LBL' fc' B ->
    (forall a, X a -> GzCallP.gz_in_blks (LB ++ LBL) a) ->
    D2 <= D -> bv_unsigned ra2 mod 2 = 0 ->
    DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d' -> DState.d_alloc_n d' + T2 < 2^31 ->
    cpre D2 T2 m' st' d' LB LBL' ra2 sp tp fc' lo B.
  Proof using LAWS.
    intros D T D2 T2 m st d LB LBL ra ra2 sp tp fc lo B X st' d' m' LBL' fc' PRE POST HX HD Hra Es Ec Ea Et.
    pose proof PRE as [DP XP]. destruct DP as (RH & _). destruct XP as (Etp & _).
    exact (GzDpostSeqP.gz_call_pre_next psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
             RATPS prelro0S rclientS L_PRELRO_RPRES L_RPRES_CLIENT L_TLS_CLIENT
             D T D2 T2 m st d LB LBL ra ra2 sp tp fc lo B X st' d' m' LBL' fc' PRE POST HX
             (tls_off st (LB ++ LBL) m X tp RH Etp HX) HD Hra Es Ec Ea Et).
  Qed.

  Lemma pre_push : forall (Dz Tz D T : Z) (m m1 : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra ra' sp tp : word) (fc : bv 32) (lo B : Z),
    cpre Dz Tz m st d LB LBL ra sp tp fc lo B ->
    0 <= D -> D + 64 <= Dz -> 0 <= Tz -> DState.d_alloc_n d + T < 2^31 -> bv_unsigned ra' mod 2 = 0 ->
    Frame.munch [(bv_unsigned sp - 64, bv_unsigned sp)] m m1 -> Frame.wmono psegsUS m m1 -> mem_inv psegsUS m1 ->
    stk psegsUS m1 lo (bv_unsigned sp - 64) ->
    cpre D T m1 st d LB LBL ra' (Z_to_bv 64 (bv_unsigned sp - 64)) tp fc lo B.
  Proof using LAWS.
    intros Dz Tz D T m m1 st d LB LBL ra ra' sp tp fc lo B PRE HD0 HD HTz HT Hra MU WM MI ST.
    destruct (cpre_mem Dz Tz m st d LB LBL ra sp tp fc lo B PRE) as (_ & _ & Hlo).
    pose proof (GzDpostSeqP.gz_call_pre_push psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS
                  prelro0S L_RHEAP_FRAME L_RAUXV_FRAME L_SCHED_FRAME L_SCHED_BELOW L_PRELRO_FRAME L_TLS_BELOW
                  Dz Tz D 0 m m1 st d LB LBL ra ra' sp tp fc (bv_unsigned sp - 64) lo B PRE HD0 ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(replace (bv_unsigned sp - (bv_unsigned sp - 64)) with 64 by lia; reflexivity)
                  ltac:(lia) Hra MU WM MI ST) as P1.
    apply (pre_next D 0 D T m1 st d LB LBL ra' ra' _ tp fc lo B (fun _ => False) st d m1 LBL fc P1
             (cpost_refl D 0 m1 st d LB LBL ra' _ tp fc lo B (fun _ => False) P1 HD0)
             (fun a H => False_ind _ H) (Z.le_refl D) Hra eq_refl eq_refl (Z.le_refl _) HT).
  Qed.

  Lemma pre_stores : forall (D T D2 T2 : Z) (m m' : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra ra2 sp tp : word) (fc : bv 32) (lo B : Z) (W : Z -> Prop),
    cpre D T m st d LB LBL ra sp tp fc lo B -> 0 <= D ->
    (forall a, W a -> GzCallP.gz_in_blks (LB ++ LBL) a) ->
    (forall x : word, ~ W (bv_unsigned x) -> m' x = m x) -> Frame.wmono psegsUS m m' -> mem_inv psegsUS m' ->
    D2 <= D -> bv_unsigned ra2 mod 2 = 0 -> DState.d_alloc_n d + T2 < 2^31 ->
    cpre D2 T2 m' st d LB LBL ra2 sp tp fc lo B.
  Proof using LAWS.
    intros D T D2 T2 m m' st d LB LBL ra ra2 sp tp fc lo B W PRE HD0 HW HA WM MI HD Hra HT.
    pose proof (cpost_stores D T m st d LB LBL ra sp tp fc lo B W m st d LBL fc m' PRE HD0
                  (cpost_refl D T m st d LB LBL ra sp tp fc lo B W PRE HD0)
                  ltac:(intros x Hx; apply HA; intros Hw; exact (Hx (conj Hw (HW _ Hw)))) WM MI) as POST.
    exact (pre_next D T D2 T2 m st d LB LBL ra ra2 sp tp fc lo B W st d m' LBL fc PRE POST HW HD Hra eq_refl eq_refl
             (Z.le_refl _) HT).
  Qed.

  Lemma post_wf : forall (D T : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp spk tp : word)
      (fc fc' : bv 32) (lo B : Z) (m1 m2 m' : mem) (Xk X : Z -> Prop) (st' : PState) (d' : DS) (LBL' : list block),
    cpre D T m st d LB LBL ra sp tp fc lo B ->
    bv_unsigned sp - D <= bv_unsigned spk <= bv_unsigned sp ->
    (forall x : word, ~ (bv_unsigned spk <= bv_unsigned x < bv_unsigned sp) -> ~ X (bv_unsigned x) -> m1 x = m x) ->
    Frame.wmono psegsUS m m1 ->
    cpost spk tp LB LBL Xk lo m1 st' d' m2 LBL' fc' B ->
    (forall x : word, ~ (bv_unsigned spk <= bv_unsigned x < bv_unsigned sp) ->
       ~ (X (bv_unsigned x) /\ GzCallP.gz_in_blks (LB ++ LBL') (bv_unsigned x)) -> m' x = m2 x) ->
    Frame.wmono psegsUS m2 m' -> mem_inv psegsUS m' -> stk psegsUS m' (bv_unsigned spk) (bv_unsigned sp) ->
    (forall a, Xk a -> X a \/ bv_unsigned spk <= a < bv_unsigned sp) ->
    cpost sp tp LB LBL X lo m st' d' m' LBL' fc' B.
  Proof using LAWS.
    intros D T m st d LB LBL ra sp spk tp fc fc' lo B m1 m2 m' Xk X st' d' LBL' PRE HS HA1 WM1 POST HA2 WM2 MI ST HX.
    exact (GzDpostSeqP.gz_call_post_seq_wf psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
             RATPS prelro0S L_RHEAP_HSTORE L_RHEAP_BELOW L_RPRES_X L_RAUXV_HSTORE L_SCHED_FRAME L_SCHED_BELOW
             L_HEAP_APART_XSYS L_RPRES_TRANS L_RPRES_WEAKEN L_RPRES_SHIFT
             D T m st d LB LBL ra sp spk tp fc fc' lo B m1 m2 m' Xk X st' d' LBL'
             PRE HS HA1 WM1 POST HA2 WM2 MI ST HX).
  Qed.

  Lemma depth_val : DEPTH = 16704.
  Proof. vm_compute. reflexivity. Qed.
  Lemma ticks_val : GzWriteDS.GZWRITE_TICKS_D = 24.
  Proof. vm_compute. reflexivity. Qed.

  Lemma wh_agree : forall (m m' : mem) (d : DS) (LBL : list block) (p : Z) (g : gzst), whandle m d LBL p g ->
    Frame.wmono psegsUS m m' -> (forall a, gzfp (Lof d LBL) p g a -> m' (Mem.wa a) = m (Mem.wa a)) ->
    whandle m' d LBL p g.
  Proof using LAWS.
    intros m m' d LBL p g HW WM HA.
    destruct HW as (Hmd & Hrep & Hhv & Hwh & HIH).
    refine (conj Hmd (conj _ (conj Hhv (conj _ HIH)))).
    - exact (gzrep_agree psegsUS gz_defrep gz_infrep m m' (Lof d LBL) (Lof d LBL) p g L_DEFREP_HF L_INFREP_HF Hrep WM
               (fun _ _ => eq_refl) HA).
    - destruct Hwh as [W Hs]. split; [exact W|].
      intros Hz. destruct (Hs Hz) as (b & s & k & Ein & Ek & RC).
      exists b, s, k. split; [exact Ein|]. split; [exact Ek|].
      apply (rw_cells_agree psegsUS m m' _ _ RC WM).
      intros a Ha. apply HA. left. change (Z.of_nat (cells_size [c8 (gz_ptr_val (blk_addr k) (gz_next_in g))])) with 8 in Ha.
      lia.
  Qed.

  Section Entry.
  Variables (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp tp : word) (fc0 : bv 32) (lo B p : Z)
            (g0 : gzst) (s0 s1 s2 s3 s4 s5 : word) (j : word) (m1 : mem).
  Hypothesis ENT0 : ENT m0 st0 d0 LB LBL0 ra sp tp fc0 lo B m1.

  #[local] Notation spk := (H.gzw_spk sp).
  #[local] Notation Xe := (H.gzw_Xe bmapS d0 LBL0 p g0).
  #[local] Notation Fr := (H.gzw_Fr rclientS LB LBL0 sp).
  #[local] Notation Xc := (H.gzw_Xc bmapS rclientS d0 LB LBL0 sp p g0).
  #[local] Notation INVC := (INV d0 LB LBL0 sp tp lo B p g0 ra s0 s1 s2 s3 s4 s5 j m1).
  #[local] Notation FRC := (H.gzw_frame ra s0 s1 s2 s3 s4 s5 j).

  Lemma PRE0 : cpre DEPTH GzWriteDS.GZWRITE_TICKS_D m0 st0 d0 LB LBL0 ra sp tp fc0 lo B.
  Proof using ENT0. exact (proj1 ENT0). Qed.

  Lemma pre0_facts : ATOP <= lo /\ lo <= bv_unsigned sp - DEPTH /\ tp = Z_to_bv 64 RATPS /\ bv_unsigned sp <= 2^47
                     /\ 0 <= DState.d_alloc_n d0 /\ DState.d_alloc_n d0 + 24 < 2^31.
  Proof using ENT0.
    destruct (cpre_mem _ _ _ _ _ _ _ _ _ _ _ _ _ PRE0) as (_ & _ & Hlo).
    pose proof PRE0 as [DP XP].
    destruct DP as (_ & _ & _ & _ & HSPB & _ & _ & _ & HAT & _).
    destruct XP as (Etp & _ & _ & _ & HB47 & _ & _ & _ & HA0 & HAT2 & _).
    rewrite ticks_val in HAT2.
    split; [exact HAT|]. split; [exact Hlo|]. split; [exact Etp|]. split; [lia|]. split; lia.
  Qed.

  Lemma spk_val : bv_unsigned spk = bv_unsigned sp + -64.
  Proof using ENT0.
    destruct pre0_facts as (HAT & Hlo & _ & HS & _). pose proof (@ATOP_lo rc) as AL. rewrite depth_val in Hlo.
    unfold H.gzw_spk. apply unsigned_lit. lia.
  Qed.

  Lemma ent_push : Frame.munch [(bv_unsigned sp + -64, bv_unsigned sp)] m0 m1 /\ Frame.wmono psegsUS m0 m1
                   /\ mem_inv psegsUS m1 /\ stk psegsUS m1 lo (bv_unsigned sp + -64).
  Proof using ENT0. exact (proj2 ENT0). Qed.

  Lemma pre1 : forall (D T : Z) (ra' : word), 0 <= D -> D + 64 <= DEPTH -> DState.d_alloc_n d0 + T < 2^31 ->
    bv_unsigned ra' mod 2 = 0 -> cpre D T m1 st0 d0 LB LBL0 ra' spk tp fc0 lo B.
  Proof using ENT0 LAWS.
    intros D T ra' HD0 HD HT Hra. destruct ent_push as (MU & WM & MI & ST).
    unfold H.gzw_spk. replace (bv_unsigned sp + -64) with (bv_unsigned sp - 64) in * by lia.
    exact (pre_push DEPTH GzWriteDS.GZWRITE_TICKS_D D T m0 m1 st0 d0 LB LBL0 ra ra' sp tp fc0 lo B PRE0 HD0 HD
             ltac:(rewrite ticks_val; lia) HT Hra MU WM MI ST).
  Qed.

  Lemma ra0_even : bv_unsigned (Z_to_bv 64 0) mod 2 = 0.
  Proof. vm_compute. reflexivity. Qed.

  Lemma pre1z : cpre (DEPTH - 64) 0 m1 st0 d0 LB LBL0 (Z_to_bv 64 0) spk tp fc0 lo B.
  Proof using ENT0 LAWS.
    destruct pre0_facts as (_ & _ & _ & _ & A0 & A1). rewrite depth_val.
    apply pre1; [lia| rewrite depth_val; lia| lia| exact ra0_even].
  Qed.

  Lemma heap_below : forall st (LBx : list block) m a, RHEAP st LBx m -> GzCallP.gz_in_blks LBx a ->
    a < bv_unsigned sp + -64.
  Proof using ENT0 LAWS.
    intros st LBx m a RH (k & Hk & Ha).
    destruct (L_RHEAP_BELOW st LBx m k RH Hk) as (_ & _ & H2).
    destruct pre0_facts as (HAT & Hlo & _). rewrite depth_val in Hlo. lia.
  Qed.

  Lemma frame_size : Z.of_nat (cells_size FRC) = 64.
  Proof. reflexivity. Qed.

  Lemma frame_kept : forall (LBx LBLx : list block) (X : Z -> Prop) (m : mem) (st2 : PState) (d2 : DS) (m' : mem)
      (LBL2 : list block) (fc2 : bv 32),
    cpost spk tp LBx LBLx X lo m st2 d2 m' LBL2 fc2 B -> (forall a, X a -> a < bv_unsigned sp + -64) ->
    rw_cells psegsUS m (bv_unsigned sp + -64) FRC -> rw_cells psegsUS m' (bv_unsigned sp + -64) FRC.
  Proof using ENT0 LAWS.
    intros LBx LBLx X m st2 d2 m' LBL2 fc2 CP HX RW.
    apply (GK.gzk_keep_frame psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS rclientS
             L_RPRES_CLIENT L_RCLIENT_ABOVE LBx LBLx spk tp X lo m st2 d2 m' LBL2 fc2 B (bv_unsigned sp + -64) FRC CP
             spk_val); [| exact RW].
    intros a Ha. rewrite frame_size in Ha. split.
    - intros HXa. pose proof (HX a HXa). lia.
    - apply (GK.gzk_frame_not_xsys psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
               L_SCHED_BELOW DEPTH GzWriteDS.GZWRITE_TICKS_D 64 m0 st0 d0 LB LBL0 ra sp tp fc0 lo B
               ltac:(rewrite depth_val; lia) PRE0). lia.
  Qed.

  Lemma frame_store : forall (m m' : mem) (W : Z -> Prop), Frame.wmono psegsUS m m' ->
    (forall x : word, ~ W (bv_unsigned x) -> m' x = m x) -> (forall a, W a -> a < bv_unsigned sp + -64) ->
    rw_cells psegsUS m (bv_unsigned sp + -64) FRC -> rw_cells psegsUS m' (bv_unsigned sp + -64) FRC.
  Proof using ENT0.
    intros m m' W WM Hout HW FR.
    apply (rw_cells_agree psegsUS m m' _ _ FR WM).
    intros a Ha. rewrite frame_size in Ha.
    destruct pre0_facts as (HAT & Hlo & _ & HS & _). pose proof (@ATOP_lo rc) as AL. rewrite depth_val in Hlo.
    apply Hout. rewrite (Mem.wa_unsigned a ltac:(lia)). intros Hw. pose proof (HW a Hw). lia.
  Qed.

  Lemma wh_state_listed : forall m d (LBL : list block) g, whandle_c m d LBL p g ->
    forall a, p <= a < p + 248 -> GzCallP.gz_in_blks LBL a.
  Proof.
    intros m d LBL g HW a Ha.
    pose proof HW as (_ & Hrep & _ & _ & HIH).
    destruct Hrep as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                      HS & _).
    destruct HS as (k & Ek & Eka & Hks).
    destruct HIH as (_ & HIN & _).
    destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k' & Ek' & Ik').
    rewrite Ek in Ek'. injection Ek' as <-.
    exists k. split; [exact Ik'| lia].
  Qed.

  Lemma fp_listed : forall (d : DS) (LBL : list block) g a, (forall a, p <= a < p + 248 -> GzCallP.gz_in_blks LBL a) ->
    gzfp (Lof d LBL) p g a -> GzCallP.gz_in_blks LBL a.
  Proof using LAWS.
    intros d LBL g a HS [Hp|(b & k & _ & _ & Ek & Ha)]; [exact (HS a Hp)|].
    exists k. split; [exact (L_BMAP_IN _ _ _ _ Ek)| exact Ha].
  Qed.

  Lemma in_blks_app_l : forall (L1 L2 : list block) a, GzCallP.gz_in_blks L2 a -> GzCallP.gz_in_blks (L1 ++ L2) a.
  Proof. intros L1 L2 a (k & Hk & Ha). exists k. split; [apply in_or_app; right; exact Hk| exact Ha]. Qed.

  Lemma ids0 : List.NoDup (map fst (DState.d_blocks d0)) /\
               Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d0) (DState.d_blocks d0)
               /\ lbl_relS (DState.d_blocks d0) LBL0.
  Proof using ENT0.
    pose proof PRE0 as [DP XP]. destruct DP as (_ & LR & ND & _).
    destruct XP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ID). destruct ID as [LT _]. auto.
  Qed.

  Lemma inv_cp : forall m st d LBL fc g, INVC m st d LBL fc g -> cpost spk tp LB LBL0 Xc lo m1 st d m LBL fc B.
  Proof. intros m st d LBL fc g (_ & CP & _). exact CP. Qed.

  Lemma inv_mi : forall m st d LBL fc g, INVC m st d LBL fc g -> mem_inv psegsUS m.
  Proof. intros m st d LBL fc g (_ & CP & _). destruct CP as [DP _]. destruct DP as (MI & _). exact MI. Qed.

  Lemma inv_heap : forall m st d LBL fc g, INVC m st d LBL fc g -> RHEAP st (LB ++ LBL) m.
  Proof. intros m st d LBL fc g (_ & CP & _). destruct CP as [DP _]. destruct DP as (_ & _ & _ & RH & _). exact RH. Qed.

  Lemma inv_ids : forall m st d LBL fc g, INVC m st d LBL fc g ->
    List.NoDup (map fst (DState.d_blocks d)) /\ Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d).
  Proof. intros m st d LBL fc g (_ & CP & _). destruct CP as (_ & _ & ND & LT & _). auto. Qed.

  Lemma inv_lr : forall m st d LBL fc g, INVC m st d LBL fc g -> lbl_relS (DState.d_blocks d) LBL.
  Proof. intros m st d LBL fc g (_ & CP & _). destruct CP as [DP _]. destruct DP as (_ & _ & _ & _ & LR & _). exact LR. Qed.

  Lemma inv_pre : forall D T m st d LBL fc g ra', INVC m st d LBL fc g -> 0 <= D -> D + 64 <= DEPTH -> 0 <= T ->
    DState.d_alloc_n d + T < 2^31 -> bv_unsigned ra' mod 2 = 0 -> cpre D T m st d LB LBL ra' spk tp fc lo B.
  Proof. intros D T m st d LBL fc g ra' (P1 & _) HD0 HD HT0 HT Hra. exact (P1 D T ra' HD0 HD HT0 HT Hra). Qed.

  Lemma gzfp_ext : forall (L : N -> option block) g g' a, gz_blks g' = gz_blks g -> gz_self g' = gz_self g ->
    gzfp L p g' a -> gzfp L p g a.
  Proof. intros L g g' a Eb Es Hf. unfold gzfp in *. rewrite Eb, Es in Hf. exact Hf. Qed.

  Lemma inv_store : forall m m' st d LBL fc g g', INVC m st d LBL fc g -> Frame.wmono psegsUS m m' -> mem_inv psegsUS m' ->
    (forall x : word, ~ (p <= bv_unsigned x < p + 248) -> m' x = m x) ->
    gz_self g' = gz_self g -> gz_blks g' = gz_blks g -> INVC m' st d LBL fc g'.
  Proof using ENT0 LAWS.
    intros m m' st d LBL fc g g' INV WM MI Hout Es Eb.
    pose proof (inv_heap m st d LBL fc g INV) as RH.
    destruct INV as (P1 & CP & BK & LK & FP & FR & SB & AN).
    assert (SBb : forall a, p <= a < p + 248 -> a < bv_unsigned sp + -64)
      by (intros a Ha; exact (heap_below st (LB ++ LBL) m a RH (in_blks_app_l LB LBL a (SB a Ha)))).
    refine (conj _ (conj _ (conj BK (conj LK (conj _ (conj _ (conj SB AN))))))).
    - intros D T ra' HD0 HD HT0 HT Hra.
      exact (pre_stores (DEPTH - 64) T D T m m' st d LB LBL ra' ra' spk tp fc lo B (fun a => p <= a < p + 248)
               (P1 (DEPTH - 64) T ra' ltac:(rewrite depth_val; lia) ltac:(lia) HT0 HT Hra) ltac:(rewrite depth_val; lia)
               (fun a Ha => in_blks_app_l LB LBL a (SB a Ha)) Hout WM MI ltac:(lia) Hra HT).
    - apply (cpost_stores (DEPTH - 64) 0 m1 st0 d0 LB LBL0 (Z_to_bv 64 0) spk tp fc0 lo B Xc m st d LBL fc m' pre1z
               ltac:(rewrite depth_val; lia) CP); [| exact WM| exact MI].
      intros x Hx. apply Hout. intros Hr. apply Hx. split.
      + left. unfold H.gzw_Xe, gzfp. left. exact Hr.
      + exact (in_blks_app_l LB LBL _ (SB _ Hr)).
    - intros a Ha. apply FP. exact (gzfp_ext _ g g' a Eb Es Ha).
    - exact (frame_store m m' (fun a => p <= a < p + 248) WM Hout SBb FR).
  Qed.

  Lemma inv_store_in : forall m m' st d LBL fc g g' b s k, INVC m st d LBL fc g -> whandle_c m d LBL p g ->
    gz_in g = Some (b, s) -> Lof d LBL b = Some k -> Frame.wmono psegsUS m m' -> mem_inv psegsUS m' ->
    (forall x : word, ~ (p <= bv_unsigned x < p + 248) -> ~ (blk_addr k <= bv_unsigned x < blk_addr k + blk_size k) ->
       m' x = m x) ->
    gz_self g' = gz_self g -> gz_blks g' = gz_blks g -> INVC m' st d LBL fc g'.
  Proof using ENT0 LAWS.
    intros m m' st d LBL fc g g' b s k INV HW Ein Ek WM MI Hout Es Eb.
    pose proof (inv_heap m st d LBL fc g INV) as RH.
    destruct INV as (P1 & CP & BK & LK & FP & FR & SB & AN).
    assert (Ik : In k LBL) by exact (L_BMAP_IN _ _ _ _ Ek).
    set (W := fun a => p <= a < p + 248 \/ blk_addr k <= a < blk_addr k + blk_size k).
    assert (Win : forall a, W a -> GzCallP.gz_in_blks (LB ++ LBL) a).
    { intros a [Ha|Ha]; [exact (in_blks_app_l LB LBL a (SB a Ha))|].
      exists k. split; [apply in_or_app; right; exact Ik| exact Ha]. }
    assert (Wb : forall a, W a -> a < bv_unsigned sp + -64)
      by (intros a Ha; exact (heap_below st (LB ++ LBL) m a RH (Win a Ha))).
    assert (Nself : b <> gz_self g).
    { destruct HW as (_ & _ & _ & _ & (ND & _)). apply (proj1 (NoDup_ListNoDup _)) in ND.
      change (gz_blks g) with (gz_self g :: gz_owned g) in ND. apply NoDup_cons_iff in ND. destruct ND as (NI & _).
      intros E. apply NI. rewrite <- E. exact (in_owned_in g b s Ein). }
    assert (Wfp : forall a, W a -> gzfp (Lof d LBL) p g a).
    { intros a [Ha|Ha]; [left; exact Ha|]. right. exists b, k. split; [| split; [exact Nself| split; [exact Ek| exact Ha]]].
      change (gz_blks g) with (gz_self g :: gz_owned g). right. exact (in_owned_in g b s Ein). }
    assert (Hout' : forall x : word, ~ W (bv_unsigned x) -> m' x = m x)
      by (intros x Hx; apply Hout; intros Hy; apply Hx; [left| right]; exact Hy).
    refine (conj _ (conj _ (conj BK (conj LK (conj _ (conj _ (conj SB AN))))))).
    - intros D T ra' HD0 HD HT0 HT Hra.
      exact (pre_stores (DEPTH - 64) T D T m m' st d LB LBL ra' ra' spk tp fc lo B W
               (P1 (DEPTH - 64) T ra' ltac:(rewrite depth_val; lia) ltac:(lia) HT0 HT Hra) ltac:(rewrite depth_val; lia)
               Win Hout' WM MI ltac:(lia) Hra HT).
    - apply (cpost_stores (DEPTH - 64) 0 m1 st0 d0 LB LBL0 (Z_to_bv 64 0) spk tp fc0 lo B Xc m st d LBL fc m' pre1z
               ltac:(rewrite depth_val; lia) CP); [| exact WM| exact MI].
      intros x Hx. apply Hout'. intros Hr. apply Hx. split; [| exact (Win _ Hr)].
      destruct (FP _ (Wfp _ Hr)) as [He|Hn]; [left; exact He| right].
      split.
      + rewrite <- spk_val.
        exact (L_RCLIENT_FRESH st (LB ++ LBL0) (LB ++ LBL) m (bv_unsigned spk) _ RH (Win _ Hr) Hn
                 ltac:(rewrite spk_val; exact (Wb _ Hr))).
      + intros HL. apply Hn. exact (in_blks_app_l LB LBL0 _ HL).
    - intros a Ha. apply FP. exact (gzfp_ext _ g g' a Eb Es Ha).
    - exact (frame_store m m' W WM Hout' Wb FR).
  Qed.

  Lemma inv_post : forall m st d LBL fc m' st' d' LBL' fc' gc g2, INVC m st d LBL fc gc -> whandle_c m d LBL p gc ->
    cpost spk tp LB LBL (gzfp (Lof d LBL) p gc) lo m st' d' m' LBL' fc' B ->
    GzCallP.gz_bkeep d d' LBL (gzfp (Lof d LBL) p gc) -> GzCallP.gz_lkeep bmapS d d' LBL LBL' ->
    GzKeepSeqP.gz_oldkeep d d' ->
    whandle_c m' d' LBL' p g2 -> gz_self g2 = gz_self gc ->
    (forall b, In b (gz_blks g2) -> In b (gz_blks gc) \/ DState.d_alloc_n d <= Z.of_N b) ->
    DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d' ->
    INVC m' st' d' LBL' fc' g2.
  Proof using ENT0 LAWS.
    intros m st d LBL fc m' st' d' LBL' fc' gc g2 INV HWc CP BK LK OK HW2 Eself BREL Esc Ecf AM.
    pose proof (inv_heap m st d LBL fc gc INV) as RH.
    pose proof (inv_lr m st d LBL fc gc INV) as R1.
    destruct (inv_ids m st d LBL fc gc INV) as (ND1 & LT1).
    destruct ids0 as (_ & LT0 & R0).
    destruct INV as (P1 & CPc & BK0 & LK0 & FP & FR & SB & AN).
    set (X2 := gzfp (Lof d LBL) p gc) in *.
    assert (X2in : forall a, X2 a -> GzCallP.gz_in_blks (LB ++ LBL) a)
      by (intros a Ha; exact (in_blks_app_l LB LBL a (fp_listed d LBL gc a SB Ha))).
    assert (X2b : forall a, X2 a -> a < bv_unsigned sp + -64)
      by (intros a Ha; exact (heap_below st (LB ++ LBL) m a RH (X2in a Ha))).
    pose proof CPc as CPc0. destruct CPc0 as [DPc _].
    destruct DPc as (_ & _ & _ & _ & _ & _ & _ & _ & _ & LVc).
    pose proof CP as CP0. destruct CP0 as [DP2 [_ [ND2 _]]].
    destruct DP2 as (_ & _ & _ & RH2 & LR2 & RP2 & _ & _ & _ & LV2).
    assert (X2Xc : forall a, X2 a -> Xc a).
    { intros a Ha. destruct (FP a Ha) as [He|Hn]; [left; exact He| right].
      split.
      - rewrite <- spk_val.
        exact (L_RCLIENT_FRESH st (LB ++ LBL0) (LB ++ LBL) m (bv_unsigned spk) a RH (X2in a Ha) Hn
                 ltac:(rewrite spk_val; exact (X2b a Ha))).
      - intros HL. apply Hn. exact (in_blks_app_l LB LBL0 a HL). }
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
    -
      intros D T ra' HD0 HD HT0 HT Hra.
      exact (pre_next (DEPTH - 64) 0 D T m st d LB LBL ra' ra' spk tp fc lo B X2 st' d' m' LBL' fc'
               (P1 (DEPTH - 64) 0 ra' ltac:(rewrite depth_val; lia) ltac:(lia) ltac:(lia) ltac:(lia) Hra) CP X2in
               ltac:(lia) Hra Esc Ecf AM HT).
    -
      apply (cpost_shrink spk tp LB LBL0 LBL' Xc X2 lo B m1 m' st' d' fc'
               (cpost_trans spk tp LB LBL0 LBL LBL' Xc X2 lo B m1 m m' st st' d d' fc fc' CPc CP)).
      intros a Ha. left. exact (X2Xc a Ha).
    -
      intros x e L0. destruct (BK0 x e L0) as [Ld|HX]; [| right; exact HX].
      destruct (BK x e Ld) as [Ld'|HX2]; [left; exact Ld'| right].
      intros k Hk Eid a Ha.
      destruct (LVc k Hk) as [HkL|HXc].
      + destruct (FP a (HX2 k HkL Eid a Ha)) as [He|Hn]; [exact He|].
        exfalso. apply Hn. exists k. split; [apply in_or_app; right; exact Hk| exact Ha].
      + destruct (HXc a Ha) as [He|[_ HnL]]; [exact He|].
        exfalso. apply HnL. exists k. split; [exact Hk| exact Ha].
    -
      apply (GzLkeepSeqP.gz_lkeep_trans RHEAP lbl_relS bmapS L_BMAP_KEEP L_RHEAP_NODUP d0 d d' LB LBL0 LBL LBL' st m
               R0 R1 RH LK0 LK).
      intros x e L0 L'. apply (OK x e); [| exact L'].
      pose proof (GzKeepSeqP.lookup_some_mem_k _ x e L0) as Hin.
      pose proof (proj1 (Forall_forall _ _) LT0 _ Hin) as Hlt. cbn [fst] in Hlt. lia.
    -
      intros a Ha.
      destruct (L_FP_KEEP st' d d' LB LBL LBL' m' p gc g2 X2 RH2 R1 ND1 LR2 ND2 LV2 BK (conj LT1 ND1)
                  Eself BREL a Ha) as [H1|[H1|H1]].
      + exact (FP a H1).
      + exact (FP a H1).
      + destruct (GzFpResultInstP.in_blks_dec (LB ++ LBL0) a) as [(k0 & Hk0 & Ha0)|Hn]; [| right; exact Hn].
        apply in_app_or in Hk0. destruct Hk0 as [Hk0|Hk0].
        * exfalso. apply H1. exists k0. split; [apply in_or_app; left; exact Hk0| exact Ha0].
        * destruct (LVc k0 Hk0) as [HkL|HXc].
          -- exfalso. apply H1. exists k0. split; [apply in_or_app; right; exact HkL| exact Ha0].
          -- destruct (HXc a Ha0) as [He|[_ HnL]]; [left; exact He|].
             exfalso. apply HnL. exists k0. split; [exact Hk0| exact Ha0].
    -
      exact (frame_kept LB LBL X2 m st' d' m' LBL' fc' CP X2b FR).
    -
      exact (wh_state_listed m' d' LBL' g2 HW2).
    - lia.
  Qed.

  Lemma inv_init : whandle m0 d0 LBL0 p g0 -> rw_cells psegsUS m1 (bv_unsigned sp + -64) FRC ->
    INVC m1 st0 d0 LBL0 fc0 g0 /\ whandle m1 d0 LBL0 p g0.
  Proof using ENT0 LAWS.
    intros HW0 FR1.
    pose proof PRE0 as [DP _]. destruct DP as (RH0 & _).
    destruct pre0_facts as (HAT & Hlo & _ & HS & A0 & A1). rewrite depth_val in Hlo.
    destruct ent_push as (MU1 & WM1 & MI1 & ST1).
    pose proof (wh_state_listed m0 d0 LBL0 g0 (GzWriteS.gz_whandle_whandle_c psegsUS bmapS gz_defrep gz_infrep
                                                  m0 d0 LBL0 p g0 HW0)) as SL0.
    split.
    - refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj FR1 (conj SL0 _))))))).
      + intros D T ra' HD0 HD HT0 HT Hra. exact (pre1 D T ra' HD0 HD HT Hra).
      + exact (cpost_refl (DEPTH - 64) 0 m1 st0 d0 LB LBL0 (Z_to_bv 64 0) spk tp fc0 lo B Xc pre1z
                 ltac:(rewrite depth_val; lia)).
      + intros x e L. left. exact L.
      + intros x e k _ _ Ekx. exact (L_BMAP_IN _ _ _ _ Ekx).
      + intros a Ha. left. exact Ha.
      + lia.
    - apply (wh_agree m0 m1 d0 LBL0 p g0 HW0 WM1).
      intros a Ha.
      destruct (fp_listed d0 LBL0 g0 a SL0 Ha) as (k & Hk & Hka).
      destruct (L_RHEAP_BELOW st0 (LB ++ LBL0) m0 k RH0 ltac:(apply in_or_app; right; exact Hk)) as (H0 & _ & H2).
      pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
      apply MU1. rewrite (Mem.wa_unsigned a ltac:(lia)). cbn [Frame.outside]. split; [lia| exact I].
  Qed.

  Lemma inv_bytes : forall m st d LBL fc g a (bs : list byte), INVC m st d LBL fc g ->
    bytes_at psegsUS m0 a bs ->
    GzCallP.gz_str_kept AddrUS.d_fabsent sched_fp rclientS LB sp tp a (Z.of_nat (length bs)) ->
    (forall x, a <= x < a + Z.of_nat (length bs) -> ~ Xe x) ->
    bytes_at psegsUS m a bs.
  Proof using ENT0 LAWS.
    intros m st d LBL fc g a bs INV (A0 & A1 & A2) KEPT NX.
    pose proof PRE0 as [DP _]. destruct DP as (RH0 & _).
    destruct pre0_facts as (HAT & Hlo & _ & HS & _). rewrite depth_val in Hlo.
    destruct ent_push as (MU1 & _).
    pose proof (inv_cp m st d LBL fc g INV) as CP. destruct CP as [DPc _].
    destruct DPc as (_ & _ & _ & _ & _ & RP & _).
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    red. split; [exact A0|]. split; [exact A1|].
    intros i Hi. rewrite <- A2 by exact Hi.
    set (x := a + Z.of_nat i).
    assert (Hx : a <= x < a + Z.of_nat (length bs)) by (unfold x; lia).
    destruct (KEPT x Hx) as (RC & NXS).
    assert (RC' : rclientS (LB ++ LBL0) (bv_unsigned spk) x).
    { apply (L_RCLIENT_MONO LB (LB ++ LBL0) (bv_unsigned sp) (bv_unsigned spk) x RC); [rewrite spk_val; lia|].
      intros (k & Hk & Hka). exists k. split; [apply in_or_app; left; exact Hk| exact Hka]. }
    destruct (L_RPRES_CLIENT _ _ _ m1 m x RP ltac:(lia) RC') as (E1 & _).
    { intros [[He|Hf]|Hs]; [exact (NX x Hx He)| exact (proj1 Hf ltac:(rewrite <- spk_val; exact RC'))| exact (NXS Hs)]. }
    assert (E0 : m1 (Mem.wa x) = m0 (Mem.wa x)).
    { apply MU1. rewrite (Mem.wa_unsigned x ltac:(lia)). cbn [Frame.outside]. split; [| exact I].
      destruct (L_RCLIENT_SPLIT LB (bv_unsigned sp) x RC) as [Hge|[Hlt|(k & Hk & Hka)]]; [lia| lia|].
      destruct (L_RHEAP_BELOW st0 (LB ++ LBL0) m0 k RH0 ltac:(apply in_or_app; left; exact Hk)) as (_ & _ & H2). lia. }
    unfold Mem.mrd. fold x. rewrite E1, E0. reflexivity.
  Qed.

  Lemma inv_exit : forall (gp s6 s7 s8 s9 s10 s11 : word) (r : Z) (gF : gzst) (mF : mem) (stF : PState) (dF : DS)
      (LBLF : list block) (fcF : bv 32) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word),
    INVC mF stF dF LBLF fcF gF -> whandle mF dF LBLF p gF ->
    GzWriteS.gz_w_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS whandle
      ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL0 lo B p m0 g0 d0 ((r, gF), dF) stF
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F' (ret_pc ra) fcF None mF (seg_rom psegsUS)).
  Proof using ENT0 LAWS.
    intros gp s6 s7 s8 s9 s10 s11 r gF mF stF dF LBLF fcF t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' INV HW.
    pose proof (inv_mi mF stF dF LBLF fcF gF INV) as MIF.
    destruct INV as (_ & CP & BK & LK & _ & FR & _).
    destruct pre0_facts as (HAT & Hlo & _ & HS & _). rewrite depth_val in Hlo.
    destruct ent_push as (MU1 & WM1 & _).
    pose proof (@ATOP_lo rc) as AL.
    unfold GzWriteS.gz_w_post.
    exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F', fcF, mF, LBLF.
    split; [reflexivity|].
    split; [| split; [exact BK| split; [exact LK| exact HW]]].
    apply (post_wf DEPTH GzWriteDS.GZWRITE_TICKS_D m0 st0 d0 LB LBL0 ra sp spk tp fc0 fcF lo B m1 mF mF Xe Xe stF dF LBLF
             PRE0).
    - rewrite spk_val, depth_val. lia.
    - intros x Hx _. apply MU1. cbn [Frame.outside]. rewrite spk_val in Hx. split; [lia| exact I].
    - exact WM1.
    - apply (cpost_shrink spk tp LB LBL0 LBLF Xe Fr lo B m1 mF stF dF fcF CP).
      intros a [Hc HnL]. right. rewrite spk_val. split; [exact Hc| exact HnL].
    - intros x _ _. reflexivity.
    - apply wmono_refl.
    - exact MIF.
    - rewrite spk_val. pose proof (stk_of_rw_cells _ _ _ _ FR) as STK. rewrite frame_size in STK.
      replace (bv_unsigned sp + -64 + 64) with (bv_unsigned sp) in STK by lia. exact STK.
    - intros a Ha. left. exact Ha.
  Qed.

  Lemma inv_cpost_e : forall m st d LBL fc g, INVC m st d LBL fc g ->
    cpost sp tp LB LBL0 Xe lo m0 st d m LBL fc B.
  Proof using ENT0 LAWS.
    intros m st d LBL fc g INV.
    pose proof (inv_mi m st d LBL fc g INV) as MIF.
    destruct INV as (_ & CP & _ & _ & _ & FR & _).
    destruct pre0_facts as (HAT & Hlo & _ & HS & _). rewrite depth_val in Hlo.
    destruct ent_push as (MU1 & WM1 & _).
    pose proof (@ATOP_lo rc) as AL.
    apply (post_wf DEPTH GzWriteDS.GZWRITE_TICKS_D m0 st0 d0 LB LBL0 ra sp spk tp fc0 fc lo B m1 m m Xe Xe st d LBL
             PRE0).
    - rewrite spk_val, depth_val. lia.
    - intros x Hx _. apply MU1. cbn [Frame.outside]. rewrite spk_val in Hx. split; [lia| exact I].
    - exact WM1.
    - apply (cpost_shrink spk tp LB LBL0 LBL Xe Fr lo B m1 m st d fc CP).
      intros a [Hc HnL]. right. rewrite spk_val. split; [exact Hc| exact HnL].
    - intros x _ _. reflexivity.
    - apply wmono_refl.
    - exact MIF.
    - rewrite spk_val. pose proof (stk_of_rw_cells _ _ _ _ FR) as STK. rewrite frame_size in STK.
      replace (bv_unsigned sp + -64 + 64) with (bv_unsigned sp) in STK by lia. exact STK.
    - intros a Ha. left. exact Ha.
  Qed.

  Lemma inv_wr_inv_h : forall m st d LBL fc g, INVC m st d LBL fc g ->
    cpre DEPTH GzWriteDS.GZWRITE_TICKS_D m0 st0 d0 LB LBL0 ra sp tp fc0 lo B
    /\ mem_inv psegsUS m /\ stk psegsUS m lo (bv_unsigned sp - 64)
    /\ rw_cells psegsUS m (bv_unsigned sp - 64) [C8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ cpost sp tp LB LBL0 Xe lo m0 st d m LBL fc B
    /\ GzCallP.gz_bkeep d0 d LBL0 Xe /\ GzCallP.gz_lkeep bmapS d0 d LBL0 LBL.
  Proof using ENT0 LAWS.
    intros m st d LBL fc g INV.
    pose proof (inv_cpost_e m st d LBL fc g INV) as CPE.
    pose proof (inv_mi m st d LBL fc g INV) as MI.
    pose proof spk_val as SK.
    destruct INV as (_ & CP & BK & LK & _ & FR & _).
    destruct CP as ((_ & STK & _) & _). rewrite SK in STK.
    replace (bv_unsigned sp - 64) with (bv_unsigned sp + -64) by lia.
    split; [exact PRE0|]. split; [exact MI|]. split; [exact STK|]. split; [exact FR|].
    split; [exact CPE|]. split; [exact BK| exact LK].
  Qed.

  Lemma fp_not_kept : forall m st d LBL fc g x, INVC m st d LBL fc g -> gzfp (Lof d LBL) p g x ->
    rclientS LB (bv_unsigned sp) x -> ~ Xe x -> False.
  Proof using ENT0 LAWS.
    intros m st d LBL fc g x INV Hf RC NX.
    pose proof (inv_heap m st d LBL fc g INV) as RH.
    destruct INV as (_ & _ & _ & _ & FP & _ & SB & _).
    destruct (FP x Hf) as [He|Hn]; [exact (NX He)|].
    pose proof (in_blks_app_l LB LBL x (fp_listed d LBL g x SB Hf)) as HIN.
    pose proof (heap_below st (LB ++ LBL) m x RH HIN) as HB.
    apply (L_RCLIENT_FRESH st LB (LB ++ LBL) m (bv_unsigned sp) x RH HIN); [| lia| exact RC].
    intros (k & Hk & Hka). apply Hn. exists k. split; [apply in_or_app; left; exact Hk| exact Hka].
  Qed.

  Lemma comp_pre_dir : forall m st d LBL fc g buf len a left (ext : list Z),
    INVC m st d LBL fc g -> gz_next_in g = GpAt a -> 0 < gz_avail_in g <= left ->
    0 < buf -> buf <= a -> a + left <= buf + len -> len < 2 ^ 31 -> buf + len < 2 ^ 63 ->
    bytes_at psegsUS m a (zbytes ext) -> GzWrite_m.byte_list ext -> left <= Z.of_nat (length ext) ->
    GzCallP.gz_str_kept AddrUS.d_fabsent sched_fp rclientS LB sp tp buf len ->
    (forall x, buf <= x < buf + len -> ~ Xe x) ->
    (forall a', gz_next_in g = GpAt a' -> 0 < gz_avail_in g ->
       0 < a' /\ gz_avail_in g < 2 ^ 31 /\ a' + gz_avail_in g < 2 ^ 63
       /\ bytes_at psegsUS m a' (zbytes (GzWrite_m.zfirst (gz_avail_in g) ext)) /\ GzWrite_m.byte_list ext
       /\ gz_avail_in g <= Z.of_nat (length ext)
       /\ GzCallP.gz_str_kept AddrUS.d_fabsent sched_fp rclientS LB spk tp a' (gz_avail_in g)
       /\ (forall x, a' <= x < a' + gz_avail_in g -> ~ gzfp (Lof d LBL) p g x))
    /\ ((forall a', gz_next_in g <> GpAt a') \/ gz_avail_in g = 0 -> ext = []).
  Proof using ENT0 LAWS.
    intros m st d LBL fc g buf len a left ext INV Ea Hav Hb0 Hba Hal Hl Hbl BY BL Hle KEPT NX.
    pose proof spk_val as SK. destruct pre0_facts as (_ & _ & _ & HS & _).
    split.
    - intros a' Ea' _. rewrite Ea in Ea'. injection Ea' as <-.
      split; [lia|]. split; [lia|]. split; [lia|].
      split.
      { unfold zbytes, GzWrite_m.zfirst. rewrite <- firstn_map.
        pose proof (InitMem.bytes_at_slice psegsUS m a (map (Z_to_bv 8) ext) 0 (Z.to_nat (gz_avail_in g)) BY
                      ltac:(rewrite length_map; lia)) as S.
        rewrite Z.add_0_r in S. cbn [skipn] in S. exact S. }
      split; [exact BL|]. split; [lia|]. split.
      + intros x Hx. destruct (KEPT x ltac:(lia)) as (RC & NXS). split; [| exact NXS].
        apply (L_RCLIENT_MONO LB LB (bv_unsigned sp) (bv_unsigned spk) x RC); [lia| exact (fun H => H)].
      + intros x Hx Hf. destruct (KEPT x ltac:(lia)) as (RC & _).
        exact (fp_not_kept m st d LBL fc g x INV Hf RC (NX x ltac:(lia))).
    - intros [Hn|H0]; [exfalso; exact (Hn a Ea)| lia].
  Qed.

  Lemma memcpy_pre : forall m st d LBL fc g pa ma ia oa q copy a (ext : list Z),
    INVC m st d LBL fc g -> whandle m d LBL p g -> gz_size g <> 0 ->
    gzrest psegsUS gz_defrep gz_infrep m (Lof d LBL) p g pa ma ia oa ->
    gz_next_in g = GpBuf q -> 0 <= copy -> q + gz_avail_in g + copy <= gz_size g ->
    bytes_at psegsUS m a (zbytes ext) -> copy <= Z.of_nat (length ext) ->
    GzCallP.gz_str_kept AddrUS.d_fabsent sched_fp rclientS LB sp tp a copy ->
    (forall x, a <= x < a + copy -> ~ Xe x) ->
    (exists junk : list byte, rw_cells psegsUS m (ia + q + gz_avail_in g) [CB (Z.to_nat copy) junk])
    /\ bytes_at psegsUS m a (firstn (Z.to_nat copy) (zbytes ext))
    /\ length (firstn (Z.to_nat copy) (zbytes ext)) = Z.to_nat copy
    /\ (a + copy <= ia + q + gz_avail_in g \/ ia + q + gz_avail_in g + copy <= a)
    /\ 0 < ia /\ ia + q + gz_avail_in g + copy < 2 ^ 64
    /\ mem_inv psegsUS m.
  Proof using ENT0 LAWS.
    intros m st d LBL fc g pa ma ia oa q copy a ext INV HW HSZ HREST Eq Hc0 Hcs BY Hle KEPT NX.
    pose proof (inv_heap m st d LBL fc g INV) as RH.
    pose proof (inv_mi m st d LBL fc g INV) as MI.
    pose proof HW as (_ & Hrep & _ & ((W & _) & _) & HIH).
    destruct W as (_ & _ & _ & _ & _ & _ & _ & _ & _ & W1).
    destruct (W1 HSZ) as (HSW & (b & bs & Ein & Lbs & _) & HP & _).
    unfold GzWrite_m.zlen in Lbs.
    assert (QA : 0 <= q /\ 0 <= gz_avail_in g).
    { destruct HP as [(A0 & [E|(q' & E & Hq')])|(q' & E & Hq' & Ha & _)]; rewrite Eq in E; try discriminate;
        injection E as <-; lia. }
    destruct HREST as (_ & _ & _ & HBUF & _).
    assert (BT : gz_bufs g = true) by (unfold gz_bufs; destruct (Z.eqb_spec (gz_size g) 0); [contradiction| reflexivity]).
    destruct (HBUF BT) as (HBI & _). rewrite Ein in HBI. unfold buf_ok in HBI.
    set (lo1 := fst (gz_in_live g)) in HBI. set (hi1 := snd (gz_in_live g)) in HBI.
    destruct HBI as ((k & Ek & Eka & Eks) & (L0 & L1) & L2 & j1 & j2 & RW).
    pose proof (L_BMAP_IN _ _ _ _ Ek) as Ik.
    assert (IkA : In k (LB ++ LBL)) by (apply in_or_app; right; exact Ik).
    destruct (L_RHEAP_BELOW st (LB ++ LBL) m k RH IkA) as (K0 & K1 & K2).
    pose proof (L_RHEAP_POS st (LB ++ LBL) m k RH IkA) as KP.
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    set (off := q + gz_avail_in g).

    assert (Nself : b <> gz_self g).
    { destruct HIH as (ND & _). apply (proj1 (NoDup_ListNoDup _)) in ND.
      change (gz_blks g) with (gz_self g :: gz_owned g) in ND. apply NoDup_cons_iff in ND. destruct ND as (NI & _).
      intros E. apply NI. rewrite <- E. exact (in_owned_in g b bs Ein). }
    assert (Wfp : forall x, ia <= x < ia + blk_size k -> gzfp (Lof d LBL) p g x).
    { intros x Hx. right. exists b, k. split; [change (gz_blks g) with (gz_self g :: gz_owned g); right;
                                              exact (in_owned_in g b bs Ein)|].
      split; [exact Nself|]. split; [exact Ek| lia]. }
    split.
    { match type of RW with rw_cells _ _ _ ?cs => set (CS := cs) in RW end.
      pose proof (cells_bytes_length _ (proj1 (proj1 RW))) as LB0. unfold CS in LB0.
      cbn [cells_size csize Nat.add] in LB0.
      pose proof (InitMem.bytes_at_slice psegsUS m ia (cells_bytes CS) (Z.to_nat off) (Z.to_nat copy) (proj2 (proj1 RW))
                    ltac:(unfold CS; rewrite LB0; lia)) as S.
      exists (firstn (Z.to_nat copy) (skipn (Z.to_nat off) (cells_bytes CS))).
      apply InitMem.rw_cells_of_parts.
      - cbn [cells_wf cell_wf]. split; [| exact I]. rewrite length_firstn, length_skipn. unfold CS. rewrite LB0.
        unfold off. clear - Hc0 Hcs QA L0 L1 L2 Lbs HSW. lia.
      - cbn [cells_bytes cbytes]. rewrite app_nil_r. rewrite Z2Nat.id in S by lia. unfold off in S.
        replace (ia + q + gz_avail_in g) with (ia + (q + gz_avail_in g)) by lia. exact S.
      - cbn [cells_size csize]. apply (InitMem.wr_at_sub psegsUS m ia (Z.of_nat (length bs))).
        + destruct RW as (_ & WR). unfold CS in WR. cbn [cells_size csize] in WR.
          replace (Z.to_nat lo1 + (Z.to_nat (hi1 - lo1) + (length bs - Z.to_nat hi1 + 0)))%nat with (length bs) in WR by lia.
          exact WR.
        + lia.
        + lia. }
    split.
    { pose proof (InitMem.bytes_at_slice psegsUS m a (zbytes ext) 0 (Z.to_nat copy) BY
                    ltac:(unfold zbytes; rewrite length_map; lia)) as S.
      rewrite Z.add_0_r in S. cbn [skipn] in S. exact S. }
    split; [unfold zbytes; rewrite length_firstn, length_map; lia|].
    split.
    { destruct (Z.le_gt_cases copy 0) as [C0|C0];
        [destruct (Z.le_gt_cases (a + copy) (ia + off)); [left| right]; unfold off in *; lia|].
      destruct (Z.le_gt_cases (a + copy) (ia + off)) as [D1|D1]; [left; unfold off in D1; lia|].
      destruct (Z.le_gt_cases (ia + off + copy) a) as [D2|D2]; [right; unfold off in D2; lia|].
      exfalso. set (x := Z.max a (ia + off)).
      destruct (KEPT x ltac:(unfold x; lia)) as (RC & _).
      exact (fp_not_kept m st d LBL fc g x INV (Wfp x ltac:(unfold x, off in *; lia)) RC (NX x ltac:(unfold x; lia))). }
    split; [lia|]. split; [unfold off in *; lia| exact MI].
  Qed.

  End Entry.
  End Laws.

  Lemma gzw_inv_init : H.gzw_inv_init_stmt RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
                         gz_defrep gz_infrep.
  Proof. unfold H.gzw_inv_init_stmt. intros. eapply inv_init; eassumption. Qed.
  Lemma gzw_inv_pre : H.gzw_inv_pre_stmt RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS.
  Proof. unfold H.gzw_inv_pre_stmt. intros. eapply inv_pre; eassumption. Qed.
  Lemma gzw_inv_store : H.gzw_inv_store_stmt RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
                          gz_defrep gz_infrep.
  Proof. unfold H.gzw_inv_store_stmt. intros. eapply inv_store; eassumption. Qed.
  Lemma gzw_inv_store_in : H.gzw_inv_store_in_stmt RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S
                             rclientS gz_defrep gz_infrep.
  Proof. unfold H.gzw_inv_store_in_stmt. intros. eapply inv_store_in; eassumption. Qed.
  Lemma gzw_inv_post : H.gzw_inv_post_stmt RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
                         gz_defrep gz_infrep.
  Proof. unfold H.gzw_inv_post_stmt. intros. eapply inv_post; eassumption. Qed.
  Lemma gzw_inv_bytes : H.gzw_inv_bytes_stmt RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
                          gz_defrep gz_infrep.
  Proof. unfold H.gzw_inv_bytes_stmt. intros. eapply inv_bytes; eassumption. Qed.
  Lemma gzw_inv_exit : H.gzw_inv_exit_stmt RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
                         gz_defrep gz_infrep.
  Proof. unfold H.gzw_inv_exit_stmt. intros. eapply inv_exit; eassumption. Qed.
  Lemma gzw_comp_pre_dir : H.gzw_comp_pre_dir_stmt RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S
                             rclientS gz_defrep gz_infrep.
  Proof. unfold H.gzw_comp_pre_dir_stmt. intros. eapply comp_pre_dir; eassumption. Qed.
  Lemma gzw_memcpy_pre : H.gzw_memcpy_pre_stmt RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S
                           rclientS gz_defrep gz_infrep.
  Proof. unfold H.gzw_memcpy_pre_stmt. intros. eapply memcpy_pre; eassumption. Qed.
End GzWriteHandleProofPc.
