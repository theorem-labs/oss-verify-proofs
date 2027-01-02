(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzReadFuelSPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadLoopInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap StrError GzErrorS GzReadM GzReadFuel GzRunFacts SysState
  GzReadRun GzRdSFuel GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadSegP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallConcP GzReadP GzReadPW2 GzZrC0 GzZrC1 GzZrC1b
  GzZrC9a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate ProgDeps.bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma rc_cover : forall (lenl : Z) (g : gzst),
  GzReadLoopInvP.C_HAVE lenl g \/ GzReadLoopInvP.C_EOF lenl g \/ GzReadLoopInvP.C_FETCH lenl g
  \/ GzReadLoopInvP.C_COPYD lenl g \/ GzReadLoopInvP.C_GZIPD lenl g.
Proof.
  intros lenl g.
  unfold GzReadLoopInvP.C_HAVE, GzReadLoopInvP.C_EOF, GzReadLoopInvP.C_FETCH, GzReadLoopInvP.C_COPYD,
    GzReadLoopInvP.C_GZIPD.
  destruct (Z.eq_dec (gz_have g) 0) as [H0|H0]; [| left; exact H0]. right.
  assert (ED : (gz_eof g <> 0 /\ gz_avail_in g = 0) \/ ~ (gz_eof g <> 0 /\ gz_avail_in g = 0)).
  { destruct (Z.eq_dec (gz_eof g) 0) as [E|E]; destruct (Z.eq_dec (gz_avail_in g) 0) as [A|A].
    - right. intros [X _]. exact (X E).
    - right. intros [X _]. exact (X E).
    - left. split; assumption.
    - right. intros [_ X]. exact (A X). }
  destruct ED as [ED|ED]; [left; exact (conj H0 ED)| right].
  destruct (Z.eq_dec (gz_how g) LOOK) as [HL|HL].
  { left. split; [exact H0|]. split; [exact ED| left; exact HL]. }
  destruct (Z_lt_dec (Z.min lenl 4294967295) (2 * gz_size g)) as [HS|HS].
  { left. split; [exact H0|]. split; [exact ED| right; exact HS]. }
  right. destruct (Z.eq_dec (gz_how g) COPY) as [HC|HC].
  - left. split; [exact H0|]. split; [exact ED|]. split; [exact HL|]. split; [lia| exact HC].
  - right. split; [exact H0|]. split; [exact ED|]. split; [exact HL|]. split; [lia| exact HC].
Qed.

Section Compose.
  Context {rc : runConstT}.
  Variables (Dr Tr : Z).
  Variables (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (fc0 : bv 32) (lo B p : Z)
            (g0 : gzst) (b len : Z) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (m1 : mem).
  Variable f : nat.

  Hypothesis H_ENTRY : GzReadLoopInvP.ENTRYF Dr d0 LB LBL0 sp tp lo B p g0 b len f.

  #[local] Notation TURN :=
    (GzReadLoopInvP.TURN_stmt Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f).
  #[local] Notation LOOP_OK :=
    (GzReadLoopInvP.LOOP_OK_stmt Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f).

   
  Hypothesis H_THAVE : TURN GzReadLoopInvP.C_HAVE.
  Hypothesis H_TEOF : TURN GzReadLoopInvP.C_EOF.
  Hypothesis H_TFETCH : TURN GzReadLoopInvP.C_FETCH.
  Hypothesis H_TCOPYD : TURN GzReadLoopInvP.C_COPYD.
  Hypothesis H_TGZIPD : TURN GzReadLoopInvP.C_GZIPD.

   
  Lemma rc_loop_ok : forall fuel : nat, LOOP_OK fuel.
  Proof using H_ENTRY H_THAVE H_TEOF H_TFETCH H_TCOPYD H_TGZIPD.
    induction fuel as [|fuel IH].
    - intros acc g d st LBL fc m ms INV HL FU TB MS. exfalso.
      destruct FU as [J R].
      destruct INV as (_ & _ & (_ & _ & BL) & _).
      pose proof H_ENTRY as (_ & _ & _ & _ & _ & HLEN & _).
      pose proof (GzReadFuelSPf.rphi_lt_fuel (len - Z.of_nat (length acc)) g (ZHooksS.gs0 d) J ltac:(lia)) as RP.
      lia.
    - intros acc g d st LBL fc m ms INV HL FU TB MS.
      destruct (rc_cover (len - Z.of_nat (length acc)) g) as [C|[C|[C|[C|C]]]].
      + exact (H_THAVE fuel IH acc g d st LBL fc m ms INV HL FU TB C MS).
      + exact (H_TEOF fuel IH acc g d st LBL fc m ms INV HL FU TB C MS).
      + exact (H_TFETCH fuel IH acc g d st LBL fc m ms INV HL FU TB C MS).
      + exact (H_TCOPYD fuel IH acc g d st LBL fc m ms INV HL FU TB C MS).
      + exact (H_TGZIPD fuel IH acc g d st LBL fc m ms INV HL FU TB C MS).
  Qed.

   
  #[local] Abbreviation PS := GzCallConcP.gzc_psegs.
  #[local] Notation Lof d LBL := (GzCallConcP.gzc_bmap (DState.d_blocks d) LBL).
  #[local] Notation spk := (Z_to_bv 64 (bv_unsigned sp + -112)).
  #[local] Notation INVR :=
    (GzReadLoopInvP.INVR Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1).
  Hypothesis PRE0 : GzZrC0.ZCPRE Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B.
  Hypothesis HDr : 112 <= Dr.
  Hypothesis MU1 : Frame.munch [(bv_unsigned sp - 112, bv_unsigned sp)] m0 m1.
  Hypothesis WM1 : Frame.wmono PS m0 m1.

  Lemma rc_post : forall (acc : list Z) (gF : gzst) (mF : mem) (stF : PState) (dF : DS) (LBLF : list block) (fcF : bv 32),
    INVR mF stF dF LBLF fcF gF acc ->
    GzZrC1.ZCPOSTC sp tp LB LBL0 (fun a => gzfp (Lof d0 LBL0) p g0 a \/ GzReadP.in_buf b len a) lo m0 stF dF mF LBLF fcF B
    /\ GzCallP.gz_lkeep GzCallConcP.gzc_bmap d0 dF LBL0 LBLF
    /\ GzStateP.gz_in_heap (Lof dF LBLF) gF LBLF
    /\ GzCallP.gz_bkeep d0 dF LBL0 (fun a => gzfp (Lof d0 LBL0) p g0 a)
    /\ GzReadPW2.blk_mkeep g0 gF (Lof d0 LBL0) (Lof dF LBLF).
  Proof using PRE0 HDr MU1 WM1.
    intros acc gF mF stF dF LBLF fcF (INV & HRH & _ & _ & _).
    destruct INV as (_ & CP & _ & LK & _ & FR & _ & MK & _ & BK0).
    destruct (GzZrC1b.zcpre_mem Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B PRE0) as (MI0 & ST0 & Hlo).
    pose proof PRE0 as [DP XP]. destruct DP as (_ & _ & _ & _ & HSPB & _). destruct XP as (_ & _ & _ & _ & HB47 & _).
    pose proof (SysStep.stk_lo_nonneg _ _ _ _ ST0) as LO0.
    assert (SPR : bv_unsigned sp <= 2^47) by lia.
    assert (Espk : bv_unsigned spk = bv_unsigned sp + -112) by (apply unsigned_lit; lia).
    pose proof CP as CP0. destruct CP0 as [DPF _]. destruct DPF as (MIF & _).
     
    pose proof (GzZrC1.cpost_shrink spk tp LB LBL0 LBLF (GzReadLoopInvP.Xe d0 LBL0 p g0 b len)
                  (GzReadLoopInvP.Fr LB LBL0 sp) lo B m1 mF stF dF fcF CP (fun a Ha => or_intror Ha)) as CPe.
    split.
    { apply (GzZrC9a.zpost_wf Dr Tr m0 st0 d0 LB LBL0 ra sp spk tp fc0 fcF lo B m1 mF mF
               (GzReadLoopInvP.Xe d0 LBL0 p g0 b len)
               (fun a => gzfp (Lof d0 LBL0) p g0 a \/ GzReadP.in_buf b len a) stF dF LBLF PRE0).
      - rewrite Espk. lia.
      - intros x Hx _. apply MU1. cbn [outside]. rewrite Espk in Hx. split; [lia| exact I].
      - exact WM1.
      - exact CPe.
      - intros x _ _. reflexivity.
      - apply wmono_refl.
      - exact MIF.
      - rewrite Espk. destruct FR as (j & FRc).
        pose proof (Frame.stk_of_rw_cells _ _ _ _ FRc) as STK.
        cbn [cells_size csize] in STK.
        replace (bv_unsigned sp + -112 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 0))))))))))))))) with (bv_unsigned sp) in STK by lia.
        exact STK.
      - intros a Ha. left. exact Ha. }
    split; [exact LK|].
    split.
    { destruct HRH as (_ & (NDb & HIN & INJ) & _).
      split; [exact NDb|]. split; [| exact INJ].
      intros b0 Hb0. destruct (HIN b0 Hb0) as (k & Ek & _). exists k. split; [exact Ek| exact (LibBlkMap.bmap_In _ _ _ _ Ek)]. }
    split; [exact BK0|].
    exact MK.
  Qed.

   
  Definition RDPOST (r : (list Z * gzst) * DS) (st' : PState) (ms' : machine_state) : Prop :=
    let '(res, d') := r in
    exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32)
           (m' : mem) (LBL' : list block),
      ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (GzReadP.wz (Z.of_nat (length (fst res)))) a1' a2' a3' a4' a5' a6' a7'
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
               F' (ret_pc ra) fc' None m' (seg_rom PS)
      /\ GzZrC1.ZCPOSTC sp tp LB LBL0 (fun a => gzfp (Lof d0 LBL0) p g0 a \/ GzReadP.in_buf b len a) lo m0 st' d' m' LBL' fc' B
      /\ GzCallP.gz_lkeep GzCallConcP.gzc_bmap d0 d' LBL0 LBL'
      /\ GzStateP.gz_in_heap (Lof d' LBL') (snd res) LBL'
      /\ GzCallP.gz_bkeep d0 d' LBL0 (fun a => gzfp (Lof d0 LBL0) p g0 a)
      /\ (GzReadPW2.rd_hpostW2 PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC snd p res m' (Lof d' LBL')
          /\ GzReadP.buf_bytes PS b (fst res) m' /\ GzReadPW2.blk_mkeep g0 (snd res) (Lof d0 LBL0) (Lof d' LBL')
          /\ (exists junk, rw_cells PS m' b [CB (Z.to_nat len) junk]) /\ Z.of_nat (length (fst res)) <= len).

   
  Hypothesis H_BUFJOIN : forall (m : mem) (acc : list Z),
    GzReadLoopInvP.BUFR b len m acc -> exists junk, rw_cells PS m b [CB (Z.to_nat len) junk].

   
  Lemma rc_final : forall (acc : list Z) (gF : gzst) (mF : mem) (stF : PState) (dF : DS) (LBLF : list block)
      (fcF : bv 32) (ms' : machine_state),
    INVR mF stF dF LBLF fcF gF acc -> GzReadLoopInvP.RETMS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms'
                                         (Z.of_nat (length acc)) mF fcF ->
    RDPOST ((acc, gF), dF) stF ms'.
  Proof using PRE0 HDr MU1 WM1 H_BUFJOIN.
    intros acc gF mF stF dF LBLF fcF ms' INV RET.
    destruct (rc_post acc gF mF stF dF LBLF fcF INV) as (CP & LK & HIN & BK & MK).
    destruct INV as (_ & HRH & BUF & _ & _).
    destruct RET as (F' & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & ERET).
    cbn [RDPOST fst snd].
    exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F', fcF, mF, LBLF.
    split; [exact ERET|]. split; [exact CP|]. split; [exact LK|]. split; [exact HIN|]. split; [exact BK|].
    destruct HRH as (REP & _ & (RHI & MSG) & (WB & WQ & UI) & CPY & _).
    split; [unfold GzReadPW2.rd_hpostW2, GzReadP.rd_hpost; cbn [snd]; tauto|].
    split; [exact (proj1 BUF)|]. split; [exact MK|].
    split; [exact (H_BUFJOIN mF acc BUF)| exact (proj2 (proj2 BUF))].
  Qed.

   
  #[local] Abbreviation strerr := StrError.strerror_m.
  #[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
  Definition TAIL (r : list Z * gzst) : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS (list Z * gzst) :=
    fun hk => let '(bytes, g1) := r in
      let got := Z.of_nat (length bytes) in
      let g2 := if (negb (len - got =? 0)) && (negb (gz_eof g1 =? 0)) then gz_set_past 1 g1 else g1 in
      ZIface.sret (bytes, g2).
  #[local] Notation LOOPM fuel lenl acc g :=
    (fun hk => GzReadM.gz_read_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
                 fuel f lenl acc g).

  Hypothesis H_EXIT :
    GzReadLoopInvP.EXIT_stmt Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.

  Lemma rc_main_path : forall (g : gzst) (d : DS) (st : PState) (LBL : list block) (fc : bv 32) (m : mem)
      (n1 j1 : Z) (own1 : list N) (R1 : list Z * gzst -> list N -> Prop) (ms : machine_state),
    SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
    GzRunFacts.gz_runL n1 j1 ZHooksD.G0 (LOOPM f len [] g) own1 R1 ->
    INVR m st d LBL fc g [] -> 0 < len ->
    GzReadLoopInvP.FUELR f len g d ->
    GzReadLoopInvP.TICKB d0 (LOOPM f len [] g) d ->
    GzReadLoopInvP.MAINMS sp gp tp p ms len b 0 m fc ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                (fun hk => ZIface.sbind (LOOPM f len [] g hk) (fun r => TAIL r hk)) d)
      st RDPOST ms.
  Proof using H_ENTRY H_THAVE H_TEOF H_TFETCH H_TCOPYD H_TGZIPD PRE0 HDr MU1 WM1 H_BUFJOIN H_EXIT.
    intros g d st LBL fc m n1 j1 own1 R1 ms SW RL INV HL FU TB MS.
    pose proof (rc_loop_ok f [] g d st LBL fc m ms INV) as LO.
    assert (E1 : len - Z.of_nat (length ([] : list Z)) = len) by (cbn [length Z.of_nat]; lia).
    assert (E2 : b + Z.of_nat (length ([] : list Z)) = b) by (cbn [length Z.of_nat]; lia).
    assert (E3 : Z.of_nat (length ([] : list Z)) = 0) by reflexivity.
    rewrite E1, E2, E3 in LO.
    apply (GzLiftSeqP.gzl_seq raw_malloc raw_free PS _ _ ZHooksD.G0 _ TAIL d n1 j1 0 0 own1 R1 (fun _ => [])
             (fun _ _ _ => True) st (GzReadLoopInvP.QEXIT Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
                                        s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1) RDPOST ms SW RL).
    - intros [bytes g1] kept _. unfold TAIL. apply GzRunFacts.gz_runL_ret; [lia| lia| exact I].
    - intros [bytes g1]. unfold TAIL. apply GzRunFacts.gz_lfr_ret.
    - exact (LO HL FU TB MS).
    - intros [acc' g'] d1 st1 ms1 (m' & LBL' & fc' & INV' & EX).
      unfold TAIL. apply ZliftSKitP.zliftS_ret. apply implM_ret.
      eapply evt_mono; [exact (H_EXIT acc' g' d1 st1 LBL' fc' m' ms1 INV' EX)|].
      intros ms' (m'' & INV'' & RET). exact (rc_final acc' _ m'' st1 d1 LBL' fc' ms' INV'' RET).
  Qed.

   
  Lemma rc_tickb_tail : forall (mr : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS (list Z * gzst)) (d : DS),
    GzReadLoopInvP.TICKB d0 (fun hk => ZIface.sbind (mr hk) (fun r => TAIL r hk)) d -> GzReadLoopInvP.TICKB d0 mr d.
  Proof using Type.
    intros mr d (r & gh & E & T).
    unfold ZIface.sbind in E.
    destruct (mr (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)) eqn:Em; cbn [Prog.mbind] in E; try discriminate.
    match type of Em with _ = Prog.MRet ?x => destruct x as [[bytes g1] gh1] end.
    cbn [fst snd] in E. unfold TAIL in E. cbn in E. injection E as _ <-.
    exists (bytes, g1), gh1. split; [exact Em| exact T].
  Qed.

   
  Definition KSK (r0 : Z * gzst) : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS (list Z * gzst) :=
    fun hk => let '(rc0, g1) := r0 in
      if rc0 =? -1 then ZIface.sret ([], g1) else ZIface.sbind (LOOPM f len [] g1 hk) (fun r => TAIL r hk).

  Hypothesis H_SKIP :
    GzReadLoopInvP.SKIP_OK_stmt Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f.
   
  Hypothesis H_LOOPRUN : forall g : gzst, 0 < len -> GzReadRun.gz_rhinvE g /\ GzReadRun.gz_rdW g ->
    GzRunFacts.gz_runL 7 7 ZHooksD.G0 (LOOPM f len [] g) (gz_blks g) (fun _ _ => True).
  Hypothesis H_LTRUN : forall g : gzst, 0 < len -> GzReadRun.gz_rhinvE g /\ GzReadRun.gz_rdW g ->
    GzRunFacts.gz_runL 7 7 ZHooksD.G0 (fun hk => ZIface.sbind (LOOPM f len [] g hk) (fun r => TAIL r hk)) (gz_blks g)
      (fun _ _ => True).
  Hypothesis H_LTLFR : forall g : gzst,
    GzRunFacts.gz_lfr ZHooksD.G0 (fun hk => ZIface.sbind (LOOPM f len [] g hk) (fun r => TAIL r hk)).
   
  Hypothesis H_FUELI : forall (m : mem) (d : DS) (LBL : list block) (g : gzst),
    GzReadLoopInvP.RHND LB p m d LBL g -> GzReadLoopInvP.FUELR f len g d.

  Lemma rc_skip_path : forall (sf : nat) (ms : machine_state),
    0 < len ->
    INVR m1 st0 d0 LBL0 fc0 g0 [] -> 0 < gz_skip g0 -> (GzRdSFuel.GZ_RD_SFUEL g0 <= sf)%nat ->
    GzReadFuelSPf.fj g0 (ZHooksS.gs0 d0) ->
    GzReadLoopInvP.SKIPMS sp gp tp p b len ms (gz_skip g0) m1 fc0 ->
    GzReadLoopInvP.TICKB d0 (fun hk => ZIface.sbind (GzReadM.gz_skip_m strerr gzerr (@GzReadFuel.rd_look strerr)
                                                     (@GzReadFuel.rd_decomp strerr f) hk sf f g0)
                                      (fun r => KSK r hk)) d0 ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                (fun hk => ZIface.sbind (GzReadM.gz_skip_m strerr gzerr (@GzReadFuel.rd_look strerr)
                                           (@GzReadFuel.rd_decomp strerr f) hk sf f g0)
                             (fun r => KSK r hk)) d0) st0 RDPOST ms.
  Proof using H_ENTRY H_THAVE H_TEOF H_TFETCH H_TCOPYD H_TGZIPD PRE0 HDr MU1 WM1 H_BUFJOIN H_EXIT H_SKIP H_LOOPRUN
    H_LTRUN H_LTLFR H_FUELI.
    intros sf ms HL INV HS SF FJ SKM TB.
    refine (H_SKIP (list Z * gzst)%type KSK RDPOST 7 7 (fun r1 => gz_blks (snd r1)) (fun _ _ _ => True) _ _ _ _ _
              sf g0 d0 st0 LBL0 fc0 m1 ms INV HS SF FJ SKM TB).
    - intros [rc0 g1] IW. unfold KSK. destruct (rc0 =? -1).
      + apply GzRunFacts.gz_runL_ret; [lia| lia| exact I].
      + exact (H_LTRUN g1 HL IW).
    - intros [rc0 g1]. unfold KSK. destruct (rc0 =? -1); [apply GzRunFacts.gz_lfr_ret| exact (H_LTLFR g1)].
    - lia.
    - intros g1 d1 st1 LBL1 fc1 m' ms1 INV1 SK0 MS1 TB1.
      cbv beta iota zeta delta [KSK] in TB1 |- *. cbn [Z.eqb] in TB1 |- *.
      destruct INV1 as (INK1 & HRH1 & BUF1 & POS1 & BAP1).
      pose proof HRH1 as (_ & _ & (RHI1 & MSG1) & RDW1 & _ & (_ & SW1 & _) & _).
      apply (rc_main_path g1 d1 st1 LBL1 fc1 m' 7 7 (gz_blks g1) (fun _ _ => True) ms1 SW1
               (H_LOOPRUN g1 HL (conj (conj RHI1 MSG1) RDW1)) (conj INK1 (conj HRH1 (conj BUF1 (conj POS1 BAP1)))) HL
               (H_FUELI m' d1 LBL1 g1 HRH1) (rc_tickb_tail _ d1 TB1) MS1).
    - intros rc1 g1 d1 st1 LBL1 fc1 m' ms1 Erc INV1 RET1 _. subst rc1.
      cbv beta iota zeta delta [KSK]. cbn [Z.eqb].
      apply ZliftSKitP.zliftS_ret. apply implM_ret. apply evt_done.
      exact (rc_final [] g1 m' st1 d1 LBL1 fc1 ms1 INV1 RET1).
  Qed.

   
  Hypothesis H_INIT :
    GzReadLoopInvP.INIT_stmt Dr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.

   
  Definition ENTRY_AT : Prop :=
    mem_inv PS m1 /\ stk PS m1 lo (bv_unsigned sp + -112)
    /\ GzReadSegP.grd_frame m1 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    /\ GzReadP.rep PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m0 (Lof d0 LBL0) p g0
    /\ GzStateP.gz_in_heap (Lof d0 LBL0) g0 (LB ++ LBL0)
    /\ GzReadM.gz_rhinv g0 /\ GzReadRun.gz_wq g0 /\ GzReadRun.gz_ui g0 /\ GzReadRun.gz_msgok g0 /\ GzReadRun.gz_rdWB g0
    /\ (gz_how g0 = COPY -> gz_avail_in g0 = 0)
    /\ (gz_how g0 <> COPY -> gz_eof g0 <> 0 -> gz_again g0 = 0 \/ gz_avail_in g0 = 0)
    /\ GzBoundS.gz_bndU g0 /\ (gz_size g0 = 0 -> gz_how g0 = LOOK /\ gz_again g0 = 0)
    /\ GzReadPW2.rd_f2s g0 d0
    /\ (exists junk, rw_cells PS m0 b [CB (Z.to_nat len) junk]).

  Lemma rc_init : ENTRY_AT -> INVR m1 st0 d0 LBL0 fc0 g0 [].
  Proof using H_INIT MU1 WM1.
    intros (MI & ST & FR & REP & HIN & RHI & WQ & UI & MSG & WB & CPY & EA & BND & SZ & F2 & BUF).
    exact (H_INIT MU1 WM1 MI ST FR REP HIN RHI WQ UI MSG WB CPY EA BND SZ F2 BUF).
  Qed.

  Lemma rc_after_main : forall ms : machine_state,
    ENTRY_AT -> 0 < len ->
    GzReadLoopInvP.TICKB d0 (fun hk => ZIface.sbind (LOOPM f len [] g0 hk) (fun r => TAIL r hk)) d0 ->
    GzReadLoopInvP.MAINMS sp gp tp p ms len b 0 m1 fc0 ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                (fun hk => ZIface.sbind (LOOPM f len [] g0 hk) (fun r => TAIL r hk)) d0) st0 RDPOST ms.
  Proof using H_ENTRY H_THAVE H_TEOF H_TFETCH H_TCOPYD H_TGZIPD PRE0 HDr MU1 WM1 H_BUFJOIN H_EXIT H_LOOPRUN H_FUELI
    H_INIT.
    intros ms EA HL TB MS.
    pose proof (rc_init EA) as INV.
    pose proof INV as (_ & HRH & _).
    pose proof HRH as (_ & _ & (RHI & MSG) & RDW & _ & (_ & SW & _) & _).
    exact (rc_main_path g0 d0 st0 LBL0 fc0 m1 7 7 (gz_blks g0) (fun _ _ => True) ms SW
             (H_LOOPRUN g0 HL (conj (conj RHI MSG) RDW)) INV HL (H_FUELI m1 d0 LBL0 g0 HRH) (rc_tickb_tail _ d0 TB) MS).
  Qed.

  Lemma rc_after_skip : forall (sf : nat) (ms : machine_state),
    ENTRY_AT -> 0 < len -> 0 < gz_skip g0 -> (GzRdSFuel.GZ_RD_SFUEL g0 <= sf)%nat ->
    GzReadLoopInvP.SKIPMS sp gp tp p b len ms (gz_skip g0) m1 fc0 ->
    GzReadLoopInvP.TICKB d0 (fun hk => ZIface.sbind (GzReadM.gz_skip_m strerr gzerr (@GzReadFuel.rd_look strerr)
                                                     (@GzReadFuel.rd_decomp strerr f) hk sf f g0)
                                      (fun r => KSK r hk)) d0 ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                (fun hk => ZIface.sbind (GzReadM.gz_skip_m strerr gzerr (@GzReadFuel.rd_look strerr)
                                           (@GzReadFuel.rd_decomp strerr f) hk sf f g0)
                             (fun r => KSK r hk)) d0) st0 RDPOST ms.
  Proof using H_ENTRY H_THAVE H_TEOF H_TFETCH H_TCOPYD H_TGZIPD PRE0 HDr MU1 WM1 H_BUFJOIN H_EXIT H_SKIP H_LOOPRUN
    H_LTRUN H_LTLFR H_FUELI H_INIT.
    intros sf ms EA HL HS SF SKM TB.
    pose proof (rc_init EA) as INV.
    pose proof INV as (_ & HRH & _).
    pose proof (H_FUELI m1 d0 LBL0 g0 HRH) as [FJ _].
    exact (rc_skip_path sf ms HL INV HS SF FJ SKM TB).
  Qed.
End Compose.
