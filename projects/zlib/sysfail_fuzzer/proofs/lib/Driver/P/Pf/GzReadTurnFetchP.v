(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS LibBlkMap StrError GzErrorS GzReadM
  GzReadFuel GzReadRun GzBoundS GzRunFacts GzReadCP0 GzReadFuelSPf GzReadSkipNx GzReadLfrS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallConcP GzRepsC GzReadP GzReadPW2 GzZrC0 GzZrC1
  GzReadSkipW AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadSegP GzReadSegGP GzReadBridgeP GzReadLen0P GzReadLoopInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation hk0 := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation FETCHM f hk g :=
  (GzReadM.gz_fetch_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
     (@GzReadFuel.rd_decomp StrError.strerror_m f) hk f g).
#[local] Abbreviation LOOPM f hk fuel lenl acc g :=
  (GzReadM.gz_read_loop StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
     (@GzReadFuel.rd_decomp StrError.strerror_m f) hk fuel f lenl acc g).

 
Lemma rtf_zlift_ext : forall (A : Type) (ma mb : GH -> SMG A) (d : DS) (st : PState)
    (Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  ma hk0 (ZHooksS.gs0 d) = mb hk0 (ZHooksS.gs0 d) ->
  implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 mb d) st Q ms ->
  implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 ma d) st Q ms.
Proof.
  intros A ma mb d st Q ms E H. unfold ZHooksS.zliftS in *.
  apply ZcLift.implMD_get_l. apply ZcLift.implMD_get_r in H. cbv beta in *. rewrite E. exact H.
Qed.

 
 
Definition rtf_K (f fuel : nat) (lenl : Z) (acc : list Z) (r : Z * gzst) : GH -> SMG (list Z * gzst) :=
  fun hk =>
    let '(rc1, g1) := r in
    if (lenl =? 0) || ((rc1 =? -1) && (gz_have g1 =? 0)) then ZIface.sret (acc, g1)
    else LOOPM f hk fuel lenl acc g1.

Lemma rtf_loop_fetch : forall (f fuel : nat) (lenl : Z) (acc : list Z) (g : gzst) (gh : ZHooksS.zgS),
  gz_have g = 0 -> ~ (gz_eof g <> 0 /\ gz_avail_in g = 0) ->
  (gz_how g = LOOK \/ Z.min lenl 4294967295 < 2 * gz_size g) ->
  LOOPM f hk0 (S fuel) lenl acc g gh
  = ZIface.sbind (FETCHM f hk0 g) (fun r => rtf_K f fuel lenl acc r hk0) gh.
Proof.
  intros f fuel lenl acc g gh HV NE HB. cbn [GzReadM.gz_read_loop]. cbv beta iota zeta.
  destruct (negb (gz_have g =? 0)) eqn:NH; [apply negb_true_iff, Z.eqb_neq in NH; contradiction|].
  destruct ((negb (gz_eof g =? 0)) && (gz_avail_in g =? 0)) eqn:E2.
  { exfalso. apply andb_prop in E2 as (X1 & X2). apply NE.
    split; [apply negb_true_iff, Z.eqb_neq in X1; exact X1 | apply Z.eqb_eq in X2; exact X2]. }
  destruct ((gz_how g =? LOOK) || (Z.min lenl 4294967295 <? 2 * gz_size g)) eqn:F2; [reflexivity|].
  exfalso. apply orb_false_iff in F2 as (F3 & F4). apply Z.eqb_neq in F3. apply Z.ltb_ge in F4.
  destruct HB as [HB|HB]; [contradiction | lia].
Qed.

 
Lemma rtf_fetch_loop_rc : forall (f n : nat) (g : gzst) (gh : ZHooksS.zgS) (r : Z * gzst) (gh' : ZHooksS.zgS),
  GzReadM.gz_fetch_loop StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m f) hk0 n g gh = Prog.MRet (r, gh') ->
  fst r = 0 \/ fst r = -1.
Proof.
  intros f. induction n as [|n IH]; intros g gh r gh' H; cbn [GzReadM.gz_fetch_loop] in H.
  { apply GzReadCP0.sret_mret in H as (-> & _). right. reflexivity. }
  cbv beta iota zeta in H.
  destruct (gz_how g =? LOOK).
  - apply GzReadCP0.sbind_mret in H as ([rc g1] & gh1 & _ & H). cbv beta iota in H.
    destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); right; reflexivity|].
    destruct (gz_how g1 =? LOOK); [apply GzReadCP0.sret_mret in H as (-> & _); left; reflexivity|].
    destruct ((gz_have g1 =? 0) && ((gz_eof g1 =? 0) || (0 <? gz_avail_in g1))); [exact (IH g1 gh1 r gh' H)|].
    apply GzReadCP0.sret_mret in H as (-> & _). left. reflexivity.
  - destruct (gz_how g =? COPY).
    + destruct (gz_out g) as [[bo oo]|]; [| apply GzReadCP0.sret_mret in H as (-> & _); right; reflexivity].
      apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & gh1 & _ & H). cbv beta iota zeta in H.
      destruct (rc =? -1); apply GzReadCP0.sret_mret in H as (-> & _); [right | left]; reflexivity.
    + destruct (gz_how g =? GZIP).
      * apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & gh1 & _ & H). cbv beta iota in H.
        destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); right; reflexivity|].
        destruct ((gz_have g1 =? 0) && ((gz_eof g1 =? 0) || (0 <? gz_avail_in g1))); [exact (IH g1 gh1 r gh' H)|].
        apply GzReadCP0.sret_mret in H as (-> & _). left. reflexivity.
      * apply GzReadCP0.sbind_mret in H as (g1 & gh1 & _ & H).
        apply GzReadCP0.sret_mret in H as (-> & _). right. reflexivity.
Qed.

Lemma rtf_fetch_rc : forall (f : nat) (g : gzst) (gh : ZHooksS.zgS) (r : Z * gzst) (gh' : ZHooksS.zgS),
  FETCHM f hk0 g gh = Prog.MRet (r, gh') -> fst r = 0 \/ fst r = -1.
Proof.
  intros f g gh r gh' H. unfold GzReadM.gz_fetch_m in H.
  destruct (GzReadM.gz_serious g && (gz_again g =? 0)).
  - apply GzReadCP0.sret_mret in H as (-> & _). right. reflexivity.
  - exact (rtf_fetch_loop_rc f f g gh r gh' H).
Qed.



Lemma rtf_turn_fuel : forall (f : nat) (lenl : Z) (g : gzst) (gh : ZHooksS.zgS) (rc : Z) (g1 : gzst)
    (gh1 : ZHooksS.zgS),
  GzReadFuelSPf.fj g gh ->
  (gz_how g <> COPY -> gz_eof g <> 0 -> gz_again g = 0 \/ gz_avail_in g = 0) ->
  gz_have g = 0 -> ~ (gz_eof g <> 0 /\ gz_avail_in g = 0) -> (GzReadM.GZ_RD_FUEL <= f)%nat ->
  FETCHM f hk0 g gh = Prog.MRet ((rc, g1), gh1) ->
  ~ (rc = -1 /\ gz_have g1 = 0) ->
  GzReadFuelSPf.fj g1 gh1 /\ GzReadFuelSPf.rphi lenl g1 gh1 < GzReadFuelSPf.rphi lenl g gh.
Proof.
  intros f lenl g gh rc g1 gh1 J EA HV NE LF E RE.
  pose proof (GzReadFuelSPf.fetch_fj f g gh (rc, g1) gh1 J HV LF E) as J1. cbn [snd] in J1.
  split; [exact J1|].
  pose proof (eq_trans (eq_sym (GzReadFuelSPf.fetch_at f g gh J HV LF)) E) as E1.
  destruct (GzReadFuelSPf.fetch_exit g gh (rc, g1) gh1 J HV E1) as (Q1 & _ & X1). cbn [fst snd] in Q1, X1.
  assert (HZ : GzReadFuelSPf.hz g = 1) by (unfold GzReadFuelSPf.hz; rewrite HV; reflexivity).
  assert (EZ : GzReadFuelSPf.ez g = 1).
  { unfold GzReadFuelSPf.ez. destruct ((gz_avail_in g =? 0) && negb (gz_eof g =? 0)) eqn:X; [|reflexivity].
    exfalso. apply andb_prop in X as (X1' & X2'). apply NE.
    split; [apply negb_true_iff, Z.eqb_neq in X2'; exact X2' | apply Z.eqb_eq in X1'; exact X1']. }
  assert (FW1 : GzReadFuelSPf.fm g1 gh1 <= GzReadFuelSPf.fm g gh + 2).
  { unfold GzReadFuelSPf.fm. pose proof (GzReadFuelSPf.fw_range g) as W0. pose proof (GzReadFuelSPf.fw_range g1) as W1.
    clear - Q1 W0 W1. lia. }
  assert (EZ1 : 0 <= GzReadFuelSPf.ez g1 <= 1)
    by (unfold GzReadFuelSPf.ez; destruct ((gz_avail_in g1 =? 0) && negb (gz_eof g1 =? 0)); lia).
  destruct (gz_have g1 =? 0) eqn:H1.
  - apply Z.eqb_eq in H1.
    assert (RC : rc <> -1) by (intros ->; apply RE; split; [reflexivity | exact H1]).
    assert (HZ1 : GzReadFuelSPf.hz g1 = 1) by (unfold GzReadFuelSPf.hz; rewrite H1; reflexivity).
    destruct (X1 RC H1) as [(A1 & EF1)|[FM1|(EG & EH)]].
    + assert (EZ0 : GzReadFuelSPf.ez g1 = 0).
      { unfold GzReadFuelSPf.ez. rewrite A1. cbn [Z.eqb andb].
        destruct (gz_eof g1 =? 0) eqn:X; [apply Z.eqb_eq in X; contradiction | reflexivity]. }
      unfold GzReadFuelSPf.rphi. rewrite EZ0, HZ1, HZ, EZ. clear - FW1. lia.
    + unfold GzReadFuelSPf.rphi. rewrite HZ1, HZ, EZ. clear - FM1 EZ1. lia.
    +  
      exfalso. subst g1 gh1.
      destruct (GzReadSkipNx.fetch_fix f g gh rc J HV LF NE RC E) as (HL & EF & AG & AV).
      assert (NC : gz_how g <> COPY) by (rewrite HL; exact (fun X => GzReadCP0.copy_not_look (eq_sym X))).
      destruct (EA NC EF) as [A|A]; contradiction.
  - assert (HZ0 : GzReadFuelSPf.hz g1 = 0) by (unfold GzReadFuelSPf.hz; rewrite H1; reflexivity).
    unfold GzReadFuelSPf.rphi. rewrite HZ0, HZ, EZ. clear - FW1 EZ1. lia.
Qed.

 
Lemma rtf_ret_mfetch : ret_pc (wz GzReadSegP.PC_GRD_MFETCH) = wz GzReadSegP.PC_GRD_MFETCH.
Proof.
  apply ret_pc_even; [unfold GzReadSegP.PC_GRD_MFETCH; cbv; split; [discriminate | reflexivity] | reflexivity].
Qed.

Section ReadTurnFetch.
  Context {rc : runConstT}.
   
  Variables (Dr : Z) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (lo B p : Z) (g0 : gzst) (b len : Z)
            (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m1 : mem) (f : nat).
  #[local] Abbreviation INVR :=
    (@GzReadLoopInvP.INVR rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1).
  #[local] Abbreviation QEXIT :=
    (@GzReadLoopInvP.QEXIT rc Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1).
  #[local] Abbreviation spk := (wz (bv_unsigned sp + -112)).
  #[local] Abbreviation INVW := GzReadSkipW.INVW.

   
  Hypothesis H_ENTRY : GzReadLoopInvP.ENTRYF Dr d0 LB LBL0 sp tp lo B p g0 b len f.
   
  Hypothesis H_CURVIEW : forall (m : mem) (ni ai no ao : Z) (zr1 zr2 : list byte),
    length zr1 = 12%nat -> length zr2 = 76%nat ->
    rw_cells psegsS m (p + 136) (GzReadBridgeP.zs_cur ni ai no ao zr1 zr2) ->
    exists (ti to : Z) (zp1 zp2 : list byte), rw_cells psegsS m (p + 136) (GzReadSegP.zs_head ni ai ti no ao to zp1 zp2).
   
  Hypothesis H_LOOPRUN : forall (fuel : nat) (lenl : Z) (acc : list Z) (g : gzst),
    0 < lenl -> INVW g ->
    GzRunFacts.gz_runL 7 7 ZHooksD.G0 (fun hk => LOOPM f hk fuel lenl acc g) (gz_blks g) (GzReadRun.rrelI INVW g).
  

  Hypothesis H_FSTEP :
    forall (Bt : Type) (K : Z * gzst -> GH -> SMG Bt) (Q : Bt * DS -> PState -> machine_state -> Prop) (n2 j2 : Z)
           (own2 : Z * gzst -> list N) (R2 : Z * gzst -> Bt -> list N -> Prop),
      (forall r, GzReadRun.gz_rhinvE (snd r) /\ GzReadRun.gz_rdW (snd r) ->
                 GzRunFacts.gz_runL n2 j2 ZHooksD.G0 (K r) (own2 r) (R2 r)) ->
      (forall r, GzRunFacts.gz_lfr ZHooksD.G0 (K r)) ->
      n2 <= 2^31 ->
      forall (acc : list Z) (g : gzst) (d : DS) (st : PState) (LBL : list block) (fc : bv 32) (m : mem)
             (ra' t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 : word)
             (F0 : bvmap 5 word),
        INVR m st d LBL fc g acc -> gz_have g = 0 -> bv_unsigned a0 = p -> bv_unsigned ra' mod 2 = 0 ->
        GzReadLoopInvP.TICKB d0 (fun hk => ZIface.sbind (FETCHM f hk g) (fun r => K r hk)) d ->
        (forall (rc1 : Z) (g1 : gzst) (gh1 : ZHooksS.zgS) (d1 : DS) (st1 : PState) (LBL1 : list block) (fc1 : bv 32)
                (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F1 : bvmap 5 word),
           FETCHM f hk0 g (ZHooksS.gs0 d) = Prog.MRet ((rc1, g1), gh1) ->
           DslZlibS.zt_sys (DState.d_t d1) = ZHooksS.gs_sys gh1 ->
           INVR m' st1 d1 LBL1 fc1 g1 acc ->
           GzReadLoopInvP.TICKB d0 (K (rc1, g1)) d1 ->
           implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (K (rc1, g1)) d1) st1 Q
             (MS (mkR ra' spk gp tp t0' t1' t2' x8 x9 (wz rc1) a1' a2' a3' a4' a5' a6' a7' x18 x19 x20 x21 x22 x23 x24
                      x25 x26 x27 t3' t4' t5' t6')
                 F1 (ret_pc ra') fc1 None m' (seg_rom psegsS))) ->
        implM psegsS
          (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => ZIface.sbind (FETCHM f hk g) (fun r => K r hk)) d)
          st Q
          (MS (mkR ra' spk gp tp t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                   t3 t4 t5 t6)
              F0 (wz AddrPS.f_gz_fetch) fc None m (seg_rom psegsS)).

   
  Lemma rtf_head : forall (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g : gzst) (acc : list Z),
    INVR m st d LBL fc g acc ->
    exists (pa ma ia oa nxw rs fn : Z) (pad1 pad2 : list byte) (ni no ao : Z) (zr1 zr2 : list byte),
      rw_cells psegsS m p
        (GzReadSegP.gz_head (gz_have g) nxw (gz_pos g) (gz_mode g) (gz_fd g) pa (gz_size g) (gz_want g) ia oa
           (gz_direct g) (gz_how g) (gz_start g) (gz_eof g) (gz_past g) (gz_level g) (gz_strategy g) rs (gz_skip g) 0
           (gz_err g) ma (GzReadBridgeP.pad0_of pad1 (gz_junk g) (gz_again g) pad2) (le4 (wz fn)))
      /\ rw_cells psegsS m (p + 136) (GzReadBridgeP.zs_cur ni (gz_avail_in g) no ao zr1 zr2)
      /\ length zr1 = 12%nat /\ length zr2 = 76%nat.
  Proof using Type.
    intros m st d LBL fc g acc HI. destruct HI as (_ & HR & _).
    destruct HR as (Hrep & _ & (RH & _) & _).
    unfold GzReadP.rep, gzrep in Hrep.
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & _ & Hcells & L1 & L2 & L3 & L4 & _).
    destruct (GzReadBridgeP.gz_cells_view m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L1 L2 Hcells)
      as (Hhead & Hcur).
    assert (Erd : gz_rd g = true) by (unfold gz_rd; rewrite (proj1 RH); apply Z.eqb_refl).
    unfold GzReadBridgeP.rd_head in Hhead. rewrite Erd in Hhead. cbn [negb pick] in Hhead.
    exists pa, ma, ia, oa, (if gz_next_live g then oa + gz_next g else nx), rs, fn, pad1, pad2.
    exists (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)),
           (if gz_has_def g then gz_ptr_val oa (gz_next_out g) else no), (pick (gz_has_def g) (gz_avail_out g) ao),
           zr1, zr2.
    split; [exact Hhead|]. split; [exact Hcur|]. split; [exact L3 | exact L4].
  Qed.

   
  Theorem gz_read_turn_fetchP :
    @GzReadLoopInvP.TURN_stmt rc Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f
      GzReadLoopInvP.C_FETCH.
  Proof using H_ENTRY H_CURVIEW H_LOOPRUN H_FSTEP.
    unfold GzReadLoopInvP.TURN_stmt. intros fuel IH acc g d st LBL fc m ms HI Hlen HF HT HC HMS.
    unfold GzReadLoopInvP.LOOP_OK_stmt in IH.
    destruct HC as (HV & NE & HB).
    pose proof H_ENTRY as (Ep & Eplo & Eimg & Elo & Esp & Elen & _ & _ & _ & _ & _ & _ & _ & EF & _).
    unfold GzReadM.GZ_RD_LEN_MAX in Elen.
    pose proof HI as (_ & HR & (_ & _ & HBl) & _).
    destruct HR as (_ & _ & (RH & _) & _ & _ & _ & HEA & _).
    set (lenl := len - Z.of_nat (length acc)) in *.
    assert (N3l : 0 < lenl < 2^31) by (clear - Hlen HBl Elen; lia).
    assert (Cp : 0 <= p < 2^64) by (clear - Ep Eplo Elo Esp; lia).
     
    apply (rtf_zlift_ext _ _ (fun hk => ZIface.sbind (FETCHM f hk g) (fun r => rtf_K f fuel lenl acc r hk)) d st _ ms).
    { exact (rtf_loop_fetch f fuel lenl acc g (ZHooksS.gs0 d) HV NE HB). }
    assert (HT2 : GzReadLoopInvP.TICKB d0
                    (fun hk => ZIface.sbind (FETCHM f hk g) (fun r => rtf_K f fuel lenl acc r hk)) d).
    { unfold GzReadLoopInvP.TICKB in HT |- *. destruct HT as (r & gh & E & T). exists r, gh. split; [| exact T].
      exact (eq_trans (eq_sym (rtf_loop_fetch f fuel lenl acc g (ZHooksS.gs0 d) HV NE HB)) E). }
     
    destruct (rtf_head m st d LBL fc g acc HI) as (pa & ma & ia & oa & nxw & rs & fn & pad1 & pad2 & ni & no & ao & zr1
                                                    & zr2 & Hhead & Hcur & L3 & L4).
    rewrite HV in Hhead.
    destruct (H_CURVIEW m ni (gz_avail_in g) no ao zr1 zr2 L3 L4 Hcur) as (ti & to & zp1 & zp2 & HZP).
    pose proof RH as (_ & Hhow & _ & _ & _ & Hav & _ & _ & _ & Hef & _).
    pose proof (GzReadFuelSPf.size_bound g RH) as Hsz. unfold GzReadM.GZ_RD_BUF_MAX in Hsz.
    unfold LOOK, COPY, GZIP in Hhow.
    assert (G1 : gz_eof g = 0 \/ gz_avail_in g <> 0) by (clear - NE; lia).
    assert (G2 : gz_how g = 0 \/ lenl < 2 * gz_size g) by (unfold LOOK in HB; clear - HB N3l; lia).
    assert (G3 : 0 <= gz_eof g < 2^31) by (clear - Hef; lia).
    assert (G4 : 0 <= gz_avail_in g < 2^31) by (clear - Hav Hsz; lia).
    assert (G5 : - 2^31 <= gz_how g < 2^31) by (clear - Hhow; lia).
    assert (G6 : 0 <= gz_size g < 2^30) by (clear - Hsz; lia).
     
    destruct HMS as (F' & ra' & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & x20 & x25 & x26 & x27 & t3 & t4
                     & t5 & t6 & Ems).
    subst ms.
    eapply implM_evt.
    { exact (GzReadSegGP.grmg_to_fetch_ok p lo (gz_mode g) (gz_fd g) pa (gz_size g) (gz_want g) ia oa (gz_direct g)
               (gz_how g) (gz_start g) (gz_level g) (gz_strategy g) rs 0 ma (le4 (wz fn)) ni ti to zp1 zp2 Ep Eplo Eimg
               (GzReadBridgeP.pad0_of pad1 (gz_junk g) (gz_again g) pad2) lenl (b + Z.of_nat (length acc))
               (Z.of_nat (length acc)) nxw (gz_pos g) (gz_eof g) (gz_past g) (gz_skip g) (gz_err g) (gz_avail_in g)
               no ao ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 F' fc m
               Hhead HZP G1 G2 G3 G4 G5 G6 N3l). }
    intros ms1 (a1' & x25' & x26' & x27' & E1). subst ms1.
     
    refine (H_FSTEP (list Z * gzst) (rtf_K f fuel lenl acc) QEXIT 7 7 (fun r => gz_blks (snd r)) (fun _ _ _ => True)
              _ _ _ acc g d st LBL fc m (wz GzReadSegP.PC_GRD_MFETCH) t0 t1 t2 (wz p) (wz lenl) (wz p) a1' a2 a3 a4 a5 a6
              a7 (wz (b + Z.of_nat (length acc))) (wz (Z.of_nat (length acc))) x20 (wz (-1)) (wz 1) (wz 4294967295)
              (wz 11) x25' x26' x27' t3 t4 t5 t6 F' HI HV _ _ HT2 _).
    -  
      intros [rc1 g1] HW. cbn [snd] in HW |- *. unfold rtf_K. cbv beta iota.
      destruct ((lenl =? 0) || ((rc1 =? -1) && (gz_have g1 =? 0))); cbv beta iota.
      + apply GzRunFacts.gz_runL_ret; [lia | lia | exact I].
      + apply (GzRunFacts.gz_runL_weaken 7 7 7 7 ZHooksD.G0 _ (gz_blks g1) (GzReadRun.rrelI INVW g1) (fun _ _ => True)
                 (Z.le_refl 7) (Z.le_refl 7) (fun _ _ _ => I)).
        exact (H_LOOPRUN fuel lenl acc g1 (proj1 N3l) HW).
    -  
      intros [rc1 g1]. unfold rtf_K. cbv beta iota.
      destruct ((lenl =? 0) || ((rc1 =? -1) && (gz_have g1 =? 0))); cbv beta iota.
      + apply GzRunFacts.gz_lfr_ret.
      + exact (GzReadLfrS.gz_read_loop_lfr_rd StrError.strerror_m f ZHooksD.G0 fuel f lenl acc g1).
    - lia.
    - apply unsigned_lit. exact Cp.
    - reflexivity.
    -  
      intros rc1 g1 gh1 d1 st1 LBL1 fc1 m' t0' t1' t2' a1b a2b a3b a4b a5b a6b a7b t3' t4' t5' t6' F1 E SYS HI1 HT1.
      rewrite rtf_ret_mfetch.
      pose proof (rtf_fetch_rc f g (ZHooksS.gs0 d) (rc1, g1) gh1 E) as Hrc. cbn [fst] in Hrc.
      destruct (rtf_head m' st1 d1 LBL1 fc1 g1 acc HI1) as (pa1 & ma1 & ia1 & oa1 & nxw1 & rs1 & fn1 & pad11 & pad21 & ni1
                                                              & no1 & ao1 & zr11 & zr21 & Hhead1 & _).
      pose proof HI1 as (_ & HR1 & _).
      destruct HR1 as (_ & _ & (RH1 & _) & _).
      pose proof RH1 as (_ & _ & _ & R4 & R5 & _).
      pose proof (GzReadFuelSPf.size_bound g1 RH1) as Hsz1. unfold GzReadM.GZ_RD_BUF_MAX in Hsz1.
      assert (Hh1 : 0 <= gz_have g1 < 2^31).
      { destruct (Z_le_gt_dec (gz_have g1) 0) as [G|G]; [clear - G R4; lia|].
        assert (G' : 0 < gz_have g1) by (clear - G; lia).
        destruct (R5 G') as (Rn0 & Rn1). clear - G Rn0 Rn1 Hsz1. lia. }
      unfold rtf_K in HT1 |- *. cbv beta iota in HT1 |- *.
      destruct ((lenl =? 0) || ((rc1 =? -1) && (gz_have g1 =? 0))) eqn:Ec.
      +  
        apply orb_true_iff in Ec. destruct Ec as [Ec|Ec]; [apply Z.eqb_eq in Ec; clear - Ec N3l; lia|].
        apply andb_prop in Ec as (Ec1 & Ec2). apply Z.eqb_eq in Ec1, Ec2. subst rc1. rewrite Ec2 in Hhead1.
        apply GzReadLen0P.rl0_implM with (r := (acc, g1)); [reflexivity|].
        eapply evt_mono.
        { eapply (GzReadSegP.grm_fetch_m1 p); first [exact Hhead1 | exact Ep | exact Eplo | exact Eimg | exact N3l]. }
        intros ms' (a0' & Ems').
        unfold GzReadLoopInvP.QEXIT. exists m', LBL1, fc1. split; [exact HI1|].
        unfold GzReadLoopInvP.EXITMS. do 25 eexists. exact Ems'.
      +  
        apply orb_false_iff in Ec. destruct Ec as (_ & Ec).
        assert (RE : ~ (rc1 = -1 /\ gz_have g1 = 0)).
        { intros (X1 & X2). apply andb_false_iff in Ec. destruct Ec as [Ec|Ec]; apply Z.eqb_neq in Ec; contradiction. }
        assert (Hr : rc1 = 0 \/ (rc1 = -1 /\ gz_have g1 <> 0)) by (clear - Hrc RE; lia).
        eapply implM_evt.
        { eapply (GzReadSegP.grm_fetch_ok p);
            first [exact Hhead1 | exact Hr | exact Hh1 | exact Ep | exact Eplo | exact Eimg | exact N3l]. }
        intros ms' (a0' & Ems').
        refine (IH acc g1 d1 st1 LBL1 fc1 m' ms' HI1 Hlen _ _ _).
        *  
          destruct HF as (J & M).
          destruct (rtf_turn_fuel f lenl g (ZHooksS.gs0 d) rc1 g1 gh1 J HEA HV NE EF E RE) as (J1 & M1).
          assert (ES : ZHooksS.gs_sys (ZHooksS.gs0 d1) = ZHooksS.gs_sys gh1) by exact SYS.
          assert (ER : GzReadFuelSPf.rphi lenl g1 (ZHooksS.gs0 d1) = GzReadFuelSPf.rphi lenl g1 gh1)
            by (unfold GzReadFuelSPf.rphi, GzReadFuelSPf.fm, GzReadFuelSPf.qm; rewrite ES; reflexivity).
          unfold GzReadLoopInvP.FUELR. split.
          -- unfold GzReadFuelSPf.fj, GzReadFuelSPf.qm in J1 |- *. rewrite ES. exact J1.
          -- rewrite ER. rewrite Nat2Z.inj_succ in M. clear - M M1. lia.
        *  
          exact HT1.
        * unfold GzReadLoopInvP.MAINMS. do 21 eexists. exact Ems'.
  Qed.
End ReadTurnFetch.
