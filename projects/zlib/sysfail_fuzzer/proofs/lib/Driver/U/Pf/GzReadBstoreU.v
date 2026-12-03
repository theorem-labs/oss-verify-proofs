(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP GzReadPW2 GzCstoreP GzDpostSeqP SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzCallConcU GzCstoreU RMallocRep GzWriteDSU PrelroKitSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GzRpresLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadLoopInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.
#[local] Abbreviation RATPU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP.

 
Lemma rbs_stk_agree : forall (m m' : mem) (lo hi : Z), stk PS m lo hi -> wmono PS m m' ->
  (forall a, lo <= a < hi -> m' (wa a) = m (wa a)) -> stk PS m' lo hi.
Proof.
  intros m m' lo hi (H1 & H2 & H) WM AG. split; [exact H1|]. split; [exact H2|].
  intros a Ha. destruct (H a Ha) as [Hw (b0 & Hb)]. split; [apply WM; exact Hw|].
  exists b0. unfold mrd in *. rewrite (AG a Ha). exact Hb.
Qed.

 
Lemma rbs_rebytes : forall m A cs cs', rw_cells PS m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  rw_cells PS m A cs'.
Proof.
  intros m A cs cs' [[Hw Hb] Hwr] Hw' Heq. split; [split; [exact Hw'| rewrite Heq; exact Hb]|].
  rewrite <- (cells_bytes_length cs') by exact Hw'. rewrite Heq, (cells_bytes_length cs Hw). exact Hwr.
Qed.

Lemma rbs_split2 : forall m A cs1 cs2, rw_cells PS m A (cs1 ++ cs2) ->
  rw_cells PS m A cs1 /\ rw_cells PS m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros m A cs1 cs2 [[Hwf Hb] Hw]. apply cells_wf_app in Hwf. destruct Hwf as [W1 W2].
  rewrite cells_bytes_app in Hb. apply bytes_at_app in Hb. destruct Hb as [B1 B2].
  rewrite (cells_bytes_length cs1 W1) in B2.
  rewrite cells_size_app, Nat2Z.inj_add in Hw. destruct Hw as (Hw0 & Hw1 & Hw2).
  split; (split; [split; assumption|]); unfold wr_at; (split; [lia|]); (split; [lia|]); intros i Hi.
  - apply Hw2. lia.
  - replace (A + Z.of_nat (cells_size cs1) + i) with (A + (Z.of_nat (cells_size cs1) + i)) by lia. apply Hw2. lia.
Qed.

Lemma rbs_join2 : forall m A cs1 cs2, rw_cells PS m A cs1 ->
  rw_cells PS m (A + Z.of_nat (cells_size cs1)) cs2 -> rw_cells PS m A (cs1 ++ cs2).
Proof.
  intros m A cs1 cs2 [[W1 B1] (Ha0 & Ha1 & Ha2)] [[W2 B2] (Hb0 & Hb1 & Hb2)].
  split; [split|].
  - apply cells_wf_app. split; assumption.
  - rewrite cells_bytes_app. apply bytes_at_app. split; [exact B1|]. rewrite (cells_bytes_length cs1 W1). exact B2.
  - rewrite cells_size_app, Nat2Z.inj_add. unfold wr_at. split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z.lt_ge_cases i (Z.of_nat (cells_size cs1))) as [L|L]; [apply Ha2; lia|].
    replace (A + i) with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1))) by lia. apply Hb2. lia.
Qed.

Section ReadBstore.
  Context {rc : runConstT}.
   
  Variables (Dr : Z) (d0 : DS) (LB LBL0 : list block) (ra sp tp : word) (lo B p : Z) (g0 : gzst) (b len : Z)
            (s0 s1 s2 s3 s4 s5 s6 : word) (m1 : mem) (f : nat).
  #[local] Abbreviation spk := (Z_to_bv 64 (bv_unsigned sp + -80)).
  #[local] Abbreviation INVK :=
    (@GzReadLoopInvU.INVK rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1).

   
  Hypothesis H_ENTRY : GzReadLoopInvU.ENTRYF Dr d0 LB LBL0 sp tp lo B p g0 b len f.
  Hypothesis H_PRL : forall ma mb : mem, GzCallConcU.gzc_prelro0U ma ->
    (forall x : word, ~ GzReadP.in_buf b len (bv_unsigned x) -> mb x = ma x) -> GzCallConcU.gzc_prelro0U mb.
   
  Hypothesis H_SPB : bv_unsigned sp <= B.

   
  Lemma rl1_pre_bstore : forall (D T : Z) (m m' : mem) (st : PState) (d : DS) (LBL : list block) (ra' : word)
      (fc : bv 32),
    GzReadLoopInvU.ZCPREU D T m st d LB LBL ra' spk tp fc lo B ->
    (forall a, GzReadP.in_buf b len a -> GzCallConcU.gzc_rclientU (LB ++ LBL) (bv_unsigned spk) a) ->
    Frame.wmono PS m m' -> mem_inv PS m' ->
    (forall x : word, ~ GzReadP.in_buf b len (bv_unsigned x) -> m' x = m x) ->
    GzReadLoopInvU.ZCPREU D T m' st d LB LBL ra' spk tp fc lo B.
  Proof using H_ENTRY H_PRL.
    intros D T m m' st d LBL ra' fc PRE ACL WM MI Hout.
    destruct H_ENTRY as (Ep & Ep8 & Eplo & Eimg & Elo & Esp & Elen & Eb & Ebl & Ebp & Ebx & Ebt & Ebc & Ebf & Efu & Ed1
                         & Ed2 & Ed3 & Ed4 & Ed5 & Ebs & Etk & H_BUFB).
    assert (MA : DrvAgree.magree PS (fun a : Z => ~ GzReadP.in_buf b len a) m m').
    { intros a Ha Hp. split; [apply Hout; rewrite wa_unsigned by exact Ha; exact Hp | apply WM]. }
    assert (Espk : bv_unsigned spk = bv_unsigned sp + -80) by (apply unsigned_lit; clear - Ep Eplo Elo Esp; lia).
    unfold GzReadLoopInvU.ZCPREU, GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre, TrampSysStmt.sys_pre,
      TrampSysStmt.errno_pre in PRE |- *.
    destruct PRE as [(HRH & HLR & HND & HRA & HSPB & (HSC & HSTK & HLO & HMI & HWIN & HTP164) & (HEC & HEW1 & HEW2)
                      & HSCH & HATOP & HBRK)
                     (HTP & HSP16 & HRA2 & HFRM & HB47 & HPRE & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS)].
    assert (HAS : ATOP <= bv_unsigned spk) by (rewrite Espk; clear - HATOP Elo; lia).
     
    pose proof (GzCstoreU.gz_rheap_cstoreU st (LB ++ LBL) (bv_unsigned spk) m m' HAS HRH WM
                  (fun x Hc _ => Hout x (fun Hw => Hc (ACL _ Hw)))) as HRH'.
    assert (HRA' := GzCstoreU.gz_rauxv_cstoreU st (LB ++ LBL) (bv_unsigned spk) m m' B HAS HRA HRH WM).
    assert (UA : forall x : word,
               (~ GzCallConcU.gzc_rclientU (LB ++ LBL) (bv_unsigned spk) (bv_unsigned x)
                /\ ~ GzCallP.gz_tsys AddrUS.d_fabsent (Z_to_bv 64 RATPU) (bv_unsigned x))
               \/ B <= bv_unsigned x -> m' x = m x).
    { intros x [[Hc _]|HB]; apply Hout; intros Hw; [exact (Hc (ACL _ Hw))|].
      pose proof (H_BUFB _ Hw) as Hb. clear - Hb HB. lia. }
    specialize (HRA' UA).
     
    pose proof (SysCellsP.sys_cells_magree PS AddrUS.d_fabsent (fun a : Z => ~ GzReadP.in_buf b len a) m m' _ MA
                  (fun a Ha Hw => Ebx a Hw (or_introl Ha)) HSC) as HSC'.
    assert (HEC' := DrvAgree.rw_cells_magree PS (fun a : Z => ~ GzReadP.in_buf b len a) m m' _ _ MA HEC).
    assert (UE : forall a,
               errno_addr tp <= a
               < errno_addr tp + Z.of_nat (cells_size [C4 (wz (DslZlibS.zt_errno (DState.d_t d)))]) ->
               ~ GzReadP.in_buf b len a).
    { intros a Ha Hw. cbn [cells_size csize] in Ha. apply (Ebx a Hw). right; left. clear - Ha. lia. }
    specialize (HEC' UE).
    pose proof (GzCallConcU.gzc_sched_frameU m m' d HSCH WM
                  (fun x Hs => Hout x (fun Hw => Ebx _ Hw (or_intror (or_intror Hs))))) as HSCH'.
     
    assert (HSTK' : stk PS m' lo (bv_unsigned spk)).
    { apply (rbs_stk_agree m m' lo (bv_unsigned spk) HSTK WM). intros a Ha. rewrite Espk in Ha. apply Hout.
      rewrite wa_unsigned by (clear - Ha Ep Eplo Esp; lia). intros Hw. apply (Ebs a Hw). clear - Ha. lia. }
     
    pose proof (H_PRL m m' HPRE Hout) as HPRE'.
    assert (HLOC' : GzCallP.gz_locale_ok PS m' tp).
    { destruct HLOC as (H48 & L & c & HL & Hc & Hrom).
      split; [exact H48|].
      pose proof (bv_unsigned_in_range 64 tp) as Htp. change (bv_modulus 64) with (2 ^ 64) in Htp.
      destruct (cells_at_bound _ _ _ _ Hc) as [HcA HcB]. cbn [cells_size csize] in HcB.
      destruct (GzDpostSeqP.gzpn_ro_c8_rom PS m' (bv_unsigned L + 40) ltac:(clear - HcA; lia) ltac:(clear - HcB; lia)
                  Hrom) as [c' Hc'].
      exists L, c'. split; [|split; [exact Hc' | exact Hrom]].
      apply (GzDpostSeqP.gzpn_ro_cells_agree PS m m' _ _ HL).
      intros i Hi. cbn [cells_size csize] in Hi. apply Hout.
      rewrite wa_unsigned by (clear - H48 Htp Hi; lia). intros Hw.
      apply (Ebt _ Hw). clear - Hi. lia. }
    exact (conj (conj HRH' (conj HLR (conj HND (conj HRA' (conj HSPB
                   (conj (conj HSC' (conj HSTK' (conj HLO (conj MI (conj HWIN HTP164)))))
                      (conj (conj HEC' (conj HEW1 HEW2)) (conj HSCH' (conj HATOP HBRK)))))))))
             (conj HTP (conj HSP16 (conj HRA2 (conj HFRM (conj HB47 (conj HPRE' (conj HLOC'
                (conj HS32 (conj HAN0 (conj HANT (conj HCFG HIDS)))))))))))).
  Qed.

   
  Hypothesis H_BUFCL : forall (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g : gzst),
    INVK m st d LBL fc g ->
    forall a, GzReadP.in_buf b len a -> GzCallConcU.gzc_rclientU (LB ++ LBL) (bv_unsigned spk) a.

   
  Lemma rl1_inv_bstore :
    @GzReadLoopInvU.INV_BSTORE_stmt rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1.
  Proof using H_ENTRY H_PRL H_BUFCL.
    intros m m' st d LBL fc g lo' hi' INV WM MI ST Hlo' Hhi' Hout.
    pose proof (H_BUFCL m st d LBL fc g INV) as ACL.
    pose proof H_ENTRY as (Ep & _ & Eplo & _ & Elo & Esp & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ed3 & _ & _ & Ebs
                           & Etk & _).
    destruct INV as (P1 & CP & BK & LK & FP & FR & REST).
    assert (TK : DState.d_alloc_n d <= DState.d_alloc_n d0 + GzReadP.GZREAD_TICKS_S) by (clear - REST; tauto).
     
    assert (IB : forall a, lo' <= a < hi' -> GzReadP.in_buf b len a)
      by (intros a Ha; unfold GzReadP.in_buf; clear - Ha Hlo' Hhi'; lia).
    assert (Hout' : forall x : word, ~ GzReadP.in_buf b len (bv_unsigned x) -> m' x = m x)
      by (intros x Hn; apply Hout; intros Hw; exact (Hn (IB _ Hw))).
    assert (MA : DrvAgree.magree PS (fun a : Z => ~ GzReadP.in_buf b len a) m m').
    { intros a Ha Hp. split; [apply Hout'; rewrite wa_unsigned by exact Ha; exact Hp | apply WM]. }
     
    assert (H112 : 0 + 80 <= Dr).
    { assert (E0 : 0 <= GzWriteDSU.GZERROR_DEPTH_U) by (vm_compute; discriminate). clear - Ed3 E0; lia. }
    assert (HT0 : DState.d_alloc_n d + 0 < 2^31)
      by (unfold GzReadP.GZREAD_TICKS_S in TK; unfold GzReadPW2.GZREAD_TICKS_W in Etk; clear - TK Etk; lia).
    assert (Hra0 : bv_unsigned (wz 0) mod 2 = 0) by reflexivity.
    pose proof (rl1_pre_bstore 0 0 m m' st d LBL (wz 0) fc (P1 0 0 (wz 0) (Z.le_refl 0) H112 (Z.le_refl 0) HT0 Hra0)
                  ACL WM MI Hout') as PRE0.
    unfold GzReadLoopInvU.ZCPREU, GzCallP.gz_call_pre, GzCallP.gz_dpre, TrampSysStmt.sys_pre, TrampSysStmt.errno_pre in PRE0.
    destruct PRE0 as [(HRH' & _ & _ & HRA' & _ & (HSC' & HSTK' & _ & _ & _ & _) & (HEC' & _ & _) & HSCH' & _ & _) _].
    refine (conj _ (conj _ (conj BK (conj LK (conj FP (conj _ REST)))))).
    -  
      intros D T ra' HD0 HD HT0' HT Hra.
      exact (rl1_pre_bstore D T m m' st d LBL ra' fc (P1 D T ra' HD0 HD HT0' HT Hra) ACL WM MI Hout').
    -  
      unfold GzReadLoopInvU.ZCPOSTCU, GzCallP.gz_call_post, GzCallP.gz_dpost in CP |- *.
      destruct CP as ((_ & _ & _ & _ & HLRp & HRP & _ & _ & _ & HKEEP) & HXP & HNDp & HIDSp).
      refine (conj (conj MI (conj HSTK' (conj HRA' (conj HRH' (conj HLRp (conj _ (conj HSC' (conj HEC' (conj HSCH'
                HKEEP))))))))) (conj HXP (conj HNDp HIDSp))).
      intros a Ha HC NX. destruct (HRP a Ha HC NX) as [E1 W1]. split.
      + rewrite <- E1. apply Hout'. rewrite wa_unsigned by exact Ha. intros Hw. apply NX. left.
        unfold GzReadLoopInvU.Xc, GzReadLoopInvU.Xe. left; right. exact Hw.
      + intros W0. apply WM. exact (W1 W0).
    -  
      destruct FR as (j & FRc). exists j.
      apply (DrvAgree.rw_cells_magree PS (fun a : Z => ~ GzReadP.in_buf b len a) m m' _ _ MA FRc).
      intros a Ha Hw. cbn [cells_size csize] in Ha. apply (Ebs a Hw). clear - Ha Elo. lia.
  Qed.
  

  #[local] Abbreviation NC a :=(bv_unsigned sp - 68 <= a < bv_unsigned sp - 64).
  Lemma rl1_pre_nstore : forall (D T : Z) (m m' : mem) (st : PState) (d : DS) (LBL : list block) (ra' : word)
      (fc : bv 32),
    GzReadLoopInvU.ZCPREU D T m st d LB LBL ra' spk tp fc lo B ->
    Frame.wmono PS m m' -> mem_inv PS m' ->
    (forall x : word, ~ NC (bv_unsigned x) -> m' x = m x) ->
    GzReadLoopInvU.ZCPREU D T m' st d LB LBL ra' spk tp fc lo B.
  Proof using H_ENTRY H_SPB.
    intros D T m m' st d LBL ra' fc PRE WM MI Hout.
    destruct H_ENTRY as (Ep & Ep8 & Eplo & Eimg & Elo & Esp & _).
    assert (MA : DrvAgree.magree PS (fun a : Z => ~ NC a) m m').
    { intros a Ha Hp. split; [apply Hout; rewrite wa_unsigned by exact Ha; exact Hp | apply WM]. }
    assert (Espk : bv_unsigned spk = bv_unsigned sp + -80) by (apply unsigned_lit; clear - Ep Eplo Elo Esp; lia).
    unfold GzReadLoopInvU.ZCPREU, GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre, TrampSysStmt.sys_pre,
      TrampSysStmt.errno_pre in PRE |- *.
    destruct PRE as [(HRH & HLR & HND & HRA & HSPB & (HSC & HSTK & HLO & HMI & HWIN & HTP164) & (HEC & HEW1 & HEW2)
                      & HSCH & HATOP & HBRK)
                     (HTP & HSP16 & HRA2 & HFRM & HB47 & HPRE & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS)].
    assert (HAS : ATOP <= bv_unsigned spk) by (rewrite Espk; clear - HATOP Elo; lia).
     
    assert (NCL : forall a, NC a -> GzCallConcU.gzc_rclientU (LB ++ LBL) (bv_unsigned spk) a).
    { intros a Ha. apply GzCallConcU.gzc_rclient_aboveU. rewrite Espk. clear - Ha. lia. }
    assert (NAT : forall a, NC a -> ATOP <= a) by (intros a Ha; clear - Ha HATOP Elo; lia).
    assert (TSB : forall a, GzCallP.gz_tsys AddrUS.d_fabsent tp a -> a < ATOP).
    { intros a Ha. rewrite HTP in Ha. exact (GzCallConcU.gzc_tsys_belowU a Ha). }
    pose proof (GzCallConcU.gzc_sched_belowU) as SCB.
     
    pose proof (GzCstoreU.gz_rheap_cstoreU st (LB ++ LBL) (bv_unsigned spk) m m' HAS HRH WM
                  (fun x Hc _ => Hout x (fun Hw => Hc (NCL _ Hw)))) as HRH'.
    assert (HRA' := GzCstoreU.gz_rauxv_cstoreU st (LB ++ LBL) (bv_unsigned spk) m m' B HAS HRA HRH WM).
    assert (UA : forall x : word,
               (~ GzCallConcU.gzc_rclientU (LB ++ LBL) (bv_unsigned spk) (bv_unsigned x)
                /\ ~ GzCallP.gz_tsys AddrUS.d_fabsent (Z_to_bv 64 RATPU) (bv_unsigned x))
               \/ B <= bv_unsigned x -> m' x = m x).
    { intros x [[Hc _]|HB]; apply Hout; intros Hw; [exact (Hc (NCL _ Hw))|]. clear - Hw HB H_SPB. lia. }
    specialize (HRA' UA).
     
    pose proof (SysCellsP.sys_cells_magree PS AddrUS.d_fabsent (fun a : Z => ~ NC a) m m' _ MA
                  (fun a Ha Hw => ltac:(pose proof (TSB a (or_introl Ha)); pose proof (NAT a Hw); lia)) HSC) as HSC'.
    assert (HEC' := DrvAgree.rw_cells_magree PS (fun a : Z => ~ NC a) m m' _ _ MA HEC).
    assert (UE : forall a,
               errno_addr tp <= a
               < errno_addr tp + Z.of_nat (cells_size [C4 (wz (DslZlibS.zt_errno (DState.d_t d)))]) ->
               ~ NC a).
    { intros a Ha Hw. cbn [cells_size csize] in Ha.
      assert (Ht : GzCallP.gz_tsys AddrUS.d_fabsent tp a) by (unfold GzCallP.gz_tsys; right; clear - Ha; lia).
      pose proof (TSB a Ht). pose proof (NAT a Hw). lia. }
    specialize (HEC' UE).
    pose proof (GzCallConcU.gzc_sched_frameU m m' d HSCH WM
                  (fun x Hs => Hout x (fun Hw => ltac:(pose proof (proj2 (SCB _ Hs)); pose proof (NAT _ Hw); lia))))
      as HSCH'.
     
    assert (HSTK' : stk PS m' lo (bv_unsigned spk)).
    { apply (rbs_stk_agree m m' lo (bv_unsigned spk) HSTK WM). intros a Ha. rewrite Espk in Ha. apply Hout.
      rewrite wa_unsigned by (clear - Ha Ep Eplo Esp; lia). clear - Ha. lia. }
     
    assert (HPRE' : GzCallConcU.gzc_prelro0U m').
    { apply (PrelroKitSU.gzc_prelro_above m m' HPRE). intros x Hx. apply Hout. intros Hw. pose proof (NAT _ Hw) as Hn.
      clear - Hx Hn. lia. }
    pose proof GzRpresLawsU.gz_tls_belowU as TLB. unfold GzDpostSeqP.GZ_TLS_BELOW in TLB. rewrite <- HTP in TLB.
    assert (HLOC' : GzCallP.gz_locale_ok PS m' tp).
    { destruct HLOC as (H48 & L & c & HL & Hc & Hrom).
      split; [exact H48|].
      pose proof (bv_unsigned_in_range 64 tp) as Htp. change (bv_modulus 64) with (2 ^ 64) in Htp.
      destruct (cells_at_bound _ _ _ _ Hc) as [HcA HcB]. cbn [cells_size csize] in HcB.
      destruct (GzDpostSeqP.gzpn_ro_c8_rom PS m' (bv_unsigned L + 40) ltac:(clear - HcA; lia) ltac:(clear - HcB; lia)
                  Hrom) as [c' Hc'].
      exists L, c'. split; [|split; [exact Hc' | exact Hrom]].
      apply (GzDpostSeqP.gzpn_ro_cells_agree PS m m' _ _ HL).
      intros i Hi. cbn [cells_size csize] in Hi. apply Hout.
      rewrite wa_unsigned by (clear - H48 Htp Hi; lia). intros Hw. pose proof (NAT _ Hw) as Hn. clear - Hi Hn TLB.
      lia. }
    exact (conj (conj HRH' (conj HLR (conj HND (conj HRA' (conj HSPB
                   (conj (conj HSC' (conj HSTK' (conj HLO (conj MI (conj HWIN HTP164)))))
                      (conj (conj HEC' (conj HEW1 HEW2)) (conj HSCH' (conj HATOP HBRK)))))))))
             (conj HTP (conj HSP16 (conj HRA2 (conj HFRM (conj HB47 (conj HPRE' (conj HLOC'
                (conj HS32 (conj HAN0 (conj HANT (conj HCFG HIDS)))))))))))).
  Qed.

   
  Lemma rl1_inv_nstore :
    @GzReadLoopInvU.INV_NSTORE_stmt rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1.
  Proof using H_ENTRY H_SPB.
    intros m m' st d LBL fc g w INV WM MI Hout HC.
    pose proof H_ENTRY as (Ep & _ & Eplo & _ & Elo & Esp & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ed3 & _ & _ & Ebs
                           & Etk & _).
    destruct INV as (P1 & CP & BK & LK & FP & FR & REST).
    assert (TK : DState.d_alloc_n d <= DState.d_alloc_n d0 + GzReadP.GZREAD_TICKS_S) by (clear - REST; tauto).
    assert (MA : DrvAgree.magree PS (fun a : Z => ~ NC a) m m').
    { intros a Ha Hp. split; [apply Hout; rewrite wa_unsigned by exact Ha; exact Hp | apply WM]. }
    assert (H112 : 0 + 80 <= Dr).
    { assert (E0 : 0 <= GzWriteDSU.GZERROR_DEPTH_U) by (vm_compute; discriminate). clear - Ed3 E0; lia. }
    assert (HT0 : DState.d_alloc_n d + 0 < 2^31)
      by (unfold GzReadP.GZREAD_TICKS_S in TK; unfold GzReadPW2.GZREAD_TICKS_W in Etk; clear - TK Etk; lia).
    assert (Hra0 : bv_unsigned (wz 0) mod 2 = 0) by reflexivity.
    pose proof (rl1_pre_nstore 0 0 m m' st d LBL (wz 0) fc (P1 0 0 (wz 0) (Z.le_refl 0) H112 (Z.le_refl 0) HT0 Hra0)
                  WM MI Hout) as PRE0.
    unfold GzReadLoopInvU.ZCPREU, GzCallP.gz_call_pre, GzCallP.gz_dpre, TrampSysStmt.sys_pre, TrampSysStmt.errno_pre in PRE0.
    destruct PRE0 as [(HRH' & _ & _ & HRA' & _ & (HSC' & HSTK' & _ & _ & _ & _) & (HEC' & _ & _) & HSCH' & _ & _) _].
    refine (conj _ (conj _ (conj BK (conj LK (conj FP (conj _ REST)))))).
    -  
      intros D T ra' HD0 HD HT0' HT Hra.
      exact (rl1_pre_nstore D T m m' st d LBL ra' fc (P1 D T ra' HD0 HD HT0' HT Hra) WM MI Hout).
    -  
      unfold GzReadLoopInvU.ZCPOSTCU, GzCallP.gz_call_post, GzCallP.gz_dpost in CP |- *.
      destruct CP as ((_ & _ & _ & _ & HLRp & HRP & _ & _ & _ & HKEEP) & HXP & HNDp & HIDSp).
      refine (conj (conj MI (conj HSTK' (conj HRA' (conj HRH' (conj HLRp (conj _ (conj HSC' (conj HEC' (conj HSCH'
                HKEEP))))))))) (conj HXP (conj HNDp HIDSp))).
      intros a Ha HC' NX. destruct (HRP a Ha HC' NX) as [E1 W1]. split.
      + rewrite <- E1. apply Hout. rewrite wa_unsigned by exact Ha. intros Hw. apply NX. left.
        unfold GzReadLoopInvU.Xc, GzReadLoopInvU.NF. right; right. exact Hw.
      + intros W0. apply WM. exact (W1 W0).
    -  
      destruct FR as (j & FRc).
      change [CB 16 j; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
        with ([CB 16 j] ++ [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]) in FRc.
      destruct (rbs_split2 _ _ _ _ FRc) as (F16 & FREST).
      pose proof F16 as F16w. destruct F16w as [[W16 _] _]. cbn [cells_wf cell_wf] in W16.
      assert (L16 : length j = 16%nat) by (clear - W16; tauto).
      assert (F16' : rw_cells PS m (bv_unsigned sp + -80) ([CB 12 (firstn 12 j)] ++ [CB 4 (skipn 12 j)])).
      { apply (rbs_rebytes _ _ _ _ F16).
        - cbn [cells_wf cell_wf app]. rewrite length_firstn, length_skipn, L16. cbn. tauto.
        - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. rewrite firstn_skipn. reflexivity. }
      destruct (rbs_split2 _ _ _ _ F16') as (F12 & _).
      assert (F12' : rw_cells PS m' (bv_unsigned sp + -80) [CB 12 (firstn 12 j)]).
      { apply (GzStateP.rw_cells_agree PS m m' _ _ F12 WM). intros a Ha. cbn [cells_size csize] in Ha.
        apply Hout. rewrite wa_unsigned by (clear - Ha Ep Eplo Elo Esp; lia). clear - Ha. lia. }
      assert (FREST' : rw_cells PS m' (bv_unsigned sp + -80 + Z.of_nat (cells_size [CB 16 j]))
                         [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { apply (GzStateP.rw_cells_agree PS m m' _ _ FREST WM). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
        apply Hout. rewrite wa_unsigned by (clear - Ha Ep Eplo Elo Esp; lia). clear - Ha. lia. }
      pose proof HC as HCw. destruct HCw as [[WC _] _].
      assert (HC4 : rw_cells PS m' (bv_unsigned sp + -80 + Z.of_nat (cells_size [CB 12 (firstn 12 j)]))
                      [CB 4 (cells_bytes [C4 w])]).
      { replace (bv_unsigned sp + -80 + Z.of_nat (cells_size [CB 12 (firstn 12 j)])) with (bv_unsigned sp - 68)
          by (cbn; clear; lia).
        apply (rbs_rebytes _ _ _ _ HC).
        - cbn [cells_wf cell_wf]. rewrite (cells_bytes_length [C4 w] WC). cbn. tauto.
        - cbn [cells_bytes]. rewrite app_nil_r. reflexivity. }
      pose proof (rbs_join2 _ _ _ _ F12' HC4) as J16.
      exists (firstn 12 j ++ cells_bytes [C4 w]).
      change [CB 16 (firstn 12 j ++ cells_bytes [C4 w]); C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
        with ([CB 16 (firstn 12 j ++ cells_bytes [C4 w])] ++ [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      apply rbs_join2.
      + apply (rbs_rebytes _ _ _ _ J16).
        * cbn [cells_wf cell_wf]. rewrite length_app, length_firstn, L16, (cells_bytes_length [C4 w] WC). cbn. tauto.
        * cbn [cells_bytes cbytes app]. rewrite !app_nil_r. reflexivity.
      + exact FREST'.
  Qed.
End ReadBstore.
