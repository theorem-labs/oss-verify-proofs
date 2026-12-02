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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallConcP GzReadP GzReadPW2 GzZrC0 GzZrC1 GzCstoreP
  GzDpostSeqP SysCellsP AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadSegP GzReadLoopInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation wz := (Z_to_bv 64).

 
Lemma rbs_stk_agree : forall (m m' : mem) (lo hi : Z), stk psegsS m lo hi -> wmono psegsS m m' ->
  (forall a, lo <= a < hi -> m' (wa a) = m (wa a)) -> stk psegsS m' lo hi.
Proof.
  intros m m' lo hi (H1 & H2 & H) WM AG. split; [exact H1|]. split; [exact H2|].
  intros a Ha. destruct (H a Ha) as [Hw (b0 & Hb)]. split; [apply WM; exact Hw|].
  exists b0. unfold mrd in *. rewrite (AG a Ha). exact Hb.
Qed.

Section ReadBstore.
  Context {rc : runConstT}.
   
  Variables (Dr : Z) (d0 : DS) (LB LBL0 : list block) (ra sp tp : word) (lo B p : Z) (g0 : gzst) (b len : Z)
            (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m1 : mem) (f : nat).
  #[local] Abbreviation spk := (Z_to_bv 64 (bv_unsigned sp + -112)).
  #[local] Abbreviation INVK :=
    (@GzReadLoopInvP.INVK rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1).

   
  Hypothesis H_ENTRY : GzReadLoopInvP.ENTRYF Dr d0 LB LBL0 sp tp lo B p g0 b len f.
  Hypothesis H_PRL : forall ma mb : mem, GzCallConcP.gzc_prelro0 ma ->
    (forall x : word, ~ GzReadP.in_buf b len (bv_unsigned x) -> mb x = ma x) -> GzCallConcP.gzc_prelro0 mb.

   
  Lemma rl1_pre_bstore : forall (D T : Z) (m m' : mem) (st : PState) (d : DS) (LBL : list block) (ra' : word)
      (fc : bv 32),
    GzZrC0.ZCPRE D T m st d LB LBL ra' spk tp fc lo B ->
    (forall a, GzReadP.in_buf b len a -> GzCallConcP.gzc_rclient (LB ++ LBL) (bv_unsigned spk) a) ->
    Frame.wmono psegsS m m' -> mem_inv psegsS m' ->
    (forall x : word, ~ GzReadP.in_buf b len (bv_unsigned x) -> m' x = m x) ->
    GzZrC0.ZCPRE D T m' st d LB LBL ra' spk tp fc lo B.
  Proof using H_ENTRY H_PRL.
    intros D T m m' st d LBL ra' fc PRE ACL WM MI Hout.
    destruct H_ENTRY as (Ep & Eplo & Eimg & Elo & Esp & Elen & Eb & Ebl & Ebp & Ebx & Ebt & Ebc & Ebf & Efu & Ed1 & Ed2
                         & Ed3 & Ed4 & Ebs & Etk & H_BUFB).
    assert (MA : DrvAgree.magree psegsS (fun a : Z => ~ GzReadP.in_buf b len a) m m').
    { intros a Ha Hp. split; [apply Hout; rewrite wa_unsigned by exact Ha; exact Hp | apply WM]. }
    assert (Espk : bv_unsigned spk = bv_unsigned sp + -112) by (apply unsigned_lit; clear - Ep Eplo Elo Esp; lia).
    unfold GzZrC0.ZCPRE, GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre, TrampSysStmt.sys_pre,
      TrampSysStmt.errno_pre in PRE |- *.
    destruct PRE as [(HRH & HLR & HND & HRA & HSPB & (HSC & HSTK & HLO & HMI & HWIN & HTP164) & (HEC & HEW1 & HEW2)
                      & HSCH & HATOP & HBRK)
                     (HTP & HSP16 & HRA2 & HFRM & HB47 & HPRE & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS)].
    assert (HAS : ATOP <= bv_unsigned spk) by (rewrite Espk; clear - HATOP Elo; lia).
     
    pose proof (GzCstoreP.gz_rheap_cstoreP st (LB ++ LBL) (bv_unsigned spk) m m' HAS HRH WM
                  (fun x Hc _ => Hout x (fun Hw => Hc (ACL _ Hw)))) as HRH'.
    assert (HRA' := GzCstoreP.gz_rauxv_cstoreP st (LB ++ LBL) (bv_unsigned spk) m m' B HAS HRA HRH WM).
    assert (UA : forall x : word,
               (~ GzCallConcP.gzc_rclient (LB ++ LBL) (bv_unsigned spk) (bv_unsigned x)
                /\ ~ GzCallP.gz_tsys AddrPS.d_fabsent (Z_to_bv 64 RMallocRep.RATP) (bv_unsigned x))
               \/ B <= bv_unsigned x -> m' x = m x).
    { intros x [[Hc _]|HB]; apply Hout; intros Hw; [exact (Hc (ACL _ Hw))|].
      pose proof (H_BUFB _ Hw) as Hb. clear - Hb HB. lia. }
    specialize (HRA' UA).
     
    pose proof (SysCellsP.sys_cells_magree psegsS AddrPS.d_fabsent (fun a : Z => ~ GzReadP.in_buf b len a) m m' _ MA
                  (fun a Ha Hw => Ebx a Hw (or_introl Ha)) HSC) as HSC'.
    assert (HEC' := DrvAgree.rw_cells_magree psegsS (fun a : Z => ~ GzReadP.in_buf b len a) m m' _ _ MA HEC).
    assert (UE : forall a,
               errno_addr tp <= a
               < errno_addr tp + Z.of_nat (cells_size [C4 (wz (DslZlibS.zt_errno (DState.d_t d)))]) ->
               ~ GzReadP.in_buf b len a).
    { intros a Ha Hw. cbn [cells_size csize] in Ha. apply (Ebx a Hw). right; left. clear - Ha. lia. }
    specialize (HEC' UE).
    pose proof (GzCallConcP.gzc_sched_frame m m' d HSCH WM
                  (fun x Hs => Hout x (fun Hw => Ebx _ Hw (or_intror (or_intror Hs))))) as HSCH'.
     
    assert (HSTK' : stk psegsS m' lo (bv_unsigned spk)).
    { apply (rbs_stk_agree m m' lo (bv_unsigned spk) HSTK WM). intros a Ha. rewrite Espk in Ha. apply Hout.
      rewrite wa_unsigned by (clear - Ha Ep Eplo Esp; lia). intros Hw. apply (Ebs a Hw). clear - Ha. lia. }
     
    pose proof (H_PRL m m' HPRE Hout) as HPRE'.
    assert (HLOC' : GzCallP.gz_locale_ok psegsS m' tp).
    { destruct HLOC as (H48 & L & c & HL & Hc & Hrom).
      split; [exact H48|].
      pose proof (bv_unsigned_in_range 64 tp) as Htp. change (bv_modulus 64) with (2 ^ 64) in Htp.
      destruct (cells_at_bound _ _ _ _ Hc) as [HcA HcB]. cbn [cells_size csize] in HcB.
      destruct (GzDpostSeqP.gzpn_ro_c8_rom psegsS m' (bv_unsigned L + 40) ltac:(clear - HcA; lia) ltac:(clear - HcB; lia)
                  Hrom) as [c' Hc'].
      exists L, c'. split; [|split; [exact Hc' | exact Hrom]].
      apply (GzDpostSeqP.gzpn_ro_cells_agree psegsS m m' _ _ HL).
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
    forall a, GzReadP.in_buf b len a -> GzCallConcP.gzc_rclient (LB ++ LBL) (bv_unsigned spk) a.

   
  Lemma rl1_inv_bstore :
    @GzReadLoopInvP.INV_BSTORE_stmt rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
  Proof using H_ENTRY H_PRL H_BUFCL.
    intros m m' st d LBL fc g lo' hi' INV WM MI ST Hlo' Hhi' Hout.
    pose proof (H_BUFCL m st d LBL fc g INV) as ACL.
    pose proof H_ENTRY as (Ep & Eplo & _ & Elo & Esp & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ed4 & Ebs & Etk
                           & _).
    destruct INV as (P1 & CP & BK & LK & FP & FR & REST).
    assert (TK : DState.d_alloc_n d <= DState.d_alloc_n d0 + GzReadP.GZREAD_TICKS_S) by (clear - REST; tauto).
     
    assert (IB : forall a, lo' <= a < hi' -> GzReadP.in_buf b len a)
      by (intros a Ha; unfold GzReadP.in_buf; clear - Ha Hlo' Hhi'; lia).
    assert (Hout' : forall x : word, ~ GzReadP.in_buf b len (bv_unsigned x) -> m' x = m x)
      by (intros x Hn; apply Hout; intros Hw; exact (Hn (IB _ Hw))).
    assert (MA : DrvAgree.magree psegsS (fun a : Z => ~ GzReadP.in_buf b len a) m m').
    { intros a Ha Hp. split; [apply Hout'; rewrite wa_unsigned by exact Ha; exact Hp | apply WM]. }
     
    assert (H112 : 0 + 112 <= Dr) by (unfold TrampSysStmt.READ_DEPTH in Ed4; clear - Ed4; lia).
    assert (HT0 : DState.d_alloc_n d + 0 < 2^31)
      by (unfold GzReadP.GZREAD_TICKS_S in TK; unfold GzReadPW2.GZREAD_TICKS_W in Etk; clear - TK Etk; lia).
    assert (Hra0 : bv_unsigned (wz 0) mod 2 = 0) by reflexivity.
    pose proof (rl1_pre_bstore 0 0 m m' st d LBL (wz 0) fc (P1 0 0 (wz 0) (Z.le_refl 0) H112 (Z.le_refl 0) HT0 Hra0)
                  ACL WM MI Hout') as PRE0.
    unfold GzZrC0.ZCPRE, GzCallP.gz_call_pre, GzCallP.gz_dpre, TrampSysStmt.sys_pre, TrampSysStmt.errno_pre in PRE0.
    destruct PRE0 as [(HRH' & _ & _ & HRA' & _ & (HSC' & HSTK' & _ & _ & _ & _) & (HEC' & _ & _) & HSCH' & _ & _) _].
    refine (conj _ (conj _ (conj BK (conj LK (conj FP (conj _ REST)))))).
    -  
      intros D T ra' HD0 HD HT0' HT Hra.
      exact (rl1_pre_bstore D T m m' st d LBL ra' fc (P1 D T ra' HD0 HD HT0' HT Hra) ACL WM MI Hout').
    -  
      unfold GzZrC1.ZCPOSTC, GzCallP.gz_call_post, GzCallP.gz_dpost in CP |- *.
      destruct CP as ((_ & _ & _ & _ & HLRp & HRP & _ & _ & _ & HKEEP) & HXP & HNDp & HIDSp).
      refine (conj (conj MI (conj HSTK' (conj HRA' (conj HRH' (conj HLRp (conj _ (conj HSC' (conj HEC' (conj HSCH'
                HKEEP))))))))) (conj HXP (conj HNDp HIDSp))).
      intros a Ha HC NX. destruct (HRP a Ha HC NX) as [E1 W1]. split.
      + rewrite <- E1. apply Hout'. rewrite wa_unsigned by exact Ha. intros Hw. apply NX. left.
        unfold GzReadLoopInvP.Xc, GzReadLoopInvP.Xe. left; right. exact Hw.
      + intros W0. apply WM. exact (W1 W0).
    -  
      destruct FR as (j & FRc). exists j.
      apply (DrvAgree.rw_cells_magree psegsS (fun a : Z => ~ GzReadP.in_buf b len a) m m' _ _ MA FRc).
      intros a Ha Hw. cbn [cells_size csize] in Ha. apply (Ebs a Hw). clear - Ha Elo. lia.
  Qed.
End ReadBstore.
