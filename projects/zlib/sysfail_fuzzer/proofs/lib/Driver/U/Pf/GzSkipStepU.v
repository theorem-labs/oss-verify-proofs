(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Exec Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP GzReadPW2 GzDpostSeqP GzBmapLawsP GzGrantLaws
  GzRclientLaws GzLoopAccP GzLoopNewP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzSkipInvU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma sks_lookup_lt : forall (x : N) (e : bptr * Z) (bl : list (N * (bptr * Z))) (n : Z),
  GzCallP.gz_ids_ok bl n -> ZHooksD.blk_lookup x bl = Some e -> Z.of_N x < n.
Proof.
  intros x e bl n [FA _]. revert FA.
  induction bl as [|[b' pq] bl IH]; intros FA; cbn [ZHooksD.blk_lookup]; [discriminate|].
  apply Forall_cons_iff in FA. destruct FA as [H0 FA]. cbn [fst] in H0.
  destruct (N.eqb_spec b' x) as [E|_]; [intros _; subst b'; exact H0| exact (IH FA)].
Qed.

Section SkipStep.
  Context {rc : runConstT}.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
   
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RPRES_CLIENT : GzCallP.GZ_RPRES_CLIENT psegsUS rpresS rclientS.
  Hypothesis GZ_TLS_CLIENT : GzCallP.GZ_TLS_CLIENT AddrUS.d_fabsent sched_fp RATPS rclientS.
  Hypothesis GZ_PRELRO_RPRES : GzCallP.GZ_PRELRO_RPRES AddrUS.d_fabsent RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_RHEAP_DISJ : GzCallP.GZ_RHEAP_DISJ RHEAP.
   
  Hypothesis GZ_RHEAP_TLS : GzDpostSeqP.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
   
  Hypothesis GZ_RPRES_NONCLIENT : GzRclientLaws.GZ_RPRES_NONCLIENT rpresS rclientS.
  Hypothesis GZ_RCLIENT_HEAP : GzRclientLaws.GZ_RCLIENT_HEAP RHEAP rclientS.
  Hypothesis BKEEP : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis UNKEPT : GzGrantLaws.GZ_GRANT_UNKEPT RHEAP lbl_relS bmapS.
  Hypothesis NAMED : GzBmapLawsP.GZ_LBL_NAMED lbl_relS bmapS.
  Hypothesis LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
   
  Variables (LB LBL0 : list block) (d0 : DS) (mp : mem) (p : Z) (g0 : gzst).
  Variables (ra sp gp tp s0 s1 : word) (lo B : Z) (f : nat) (DK TS : Z).
  

  Hypothesis IDS0 : GzCallP.gz_ids_ok (DState.d_blocks d0) (DState.d_alloc_n d0).
  Hypothesis G0OLD : forall b, In b (gz_blks g0) -> Z.of_N b < DState.d_alloc_n d0.
  Hypothesis LOSP : ATOP <= lo <= bv_unsigned sp - 32.

  #[local] Abbreviation Lof d LBL := (bmapS (DState.d_blocks d) LBL).
  #[local] Abbreviation spk := (GzSkipInvU.spk sp).

  Lemma skl_step : @GzSkipInvU.skl_step_stmt rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                     bmapS gz_defrep gz_infrep LB LBL0 d0 mp p g0 sp tp lo B DK.
  Proof using BKEEP G0OLD GZ_PRELRO_RPRES GZ_RCLIENT_HEAP GZ_RHEAP_BELOW GZ_RHEAP_DISJ GZ_RHEAP_TLS GZ_RPRES_CLIENT
    GZ_RPRES_LIST GZ_RPRES_NONCLIENT GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_TLS_CLIENT IDS0 LOOKUP LOSP NAMED NODUP UNKEPT.
    unfold GzSkipInvU.skl_step_stmt.
    intros st d m LBL fc g st' d' m' LBL' fc' g' HA HH CP2 LK2 S2 C2 A2 MK2 INH' SELF' FRESH TABLE DROPPED.
    unfold GzSkipInvU.skl_acc in HA |- *.
    pose proof HA as (CP1 & _ & _ & _ & _ & _ & _ & A1).
    destruct CP1 as (DP1 & _ & ND1 & IDS1).
    destruct DP1 as (_ & _ & _ & RH1 & R1 & _).
    pose proof CP2 as (DP2 & _ & ND2 & _).
    destruct DP2 as (_ & _ & _ & RH2 & R2 & _ & _ & _ & _ & DROP2).
    destruct HH as (REP & INH & _).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0.
    assert (USPK : bv_unsigned spk = bv_unsigned sp - 32)
      by (unfold GzSkipInvU.spk; rewrite unsigned_lit by lia; reflexivity).
     
    assert (FPB : forall a, gzfp (Lof d LBL) p g a -> GzCallP.gz_in_blks (LB ++ LBL) a /\ a < bv_unsigned spk).
    { destruct INH as (_ & HIN & _).
      intros a [HS|(b & k & Ib & _ & Lb & Hk)].
      - destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                         & (k & Lk & Ak & Sk) & _).
        assert (SELFIN : In (gz_self g) (gz_blks g))
          by (unfold gz_blks; apply in_or_app; left; left; reflexivity).
        destruct (HIN (gz_self g) SELFIN) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-.
        pose proof (GZ_RHEAP_BELOW st _ m k RH1 Ik') as (_ & _ & BK).
        split; [exists k; split; [exact Ik'|]|]; clear - HS Ak Sk BK LOSP USPK; lia.
      - destruct (HIN b Ib) as (k' & Lk' & Ik'). rewrite Lb in Lk'. injection Lk' as <-.
        pose proof (GZ_RHEAP_BELOW st _ m k RH1 Ik') as (_ & _ & BK).
        split; [exists k; split; [exact Ik'|]|]; clear - Hk BK LOSP USPK; lia. }
    split.
    -  
      assert (MIDL : forall (x : N) (e : bptr * Z), ZHooksD.blk_lookup x (DState.d_blocks d0) = Some e ->
                ZHooksD.blk_lookup x (DState.d_blocks d') = Some e -> ZHooksD.blk_lookup x (DState.d_blocks d) = Some e).
      { intros x e L0 L2. destruct (TABLE x e L2) as [L1|FR]; [exact L1|].
        pose proof (sks_lookup_lt x e _ _ IDS0 L0) as LT. exfalso. clear - FR LT A1. lia. }
       
      assert (MIDB : forall b0, In b0 (gz_blks g0) -> In b0 (gz_blks g') -> In b0 (gz_blks g)).
      { intros b0 I0 I2. destruct (in_dec N.eq_dec b0 (gz_blks g)) as [I1|N1]; [exact I1|].
        pose proof (FRESH b0 I2 N1) as F1. pose proof (G0OLD b0 I0) as F0. exfalso. clear - F0 F1 A1. lia. }
      destruct INH' as (_ & HP2 & _).
      pose proof (GzLoopNewP.acc_new RHEAP lbl_relS bmapS UNKEPT NAMED LOOKUP st' LB LBL LBL' m' d d' g g'
                    RH2 R1 R2 ND1 ND2 IDS1 FRESH DROPPED) as NEW.
      pose proof (GzLoopAccP.acc_fpm RHEAP bmapS NODUP GZ_RHEAP_DISJ LB LBL LBL' p GzReadP.no_buf
                    (fun a => gzfp (Lof d LBL) p g a \/ GzReadP.no_buf a) d d' g g' st' m' RH2 SELF' MK2 HP2 DROP2
                    (fun a H => H) (fun a H => False_ind _ H) NEW) as FPM.
      exact (GzLoopAccP.acc_step psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS rclientS
               bmapS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP BKEEP NODUP
               spk tp LB LBL0 lo B p GzReadP.no_buf mp d0 g0 st d m LBL fc g
               (fun a => gzfp (Lof d LBL) p g a \/ GzReadP.no_buf a) st' d' m' LBL' fc' g'
               HA CP2 (fun a H => H) LK2 MIDL MK2 MIDB FPM FPB (fun a H => False_ind _ H) S2 C2 A2).
    -  
      intros HC D T ra2 HD HT HAN Hra2.
      assert (HAN0 : DState.d_alloc_n d + T < 2 ^ 31) by (clear - HAN A2; lia).
      pose proof (HC D T ra2 HD HT HAN0 Hra2) as PRE.
      pose proof PRE as (_ & (HTP & _)).
      assert (XB : forall a, (gzfp (Lof d LBL) p g a \/ GzReadP.no_buf a) -> GzCallP.gz_in_blks (LB ++ LBL) a)
        by (intros a [Ha|[]]; exact (proj1 (FPB a Ha))).
      assert (XT : forall i, 0 <= i < 8 -> ~ (gzfp (Lof d LBL) p g (bv_unsigned tp - 48 + i)
                                              \/ GzReadP.no_buf (bv_unsigned tp - 48 + i))).
      { intros i Hi HX. pose proof (XB _ HX) as IB. rewrite HTP in IB.
        apply (GZ_RHEAP_TLS st _ m _ RH1 IB). clear - Hi. lia. }
      exact (GzDpostSeqP.gz_call_pre_next psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
               RATPS prelro0S rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT D T D T m st d LB LBL ra2 ra2 spk tp
               fc lo B (fun a => gzfp (Lof d LBL) p g a \/ GzReadP.no_buf a) st' d' m' LBL' fc' PRE CP2 XB XT
               (Z.le_refl D) Hra2 S2 C2 A2 HAN).
  Qed.
End SkipStep.
