(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Exec Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel
  GzReadRun GzBoundS GzRunFacts GzEAKeepLoad GzReadSkipNx GzReadFuelSPf GzRdPreFetch.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP GzReadPW2 GzLoopAccP GzDpostSeqP GzBmapLawsP
  GzRclientLaws GzGrantLaws.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzHandleSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzSkipWalkU GzSkipPfU GzSkipInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
Local Notation wz := (Z_to_bv 64).
#[local] Notation skh := GzReadM.gz_skip_have_m.

 
Lemma skh_in : forall g, gz_in (skh g) = gz_in g. Proof. reflexivity. Qed.
Lemma skh_out : forall g, gz_out (skh g) = gz_out g. Proof. reflexivity. Qed.
Lemma skh_msg : forall g, gz_msg (skh g) = gz_msg g. Proof. reflexivity. Qed.
Lemma skh_path : forall g, gz_path (skh g) = gz_path g. Proof. reflexivity. Qed.
Lemma skh_self : forall g, gz_self (skh g) = gz_self g. Proof. reflexivity. Qed.
Lemma skh_reset : forall g, gz_reset (skh g) = gz_reset g. Proof. reflexivity. Qed.
Lemma skh_finish : forall g, gz_finish (skh g) = gz_finish g. Proof. reflexivity. Qed.
Lemma skh_blks : forall g, gz_blks (skh g) = gz_blks g. Proof. reflexivity. Qed.

Lemma skh_pos_id : forall g, gz_ranges g -> gz_pos (skh g) = gz_pos g + Z.min (gz_have g) (gz_skip g).
Proof.
  intros g R. rewrite GzSkipPfU.skh_pos. apply GzRdPreFetch.s64_id.
  destruct R as (R1 & R2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R18 & _ & _ & _ & _
                 & (R23a & R23b) & R23c).
  unfold gz_u32, gz_s64, GZ_OFF_MAX in *. lia.
Qed.

Lemma skh_ranges : forall g, gz_ranges g -> gz_ranges (skh g).
Proof.
  intros g R. pose proof (skh_pos_id g R) as EP.
  unfold gz_ranges, gz_posbound, gz_bytes_ok in *.
  rewrite EP, GzSkipPfU.skh_have, GzSkipPfU.skh_skip, GzSkipPfU.skh_mode, GzSkipPfU.skh_fd, GzSkipPfU.skh_size,
    GzSkipPfU.skh_want, GzSkipPfU.skh_direct, GzSkipPfU.skh_junk, GzSkipPfU.skh_how, GzSkipPfU.skh_again,
    GzSkipPfU.skh_start, GzSkipPfU.skh_eof, GzSkipPfU.skh_past, GzSkipPfU.skh_level, GzSkipPfU.skh_strategy, skh_reset,
    skh_finish, GzSkipPfU.skh_err, GzSkipPfU.skh_avail_in, GzSkipPfU.skh_avail_out, skh_path, skh_msg, skh_in, skh_out.
  clear EP.
  destruct R as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19
                 & R20 & R21 & R22 & (R23a & R23b) & R23c).
  unfold gz_u32, gz_s32, gz_s64, GZ_OFF_MAX in *.
  split; [lia|]. split; [lia|].
  do 15 (split; [assumption|]).
  split; [lia|]. do 3 (split; [assumption|]). split; [exact R22|]. lia.
Qed.

Lemma skh_pure : forall g, GzReadM.gz_rhinv g -> 0 < gz_have g -> GzReadRun.gz_wq g -> GzReadRun.gz_ui g ->
  GzReadRun.gz_msgok g -> GzReadRun.gz_rdWB g -> (gz_how g = COPY -> gz_avail_in g = 0) -> GzEAKeepLoad.gz_ea g ->
  GzReadM.gz_rhinv (skh g) /\ GzReadRun.gz_wq (skh g) /\ GzReadRun.gz_ui (skh g) /\ GzReadRun.gz_msgok (skh g)
  /\ GzReadRun.gz_rdWB (skh g) /\ (gz_how (skh g) = COPY -> gz_avail_in (skh g) = 0) /\ GzEAKeepLoad.gz_ea (skh g).
Proof.
  intros g RH HP WQ UI MO WB CP EA.
  split; [exact (GzReadFuelSPf.skip_have_rhinv g RH HP)|].
  unfold GzReadRun.gz_wq, GzReadRun.gz_ui, GzReadRun.gz_msgok, GzReadRun.gz_rdWB, GzEAKeepLoad.gz_ea in *.
  rewrite GzSkipPfU.skh_strm, GzSkipPfU.skh_err, skh_msg, skh_in, GzSkipPfU.skh_how, GzSkipPfU.skh_avail_in,
    GzSkipPfU.skh_eof, GzSkipPfU.skh_again.
  exact (conj WQ (conj UI (conj MO (conj WB (conj CP EA))))).
Qed.

Lemma skh_f2s : forall g d, GzReadPW2.rd_f2s g d -> GzReadPW2.rd_f2s (skh g) d.
Proof. intros g d. unfold GzReadPW2.rd_f2s, GzReadPW2.rd_f2. rewrite GzSkipPfU.skh_fd. exact (fun H => H). Qed.

Lemma skh_inheap : forall L g LBs, gz_in_heap L g LBs -> gz_in_heap L (skh g) LBs.
Proof. intros L g LBs. unfold gz_in_heap. rewrite skh_blks. exact (fun H => H). Qed.

Lemma skh_gzfp : forall L p g a, gzfp L p (skh g) a -> gzfp L p g a.
Proof. intros L p g a. unfold gzfp. rewrite skh_blks, skh_self. exact (fun H => H). Qed.

Lemma self_in : forall g, In (gz_self g) (gz_blks g).
Proof. intros g. unfold gz_blks. apply in_or_app. left. cbn [In]. left. reflexivity. Qed.

Lemma out_in : forall g bo oo, gz_out g = Some (bo, oo) -> In bo (gz_blks g).
Proof.
  intros g bo oo E. unfold gz_blks. rewrite E. apply in_or_app. right. apply in_or_app. right.
  apply in_or_app. left. cbn [In]. left. reflexivity.
Qed.

Lemma owned_in : forall g b, In b (gz_owned g) -> In b (gz_blks g).
Proof. intros g b H. unfold gz_owned in H. destruct (gz_blks g) as [|x l]; [destruct H| right; exact H]. Qed.

 
Lemma skl_m_have : forall n f g hk, gz_have g <> 0 -> gz_skip (skh g) <> 0 ->
  GzSkipInvU.skl_m (S n) f g hk = GzSkipInvU.skl_m n f (skh g) hk.
Proof.
  intros n f g hk H1 H2. unfold GzSkipInvU.skl_m. cbn [GzReadM.gz_skip_loop].
  replace (gz_have g =? 0) with false by (symmetry; apply Z.eqb_neq; exact H1).
  replace (gz_skip (skh g) =? 0) with false by (symmetry; apply Z.eqb_neq; exact H2).
  reflexivity.
Qed.

Lemma skip_nx_have : forall f n g gh, GzReadSkipNx.skip_nx f n g gh -> gz_have g <> 0 -> gz_skip (skh g) <> 0 ->
  GzReadSkipNx.skip_nx f (pred n) (skh g) gh.
Proof. intros f n g gh H. destruct H as [n0 g1 gh0 _ C2 _]. exact C2. Qed.

Section SkipHave.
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

  Hypothesis GZ_RHEAP_FRAME : @GzCallP.GZ_RHEAP_FRAME rc psegsUS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RPRES_STK : @GzCallP.GZ_RPRES_STK rc psegsUS rpresS.
  Hypothesis GZ_RAUXV_FRAME : @GzCallP.GZ_RAUXV_FRAME rc psegsUS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME psegsUS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsUS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsUS gz_infrep.
  Hypothesis GZ_RHEAP_HSTORE : GzCallP.GZ_RHEAP_HSTORE psegsUS RHEAP.
  Hypothesis GZ_RAUXV_HSTORE : GzCallP.GZ_RAUXV_HSTORE psegsUS RHEAP rauxv_okS.
  Hypothesis GZ_HEAP_APART_XSYS : GzCallP.GZ_HEAP_APART_XSYS AddrUS.d_fabsent RHEAP sched_fp RATPS.
  Hypothesis GZ_RPRES_X : GzCallP.GZ_RPRES_X psegsUS rpresS.
  Hypothesis GZ_RPRES_CLIENT : GzCallP.GZ_RPRES_CLIENT psegsUS rpresS rclientS.
  Hypothesis GZ_TLS_CLIENT : GzCallP.GZ_TLS_CLIENT AddrUS.d_fabsent sched_fp RATPS rclientS.
  Hypothesis GZ_RHEAP_POS : GzCallP.GZ_RHEAP_POS RHEAP.
  Hypothesis GZ_RHEAP_TLS : GzDpostSeqP.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
   
  Hypothesis GZ_PRELRO_RPRES : GzCallP.GZ_PRELRO_RPRES AddrUS.d_fabsent RHEAP rpresS sched_fp RATPS prelro0S.

  Variables (LB LBL0 : list block) (d0 : DS) (mp : mem) (p : Z) (g0 : gzst).
  Variables (ra sp gp tp s0 s1 : word) (lo B : Z) (f : nat) (DK TS : Z).
  

  Hypothesis DK0 : 0 <= DK.
  Hypothesis D0A : DState.d_alloc_n d0 + 6 < 2 ^ 31.
  Hypothesis P8 : p mod 8 = 0.

  #[local] Notation cpre := (@GzCallP.gz_call_pre rc psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS
                               prelro0S).
  #[local] Notation cpost := (GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                                rauxv_okS).
  #[local] Notation Lof d LBL := (bmapS (DState.d_blocks d) LBL).
  #[local] Notation spk := (GzSkipInvU.spk sp).

  Lemma sh_inblk : forall st (LBs : list block) (m : mem) (L : N -> option block) g b k,
    RHEAP st LBs m -> gz_in_heap L g LBs -> In b (gz_blks g) -> L b = Some k ->
    0 < blk_addr k /\ blk_addr k + blk_size k <= ATOP /\ In k LBs.
  Proof using GZ_RHEAP_BELOW GZ_RHEAP_POS.
    intros st LBs m L g b k RH (_ & HB & _) Ib Lb. destruct (HB b Ib) as (k' & Lk' & Ik').
    rewrite Lb in Lk'. injection Lk' as E. subst k'.
    pose proof (GZ_RHEAP_POS st LBs m k RH Ik') as H1.
    pose proof (GZ_RHEAP_BELOW st LBs m k RH Ik') as (_ & _ & H2). auto.
  Qed.

  Lemma sh_fp : forall st (LBs : list block) (m : mem) (L : N -> option block) g,
    RHEAP st LBs m -> gz_in_heap L g LBs -> 0 < p -> p + 248 <= ATOP ->
    forall a, (p <= a < p + 248 \/ GzStateP.gz_blks_fp L (GzStateP.gz_owned g) a) -> 0 <= a < 2 ^ 64.
  Proof using GZ_RHEAP_BELOW GZ_RHEAP_POS.
    intros st LBs m L g RH INH HP0 HPA a [Ha|(b & k & Ib & Lb & Hk)]; pose proof (@ATOP_hi rc) as AH.
    - clear - Ha HP0 HPA AH. lia.
    - destruct (sh_inblk st LBs m L g b k RH INH (owned_in g b Ib) Lb) as (K1 & K2 & _).
      clear - K1 K2 Hk AH. lia.
  Qed.

  Lemma sh_ib : forall (m : mem) (L : N -> option block) g (LBs : list block),
    GzStateP.gzrep psegsUS gz_defrep gz_infrep m L p g -> gz_in_heap L g LBs ->
    exists k, In k LBs /\ blk_addr k = p /\ 248 <= blk_size k /\ L (gz_self g) = Some k.
  Proof using.
    intros m L g LBs REP (_ & HB & _).
    destruct REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & (k & Lk & Ak & Sk) & _).
    destruct (HB (gz_self g) (self_in g)) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as E. subst k'.
    exists k. auto.
  Qed.

  Lemma sh_out : forall st (LBs : list block) (m : mem) (L : N -> option block) g pa ma ia oa,
    RHEAP st LBs m -> gz_in_heap L g LBs -> GzReadM.gz_rhinv g -> 0 < gz_have g ->
    GzStateP.gzrest psegsUS gz_defrep gz_infrep m L p g pa ma ia oa ->
    0 < oa + gz_next g /\ oa + gz_next g + gz_have g < 2 ^ 63.
  Proof using GZ_RHEAP_BELOW GZ_RHEAP_POS.
    intros st LBs m L g pa ma ia oa RH INH RHI HP (_ & _ & _ & HBUF & _).
    pose proof RHI as (_ & _ & SZ & _ & HNX & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZM & _).
    destruct (HNX HP) as (NX0 & NX1).
    destruct SZ as [(S0 & _ & _)| (SP0 & bi & ii & bo & oo & _ & _ & EO & LO)]; [exfalso; clear - S0 NX0 NX1 HP; lia|].
    assert (BF : GzStateP.gz_bufs g = true).
    { unfold GzStateP.gz_bufs. replace (gz_size g =? 0) with false by (symmetry; apply Z.eqb_neq; clear - SP0; lia).
      reflexivity. }
    destruct (HBUF BF) as (_ & BO). rewrite EO in BO. destruct BO as ((k & Lk & Ak & Sk) & _).
    destruct (sh_inblk st LBs m L g bo k RH INH (out_in g bo oo EO) Lk) as (K1 & K2 & _).
    pose proof (@ATOP_hi rc) as AH. clear - K1 K2 Ak Sk LO NX0 NX1 HP AH. lia.
  Qed.

   
  Lemma sh_store : forall (st : PState) (d : DS) (m m' : mem) (LBL : list block) (fc : bv 32) (g : gzst) (ra0 : word),
    cpre 0 0 m st d LB LBL ra0 spk tp fc lo B ->
    GzStateP.gzrep psegsUS gz_defrep gz_infrep m (Lof d LBL) p g -> gz_in_heap (Lof d LBL) g (LB ++ LBL) ->
    Frame.munch [(p, p + 136)] m m' -> Frame.wmono psegsUS m m' -> mem_inv psegsUS m' ->
    cpost spk tp LB LBL (fun a => p <= a < p + 136) lo m st d m' LBL fc B.
  Proof using GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME GZ_SCHED_BELOW
    GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RHEAP_FRAME GZ_RPRES_STK GZ_RAUXV_FRAME.
    intros st d m m' LBL fc g ra0 PRE REP INH MU WM MI'.
    destruct (sh_ib m _ g (LB ++ LBL) REP INH) as (k & Ik & Ak & Sk & _).
    assert (IB : forall a, p <= a < p + 136 -> GzCallP.gz_in_blks (LB ++ LBL) a)
      by (intros a Ha; exists k; split; [exact Ik| clear - Ak Sk Ha; lia]).
    pose proof PRE as ((_ & _ & _ & _ & _ & (_ & STK & _ & MI & _ & _) & _) & _).
    pose proof (bv_unsigned_in_range _ spk) as SPR. unfold bv_modulus in SPR.
    apply (GzDpostSeqP.gz_call_post_seq_w psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
             RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME GZ_SCHED_BELOW
             GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN 0 0 m st d LB LBL ra0 spk spk tp fc fc lo B m m m'
             (fun a => p <= a < p + 136) (fun a => p <= a < p + 136) st d LBL PRE).
    - clear - SPR. lia.
    - intros x _ _. reflexivity.
    - apply Frame.wmono_refl.
    - exact (GzDpostSeqP.gz_call_post_frame psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
               RATPS prelro0S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW
               0 0 m st d LB LBL ra0 spk tp fc lo B (bv_unsigned spk) m _ PRE ltac:(clear - SPR; lia)
               (Frame.munch_refl _ _) (Frame.wmono_refl _ _) MI STK).
    - intros x _ HX. apply MU. cbn [Frame.outside]. split; [| exact I].
      intros Hx. apply HX. split; [exact Hx| exact (IB _ Hx)].
    - exact WM.
    - exact MI'.
    - apply Frame.stk_empty. clear - SPR. lia.
    - intros a H. exact H.
  Qed.

   
  Lemma sh_acc : forall (st : PState) (d : DS) (m m' : mem) (LBL : list block) (fc : bv 32) (g : gzst),
    GzLoopAccP.acc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS
      spk tp LB LBL0 lo B p GzReadP.no_buf mp d0 g0 st d m LBL fc g ->
    cpost spk tp LB LBL (fun a => p <= a < p + 136) lo m st d m' LBL fc B ->
    GzLoopAccP.acc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS
      spk tp LB LBL0 lo B p GzReadP.no_buf mp d0 g0 st d m' LBL fc (skh g).
  Proof using GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST.
    intros st d m m' LBL fc g (CP1 & LK & MK & FP & R0 & S1 & C1 & A1) CP2.
    destruct CP1 as (DP1 & XP1). destruct CP2 as (DP2 & _).
    pose proof DP1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & KP1).
    pose proof (GzDpostSeqP.gz_dpost_trans psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                  GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST spk tp LB LBL0 LBL LBL _ _ lo B mp m m' st st d d
                  DP1 DP2 KP1) as DT.
    split.
    { apply (GzWalkKitP.gzk_cpost_weaken psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
               GZ_RPRES_WEAKEN spk tp LB LBL0 _ _ lo mp st d m' LBL fc B (conj DT XP1)).
      intros a [Ha|Ha]; [exact Ha|]. left. unfold gzfp. left. clear - Ha. lia. }
    split; [exact LK|].
    split; [intros b0 I0 I1; rewrite skh_blks in I1; exact (MK b0 I0 I1)|].
    split; [intros a Fa; exact (FP a (skh_gzfp _ _ _ _ Fa))|].
    exact (conj R0 (conj S1 (conj C1 A1))).
  Qed.

  Lemma skl_more : @GzSkipInvU.skl_more_stmt rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S bmapS
                     gz_defrep gz_infrep LB LBL0 d0 mp p g0 ra sp gp tp s0 s1 lo B f DK TS.
  Proof using GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW FDH FIH
    GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_HEAP_APART_XSYS GZ_RPRES_X GZ_RPRES_CLIENT GZ_TLS_CLIENT GZ_RHEAP_POS
    GZ_RHEAP_TLS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_PRELRO_RPRES DK0 D0A P8.
    unfold GzSkipInvU.skl_more_stmt.
    intros n st d m LBL fc g Q F ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      INV HV HLT K.
    unfold GzSkipInvU.skl_inv, GzSkipInvU.skl_cpre, GzSkipInvU.skl_frame, GzSkipInvU.skl_hnd, GzSkipInvU.skl_mod
      in INV.
    destruct INV as (ACC & CPR & (FR & STKF & MI) & (REP & INH & RH & WQ & UI & MO & WB & CP & EA & LOW & PSB & F2S & SZ0)
                     & ((l & NX) & (r & gh' & RUN & T1 & T2))).
    assert (AN : DState.d_alloc_n d + 0 < 2 ^ 31) by (clear - T1 T2 D0A; lia).
    pose proof (CPR 0 0 (wz 0) ltac:(clear - DK0; lia) ltac:(lia) AN ltac:(rewrite unsigned_lit by lia; reflexivity))
      as PRE0.
    pose proof PRE0 as ((HR & _ & _ & _ & HSPB & (_ & STK0 & LOD & _ & _ & _) & _ & _ & HATOP & _)
                        & (HTP & _ & _ & _ & HB47 & _)).
    pose proof FR as (j & FRc).
    pose proof (rw_cells_bound psegsUS _ _ _ FRc) as (FB0 & _).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    assert (USP : bv_unsigned spk = bv_unsigned sp - 32)
      by (unfold GzSkipInvU.spk; apply unsigned_lit; clear - FB0 SPR; lia).
    rewrite USP in HSPB, LOD.
    pose proof RH as (MDr & _ & _ & HV0 & HNX & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZM & _).
    assert (RD : GzStateP.gz_rd g = true) by (unfold GzStateP.gz_rd; rewrite MDr; apply Z.eqb_refl).
    pose proof REP as (pa0 & ma0 & ia0 & oa0 & nx0 & st0 & jk0 & hw0 & ef0 & rs0 & fn0 & ni0 & no0 & ao0 & q1 & q2 & q3
                       & q4 & _ & _ & _ & _ & _ & _ & RG & _).
    destruct (sh_ib m _ g (LB ++ LBL) REP INH) as (ks & Iks & Aks & Sks & Lks).
    destruct (sh_inblk st (LB ++ LBL) m _ g (gz_self g) ks HR INH (self_in g) Lks) as (KP0 & KP1 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (HP : 0 < gz_have g) by (clear - HV HV0; lia).
    destruct (HNX HP) as (NX0 & NX1).
    unfold GzBoundS.gz_lowU in LOW. destruct LOW as (LW1 & LW2).
    unfold GzBoundS.GZ_BND, GzBoundS.GZ_STEP in PSB.
    assert (HP0 : 0 < p) by (clear - KP0 Aks; lia).
    assert (HPA : p + 248 <= ATOP) by (clear - KP1 Aks Sks; lia).
    assert (IB : forall a, p <= a < p + 136 -> GzCallP.gz_in_blks (LB ++ LBL) a)
      by (intros a Ha; exists ks; split; [exact Iks| clear - Aks Sks Ha; lia]).
    unfold GzSkipInvU.skl_ms.
    apply (GzSkipPfU.skl_more gz_defrep gz_infrep FDH FIH Q m (Lof d LBL) p g lo ra' ra sp gp tp t0 t1 t2 s0 s1
             a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc REP RD).
    - clear - HP NX0 NX1 SZM. lia.
    - clear - HLT LW2 PSB NX0 NX1 SZM. lia.
    - clear - LW2 NX0 NX1 SZM. lia.
    - clear - HLT PSB. lia.
    - apply GzRdPreFetch.s64_id. clear - HLT PSB LW2. lia.
    - exact (skh_ranges g RG).
    - intros pa ma ia oa Hr. exact (sh_out st (LB ++ LBL) m _ g pa ma ia oa HR INH RH HP Hr).
    - exact (sh_fp st (LB ++ LBL) m _ g HR INH HP0 HPA).
    - exact HP0.
    - exact P8.
    - clear - HPA HATOP. lia.
    - clear - AL HATOP. lia.
    - exact FR.
    - clear - LOD. lia.
    - clear - HSPB HB47. lia.
    - exact MI.
    - intros u0 u1 u2 v0 v1 v2 v3 v4 v5 v6 v7 u3 u4 u5 u6 m' MU WM MI' REP' FR'.
      apply (K m' ra' u0 u1 u2 v0 v1 v2 v3 v4 v5 v6 v7 u3 u4 u5 u6).
      pose proof (sh_store st d m m' LBL fc g (wz 0) PRE0 REP INH MU WM MI') as STO.
      assert (SKN : gz_skip (skh g) <> 0) by (rewrite GzSkipPfU.skh_skip; clear - HLT; lia).
      destruct (skh_pure g RH HP WQ UI MO WB CP EA) as (RH' & WQ' & UI' & MO' & WB' & CP' & EA').
      pose proof (skh_pos_id g RG) as EP.
      unfold GzSkipInvU.skl_inv, GzSkipInvU.skl_acc, GzSkipInvU.skl_cpre, GzSkipInvU.skl_frame, GzSkipInvU.skl_hnd,
        GzSkipInvU.skl_mod.
      split; [exact (sh_acc st d m m' LBL fc g ACC STO)|].
      split.
      { intros D T ra2 HD HT HA HR2.
        apply (GzDpostSeqP.gz_call_pre_next psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                 rauxv_okS RATPS prelro0S rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT D T D T m st d LB LBL
                 ra2 ra2 spk tp fc lo B _ st d m' LBL fc (CPR D T ra2 HD HT HA HR2) STO).
        - exact IB.
        - intros i Hi Hx. cbv beta in Hx. apply (GZ_RHEAP_TLS st (LB ++ LBL) m _ HR (IB _ Hx)).
          rewrite <- HTP. clear - Hi. lia.
        - lia.
        - exact HR2.
        - reflexivity.
        - reflexivity.
        - lia.
        - exact HA. }
      split.
      { split; [exact FR'|]. split; [| exact MI'].
        apply (Frame.stk_transport_disjoint psegsUS [(p, p + 136)] m m' lo (bv_unsigned sp + -32) STKF MU WM).
        cbn [Frame.disjoint_from]. split; [right; clear - HPA HATOP; lia| exact I]. }
      split.
      { split; [exact REP'|]. split; [exact (skh_inheap _ g _ INH)|].
        split; [exact RH'|]. split; [exact WQ'|]. split; [exact UI'|]. split; [exact MO'|]. split; [exact WB'|].
        split; [exact CP'|]. split; [exact EA'|].
        split; [unfold GzBoundS.gz_lowU; rewrite EP, GzSkipPfU.skh_skip, GzSkipPfU.skh_have; clear - HLT LW2; lia|].
        split; [rewrite EP, GzSkipPfU.skh_skip; unfold GzBoundS.GZ_BND, GzBoundS.GZ_STEP; clear - PSB; lia|].
        split; [exact (skh_f2s g d F2S)|].
        rewrite GzSkipPfU.skh_size, GzSkipPfU.skh_how, GzSkipPfU.skh_again. exact SZ0. }
      split.
      { exists l. exact (skip_nx_have f (S n) g _ NX HV SKN). }
      exists r, gh'. rewrite <- (skl_m_have n f g (ZHooksS.hooksS ZHooksD.G0) HV SKN).
      exact (conj RUN (conj T1 T2)).
  Qed.

  Lemma skl_done : @GzSkipInvU.skl_done_stmt rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S bmapS
                     gz_defrep gz_infrep LB LBL0 d0 mp p g0 ra sp gp tp s0 s1 lo B f DK TS.
  Proof using GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW FDH FIH
    GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_HEAP_APART_XSYS GZ_RPRES_X GZ_RHEAP_POS GZ_RPRES_TRANS GZ_RPRES_WEAKEN
    GZ_RPRES_LIST DK0 D0A P8.
    unfold GzSkipInvU.skl_done_stmt.
    intros n st d m LBL fc g F ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      INV HV HSK.
    unfold GzSkipInvU.skl_inv, GzSkipInvU.skl_cpre, GzSkipInvU.skl_frame, GzSkipInvU.skl_hnd, GzSkipInvU.skl_mod
      in INV.
    destruct INV as (ACC & CPR & (FR & STKF & MI) & (REP & INH & RH & WQ & UI & MO & WB & CP & EA & LOW & PSB & F2S & SZ0)
                     & ((l & NX) & (r & gh' & RUN & T1 & T2))).
    assert (AN : DState.d_alloc_n d + 0 < 2 ^ 31) by (clear - T1 T2 D0A; lia).
    pose proof (CPR 0 0 (wz 0) ltac:(clear - DK0; lia) ltac:(lia) AN ltac:(rewrite unsigned_lit by lia; reflexivity))
      as PRE0.
    pose proof PRE0 as ((HR & _ & _ & _ & HSPB & (_ & STK0 & LOD & _ & _ & _) & _ & _ & HATOP & _)
                        & (HTP & _ & _ & _ & HB47 & _)).
    pose proof FR as (j & FRc).
    pose proof (rw_cells_bound psegsUS _ _ _ FRc) as (FB0 & _).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    assert (USP : bv_unsigned spk = bv_unsigned sp - 32)
      by (unfold GzSkipInvU.spk; apply unsigned_lit; clear - FB0 SPR; lia).
    rewrite USP in HSPB, LOD.
    pose proof RH as (MDr & _ & _ & HV0 & HNX & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZM & _).
    assert (RD : GzStateP.gz_rd g = true) by (unfold GzStateP.gz_rd; rewrite MDr; apply Z.eqb_refl).
    pose proof REP as (pa0 & ma0 & ia0 & oa0 & nx0 & st0 & jk0 & hw0 & ef0 & rs0 & fn0 & ni0 & no0 & ao0 & q1 & q2 & q3
                       & q4 & _ & _ & _ & _ & _ & _ & RG & _).
    destruct (sh_ib m _ g (LB ++ LBL) REP INH) as (ks & Iks & Aks & Sks & Lks).
    destruct (sh_inblk st (LB ++ LBL) m _ g (gz_self g) ks HR INH (self_in g) Lks) as (KP0 & KP1 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (HP : 0 < gz_have g) by (clear - HV HV0; lia).
    destruct (HNX HP) as (NX0 & NX1).
    unfold GzBoundS.gz_lowU in LOW. destruct LOW as (LW1 & LW2).
    unfold GzBoundS.GZ_BND, GzBoundS.GZ_STEP in PSB.
    assert (HP0 : 0 < p) by (clear - KP0 Aks; lia).
    assert (HPA : p + 248 <= ATOP) by (clear - KP1 Aks Sks; lia).
    assert (HSZ : p + RehostTac.GZ_STATE_SIZE <= lo) by (unfold RehostTac.GZ_STATE_SIZE; clear - HPA HATOP; lia).
    assert (HIMG : 1683456 <= lo) by (clear - AL HATOP; lia).
    assert (LOSP : lo <= bv_unsigned sp - 32) by (clear - LOD; lia).
    assert (SP63 : bv_unsigned sp < 2 ^ 63) by (clear - HSPB HB47; lia).
    assert (HH31 : gz_have g < 2 ^ 31) by (clear - HP NX0 NX1 SZM; lia).
    assert (HPOS : - 2 ^ 63 <= gz_pos g) by (clear - LW2 NX0 NX1 SZM; lia).
    assert (HPS : gz_pos g + gz_skip g < 2 ^ 63) by (clear - PSB; lia).
    assert (Mn : Z.min (gz_have g) (gz_skip g) = gz_skip g) by (clear - HSK; lia).
    destruct (GzSkipPfU.sk_view gz_defrep gz_infrep m (Lof d LBL) p g REP RD)
      as (pa & ma & ia & oa & nx & st1 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
          & Hrest & L1 & L2 & L3 & L4 & H1 & H2).
    destruct (sh_out st (LB ++ LBL) m _ g pa ma ia oa HR INH RH HP Hrest) as (HO0 & HO1).
    assert (NL : GzStateP.gz_next_live g = true).
    { unfold GzStateP.gz_next_live. rewrite RD. apply Z.ltb_lt. exact HP. }
    rewrite NL in H1. cbv iota beta in H1.
    assert (HNS : oa + gz_next g + gz_skip g < 2 ^ 63) by (clear - HO1 HSK; lia).
    eapply evt_cut.
    { unfold GzSkipInvU.skl_ms.
      eapply (GzSkipWalkU.gsk_have_done p lo); eassumption. }
    intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM
                & MI' & STK' & H1'); subst ms'.
    apply evt_done.
    pose proof (sh_store st d m m' LBL fc g (wz 0) PRE0 REP INH MU WM MI') as STO.
    destruct (skh_pure g RH HP WQ UI MO WB CP EA) as (RH' & WQ' & UI' & MO' & WB' & CP' & _).
    pose proof (GzSkipPfU.sk_cells_above m m' p (p + 136) (p + 136) _ MU WM H2 ltac:(lia)) as C2.
    assert (REP' : GzStateP.gzrep psegsUS gz_defrep gz_infrep m' (Lof d LBL) p (skh g)).
    { apply (GzSkipPfU.skh_rep gz_defrep gz_infrep FDH FIH m m' (Lof d LBL) p g pa ma ia oa st1 jk hw ef rs fn ni no ao
               pad1 pad2 zr1 zr2 REP Hrest L1 L2 L3 L4 RD HP ltac:(clear - HSK; lia)); try assumption.
      - rewrite Mn. apply GzRdPreFetch.s64_id. clear - HPOS HPS HSK. lia.
      - exact (skh_ranges g RG).
      - intros a Hfp Hw. pose proof (sh_fp st (LB ++ LBL) m _ g HR INH HP0 HPA a Hfp) as Ha. apply MU.
        cbv beta iota delta [Frame.outside]. rewrite wa_unsigned by (clear - Ha; lia).
        split; [unfold GzStateP.gz_state_w in Hw; clear - Hw; lia| exact I].
      - cbv zeta. rewrite Mn. exact H1'. }
    unfold GzSkipInvU.skl_post. cbv beta iota zeta.
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F, fc, m', LBL.
    split; [reflexivity|].
    split; [exact (sh_acc st d m m' LBL fc g ACC STO)|].
    split; [exact STK'|].
    split; [exact (skh_inheap _ g _ INH)|].
    split; [exact (skh_f2s g d F2S)|].
    split; [exact REP'|].
    exact (conj RH' (conj WQ' (conj UI' (conj CP' (conj MO' WB'))))).
  Qed.
End SkipHave.
