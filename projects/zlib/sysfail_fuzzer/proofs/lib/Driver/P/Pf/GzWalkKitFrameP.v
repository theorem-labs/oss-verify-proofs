(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzDpostSeqP GzWriteS GzRpresFreshP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
Import ListNotations.
Open Scope Z_scope.

Module GC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallP.
Module GK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzWalkKitP.
Module GW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteS.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzWalkKitFrame.
  Context {rc : runConstT}.
  Variable psegsS : list Segment.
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

  #[local] Abbreviation cpre := (@GC.gz_call_pre rc psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).
  #[local] Abbreviation cpost := (GC.gz_call_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).
  #[local] Notation Lof d LBL := (bmapS (DState.d_blocks d) LBL).

   
  Lemma gzk_frame_stk : forall (m : mem) (lo SP k : Z) (cs : list cell),
    0 <= k -> lo <= SP - k -> stk psegsS m lo (SP - k) -> rw_cells psegsS m (SP - k) cs -> Z.of_nat (cells_size cs) = k ->
    stk psegsS m lo SP.
  Proof using Type.
    intros m lo SP k cs Hk LO ST RW SZ.
    pose proof (stk_of_rw_cells psegsS m (SP - k) cs RW) as S2. rewrite SZ in S2.
    replace (SP - k + k) with SP in S2 by lia.
    eapply stk_merge; [exact ST| exact S2| lia].
  Qed.

  Hypothesis GZ_RHEAP_FRAME : @GC.GZ_RHEAP_FRAME rc psegsS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GC.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RAUXV_FRAME : @GC.GZ_RAUXV_FRAME rc psegsS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GC.GZ_SCHED_FRAME psegsS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GC.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_RPRES_STK : @GC.GZ_RPRES_STK rc psegsS rpresS.

   
  Lemma gzk_post_push : forall (D TICKS k : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word)
      (fc : bv 32) (lo B : Z) (m1 : mem) (cs : list cell),
    0 <= k <= D -> cpre D TICKS m st d LB LBL ra sp tp fc lo B ->
    Frame.munch [(bv_unsigned sp - k, bv_unsigned sp)] m m1 -> Frame.wmono psegsS m m1 -> mem_inv psegsS m1 ->
    stk psegsS m1 lo (bv_unsigned sp - k) -> rw_cells psegsS m1 (bv_unsigned sp - k) cs -> Z.of_nat (cells_size cs) = k ->
    cpost sp tp LB LBL (fun _ => False) lo m st d m1 LBL fc B.
  Proof using GZ_RAUXV_FRAME GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RPRES_STK GZ_SCHED_BELOW GZ_SCHED_FRAME.
    intros D TICKS k m st d LB LBL ra sp tp fc lo B m1 cs HD PRE MU WM MI ST RW SZ.
    assert (LOk : lo <= bv_unsigned sp - k).
    { pose proof PRE as ((_ & _ & _ & _ & _ & (_ & _ & LOD & _) & _) & _). lia. }
    apply (GK.gzk_inv_init psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
             GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
             D TICKS k m st d LB LBL ra sp tp fc lo B m1 HD PRE MU WM MI).
    exact (gzk_frame_stk m1 lo (bv_unsigned sp) k cs ltac:(lia) LOk ST RW SZ).
  Qed.

  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.

  

  Lemma gzk_wpost : forall (HP : mem -> DS -> list block -> Z -> gzst -> Prop)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (LB LBL : list block) (lo B p : Z) (m : mem) (g : gzst)
      (d : DS) (r : Z) (g' : gzst) (d' : DS) (st' : PState)
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem)
      (LBL' : list block) (X : Z -> Prop),
    cpost sp tp LB LBL X lo m st' d' m' LBL' fc' B ->
    (forall a, X a -> gzfp (Lof d LBL) p g a) ->
    GC.gz_bkeep d d' LBL (gzfp (Lof d LBL) p g) -> GC.gz_lkeep bmapS d d' LBL LBL' ->
    HP m' d' LBL' p g' ->
    GW.gz_w_post psegsS SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS HP
      ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d ((r, g'), d') st'
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F' (ret_pc ra) fc' None m' (seg_rom psegsS)).
  Proof using GZ_RPRES_WEAKEN.
    intros HP ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d r g' d' st'
      t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' LBL' X CP XF BK LK HPm.
    unfold GW.gz_w_post.
    exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F', fc', m', LBL'.
    split; [reflexivity|].
    split; [| split; [exact BK| split; [exact LK| exact HPm]]].
    exact (GK.gzk_cpost_weaken psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
             sp tp LB LBL X (gzfp (Lof d LBL) p g) lo m st' d' m' LBL' fc' B CP XF).
  Qed.

   
  Lemma gzk_cpost_c : forall
      (gz_defrep : mem -> (N -> option block) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm ->
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop)
      (gz_infrep : mem -> (N -> option block) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm ->
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (LB LBL : list block) (lo B p : Z) (m : mem) (g : gzst)
      (d : DS) (r : Z) (g' : gzst) (ext' : list Z) (d' : DS) (st' : PState)
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem)
      (LBL' : list block) (X : Z -> Prop),
    cpost sp tp LB LBL X lo m st' d' m' LBL' fc' B ->
    (forall a, X a -> gzfp (Lof d LBL) p g a) ->
    GC.gz_bkeep d d' LBL (gzfp (Lof d LBL) p g) -> GC.gz_lkeep bmapS d d' LBL LBL' ->
    GW.gz_whandle psegsS bmapS gz_defrep gz_infrep m' d' LBL' p g' ->
    GW.gz_bufkeep (Lof d LBL) (Lof d' LBL') g g' ->
    GW.gz_c_post psegsS SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS gz_defrep gz_infrep
      ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d ((r, g', ext'), d') st'
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F' (ret_pc ra) fc' None m' (seg_rom psegsS)).
  Proof using GZ_RPRES_WEAKEN.
    intros gz_defrep gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d r g' ext' d' st'
      t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' LBL' X CP XF BK LK WH BU.
    unfold GW.gz_c_post.
    exact (gzk_wpost (fun m1 d1 LBL1 p1 g1 => GW.gz_whandle psegsS bmapS gz_defrep gz_infrep m1 d1 LBL1 p1 g1
                                                /\ GW.gz_bufkeep (Lof d LBL) (Lof d1 LBL1) g g1)
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d r g' d' st'
             t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' LBL' X CP XF BK LK (conj WH BU)).
  Qed.
End GzWalkKitFrame.



Section GzWalkKitTick.
  Context {rc : runConstT}.
  Variable psegsS : list Segment.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.

  #[local] Abbreviation cpre := (@GC.gz_call_pre rc psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).
  #[local] Abbreviation cpost := (GC.gz_call_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).

  Hypothesis GZ_RHEAP_FRAME : @GC.GZ_RHEAP_FRAME rc psegsS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GC.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RAUXV_FRAME : @GC.GZ_RAUXV_FRAME rc psegsS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GC.GZ_SCHED_FRAME psegsS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GC.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_RPRES_STK : @GC.GZ_RPRES_STK rc psegsS rpresS.
  Hypothesis GZ_PRELRO_FRAME : @GC.GZ_PRELRO_FRAME rc psegsS prelro0S.
  Hypothesis TLSB0 : @GC.GZ_TLS_BELOW rc RATPS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_RPRES_CLIENT : GC.GZ_RPRES_CLIENT psegsS rpresS rclientS.
  Hypothesis GZ_PRELRO_RPRES : GC.GZ_PRELRO_RPRES SYS_B RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_TLS_CLIENT : GC.GZ_TLS_CLIENT SYS_B sched_fp RATPS rclientS.
  Hypothesis GZ_RHEAP_TLS0 : GC.GZ_RHEAP_TLS RHEAP RATPS.

   
  Lemma gzk_pre_kt : forall (STACK TICKS D' TICKS' k : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra RA2 sp tp : word) (fc : bv 32) (lo B : Z) (X1 : Z -> Prop) (st1 : PState) (d1 : DS) (m1 : mem)
      (LBL1 : list block) (fc1 : bv 32),
    0 <= k -> k mod 16 = 0 -> 0 <= D' -> D' + k <= STACK ->
    cpre STACK TICKS m st d LB LBL ra sp tp fc lo B ->
    cpost sp tp LB LBL X1 lo m st1 d1 m1 LBL1 fc1 B ->
    (forall a, X1 a -> GC.gz_in_blks (LB ++ LBL) a) ->
    DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d1 -> DState.d_alloc_n d1 + TICKS' < 2^31 ->
    stk psegsS m1 lo (bv_unsigned sp - k) -> bv_unsigned RA2 mod 2 = 0 ->
    cpre D' TICKS' m1 st1 d1 LB LBL1 RA2 (Z_to_bv 64 (bv_unsigned sp - k)) tp fc1 lo B.
  Proof using GZ_PRELRO_FRAME GZ_PRELRO_RPRES GZ_RAUXV_FRAME GZ_RHEAP_FRAME GZ_RHEAP_TLS0 GZ_RPRES_CLIENT GZ_SCHED_BELOW
    GZ_SCHED_FRAME GZ_TLS_CLIENT TLSB0.
    intros STACK TICKS D' TICKS' k m st d LB LBL ra RA2 sp tp fc lo B X1 st1 d1 m1 LBL1 fc1 Hk Hk16 HD0 HD1 PRE P1 X1B
      S1 C1 A0 AT STK RA2E.
    pose proof PRE as PRE'. destruct PRE' as ((HR & _) & (HTP & HSP16 & HRA & _)).
    assert (X1T : forall i, 0 <= i < 8 -> ~ X1 (bv_unsigned tp - 48 + i)).
    { intros i Hi HX. pose proof (X1B _ HX) as HB. subst tp.
      exact (GK.gzk_RHEAP_TLS RHEAP RATPS GZ_RHEAP_TLS0 st _ m i HR Hi HB). }
    pose proof (GzDpostSeqP.gz_call_pre_next psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                  RATPS prelro0S rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT
                  STACK TICKS STACK TICKS' m st d LB LBL ra ra sp tp fc lo B X1 st1 d1 m1 LBL1 fc1 PRE P1 X1B X1T
                  ltac:(lia) HRA S1 C1 A0 AT) as PRE1.
    destruct P1 as ((MI1 & _) & _).
    assert (S16 : (bv_unsigned sp - k) mod 16 = 0) by (rewrite Zminus_mod, HSP16, Hk16; reflexivity).
    apply (GK.gzk_cpre_lower psegsS SYS_B RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
             GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0
             STACK TICKS' k D' TICKS' m1 m1 st1 d1 LB LBL1 ra RA2 sp tp fc1 lo B);
      [exact Hk| exact HD0| lia| lia| exact PRE1| intros x _; reflexivity|
       intros a Ha _; split; [reflexivity| exact (fun H => H)]| apply Frame.wmono_refl| exact MI1| exact STK| exact S16|
       exact RA2E].
  Qed.

  

  Lemma gzk_inv_extend_t : forall (D TICKS k : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word)
      (fc : bv 32) (lo B : Z) (X1 Xk : Z -> Prop) (st1 : PState) (d1 : DS) (m1 : mem) (LBL1 : list block) (fc1 : bv 32)
      (st2 : PState) (d2 : DS) (m2 : mem) (LBL2 : list block) (fc2 : bv 32),
    0 <= k <= D ->
    cpre D TICKS m st d LB LBL ra sp tp fc lo B ->
    cpost sp tp LB LBL X1 lo m st1 d1 m1 LBL1 fc1 B ->
    (forall a, X1 a -> GC.gz_in_blks (LB ++ LBL) a) ->
    (forall i, 0 <= i < 8 -> ~ X1 (bv_unsigned tp - 48 + i)) ->
    DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d1 -> DState.d_alloc_n d1 < 2^31 ->
    cpost (Z_to_bv 64 (bv_unsigned sp - k)) tp LB LBL1 Xk lo m1 st2 d2 m2 LBL2 fc2 B ->
    stk psegsS m2 (bv_unsigned sp - k) (bv_unsigned sp) ->
    cpost sp tp LB LBL (fun a => X1 a \/ Xk a) lo m st2 d2 m2 LBL2 fc2 B.
  Proof using GZ_PRELRO_RPRES GZ_RAUXV_FRAME GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RPRES_CLIENT GZ_RPRES_LIST GZ_RPRES_STK
    GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_SCHED_BELOW GZ_SCHED_FRAME GZ_TLS_CLIENT.
    intros D TICKS k m st d LB LBL ra sp tp fc lo B X1 Xk st1 d1 m1 LBL1 fc1 st2 d2 m2 LBL2 fc2 HD PRE P1 X1B X1T S1 C1 A0
      AT P2 STK2.
    pose proof PRE as PRE'. destruct PRE' as ((_ & _ & _ & _ & _ & (_ & _ & LOD & _) & _ & _ & HATOP & _) &
                                             (_ & _ & HRA & _)).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - k)) = bv_unsigned sp - k)
      by (rewrite unsigned_lit by lia; reflexivity).
    pose proof (GzDpostSeqP.gz_call_pre_next psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                  RATPS prelro0S rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT
                  D TICKS D 0 m st d LB LBL ra ra sp tp fc lo B X1 st1 d1 m1 LBL1 fc1 PRE P1 X1B X1T
                  ltac:(lia) HRA S1 C1 A0 ltac:(lia)) as PRE1.
    pose proof P2 as P2'. destruct P2' as ((MI2 & _) & _).
    pose proof (GzDpostSeqP.gz_call_post_seq psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                  GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS
                  GZ_RPRES_WEAKEN D m1 st1 d1 LB LBL1 sp (Z_to_bv 64 (bv_unsigned sp - k)) tp lo B m1 m2 m2 Xk Xk st2 d2
                  LBL2 fc2 (proj1 PRE1) ltac:(rewrite USP; lia) (Frame.munch_refl _ _) (Frame.wmono_refl _ _) P2
                  (Frame.munch_refl _ _) (Frame.wmono_refl _ _) MI2 ltac:(rewrite USP; exact STK2) (fun a H => H)) as P2S.
    destruct P1 as (DP1 & _). destruct P2S as (DP2 & XP2).
    split; [| exact XP2].
    apply (GzDpostSeqP.gz_dpost_trans psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
             GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST sp tp LB LBL LBL1 LBL2 X1 Xk lo B m m1 m2 st1 st2 d1 d2 DP1 DP2).
    destruct DP1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & KP1). exact KP1.
  Qed.

  

  Hypothesis GZ_RPRES_RESTRICT : GzRpresFreshP.GZ_RPRES_RESTRICT rpresS rclientS.
  Lemma gzk_cpost_clip : forall (sp tp : word) (LB LBL : list block) (X X' : Z -> Prop) (lo : Z) (m : mem) (st' : PState)
      (d' : DS) (m' : mem) (LBL' : list block) (fc' : bv 32) (B : Z),
    cpost sp tp LB LBL X lo m st' d' m' LBL' fc' B ->
    (forall a, X a -> rclientS (LB ++ LBL) (bv_unsigned sp) a -> X' a) ->
    (forall k, In k LBL -> In k LBL' \/ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> X' a)) ->
    cpost sp tp LB LBL X' lo m st' d' m' LBL' fc' B.
  Proof using GZ_RPRES_RESTRICT.
    intros sp tp LB LBL X X' lo m st' d' m' LBL' fc' B ((MI & STK & AUX & RH & LR & RP & SC & EC & SR & _) & XP) HX HLV.
    split; [| exact XP].
    refine (conj MI (conj STK (conj AUX (conj RH (conj LR (conj _ (conj SC (conj EC (conj SR HLV))))))))).
    apply (GZ_RPRES_RESTRICT (LB ++ LBL) (bv_unsigned sp) (fun a => X a \/ GC.gz_xsys SYS_B sched_fp tp a) _ m m' RP).
    intros a [HXa|HS] HC; [left; exact (HX a HXa HC)| right; exact HS].
  Qed.
End GzWalkKitTick.
