(*                         (                   ; SerKindsA r4's ser_none_A_stmt, approved): the no-payload top (dsl.c's
   default case). Tree path D17b/DUAU/Tr2/Sp/A_serNoneA.v. NEW.
   - ser_none_A: A_serWrapA.ser_frontA, then A_serEntAW.ser_dispA's default exit (a0 := 1, straight to + 0x540: the
     kind is none of K_RAW / K_ZBUF / K_DEF / K_INF, by lib_lawsA's ll_kindsA with h_p = None, and 0 <= kind <= 64 by
     vm_wf), then A_serWrapA.ser_backA at r = 1 with the K kit's kinvA at the dispatch memory itself (A_serKglueA.kframe_ofA
     for the frame). S's cells stay the empty stream's: S_cellsNA m [] is S_cells0A m (scells_nil_0A). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require KitFacts VmRepA DState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA A_serEntAW A_serKeptA LibRepA SerKindsA A_serKglueA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_serKkitA A_serWrapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

(** S's cells for the empty stream are S's entry cells *)
Lemma scells_nil_0A : forall (m : mem) F, S_cellsNA m F [] -> S_cells0A m F.
Proof. intros m F H. unfold S_cellsNA in H. cbv zeta in H. rewrite firstn_nil in H. exact H. Qed.

Section SerNoneA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  Theorem ser_none_A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.SerKindsA.ser_none_A_stmt AI glob_shzA.
  Proof.
    intros librep hp LLAWS (LAWS & HSM1 & HSM0 & FREL).
    intros F RNG d s c i kind n ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           FR fc m AOK SM2 SM1 FP MC DI SC0 S1E SAB STOP SZS SWS Hi NTH K0 -> HG -> _ -> -> -> -> FRM.
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff librep hp AI glob_shzA F RNG d s m c)) in MC.
    destruct MC as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & _ & _ & _ & LR & _).
    (* the kind: 5 .. 64 *)
    set (e := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d)
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) in *.
    assert (INE : In e (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d)).
    { unfold e. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.nthN_nth. apply nth_In.
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vw_h_len _ WF). lia. }
    pose proof (proj1 (Forall_forall _ _) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vw_h _ WF) e INE) as (KR & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ll_kindsA librep hp LLAWS m d (pws c) LA LBL e LR INE)
      as (KD & KI & _ & _ & KRW & KZ).
    rewrite NTH in KR, KD, KI, KRW, KZ.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p] in KR, KD, KI, KRW, KZ.
    assert (N1 : kind <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_RAW) by (intros E; destruct (proj1 KRW E) as (? & ?); discriminate).
    assert (N2 : kind <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_ZBUF) by (intros E; destruct (proj1 KZ E) as (? & ?); discriminate).
    assert (N3 : kind <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_DEF) by (intros E; destruct (proj1 KD E) as (? & ? & ?); discriminate).
    assert (N4 : kind <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_INF) by (intros E; destruct (proj1 KI E) as (? & ? & ?); discriminate).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_RAW, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_ZBUF,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_DEF, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_INF in N1, N2, N3, N4.
    pose proof (ser_frontA librep hp AI glob_shzA HSM1) as FRONT.
    pose proof (ser_backA librep hp AI glob_shzA LLAWS LAWS FREL) as BACK.
    unfold ser_frontA_stmt in FRONT. unfold ser_backA_stmt in BACK.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono.
    { eapply (FRONT kind F RNG d s c m LA LBL errv);
        [exact AOK| exact SM1| exact FP| exact MO| exact SC0| exact S1E| exact SAB| exact STOP| exact SZS|].
      intros m1 F0 w0 w1 w2 jk y1 y5 y6 y7 z12 z13 z14 z15 y16 y17 y28 y29 y30 y31 EF SC1 CF1 CSH1 SAV1.
      pose proof EF as (F0P & F64 & ABK & FLO & FHI & KG & SM & MU & FK & GR & SZ1).
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serEntAW.ser_dispA _ RNG kind m1).
      - lia.
      - intros [E|E]; exfalso; lia.
      - intros E; exfalso; lia.
      - intros E; exfalso; lia.
      - intros _.
        eapply (BACK 1 F RNG d s c m LA LBL errv m1 m1 F0 [] (-8) (-8) (-8) (-8) (-8) (-8)
                  ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
          [exact AOK| exact FP| exact MO| exact S1E| exact SAB| exact SZS| exact SWS| exact EF| exact SAV1| | exact FRM].
        unfold kinvA. split; [exact SM|]. split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serKeptA.ser_keep_refl _ _ m1)|].
        split; [exact (wmono_refl psegs m1)|]. split; [exact SC1|].
        exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serKglueA.kframe_ofA m1 F0 w0 w1 w2 _ jk CF1 CSH1). }
    intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m' & E & P1 & P2 & P3 & P4 & P5 & P6).
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m'.
    split; [exact E|]. split; [exact P1|]. split; [exact P2|]. split; [exact (scells_nil_0A m' F P3)|].
    split; [exact P4|]. split; [exact P5| exact P6].
  Qed.
End SerNoneA.
