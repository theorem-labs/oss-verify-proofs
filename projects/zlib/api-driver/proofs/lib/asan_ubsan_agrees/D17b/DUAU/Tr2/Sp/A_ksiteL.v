(*                        (claim             ;                        the AU twin of             for ASpMachKC's KEEPC_I):                             = relabel_au r14 (                         , ASan r2 -> AU r2) of         's DUA                            (        , placed), 9 path rewrites, AddrA 0, DAImg 0; ONE REVIEW-VOCAB line (l.28 below, the ArmStmtA import): no hand edit, because the text compiles over the AU ArmStmtA (round ksl1, rc 0), so its statements hold in the AU frame vocabulary; no frame-vocabulary lemma is defined here. This line is the only other change. *)
(*                     (                  ;           's C2 site-instance bundle,       ): r2 port of         D17b/DUA/Sp/A_ksiteL.v by           's relabel_a1 + repath_a1 (base md5         ); no hand edit; statements and proofs as 11-15. *)
(*              (arm_machA's instance,           ): A_ksiteS.keep_siteA_stmt at the concrete library librepA, from
          's A_ksiteC.keep_siteC_stmt at every fixed header map (librepAH HA). LibRepA's LR_FILE holds only at a fixed
   map (route X), so keep_siteA (A_ksiteA, which takes LR_FILE) cannot be had at librepA directly; this is the lift
   A_kcurA's keep_cur_infA makes for keep inside the cursor arms (minvo_openKA / minvo_closeKA), stated once for the
   keep site itself: open the entry's invariant at its map, run keep_siteC there, weaken keepC_postA to keepA_postA
   and close the result's invariant back to librepA. Section hypothesis: KEEPC (keep_siteC at every map).
   Also kill_stmtAH_of_x: pc-inflate's A_killXS.kill_stmtA_of_x at a FIXED header map (librepAH H), for the two
   destructors keep_siteC calls there; the same proof with the map given, not opened. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_ksiteS A_ksiteC A_killXS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Open Scope Z_scope.

Section KsiteL.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable srep_defA : mem -> (N -> option (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z))
                       -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z))
                       -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z) -> (Z -> option Z)
                   -> Prop.
  Variable tfpA : zt -> list (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z) -> (Z -> option Z) -> Z
                  -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation LIB := (librepA srep_defA srep_infA trepA tfpA).
  #[local] Abbreviation LIBH := (librepAH srep_defA srep_infA trepA tfpA).

  (** A_killXS.kill_stmtA_of_x at a fixed header map H *)
  Lemma kill_stmtAH_of_x : forall H entry act pv F i d,
    A_killXS.kill_stmtAx srep_defA srep_infA trepA tfpA hp AI glob_shzA entry act pv F i d ->
    kill_stmtA (LIBH H) hp AI glob_shzA entry act pv F i d.
  Proof.
    intros H entry act pv F i d KX. unfold kill_stmtA.
    intros RNG s ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m c LA LBL
           AOK FP MK DI SPR SP16 Hgp Htp Hra Ha0 Hfc.
    destruct MK as (errv & V & REL & WF & CH & SCR & HP & LX & REST).
    assert (MKx : MemInvKcA (A_killXS.librepAtA srep_defA srep_infA trepA tfpA LA H) hp AI glob_shzA F RNG i pv d s m c
                    LA LBL).
    { exists errv. exact (conj V (conj REL (conj WF (conj CH (conj SCR (conj HP (conj (conj eq_refl LX) REST))))))). }
    eapply ImplAKit.implMDA_mono.
    { exact (KX LA H RNG s ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
               m c LA LBL AOK FP MKx DI SPR SP16 Hgp Htp Hra Ha0 Hfc). }
    cbv beta. intros r s' RNG' ms' (FPLE & P). split; [exact FPLE|].
    unfold kill_postA in P |- *.
    destruct P as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR' & fc' & m' & EMS & FRM & MC
                   & REST').
    exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, FR', fc', m'.
    split; [exact EMS|]. split; [exact FRM|]. split; [| exact REST'].
    destruct MC as (LA' & LBL' & errv' & V' & REL' & WF' & CH' & SCR' & HP' & (_ & LX') & REST'').
    exists LA', LBL', errv'.
    exact (conj V' (conj REL' (conj WF' (conj CH' (conj SCR' (conj HP' (conj LX' REST''))))))).
  Qed.

  Hypothesis KEEPC : forall HA, A_ksiteC.keep_siteC_stmt RESV (LIBH HA) hp AI glob_shzA.

  (** the opened invariant at the entry's header map, and back (A_kcurA's minvo_openKA / minvo_closeKA, at any reps) *)
  Lemma minvo_openL : forall F RNG d s m c LA LBL errv,
    MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv ->
    exists HA, MemInvAo (LIBH HA) hp AI glob_shzA F RNG d s m c LA LBL errv.
  Proof.
    intros F RNG d s m c LA LBL errv H. unfold MemInvAo in H |- *.
    repeat lazymatch type of H with _ /\ _ => let X := fresh "C" in destruct H as [X H] end.
    lazymatch goal with X : librepA _ _ _ _ _ _ _ _ _ |- _ => destruct X as [HA HX] end.
    exists HA. repeat (split; [assumption|]). assumption.
  Qed.
  Lemma minvo_closeL : forall HA F RNG d s m c LA LBL errv,
    MemInvAo (LIBH HA) hp AI glob_shzA F RNG d s m c LA LBL errv ->
    MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv.
  Proof.
    intros HA F RNG d s m c LA LBL errv H. unfold MemInvAo in H |- *.
    repeat lazymatch type of H with _ /\ _ => let X := fresh "C" in destruct H as [X H] end.
    repeat (split; [first [assumption| exists HA; assumption]|]). assumption.
  Qed.

  Theorem keep_siteA_of_C : A_ksiteS.keep_siteA_stmt RESV LIB hp AI glob_shzA.
  Proof.
    unfold A_ksiteS.keep_siteA_stmt. intros.
    lazymatch goal with H : MemInvAo LIB _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct (minvo_openL _ _ _ _ _ _ _ _ _ H) as [HA MOH] end.
    eapply ImplAKit.implMDA_mono.
    - eapply (KEEPC HA); eassumption.
    - intros r s' RNG' ms' [FL P]. split; [exact FL|].
      unfold A_ksiteC.keepC_postA in P. unfold A_ksiteS.keepA_postA.
      destruct P as (ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m' & c'
                     & EQ & FC' & (LA' & LBL' & errv' & MO' & _) & RW' & PF & DI' & MF & WV & _).
      exists ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m', c'.
      split; [exact EQ|]. split; [exact FC'|].
      split; [apply MemInvAc_iff; exists LA', LBL', errv'; exact (minvo_closeL HA _ _ _ _ _ _ _ _ _ MO')|].
      split; [exact RW'|]. split; [exact PF|]. split; [exact DI'|]. split; [exact MF|]. exact WV.
  Qed.
End KsiteL.
