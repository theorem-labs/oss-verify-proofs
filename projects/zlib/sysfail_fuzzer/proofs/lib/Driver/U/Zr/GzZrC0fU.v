(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzWriteS GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC AddrUS GzWriteAtSU GzHandleSU RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrC0U GzZrC0bU GzZrC0dU GzZrTopCU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma wok_gpat0 : forall g a, gz_wok g -> gz_next_in g = GpAt a -> 0 < gz_avail_in g -> False.
Proof.
  intros g a W E H.
  destruct (Z.eq_dec (gz_size g) 0) as [S0|S0].
  - unfold gz_wok in W. destruct W as (_ & _ & _ & _ & _ & _ & _ & _ & W9 & _).
    destruct (W9 S0) as (_ & _ & _ & A0). lia.
  - unfold gz_wok in W. destruct W as (_ & _ & _ & _ & _ & _ & _ & _ & _ & W10).
    specialize (W10 S0). decompose [and or ex] W10; try lia; congruence.
Qed.

 
Lemma wok_want8 : forall g, gz_wok g -> 8 <= gz_want g.
Proof. intros g W. unfold gz_wok in W. destruct W as (_ & W2 & _). lia. Qed.

Section GzZrC0fU.
  Context {rc : runConstT}.

   
  Definition ZCOMPU (D T : Z) : Prop :=
    @GzWriteAtSU.zcomp_at5U rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
      GzCallConcU.gzc_bmapU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
      GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU U.GzRepsC.gz_defrepC U.GzRepsC.gz_infrepC
      D T.
  Definition ZZEROU (D T : Z) : Prop :=
    @GzWriteAtSU.zzero_at5U rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
      GzCallConcU.gzc_bmapU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
      GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U U.GzRepsC.gz_defrepC U.GzRepsC.gz_infrepC D T.

   
  Definition ZINITU (D T : Z) : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (lo B : Z),
      bv_unsigned a0 = p -> GzHandleSU.gz_ptrU p -> GzZrC0U.ZWH m d LBL p g -> gz_size g = 0 ->
      GzZrC0U.ZCPRE D T m st d LB LBL ra sp tp fc lo B ->
      implM GzCallConcU.gzc_psegsU (GzWriteS.gz_init_z g d) st
        (GzWriteS.gz_w_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
           GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_bmapU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
           GzCallConcU.gzc_rauxv_okU GzZrC0U.ZWH ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrUS.f_gz_init) fc None m (seg_rom GzCallConcU.gzc_psegsU)).

   
  Lemma zwh_ptrU : forall D T m st d LB LBL ra sp tp fc lo B p g,
    GzZrC0U.ZWH m d LBL p g -> GzZrC0U.ZCPRE D T m st d LB LBL ra sp tp fc lo B -> GzHandleSU.gz_ptrU p.
  Proof.
    intros D T m st d LB LBL ra sp tp fc lo B p g HW PRE.
    pose proof HW as (_ & Hrep & _ & _ & HIH).
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                      HS & _).
    destruct HS as (k & Ek & Eka & Hks).
    destruct HIH as (_ & HIN & _).
    destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k' & Ek' & Ik').
    rewrite Ek in Ek'. injection Ek' as <-.
    pose proof PRE as [DP _]. destruct DP as (RH & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m k RH
                  ltac:(apply in_or_app; right; exact Ik')) as (A0 & A16 & _).
    unfold GzHandleSU.gz_ptrU. clear - A0 A16 Eka. lia.
  Qed.

   
  Lemma zinitU_bridge : forall D T, ZINITU D T -> GzZrC0bU.zinit_at5 D T.
  Proof.
    intros D T H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL p g lo B Ha0 HW Hs0 PRE.
    exact (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m st d LB LBL p g lo B Ha0 (zwh_ptrU D T m st d LB LBL ra sp tp fc lo B p g HW PRE) HW Hs0 PRE).
  Qed.

   
  Lemma zwh_wok : forall m d LBL p g, GzZrC0U.ZWH m d LBL p g -> gz_wok g.
  Proof. intros m d LBL p g (_ & _ & _ & (W & _) & _). exact (proj1 W). Qed.

   
  Lemma zcomp_at5U_bridge5 : forall D T, ZCOMPU D T -> GzZrC0bU.zcomp_at5 D T.
  Proof.
    intros D T H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL p g flush ext lo B Ha0 Ha1 Hfl HW _ HE HP.
    pose proof (zwh_wok m d LBL p g HW) as HWOK.
    eapply implM_mono.
    - apply (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               F fc m st d LB LBL p g flush ext lo B Ha0 Ha1 Hfl HW); [| exact HE | exact HP].
      intros a Ea Pa. exfalso. exact (wok_gpat0 g a HWOK Ea Pa).
    - intros [[[r g'] x] d'] st' ms' HQ.
      unfold GzWriteS.gz_c_post_c, GzWriteS.gz_w_post in HQ.
      unfold GzZrC0bU.ZCPOST5, GzZrC0bU.ZWPOST5.
      destruct HQ as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & m' & LBL'
                      & E & CP & BK & LK & _ & BF & STR & _ & _ & IBK).
      exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F', fc', m', LBL'.
      exact (conj E (conj CP (conj BK (conj LK (conj (STR HW) (conj BF IBK)))))).
  Qed.

   
  Theorem gz_zero_at5U_c : forall (Dz Tz Dc Tc Di Ti : Z),
    ZCOMPU Dc Tc -> ZINITU Di Ti -> GzZrC0dU.F2G8_stmt ->
    48 <= Dz /\ 0 <= Dc /\ Dc + 48 <= Dz /\ 0 <= Di /\ Di + 48 <= Dz /\ 0 <= Tc /\ 0 <= Ti /\ Ti <= Tz /\ 7 + Tc <= Tz ->
    ZZEROU Dz Tz.
  Proof.
    intros Dz Tz Dc Tc Di Ti HCOMP HINIT F2G8 HB.
    exact (GzZrTopCU.gz_zero_at_c Dz Tz Dc Tc Di Ti (zcomp_at5U_bridge5 Dc Tc HCOMP) (zinitU_bridge Di Ti HINIT) F2G8
             wok_want8 HB).
  Qed.
End GzZrC0fU.
