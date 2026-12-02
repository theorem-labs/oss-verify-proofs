(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateState InflateHead GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallConcP GzDpostSeqP Sp.GzRpresLawsP AddrPS GzZrC0 GzZrC1b GzZrC9a
  ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.

Section GzDcC.
  Context {rc : runConstT}.

   
  Lemma zpre_push96 : forall (Dz Tz D T : Z) (m m1 : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra ra' sp tp : word) (fc : bv 32) (lo B : Z),
    GzZrC0.ZCPRE Dz Tz m st d LB LBL ra sp tp fc lo B ->
    0 <= D -> D + 96 <= Dz -> 0 <= Tz -> DState.d_alloc_n d + T < 2^31 -> bv_unsigned ra' mod 2 = 0 ->
    Frame.munch [(bv_unsigned sp - 96, bv_unsigned sp)] m m1 -> Frame.wmono PS m m1 -> mem_inv PS m1 ->
    stk PS m1 lo (bv_unsigned sp - 96) ->
    GzZrC0.ZCPRE D T m1 st d LB LBL ra' (Z_to_bv 64 (bv_unsigned sp - 96)) tp fc lo B.
  Proof.
    intros Dz Tz D T m m1 st d LB LBL ra ra' sp tp fc lo B PRE HD0 HD HTz HT Hra MU WM MI ST.
    destruct (GzZrC1b.zcpre_mem Dz Tz m st d LB LBL ra sp tp fc lo B PRE) as (_ & _ & Hlo).
    pose proof (GzDpostSeqP.gz_call_pre_push PS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_lbl_rel
                  GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP
                  GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rheap_frame GzCallConcP.gzc_rauxv_frame
                  GzCallConcP.gzc_sched_frame GzCallConcP.gzc_sched_below GzCallConcP.gzc_prelro_frame
                  GzRpresLawsP.gz_tls_belowP
                  Dz Tz D 0 m m1 st d LB LBL ra ra' sp tp fc (bv_unsigned sp - 96) lo B PRE HD0 ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(replace (bv_unsigned sp - (bv_unsigned sp - 96)) with 96 by lia; reflexivity)
                  ltac:(lia) Hra MU WM MI ST) as P1.
    apply (GzZrC9a.zpre_next D 0 D T m1 st d LB LBL ra' ra' _ tp fc lo B (fun _ => False) st d m1 LBL fc P1
             (GzZrC1b.cpost_refl D 0 m1 st d LB LBL ra' _ tp fc lo B (fun _ => False) P1 HD0)
             (fun a H => False_ind _ H) (Z.le_refl D) Hra eq_refl eq_refl (Z.le_refl _) HT).
  Qed.
End GzDcC.



Definition INFLRUN_stmt : Prop :=
  forall (garb : Z -> Z -> Z) (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (ist : InflateState.inflate_state)
         (inb : list Z) (left : Z) (z : ZIface.zstrm)
         (a : (InflateState.inflate_state * ZIface.ZRet) * GzHeader.gz_header) (gs : ZHooksS.zgS),
    InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS garb)) ist (ZIface.mkZCall inb left z)
      ZIface.Z_NO_FLUSH GzHeader.gz_header_zero (ZHooksS.gs0 d) = Prog.MRet (a, gs) ->
    exists gz : ZHooksD.zghost,
      InflateHead.inflate_hm InflateState.ivar_16 (ZHooksD.hooksD ZHooksD.req_zc garb) ist (ZIface.mkZCall inb left z)
        ZIface.Z_NO_FLUSH GzHeader.gz_header_zero
        (ZHooksD.mkG (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) []) = Prog.MRet (a, gz)
      /\ ZHooksS.gs_log gs = ZHooksD.zg_log gz /\ ZHooksS.gs_tick gs = ZHooksD.zg_tick gz
      /\ ZHooksS.gs_sys gs = DslZlibS.zt_sys (DState.d_t d)
      /\ ZHooksS.gs_errno gs = (if ZHooksS.has_deny (ZHooksD.zg_log gz) then DslZlibS.ENOMEM
                                else DslZlibS.zt_errno (DState.d_t d)).



Lemma infl_zliftS_of_zc : INFLRUN_stmt ->
  forall (segs : list Segment) (garb : Z -> Z -> Z) (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj)
         (ist : InflateState.inflate_state) (inb : list Z) (left : Z) (z : ZIface.zstrm)
         (a : (InflateState.inflate_state * ZIface.ZRet) * GzHeader.gz_header) (gs : ZHooksS.zgS) (s : PState)
         (Q : ((InflateState.inflate_state * ZIface.ZRet) * GzHeader.gz_header) * DState.dstate bptr DslZlibS.zt DslZlibS.zobj
              -> PState -> machine_state -> Prop) (ms : machine_state),
    InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS garb)) ist (ZIface.mkZCall inb left z)
      ZIface.Z_NO_FLUSH GzHeader.gz_header_zero (ZHooksS.gs0 d) = Prog.MRet (a, gs) ->
    implM segs (ZHooksS.zliftZC raw_malloc raw_free ZHooksD.req_zc garb
                  (fun hk => InflateHead.inflate_hm InflateState.ivar_16 hk ist (ZIface.mkZCall inb left z)
                               ZIface.Z_NO_FLUSH GzHeader.gz_header_zero) d) s Q ms ->
    implM segs (ZHooksS.zliftS raw_malloc raw_free garb
                  (fun hk => InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z hk) ist (ZIface.mkZCall inb left z)
                               ZIface.Z_NO_FLUSH GzHeader.gz_header_zero) d) s Q ms.
Proof.
  intros IR segs garb d ist inb left z a gs s Q ms RS H.
  destruct (IR garb d ist inb left z a gs RS) as (gz & RD & L & T & SY & ER).
  exact (ZliftSKitP.zliftS_of_zc raw_malloc raw_free segs _ garb
           (fun G hk => InflateHead.inflate_hm InflateState.ivar_16 hk ist (ZIface.mkZCall inb left z)
                          ZIface.Z_NO_FLUSH GzHeader.gz_header_zero)
           d a gz gs s Q ms RD RS L T SY ER H).
Qed.
