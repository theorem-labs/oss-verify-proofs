(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateHead InflateSync GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarDef Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU.
Import -(notations) ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadPlace.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep ZHooksD DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZiStmtDU ZiStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiStmtHkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiStmtZcEQU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzReadM SysState LibBlkMap ZHookAgreeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzStateP TrampSysStmt ZliftSKitP ZliftSeqDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC GzDcZU GzDcRU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Frame.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation IR := ((InflateState.inflate_state * ZIface.ZRet) * GzHeader.gz_header)%type.
#[local] Abbreviation ZCPREU rc D T :=
  (@GzCallP.gz_call_pre rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_lbl_relU
     GzCallConcU.gzc_sched_repU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U D T).



Lemma infl_zliftS_of_zcU :
  forall (segs : list Segment) (garb : Z -> Z -> Z) (d : DS) (ist : InflateState.inflate_state) (inb : list Z) (left : Z)
         (z : ZIface.zstrm) (a : IR) (gs : ZHooksS.zgS) (s : PState) (Q : IR * DS -> PState -> machine_state -> Prop)
         (ms : machine_state),
    InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS garb)) ist (ZIface.mkZCall inb left z)
      ZIface.Z_NO_FLUSH GzHeader.gz_header_zero (ZHooksS.gs0 d) = Prog.MRet (a, gs) ->
    implM segs (ZHooksS.zliftZC raw_malloc raw_free ZHooksD.req_zc garb
                  (fun hk => InflateHead.inflate_hm InflateState.ivar_16 hk ist (ZIface.mkZCall inb left z)
                               ZIface.Z_NO_FLUSH GzHeader.gz_header_zero) d) s Q ms ->
    implM segs (ZHooksS.zliftS raw_malloc raw_free garb
                  (fun hk => InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z hk) ist (ZIface.mkZCall inb left z)
                               ZIface.Z_NO_FLUSH GzHeader.gz_header_zero) d) s Q ms.
Proof.
  intros segs garb d ist inb left z a gs s Q ms RS H.
  destruct (ZHookAgreeS.inflrun bptr garb d ist inb left z a gs RS) as (gz & RD & L & T & SY & ER).
  exact (ZliftSKitP.zliftS_of_zc raw_malloc raw_free segs _ garb
           (fun G hk => InflateHead.inflate_hm InflateState.ivar_16 hk ist (ZIface.mkZCall inb left z)
                          ZIface.Z_NO_FLUSH GzHeader.gz_header_zero)
           d a gz gs s Q ms RD RS L T SY ER H).
Qed.

Section GzDcIU.
  Context {rc : runConstT}.

   
  Definition infl_gpostU (X' : Z -> Prop) (d : DS) (LB LBL : list block) (m : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo B : Z)
      (P : InflateState.inflate_state -> ZIface.ZRet -> GzHeader.gz_header ->
           mem -> (N -> option block) -> list (N * (bptr * Z)) -> list N -> Prop)
      : IR * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => let '(res, d') := r in let '(ir, hd') := res in let '(ist', zr) := ir in
      exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
             (nb : list (N * (bptr * Z))) (NL : list block),
        ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (ZIface.zr_rc zr)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                      s7 s8 s9 s10 s11 t3' t4' t5' t6')
                 FR' (ret_pc ra) fc' None m' (seg_rom psegsUS)
        /\ GzCallP.gz_call_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
             GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
             GzCallConcU.gzc_rauxv_okU sp tp LB LBL X' lo m st' d' m' (NL ++ LBL) fc' B
        /\ GzCallP.gz_lkeep GzCallConcU.gzc_bmapU d d' LBL (NL ++ LBL)
        /\ DState.d_blocks d' = nb ++ DState.d_blocks d
        /\ DState.d_sched32 d' = DState.d_sched32 d /\ DState.d_cfg d' = DState.d_cfg d
        /\ DslZlibS.zt_sys (DState.d_t d') = DslZlibS.zt_sys (DState.d_t d)
        /\ (DslZlibS.zt_errno (DState.d_t d') = DslZlibS.zt_errno (DState.d_t d)
            \/ DslZlibS.zt_errno (DState.d_t d') = DslZlibS.ENOMEM)
        /\ DState.d_alloc_n d <= DState.d_alloc_n d' <= DState.d_alloc_n d + ZiStmt2DU.ZI2_TICKS
        /\ (forall b, In b (map fst nb) -> DState.d_alloc_n d <= Z.of_N b < DState.d_alloc_n d')
        /\ List.NoDup (map fst nb) /\ LibBlkMap.lbl_rel nb NL
        /\ P ist' zr hd' m' (LibBlkMap.bmap (DState.d_blocks d') (NL ++ LBL)) nb [].

   
  Lemma infl_stepU :
    forall (D T : Z) (X' : Z -> Prop) (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (lo B : Z)
           (X : InflateState.inflate_state -> ZIface.ZRet -> GzHeader.gz_header -> Z -> Prop)
           (P : InflateState.inflate_state -> ZIface.ZRet -> GzHeader.gz_header ->
                mem -> (N -> option block) -> list (N * (bptr * Z)) -> list N -> Prop)
           (ist : InflateState.inflate_state) (inb : list Z) (left : Z) (z : ZIface.zstrm)
           (C : Type) (K : IR -> GH -> ZIface.SM ZHooksS.zgS C) (Q : C * DS -> PState -> machine_state -> Prop)
           (ms0 : machine_state) (a : IR) (tk : Z) (sy1 : SysState.sysS) (e1 : Z) (l1 : list ZHooksD.zev)
           (a2 : C) (tk2 : Z) (sy2 : SysState.sysS) (e2 : Z) (l2 : list ZHooksD.zev),
      ZCPREU rc D T m st d LB LBL ra sp tp fc lo B ->
      (forall i zr h x, X i zr h x -> X' x) ->
      (forall i zr h x, TrampSysStmt.PLAN_TAB AddrUS.d_fabsent <= x < TrampSysStmt.SYS_END AddrUS.d_fabsent ->
         ~ X i zr h x) ->
      (forall i zr h m' L' nb fr, P i zr h m' L' nb fr -> fr = []) ->
      implM psegsUS (ZHooksS.zliftZC raw_malloc raw_free (ZiStmtHkU.hi_req ZiStmtHkU.HI_ZC) ZHooksD.G0
                      (fun hk => InflateHead.inflate_hm InflateState.ivar_16 hk ist (ZIface.mkZCall inb left z)
                                   ZIface.Z_NO_FLUSH GzHeader.gz_header_zero) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ir, hd') := res in let '(ist', zr) := ir in
           ZiStmtZcEQU.zi_hook_postEU (X ist' zr hd') d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B
             (ZIface.zr_rc zr) d' st' (P ist' zr hd') ms') ms0 ->
      InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS ZHooksD.G0)) ist
        (ZIface.mkZCall inb left z) ZIface.Z_NO_FLUSH GzHeader.gz_header_zero (ZHooksS.gs0 d)
        = Prog.MRet (a, ZHooksS.mkGS tk (DState.d_sched32 d) (DState.d_cfg d) sy1 e1 l1) ->
      (forall l, K a (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.mkGS tk (DState.d_sched32 d) (DState.d_cfg d) sy1 e1 l)
                 = Prog.MRet (a2, ZHooksS.mkGS tk2 (DState.d_sched32 d) (DState.d_cfg d) sy2 e2 (l2 ++ l))) ->
      (forall d1 st1 ms1,
         infl_gpostU X' d LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B P (a, d1) st1 ms1 ->
         DState.d_alloc_n d1 = tk -> DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
         DState.d_t d1 = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (DState.d_t d) sy1) e1 ->
         map fst (DState.d_blocks d1) = ZliftSeqDP.ids_replay (rev l1) (map fst (DState.d_blocks d)) ->
         implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (K a) d1) st1 Q ms1) ->
      implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                      (fun hk => ZIface.sbind (InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z hk) ist
                                                 (ZIface.mkZCall inb left z) ZIface.Z_NO_FLUSH GzHeader.gz_header_zero)
                                              (fun r => K r hk)) d) st Q ms0.
  Proof.
    intros D T X' d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B X P ist inb left z C K Q
      ms0 a tk sy1 e1 l1 a2 tk2 sy2 e2 l2 PRE HXX HXS HFR HC RUN KRUN HK.
     
    pose proof (GzDcZU.gz_infl_post_mapU D T X' d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B
                  X P _ ms0 PRE HXX HXS HFR HC) as HG.
     
    pose proof (infl_zliftS_of_zcU psegsUS ZHooksD.G0 d ist inb left z a _ st
                  (infl_gpostU X' d LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B P) ms0 RUN HG) as HS.
    exact (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free psegsUS _ _ ZHooksD.G0
             (fun hk => InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z hk) ist (ZIface.mkZCall inb left z)
                          ZIface.Z_NO_FLUSH GzHeader.gz_header_zero)
             K d a tk sy1 e1 l1 a2 tk2 sy2 e2 l2 st _ Q ms0 RUN KRUN HS HK).
  Qed.

  

  Lemma infl_step_repU : ZiStmtZcEQU.inflate_stmtU_zcQ ->
    forall (D T : Z) (X' : Z -> Prop) (m : mem) (st : PState) (d : DS) (LB LBL : list block)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo B p : Z) (g : GzStateS.gzst) (z : zstrm) (ist : inflate_state)
           (q inp outp cap : Z) (junk : list byte)
           (C : Type) (K : IR -> GH -> ZIface.SM ZHooksS.zgS C) (Q : C * DS -> PState -> machine_state -> Prop)
           (a : IR) (tk : Z) (sy1 : SysState.sysS) (e1 : Z) (l1 : list ZHooksD.zev)
           (a2' : C) (tk2 : Z) (sy2 : SysState.sysS) (e2 : Z) (l2 : list ZHooksD.zev),
      ZCPREU rc D T m st d LB LBL ra sp tp fc lo B -> ZI_STACK_U <= D -> ZI2_TICKS <= T ->
      GzStateP.gzrep psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m (bmap (d_blocks d) LBL) p g ->
      GzStateP.gz_in_heap (bmap (d_blocks d) LBL) g (LB ++ LBL) ->
      GzReadM.gz_rhinv g -> GzStateS.gz_strm g = GzStateS.GzInf z ist -> 0 < GzStateS.gz_avail_in g ->
       
      (exists bi ii k, GzStateS.gz_in g = Some (bi, ii) /\ bmap (d_blocks d) LBL bi = Some k
         /\ GzStateS.gz_next_in g = GzStateS.GpBuf q /\ inp = blk_addr k + q) ->
       
      InflPadPlace.pad_place psegsUS m inp ->
      (inp + zlength (GzReadM.gz_in_bytes g) <= AddrUS.img_lo \/ AddrUS.img_hi <= inp - 4) ->
      (forall a, inp - 4 <= a < inp -> ~ fp_strm (p + 136) a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
       
      rw_cells psegsUS m (p + 160) [C8 (Z_to_bv 64 outp)] -> rw_cells psegsUS m (p + 168) [C4 (Z_to_bv 64 cap)] ->
      rw_cells psegsUS m outp [CB (Z.to_nat cap) junk] -> 0 < cap < 2^31 ->
      0 < outp /\ (outp + cap <= AddrUS.img_lo \/ AddrUS.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp cap -> outp + cap <= B ->
      (forall a, outp <= a < outp + cap ->
         ~ fp_strm (p + 136) a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a
         /\ ~ (inp - 4 <= a < inp + zlength (GzReadM.gz_in_bytes g)) /\ ~ ZiStmtHkU.hi_X ZiStmtHkU.HI_ZC a) ->
       
      (forall HA i zr h x, GzDcRU.infl_XU (bmap (d_blocks d) LBL) HA (p + 136) ist outp cap i zr h x -> X' x) ->
       
      InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS ZHooksD.G0)) ist
        (ZIface.mkZCall (GzReadM.gz_in_bytes g) cap z) ZIface.Z_NO_FLUSH GzHeader.gz_header_zero (ZHooksS.gs0 d)
        = Prog.MRet (a, ZHooksS.mkGS tk (DState.d_sched32 d) (DState.d_cfg d) sy1 e1 l1) ->
      (forall l, K a (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.mkGS tk (DState.d_sched32 d) (DState.d_cfg d) sy1 e1 l)
                 = Prog.MRet (a2', ZHooksS.mkGS tk2 (DState.d_sched32 d) (DState.d_cfg d) sy2 e2 (l2 ++ l))) ->
       
      (forall HA d1 st1 ms1,
         infl_gpostU X' d LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B
           (GzDcRU.infl_PU HA (p + 136) inp (GzReadM.gz_in_bytes g) outp cap ist) (a, d1) st1 ms1 ->
         DState.d_alloc_n d1 = tk -> DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
         DState.d_t d1 = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (DState.d_t d) sy1) e1 ->
         map fst (DState.d_blocks d1) = ZliftSeqDP.ids_replay (rev l1) (map fst (DState.d_blocks d)) ->
         implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (K a) d1) st1 Q ms1) ->
      implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                      (fun hk => ZIface.sbind (InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z hk) ist
                                                 (ZIface.mkZCall (GzReadM.gz_in_bytes g) cap z) ZIface.Z_NO_FLUSH
                                                 GzHeader.gz_header_zero)
                                              (fun r => K r hk)) d) st Q
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (p + 136)) (Z_to_bv 64 ZIface.Z_NO_FLUSH) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 AddrUS.f_inflate) fc None m (seg_rom psegsUS)).
  Proof.
    intros INFQ D T X' m st d LB LBL ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc lo B p g z ist q inp outp cap junk C K Q a tk sy1 e1 l1 a2' tk2 sy2 e2 l2
      PRE HD HT REP HEAP RH ESTRM HAI IN PAD PIMG PADAP CNO CAO OUTB HCAP HOUT1 HOUT2 HOUT3 HOUTAP HXX RUN KRUN HK.
     
    destruct (GzDcRU.infl_at_repU INFQ D T m st d LB LBL ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo B p g z ist q inp outp cap junk PRE HD HT REP HEAP RH ESTRM HAI IN PAD
                PIMG PADAP CNO CAO OUTB HCAP HOUT1 HOUT2 HOUT3 HOUTAP) as [HA HC].
     
    pose proof PRE as [DP _].
    destruct DP as (RHP & _).
    pose proof REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                       HS & _).
    pose proof HEAP as (_ & INb & _).
    destruct HS as (k0 & Lself & Ek0 & Sk0).
    assert (Iself : In (GzStateS.gz_self g) (GzStateS.gz_blks g)) by (unfold GzStateS.gz_blks; left; reflexivity).
    destruct (INb _ Iself) as (k0' & Lk0' & Ik0). rewrite Lself in Lk0'. injection Lk0' as <-.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m k0 RHP Ik0) as RR0.
    unfold rblock_range in RR0. destruct RR0 as (P0 & _ & PS0 & PATOP & PIMG0).
    assert (PVI : p + 136 + ZSTRM_SIZE' <= AddrUS.img_lo \/ AddrUS.img_hi <= p + 136)
      by (unfold ZSTRM_SIZE'; destruct PIMG0; lia).
    assert (HLB : forall b k, bmap (d_blocks d) LBL b = Some k -> In k (LB ++ LBL))
      by (intros b k Hb; apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Hb)).
     
    apply (infl_stepU D T X' d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B
             (GzDcRU.infl_XU (bmap (d_blocks d) LBL) HA (p + 136) ist outp cap)
             (GzDcRU.infl_PU HA (p + 136) inp (GzReadM.gz_in_bytes g) outp cap ist)
             ist (GzReadM.gz_in_bytes g) cap z C K Q _ a tk sy1 e1 l1 a2' tk2 sy2 e2 l2 PRE).
    - intros i zr h x Hx. exact (HXX HA i zr h x Hx).
    - intros i zr h x Hx. exact (GzDcZU.zi_win_sysU HA (bmap (d_blocks d) LBL) st (LB ++ LBL) m (p + 136) ist outp cap h x
                                   RHP HLB PVI (proj2 HOUT1) Hx).
    - intros i zr h m' L' nb fr Hp. exact (proj1 Hp).
    - exact HC.
    - exact RUN.
    - exact KRUN.
    - intros d1 st1 ms1 Hg. exact (HK HA d1 st1 ms1 Hg).
  Qed.
End GzDcIU.
