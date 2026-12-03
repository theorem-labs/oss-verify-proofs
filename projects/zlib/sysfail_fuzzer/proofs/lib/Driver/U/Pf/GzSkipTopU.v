(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Exec Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Port Require Import RehostTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Port Require Import RehostU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel
  GzReadRun GzBoundS GzRunFacts GzReadSkipNx GzRdSFuel GzEAKeepLoad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP GzReadPW2 GzLoopAccP GzDpostSeqP GzBmapLawsP
  GzRclientLaws GzGrantLaws GzReadRunW2Pf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzHandleSU GzReadSUW GzRocDSU GzWriteDSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzSkipWalkU GzSkipInvU GzAvailPfU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation wz := (Z_to_bv 64).

 
Section GskEntry.
Variables (A lo : Z).
Hypothesis HA : 0 < A.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : AddrUS.img_hi <= lo.
Hypothesis HAal : A mod 8 = 0.

Lemma gskt_entry : forall
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegsUS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2^63 ->
  mem_inv psegsUS m ->
  evt psegsUS (fun ms' => exists a0 m',
               ms' = MS (mkR ra (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (-1)) a0 a1 a2 a3 a4 a5 a6 a7
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GzSkipWalkU.PC_GSK_LOOP) fc None m' (seg_rom psegsUS)
               /\ GzSkipWalkU.gsk_frame m' sp ra s0 s1 /\ stk psegsUS m' lo (bv_unsigned sp + -32)
               /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m' /\ wmono psegsUS m m' /\ mem_inv psegsUS m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GzSkipWalkU.GZ_SKIP_R) fc None m (seg_rom psegsUS)).
Proof using HA HAlo Hlo HAal.
  intros until m. intros STK LO1 SP63 MI.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  pose proof (GzSkipWalkU.gzl_land7 A HAal) as HAl7.
  unfold GZ_STATE_SIZE in HAlo.
  unfold GzSkipWalkU.GZ_SKIP_R, GzSkipWalkU.PC_GSK_LOOP. carve_frame 32%nat STK.
  do 7 zs. rewrite ?HAl7. br_false. do 2 zs.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [eexists; exact FR|]. split; [exact STK|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.
End GskEntry.

 
Lemma skt_lookup_in : forall (x : N) (bl : list (N * (bptr * Z))) (e : bptr * Z),
  ZHooksD.blk_lookup x bl = Some e -> In x (map fst bl).
Proof.
  intros x bl. induction bl as [|[b' pq] bl IH]; intros e H; cbn [ZHooksD.blk_lookup] in H; [discriminate|].
  cbn [map fst]. destruct (N.eqb_spec b' x) as [E|E]; [left; exact E| right; exact (IH e H)].
Qed.

Section GzSkipTop.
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
   
  Variable GZFETCH_DEPTH_SU : Z.
  Hypothesis HDF : 0 <= GZFETCH_DEPTH_SU.
   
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
  Hypothesis GZ_PRELRO_HSTORE : GzCallP.GZ_PRELRO_HSTORE psegsUS RHEAP prelro0S.
  Hypothesis GZ_HEAP_APART_XSYS : GzCallP.GZ_HEAP_APART_XSYS AddrUS.d_fabsent RHEAP sched_fp RATPS.
  Hypothesis GZ_RPRES_X : GzCallP.GZ_RPRES_X psegsUS rpresS.
  Hypothesis GZ_RPRES_CLIENT : GzCallP.GZ_RPRES_CLIENT psegsUS rpresS rclientS.
  Hypothesis GZ_TLS_CLIENT : GzCallP.GZ_TLS_CLIENT AddrUS.d_fabsent sched_fp RATPS rclientS.
  Hypothesis GZ_RHEAP_TLS : GzDpostSeqP.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis BMAP_IN : GzCallP.BMAP_IN bmapS.
  Hypothesis LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.

  #[local] Notation DKS := (Z.max GZFETCH_DEPTH_SU GzWriteDSU.GZERROR_DEPTH_U).
  #[local] Notation cpre := (@GzCallP.gz_call_pre rc psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS
                               prelro0S).

   
  Definition skl_entry (LB LBL0 : list block) (d0 : DS) (p : Z) (g0 : gzst) (ra sp tp : word) (lo : Z) (f : nat)
      (DK TS : Z) : Prop :=
    GzCallP.gz_ids_ok (DState.d_blocks d0) (DState.d_alloc_n d0)
    /\ (forall b, In b (gz_blks g0) -> Z.of_N b < DState.d_alloc_n d0)
    /\ ATOP <= lo <= bv_unsigned sp - 32
    /\ GZFETCH_DEPTH_SU <= DK /\ GzWriteDSU.GZERROR_DEPTH_U <= DK /\ 0 <= GZFETCH_DEPTH_SU
    /\ DState.d_alloc_n d0 + TS < 2 ^ 31
    /\ (GzReadM.GZ_RD_FUEL <= f)%nat
    /\ GzHandleSU.gz_ptrU p /\ bv_unsigned ra mod 2 = 0 /\ errno_addr tp mod 4 = 0
     
    /\ (forall a, bv_unsigned sp - 32 <= a < bv_unsigned sp -> ~ GzCallP.gz_xsys AddrUS.d_fabsent sched_fp tp a).

   
  Hypothesis SKLOOP : forall (LB LBL0 : list block) (d0 : DS) (mp : mem) (p : Z) (g0 : gzst)
      (ra sp gp tp s0 s1 : word) (lo B : Z) (f : nat),
    skl_entry LB LBL0 d0 p g0 ra sp tp lo f DKS GzReadSUW.GZSKIP_TICKS_WU ->
    @GzSkipInvU.skl_loop_stmt rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S bmapS gz_defrep
      gz_infrep LB LBL0 d0 mp p g0 ra sp gp tp s0 s1 lo B f DKS GzReadSUW.GZSKIP_TICKS_WU.

   
  Lemma skt_cpre_mono : forall (D D' TICKS TICKS' : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra sp tp : word) (fc : bv 32) (lo B : Z),
    0 <= D' <= D -> DState.d_alloc_n d + TICKS' < 2 ^ 31 ->
    cpre D TICKS m st d LB LBL ra sp tp fc lo B -> cpre D' TICKS' m st d LB LBL ra sp tp fc lo B.
  Proof using Type.
    intros D D' TICKS TICKS' m st d LB LBL ra sp tp fc lo B HD HT H.
    unfold GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre, TrampSysStmt.sys_pre, TrampSysStmt.errno_pre in *.
    destruct H as ((HR & HL & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSAP & HTP) & (E1 & E2 & E3) & HSCH & HATOP
                    & HBRK) & (HTPE & HSP16 & HRA2 & HFRM & HB47 & HPRL & HLOC & HSCHB & HAN0 & HANT & HCFG & HIDS)).
    split.
    - split; [exact HR|]. split; [exact HL|]. split; [exact HND|]. split; [exact HAUX|]. split; [exact HSPB|].
      split; [split; [exact HSYS|]; split; [exact HSTK|]; split; [lia|]; split; [exact HMI|]; split; [lia | exact HTP]|].
      split; [split; [exact E1|]; split; [lia | exact E3]|].
      split; [exact HSCH|]. split; [exact HATOP | exact HBRK].
    - exact (conj HTPE (conj HSP16 (conj HRA2 (conj HFRM (conj HB47 (conj HPRL (conj HLOC (conj HSCHB (conj HAN0
               (conj HT (conj HCFG HIDS))))))))))).
  Qed.

  Theorem gz_skip_walkSUW2 :
    @GzReadSUW.gz_skip_stmtSUW2 rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS bmapS
      gz_defrep gz_infrep (GzRocDSU.GZSKIP_FRAME_U + DKS).
  Proof using rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS bmapS gz_defrep gz_infrep
    GZFETCH_DEPTH_SU HDF GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW FDH FIH
    GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_PRELRO_HSTORE GZ_HEAP_APART_XSYS GZ_RPRES_X GZ_RPRES_CLIENT GZ_TLS_CLIENT
    GZ_RHEAP_TLS GZ_RPRES_TRANS GZ_RPRES_WEAKEN BMAP_IN LOOKUP SKLOOP.
    unfold GzReadSUW.gz_skip_stmtSUW2, GzReadPW2.rd_contractBKDH, GzReadPW2.rdo_contractBKDH.
    intros p g a1 a2 f sf Hf Hsf d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
      s9 s10 s11 t3 t4 t5 t6 F fc lo B Hargs Hpre Hrep Hheap Hhpre Hdpre Hxpre _ _.
    destruct Hargs as (Ha0 & -> & ->).
    pose proof Hpre as ((HR & HL & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSAP & HTP) & HERRP & HSCH & HATOP
                         & HBRK) & (HTPE & HSP16 & HRA2 & HFRM & HB47 & HPRL & HLOC & HSCHB & HAN0 & HANT & HCFG & HIDS)).
    pose proof Hhpre as (HPTR & Hrh & Hwq & Hui & Hmsg & Hwb & HSK & HCP & HEA & Hlow & Hsum & HSZ0).
    pose proof HPTR as (HP0 & HP8). pose proof HERRP as (_ & HE2 & _).
    pose proof (@ATOP_lo rc) as ATL. pose proof (@ATOP_hi rc) as ATH.
    pose proof (bv_unsigned_in_range _ sp) as HSPR. unfold bv_modulus in HSPR.
    change (2 ^ Z.of_N 64) with (2 ^ 64) in HSPR.
    assert (EA0 : a0 = wz p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    subst a0.
     
    pose proof Hheap as (_ & HIN & _).
    destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk0 & Hin0).
    pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k0 HR Hin0) as (HK0 & HK1 & HK2).
    assert (HPB : p + 248 <= ATOP).
    { pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
      destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                         & Hself & _).
      destruct Hself as (k' & Hk' & Ha & Hsz'). rewrite Hk0 in Hk'. injection Hk' as <-. clear - HK2 Ha Hsz'. lia. }
    assert (DK0 : 0 <= DKS) by (clear - HDF; lia).
    assert (LO32 : lo <= bv_unsigned sp - 32) by (clear - HLOD DK0; unfold GzRocDSU.GZSKIP_FRAME_U in HLOD; lia).
    assert (SP63 : bv_unsigned sp < 2 ^ 63) by (clear - HSPB HB47; lia).
    assert (USPK : bv_unsigned (GzSkipInvU.spk sp) = bv_unsigned sp - 32).
    { unfold GzSkipInvU.spk. rewrite unsigned_lit; [reflexivity|]. clear - LO32 HATOP ATL HSPR. lia. }
    match goal with |- implM _ ?C _ ?Q _ => set (CC := C); set (QP := Q) end.
     
    eapply (implM_evt psegsUS CC st QP);
      [ exact (gskt_entry p lo ltac:(exact HP0) ltac:(clear - HPB HATOP; unfold GZ_STATE_SIZE; lia)
                 ltac:(clear - ATL HATOP; lia) HP8 ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                 s10 s11 t3 t4 t5 t6 F fc m HSTK LO32 SP63 HMI) |].
    intros ms1 (a0' & m1 & -> & FR1 & ST1 & MU1 & WM1 & MI1).
    assert (U1 : forall x : word, ~ (bv_unsigned sp - 32 <= bv_unsigned x < bv_unsigned sp) -> m1 x = m x)
      by (intros x Hx; apply MU1; split; [exact Hx | exact I]).
    assert (ST1' : stk psegsUS m1 lo (bv_unsigned (GzSkipInvU.spk sp))) by (rewrite USPK; exact ST1).
     
    assert (CPRE : forall (D T : Z) (ra2 : word), 0 <= D <= DKS -> 0 <= T -> DState.d_alloc_n d + T < 2 ^ 31 ->
              bv_unsigned ra2 mod 2 = 0 -> cpre D T m1 st d LB LBL ra2 (GzSkipInvU.spk sp) tp fc lo B).
    { intros D T ra2 HD HT HAT HR2.
      apply (@GzAvailPfU.avail_callee_pre rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
               GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW rclientS GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_PRELRO_HSTORE
               GZ_HEAP_APART_XSYS GZ_RPRES_X GZ_RPRES_CLIENT GZ_TLS_CLIENT GZ_RHEAP_TLS D T m m1 st d LB LBL ra ra2 sp
               (GzSkipInvU.spk sp) tp fc lo B (blk_addr k0) 0 k0).
      all: [> clear - HD; lia
           | apply (skt_cpre_mono (GzRocDSU.GZSKIP_FRAME_U + DKS) (32 + D) GzReadSUW.GZSKIP_TICKS_WU T);
             [clear - HD; unfold GzRocDSU.GZSKIP_FRAME_U; lia | exact HAT | exact Hpre]
           | exact USPK | exact HR2 | exact Hin0 | clear - HK1; lia | clear - HK1; lia
           | intros x Hx _; exact (U1 x Hx) | exact WM1 | exact MI1 | exact ST1 ]. }
     
    assert (ENTRY : skl_entry LB LBL d p g ra sp tp lo f DKS GzReadSUW.GZSKIP_TICKS_WU).
    { split; [exact HIDS|]. split.
      { intros b Hb. destruct (HIN b Hb) as (k & Hk & _).
        pose proof (skt_lookup_in _ _ _ (LOOKUP _ _ _ _ HL Hk)) as HI.
        destruct HIDS as (HF & _). rewrite Forall_forall in HF.
        apply in_map_iff in HI as ([x' e'] & Ex & Hy). cbn [fst] in Ex. subst x'. exact (HF _ Hy). }
      split; [clear - HATOP LO32; lia|]. split; [clear; lia|]. split; [clear; lia|]. split; [exact HDF|].
      split; [exact HANT|]. split; [exact Hf|]. split; [exact HPTR|]. split; [exact HRA2|]. split; [exact Hxpre|].
      intros a Ha HX. unfold GzCallP.gz_xsys in HX.
      destruct HX as [HX | [HX | HX]];
        [ clear - HSAP Ha HX DK0; unfold GzRocDSU.GZSKIP_FRAME_U in HSAP; lia
        | clear - HE2 Ha HX DK0; unfold GzRocDSU.GZSKIP_FRAME_U in HE2; lia
        | pose proof (GZ_SCHED_BELOW a HX) as HB; clear - HB Ha HATOP LO32; lia ]. }
     
    assert (INV : @GzSkipInvU.skl_inv rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S bmapS gz_defrep
                    gz_infrep LB LBL d m1 p g ra sp tp s0 s1 lo B f DKS GzReadSUW.GZSKIP_TICKS_WU sf st d m1 LBL fc g).
    { unfold GzSkipInvU.skl_inv.
      split.
      { unfold GzSkipInvU.skl_acc.
        apply (GzLoopAccP.acc_init psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS BMAP_IN);
          [| exact HL].
        exact (@GzDpostSeqP.gz_call_post_frame rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                 rauxv_okS RATPS prelro0S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME
                 GZ_SCHED_BELOW 0 0 m1 st d LB LBL ra (GzSkipInvU.spk sp) tp fc lo B (bv_unsigned (GzSkipInvU.spk sp)) m1 _
                 (CPRE 0 0 ra ltac:(clear - DK0; lia) ltac:(lia) ltac:(clear - HANT HAN0; unfold GzReadSUW.GZSKIP_TICKS_WU in HANT; lia) HRA2)
                 ltac:(lia) (Frame.munch_refl _ _) (Frame.wmono_refl _ _) MI1 ST1'). }
      split; [unfold GzSkipInvU.skl_cpre; exact CPRE|].
      split; [exact (conj FR1 (conj ST1 MI1))|].
      split.
      { unfold GzSkipInvU.skl_hnd.
        split; [exact (@GzAvailPfU.avail_rep_munch rc RHEAP gz_defrep gz_infrep GZ_RHEAP_BELOW FDH FIH m m1 _ p g st
                         (LB ++ LBL) (bv_unsigned sp - 32) (bv_unsigned sp) ltac:(clear - HATOP LO32; lia)
                         ltac:(clear - HSPR; lia) HR Hheap Hrep MU1 WM1)|].
        split; [exact Hheap|]. split; [exact Hrh|]. split; [exact Hwq|]. split; [exact Hui|]. split; [exact Hmsg|].
        split; [exact Hwb|]. split; [exact HCP|]. split; [exact HEA|]. split; [exact Hlow|].
        split; [| exact (conj Hdpre HSZ0)].
        pose proof Hrh as (_ & _ & _ & HHV & _). clear - Hsum HHV. unfold GzBoundS.gz_sum in Hsum. lia. }
      unfold GzSkipInvU.skl_mod. split.
      - exists []. exact (GzReadSkipNx.skip_nx_entry f sf g (GzRunFacts.gs_app (ZHooksS.gs0 d) []) (conj Hrh Hmsg) (conj Hwb (conj Hwq Hui))
                            (proj1 (proj2 Hdpre)) HCP HEA (proj1 Hdpre) Hf Hsf).
      - destruct (GzReadRunW2Pf.gz_skip_runW2 g f sf (conj Hrh Hmsg) (conj Hwb (conj Hwq Hui)) (ZHooksS.gs0 d)
                    (proj1 (proj2 Hdpre))) as (r & gh' & es & E & _ & _ & _ & _ & TK & NTK & _).
        exists r, gh'. split; [exact E|].
        rewrite TK. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
        clear - HAN0 HANT NTK. unfold GzReadSUW.GZSKIP_TICKS_WU in *.
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by lia. lia. }
     
    apply (implM_mono psegsUS CC st
             (GzSkipInvU.skl_post RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep gz_infrep
                LB LBL d m1 p g ra sp gp tp s0 s1 lo B s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) QP).
    { exact (SKLOOP LB LBL d m1 p g ra sp gp tp s0 s1 lo B f ENTRY sf st d m1 LBL fc g F ra t0 t1 t2 a0' a1 a2 a3 a4 a5
               a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 INV HSK). }
    intros [[rv g'] d'] st' ms' POST.
    unfold GzSkipInvU.skl_post in POST.
    destruct POST as (t0' & t1' & t2' & a1'' & a2'' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & mf
                      & LBL' & -> & ACC & STKf & INH' & F2S' & REP' & RH' & WQ' & UI' & CP' & MSG' & WB').
    unfold GzSkipInvU.skl_acc, GzLoopAccP.acc in ACC.
    destruct ACC as (CPA & LKA & MKA & _).
    pose proof CPA as ((MIf & _) & _).
    destruct (stk_split psegsUS mf lo (bv_unsigned (GzSkipInvU.spk sp)) (bv_unsigned sp) STKf
                ltac:(rewrite USPK; clear - LO32; lia)) as [_ STKk].
    subst QP. cbv beta iota.
    exists t0', t1', t2', a1'', a2'', a3', a4', a5', a6', a7', t3', t4', t5', t6', F', fc', mf, LBL'.
    split; [reflexivity|].
    split.
    { exact (GzDpostSeqP.gz_call_post_seq psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
               GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS
               GZ_RPRES_WEAKEN (GzRocDSU.GZSKIP_FRAME_U + DKS) m st d LB LBL sp (GzSkipInvU.spk sp) tp lo B m1 mf mf _ _
               st' d' LBL' fc' (proj1 Hpre)
               ltac:(rewrite USPK; clear - DK0 HSPR; unfold GzRocDSU.GZSKIP_FRAME_U; lia)
               ltac:(rewrite USPK; exact MU1) WM1 CPA (Frame.munch_refl _ _) (Frame.wmono_refl _ _) MIf STKk
               (fun a H => H)). }
    split; [exact LKA|]. split; [exact INH'|]. split; [exact F2S'|].
    unfold GzReadPW2.rd_hpostW2, GzReadP.rd_hpost. cbn [snd fst].
    exact (conj (conj (conj REP' RH') (conj WQ' (conj UI' CP'))) (conj MKA (conj MSG' WB'))).
  Qed.
End GzSkipTop.
