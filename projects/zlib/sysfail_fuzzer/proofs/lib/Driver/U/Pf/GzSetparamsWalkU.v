(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzErrorS StrError GzWrite_m GzSetparamsM GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzCallP GzOpenS GzWriteS GzWriteDS GzSetparamsS GzCloseS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDpostSeqP ZliftSKitP GzKeepSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC GzRepsCFrame GzOpenSU GzSetparamsSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzWriteDSU GzWriteAtSU GzWriteAtSUc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GzRpresLawsU USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSeqDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunS GzRunFacts GzErrorRun GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRunPf GzSetparamsRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzReadFrameU GzReadFrameHU.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require GzHeader DeflateGz DeflateHdrpDef Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDinvDef GzDinvFacts GzSizeInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunCPf GzCompRunBDr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZDefKeepG.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require ZtKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzDeflBridgeU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU ZdParamsNiStmtU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcRep0U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU ZdStmtDU ZdStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_iface RMalloc_ifaceP ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiStmtU ZdRdiDefU ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdNoGuardU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdTwinU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Sites Require blk_params_pm_r2_proof.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.      



Lemma rw_cells_mid_sp : forall m A pre c post,
  rw_cells psegsUS m A (pre ++ c :: post) -> rw_cells psegsUS m (A + Z.of_nat (cells_size pre)) [c].
Proof.
  intros m A pre c post [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf as [Hwf1 Hwf2]. cbn [cells_wf] in Hwf2. destruct Hwf2 as [Hc Hpost].
  rewrite cells_bytes_app in Hb. apply bytes_at_app in Hb as [Hb1 Hb2]. cbn [cells_bytes] in Hb2.
  apply bytes_at_app in Hb2 as [Hb2 Hb3].
  rewrite (cells_bytes_length pre Hwf1) in Hb2.
  split.
  - split; [cbn [cells_wf]; split; [exact Hc | exact I] | cbn [cells_bytes]; rewrite app_nil_r; exact Hb2].
  - eapply wr_at_sub; [exact Hw | lia |]. rewrite cells_size_app. cbn [cells_size]. lia.
Qed.

 
Section Cells.
  Context {rc : runConstT}.
  Variable gd : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gi : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Lemma gzrep_cells_sp : forall m L p g, GzStateP.gzrep psegsUS gd gi m L p g ->
    rw_cells psegsUS m (p + 24) [GzStateP.c4 (gz_mode g)] /\ rw_cells psegsUS m (p + 40) [GzStateP.c4 (gz_size g)]
    /\ rw_cells psegsUS m (p + 64) [GzStateP.c4 (gz_direct g)] /\ rw_cells psegsUS m (p + 76) [GzStateP.c4 (gz_again g)]
    /\ rw_cells psegsUS m (p + 96) [GzStateP.c4 (gz_level g)]
    /\ rw_cells psegsUS m (p + 100) [GzStateP.c4 (gz_strategy g)]
    /\ rw_cells psegsUS m (p + 112) [GzStateP.c8 (gz_skip g)] /\ rw_cells psegsUS m (p + 120) [GzStateP.c4 (gz_err g)]
    /\ rw_cells psegsUS m (p + 144) [GzStateP.c4 (gz_avail_in g)]
    /\ GzStateP.blk_is L (gz_self g) p 248 /\ 0 <= p /\ p + 248 <= 2^64 /\ gz_ranges g
    /\ (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE).
  Proof using.
    intros m L p g (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                    Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap).
    pose proof (rw_cells_bound psegsUS _ _ _ Hc) as [B0 B1].
    cbn [GzStateP.gz_cells cells_size csize GzStateP.c4 GzStateP.c8 Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in B1.
    unfold GzStateP.gz_cells in Hc.
    split; [exact (rw_cells_mid_sp m p [_; _; _; _] _ _ Hc)|].
    split; [exact (rw_cells_mid_sp m p [_; _; _; _; _; _; _] _ _ Hc)|].
    split; [exact (rw_cells_mid_sp m p [_; _; _; _; _; _; _; _; _; _; _] _ _ Hc)|].
    split; [exact (rw_cells_mid_sp m p [_; _; _; _; _; _; _; _; _; _; _; _; _; _] _ _ Hc)|].
    split; [exact (rw_cells_mid_sp m p [_; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _] _ _ Hc)|].
    split; [exact (rw_cells_mid_sp m p [_; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _] _ _ Hc)|].
    split; [exact (rw_cells_mid_sp m p [_; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _] _ _ Hc)|].
    split; [exact (rw_cells_mid_sp m p [_; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _] _ _ Hc)|].
    split; [exact (rw_cells_mid_sp m p [_; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _] _ _ Hc)|].
    split; [exact Hs|]. split; [exact B0|]. split; [lia|]. split; [exact Hr | exact Hm].
  Qed.

   
  Lemma gzrep_in_sp : forall m L p g, GzStateP.gzrep psegsUS gd gi m L p g -> gz_size g <> 0 ->
    forall b s, gz_in g = Some (b, s) ->
    exists ia k, rw_cells psegsUS m (p + 48) [GzStateP.c8 ia] /\ L b = Some k /\ blk_addr k = ia.
  Proof using.
    intros m L p g (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                    Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap) SZ b s IN.
    destruct Hrest as (_ & _ & _ & HB & _).
    assert (BU : GzStateP.gz_bufs g = true) by (unfold GzStateP.gz_bufs; rewrite (proj2 (Z.eqb_neq _ _) SZ); reflexivity).
    destruct (HB BU) as (BI & _). rewrite IN in BI. destruct BI as ((k & Hk & HA & _) & _).
    unfold GzStateP.gz_cells in Hc.
    exists ia, k. split; [exact (rw_cells_mid_sp m p [_; _; _; _; _; _; _; _; _] _ _ Hc) | split; [exact Hk | exact HA]].
  Qed.

   
  Lemma gzrep_apart_sp : forall m L p g, GzStateP.gzrep psegsUS gd gi m L p g -> GzStateP.gz_apart L g p.
  Proof using.
    intros m L p g (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                    Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap). exact Hap.
  Qed.
End Cells.

 
Lemma rw_cells_C8_eq_sp : forall m A (x y : word), rw_cells psegsUS m A [C8 x] -> rw_cells psegsUS m A [C8 y] -> x = y.
Proof.
  intros m A x y R1 R2.
  pose proof (rw_cells_bytes_at _ _ _ _ R1) as (_ & _ & H1). pose proof (rw_cells_bytes_at _ _ _ _ R2) as (_ & _ & H2).
  cbn [cells_bytes cbytes] in H1, H2. rewrite !app_nil_r in H1, H2.
  assert (E : le8 x = le8 y).
  { apply List.nth_error_ext. intros i. pose proof (length_le8 x) as Lx. pose proof (length_le8 y) as Ly.
    destruct (Nat.lt_ge_cases i 8) as [LT|GE].
    - rewrite <- (H1 i ltac:(lia)), <- (H2 i ltac:(lia)). reflexivity.
    - rewrite (proj2 (nth_error_None (le8 x) i)) by lia. rewrite (proj2 (nth_error_None (le8 y) i)) by lia. reflexivity. }
  rewrite <- (le_bytes_to_word_le8 x), <- (le_bytes_to_word_le8 y), E. reflexivity.
Qed.

 
 
Lemma msg_freed_owned_sp : forall g b, gz_msg_freed g = Some b -> In b (GzStateP.gz_owned g).
Proof.
  intros g b Hb. unfold GzStateP.gz_owned, gz_blks. unfold gz_msg_freed in Hb.
  destruct (gz_msg g) as [|bm sm] eqn:EM; [discriminate|].
  destruct (gz_err g =? ZIface.Z_MEM_ERROR); [discriminate|]. injection Hb as <-. cbn [tl app].
  right. apply in_or_app. right. apply in_or_app. right. left. reflexivity.
Qed.

Lemma errx_in_gzfp_sp : forall L p g a, GzStateP.gz_apart L g p -> GzStateP.blk_is L (gz_self g) p 248 ->
  GzOpenS.gz_error_x L p g a -> GzStateP.gzfp L p g a.
Proof.
  intros L p g a AP BS [H|[H|(b & Hb & (b' & k & Ib' & Lb' & R))]]; [left; lia | left; lia |].
  destruct Ib' as [<-|[]]. pose proof (msg_freed_owned_sp g b Hb) as IO.
  right. exists b, k. split; [| split; [| split; [exact Lb' | exact R]]].
  - unfold GzStateP.gz_owned in IO. unfold gz_blks in *. cbn [tl app] in IO |- *. right. exact IO.
  - intros Eb. subst b. destruct BS as (k' & Hk' & HA & HN). rewrite Lb' in Hk'. injection Hk' as <-.
    destruct (AP _ k IO Lb') as [A|A]; lia.
Qed.

Lemma errx_off_state_sp : forall L p g a, GzStateP.gz_apart L g p -> p <= a < p + 248 -> ~ (p + 120 <= a < p + 124) ->
  ~ (p + 128 <= a < p + 136) -> ~ GzOpenS.gz_error_x L p g a.
Proof.
  intros L p g a AP Ha N1 N2 [H|[H|(b & Hb & (b' & k & Ib' & Lb' & R))]]; [exact (N1 H) | exact (N2 H) |].
  destruct Ib' as [<-|[]].
  destruct (AP b k (msg_freed_owned_sp g b Hb) Lb') as [A|A]; lia.
Qed.

Section GzCallSp.
  Context {rc : runConstT}.
  #[local] Abbreviation cpreS := (@GzCallP.gz_call_pre rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                                    GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_rauxv_okU
                                    GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U).

   
  Lemma cpre_weaken_sp : forall D T D' T' m st d LB LBL ra sp tp fc lo B, 0 <= D' <= D -> T' <= T ->
    cpreS D T m st d LB LBL ra sp tp fc lo B -> cpreS D' T' m st d LB LBL ra sp tp fc lo B.
  Proof.
    intros D T D' T' m st d LB LBL ra sp tp fc lo B HD HT
      ((HRH & HL & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSAP & HTP) & (HERR & HEAP1 & HEAP2) & HSCH & HATOP & HBRK)
       & (HTPe & HSP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
    split.
    - split; [exact HRH|]. split; [exact HL|]. split; [exact HND|]. split; [exact HAUX|]. split; [exact HSPB|].
      split; [split; [exact HSYS|]; split; [exact HSTK|]; split; [lia|]; split; [exact HMI|]; split; [lia | exact HTP]|].
      split; [split; [exact HERR|]; split; [lia | exact HEAP2]|].
      split; [exact HSCH|]. split; [exact HATOP | exact HBRK].
    - split; [exact HTPe|]. split; [exact HSP16|]. split; [exact HRA|]. split; [exact HFRM|]. split; [exact HB47|].
      split; [exact HPRL|]. split; [exact HLOC|]. split; [exact HS32|]. split; [exact HAN|]. split; [lia|].
      split; [exact HCFG | exact HIDS].
  Qed.

   
  Lemma cpre_ra_sp : forall D T m st d LB LBL ra ra2 sp tp fc lo B, bv_unsigned ra2 mod 2 = 0 ->
    cpreS D T m st d LB LBL ra sp tp fc lo B -> cpreS D T m st d LB LBL ra2 sp tp fc lo B.
  Proof.
    intros D T m st d LB LBL ra ra2 sp tp fc lo B R2 (DP & (HTPe & HSP16 & HRA & XR)).
    split; [exact DP |]. split; [exact HTPe |]. split; [exact HSP16 |]. split; [exact R2 | exact XR].
  Qed.

   
  Lemma frame_not_xsys_sp : forall D TICKS m st d LB LBL ra sp tp fc lo B, 32 <= D ->
    cpreS D TICKS m st d LB LBL ra sp tp fc lo B ->
    forall a, bv_unsigned sp - 32 <= a < bv_unsigned sp -> ~ GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU tp a.
  Proof.
    intros D TICKS m st d LB LBL ra sp tp fc lo B HD
      ((_ & _ & _ & _ & _ & (_ & _ & LOD & _ & SAP & _) & (_ & EAP & _) & _ & HATOP & _) & _) a Ha.
    pose proof (@ATOP_lo rc) as HA0. unfold GzCallP.gz_xsys, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *.
    intros [H|[H|H]]; [lia | lia |]. pose proof (GzCallConcU.gzc_sched_belowU _ H). lia.
  Qed.
End GzCallSp.

 
Lemma keep_cells_sp : forall (LB : list block) (spk : Z) (X : Z -> Prop) (m m' : mem) (A : Z) (cs : list cell),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.USpPres.rpres LB spk X m m' ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> 0 <= a < 2^64 /\ (spk <= a \/ GzCallP.gz_in_blks LB a) /\ ~ X a) ->
  rw_cells psegsUS m A cs -> rw_cells psegsUS m' A cs.
Proof.
  intros LB spk X m m' A cs RP HA C.
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsCFrame.rw_cells_agree_pw m m' A cs C).
  intros a Ha. destruct (HA a Ha) as (R & [Hs | Hb] & Hx).
  - exact (proj1 (GzCallConcU.gzc_rpres_clientU LB spk X m m' a RP R (GzCallConcU.gzc_rclient_aboveU LB spk a Hs) Hx)).
  - exact (proj1 (GzCallConcU.gzc_rpres_blkU LB spk X m m' a RP R Hb Hx)).
Qed.

 
 
 
Local Open Scope Z_scope.


Lemma gsp_pro : forall (Q : machine_state -> Prop) (SP : Z) (junk : list byte) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  rw_cells psegsUS m (SP - 32) [CB 32 junk] -> mem_inv psegsUS m -> bv_unsigned a0 <> 0%Z -> Z.land (bv_unsigned a0) 7 = 0 ->
  (forall (a3' : word) (m' : mem),
     rw_cells psegsUS m' (SP - 32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
     munch [(SP - 32, SP)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR ra (Z_to_bv 64 (SP - 32)) gp tp t0 t1 t2 a0 s1 (Z_to_bv 64 (-2)) a1 a2 a3' a4 a5 a6 a7 s2 s3 s4
                           s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      FR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x28))) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                        t3 t4 t5 t6)
                   FR (Z_to_bv 64 AddrUS.f_gzsetparams) fc None m (seg_rom psegsUS)).
Proof.
  intros Q SP junk m FR fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    C MI A0 L7 K.
  pose proof (munch_refl [(SP - 32, SP)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  replace (SP - 32) with (SP + -32) in C by lia.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  br_f B.
   
  zstep. zstep.
  br_f BA.
  replace (SP + -32) with (SP - 32) in C by lia.
  eapply K; [exact C | exact MU | exact WM | exact MI].
Qed.

 
Lemma bveq_lit_sp : forall x y, -2^31 <= x < 2^31 -> -2^31 <= y < 2^31 ->
  bv_eqb (Z_to_bv 64 x) (Z_to_bv 64 y) = (x =? y).
Proof.
  intros x y Hx Hy. unfold bv_eqb. rewrite !unsigned_lit_wrap.
  destruct (Z.eqb_spec x y) as [E|E]; destruct (Z.eqb_spec (x mod 2^64) (y mod 2^64)) as [F|F];
    try reflexivity; [subst; exfalso; apply F; reflexivity |].
  exfalso. apply E. Z.div_mod_to_equations. lia.
Qed.



Lemma gsp_chk : forall (Q : machine_state -> Prop) (P mode err again direct : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  rw_cells psegsUS m (P + 24) [GzStateP.c4 mode] -> rw_cells psegsUS m (P + 120) [GzStateP.c4 err] ->
  rw_cells psegsUS m (P + 76) [GzStateP.c4 again] -> rw_cells psegsUS m (P + 64) [GzStateP.c4 direct] ->
  mem_inv psegsUS m -> 0 <= P -> P + 248 <= 2^64 ->
  -2^31 <= mode < 2^31 -> -2^31 <= err < 2^31 -> -2^31 <= again < 2^31 -> -2^31 <= direct < 2^31 ->
  (forall a3' a4' : word,
     negb (mode =? GZ_WRITE) || (negb (err =? 0) && (again =? 0)) || negb (direct =? 0) = true ->
     evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 P) s1 a0 a1 a2 a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                           t3 t4 t5 t6)
                      FR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x50))) fc None m (seg_rom psegsUS))) ->
  (forall a3' a4' : word,
     negb (mode =? GZ_WRITE) || (negb (err =? 0) && (again =? 0)) || negb (direct =? 0) = false ->
     evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 P) s1 a0 a1 a2 a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                           t3 t4 t5 t6)
                      FR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x68))) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 P) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                        t3 t4 t5 t6)
                   FR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x28))) fc None m (seg_rom psegsUS)).
Proof.
  intros Q P mode err again direct m FR fc ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 CM CE CA CD MI P0 P1 RM RE RA RD KR KC.
  unfold GzStateP.c4 in *.
  assert (GW : GZ_WRITE = 31153) by reflexivity.
   
  Local Ltac gsp_guard GW :=
    rewrite ?GW; repeat match goal with
      | |- context [?x =? ?y] =>
          first [ rewrite (proj2 (Z.eqb_eq x y)) by lia | rewrite (proj2 (Z.eqb_neq x y)) by lia ]
      end;
    repeat match goal with |- context [?x =? ?y] => destruct (x =? y) end; reflexivity.
   
  Local Ltac gsp_dec E := rewrite ?bveq_lit_sp by lia;
    first [ rewrite (proj2 (Z.eqb_eq _ _) E) | rewrite (proj2 (Z.eqb_neq _ _) E) ]; cbn [negb].
   
  zstep. rewrite F_fmt_fp_lib.sx32_lit by lia.
  zstep. zstep. zstep.
  destruct (Z.eqb_spec mode 31153) as [EM|EM]; gsp_dec EM.
  2: { apply KR. gsp_guard GW. }
   
  zstep. rewrite F_fmt_fp_lib.sx32_lit by lia. zstep.
   
  assert (DIRT : forall a3x a4x : word, (err = 0 \/ again <> 0) ->
            evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 P) s1 a0 a1 a2 a3x a4x a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                  s10 s11 t3 t4 t5 t6)
                             FR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x48))) fc None m (seg_rom psegsUS))).
  { intros a3x a4x HEA. zstep. rewrite F_fmt_fp_lib.sx32_lit by lia. zstep.
    destruct (Z.eqb_spec direct 0) as [ED|ED]; gsp_dec ED.
    - apply KC. destruct HEA as [HE|HA]; gsp_guard GW.
    - apply KR. gsp_guard GW. }
  destruct (Z.eqb_spec err 0) as [EE|EE]; gsp_dec EE.
  - apply DIRT. left. exact EE.
  -  
    zstep. rewrite F_fmt_fp_lib.sx32_lit by lia. zstep.
    destruct (Z.eqb_spec again 0) as [EA|EA]; gsp_dec EA.
    + apply KR. gsp_guard GW.
    + apply DIRT. right. exact EA.
Qed.

 
Lemma gsp_ret48 : forall (Q : machine_state -> Prop) (SP : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (rao s0o s1o s2o ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  rw_cells psegsUS m (SP - 32) [C8 s2o; C8 s1o; C8 s0o; C8 rao] -> mem_inv psegsUS m ->
  evt psegsUS Q (MS (mkR rao (Z_to_bv 64 SP) gp tp t0 t1 t2 s0o s1o a0 a1 a2 a3 a4 a5 a6 a7 s2o s3 s4 s5 s6 s7 s8 s9 s10 s11
                        t3 t4 t5 t6)
                   FR (ret_pc rao) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR ra (Z_to_bv 64 (SP - 32)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                        s11 t3 t4 t5 t6)
                   FR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x50))) fc None m (seg_rom psegsUS)).
Proof.
  intros Q SP m FR fc rao s0o s1o s2o ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
    t5 t6 C MI K.
   
  zstep. zstep. zstep. zstep. zstep.
  replace (SP - 32 + 32) with SP by lia.
  zstep. exact K.
Qed.

 
Lemma bveq_lit64_sp : forall x y, 0 <= x < 2^64 -> 0 <= y < 2^64 -> bv_eqb (Z_to_bv 64 x) (Z_to_bv 64 y) = (x =? y).
Proof. intros x y Hx Hy. unfold bv_eqb. rewrite !unsigned_lit by lia. reflexivity. Qed.

 
Lemma gsp_b0 : forall (Q : machine_state -> Prop) (P SK : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  rw_cells psegsUS m (P + 112) [GzStateP.c8 SK] -> mem_inv psegsUS m -> 0 <= P -> P + 248 <= 2^64 -> 0 <= SK < 2^63 ->
  (SK = 0 ->
     evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 SK) (Z_to_bv 64 P) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                           s8 s9 s10 s11 t3 t4 t5 t6)
                      FR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xdc))) fc None m (seg_rom psegsUS))) ->
  (SK <> 0 ->
     evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 SK) (Z_to_bv 64 P) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                           s8 s9 s10 s11 t3 t4 t5 t6)
                      FR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xc0))) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 P) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                        t3 t4 t5 t6)
                   FR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xb8))) fc None m (seg_rom psegsUS)).
Proof.
  intros Q P SK m FR fc ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    C MI P0 P1 RS KZ KN.
  unfold GzStateP.c8 in C.
  zstep. zstep.
  destruct (Z.eqb_spec SK 0) as [E|E]; rewrite ?bveq_lit64_sp by lia;
    [rewrite (proj2 (Z.eqb_eq _ _) E) | rewrite (proj2 (Z.eqb_neq _ _) E)]; cbn [negb].
  - apply KZ. exact E.
  - apply KN. exact E.
Qed.



Lemma gsp_d4 : forall (Q : machine_state -> Prop) (P SZ AV : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  rw_cells psegsUS m (P + 40) [GzStateP.c4 SZ] -> rw_cells psegsUS m (P + 144) [GzStateP.c4 AV] ->
  mem_inv psegsUS m -> 0 <= P -> P + 248 <= 2^64 -> -2^31 <= SZ < 2^31 -> -2^31 <= AV < 2^31 ->
  (forall a0' : word, SZ = 0 ->
     evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' (Z_to_bv 64 P) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                           t3 t4 t5 t6)
                      FR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x120))) fc None m (seg_rom psegsUS))) ->
  (forall a0' : word, SZ <> 0 -> AV = 0 ->
     evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' (Z_to_bv 64 P) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                           t3 t4 t5 t6)
                      FR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x104))) fc None m (seg_rom psegsUS))) ->
  (SZ <> 0 -> AV <> 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xf8))) sp gp tp t0 t1 t2 s0 s1 s0 (Z_to_bv 64 5) a2
                           a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      FR (Z_to_bv 64 AddrUS.f_gz_comp) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 P) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                        t3 t4 t5 t6)
                   FR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xdc))) fc None m (seg_rom psegsUS)).
Proof.
  intros Q P SZ AV m FR fc ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    CS CA MI P0 P1 RS RA KZ KA KC.
  unfold GzStateP.c4 in *.
  zstep. rewrite F_fmt_fp_lib.sx32_lit by lia. zstep.
  destruct (Z.eqb_spec SZ 0) as [E|E]; gsp_dec E.
  - apply KZ. exact E.
  - zstep. rewrite F_fmt_fp_lib.sx32_lit by lia. zstep.
    destruct (Z.eqb_spec AV 0) as [E2|E2]; gsp_dec E2.
    + apply KA; [exact E | exact E2].
    + zstep. zstep. zstep. apply KC; [exact E | exact E2].
Qed.

 
Lemma gsp_call_zero : forall (Q : machine_state -> Prop) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  mem_inv psegsUS m ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xc8))) sp gp tp t0 t1 t2 s0 s1 s0 a1 a2 a3 a4 a5 a6
                        a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   FR (Z_to_bv 64 AddrUS.f_gz_zero) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   FR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xc0))) fc None m (seg_rom psegsUS)).
Proof.
  intros Q m FR fc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 MI K.
  zstep. zstep. exact K.
Qed.

 
Lemma gsp_c0 : forall (Q : machine_state -> Prop) (R : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  mem_inv psegsUS m -> -2^31 <= R < 2^31 ->
  (R = -1 ->
     evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 R) s0 s2 s1 (Z_to_bv 64 (-1)) a5 a6 a7 s2 s3 s4 s5 s6 s7
                           s8 s9 s10 s11 t3 t4 t5 t6)
                      FR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x144))) fc None m (seg_rom psegsUS))) ->
  (R <> -1 ->
     evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 R) s0 s2 s1 (Z_to_bv 64 (-1)) a5 a6 a7 s2 s3 s4 s5 s6 s7
                           s8 s9 s10 s11 t3 t4 t5 t6)
                      FR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xdc))) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 R) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                        t3 t4 t5 t6)
                   FR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xc8))) fc None m (seg_rom psegsUS)).
Proof.
  intros Q R m FR fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    MI RR KE KN.
  zstep. zstep. zstep. zstep. zstep.
  destruct (Z.eqb_spec R (-1)) as [E|E]; gsp_dec E.
  - apply KE. exact E.
  - apply KN. exact E.
Qed.

 
Lemma gsp_13c : forall (Q : machine_state -> Prop) (P SP ERR : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (rao s0o s1o s2o ra gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  rw_cells psegsUS m (P + 120) [GzStateP.c4 ERR] -> rw_cells psegsUS m (SP - 32) [C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
  mem_inv psegsUS m -> 0 <= P -> P + 248 <= 2^64 -> -2^31 <= ERR < 2^31 ->
  evt psegsUS Q (MS (mkR rao (Z_to_bv 64 SP) gp tp t0 t1 t2 s0o s1o (Z_to_bv 64 ERR) (Z_to_bv 64 P) a2 a3 a4 a5 a6 a7 s2o
                        s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   FR (ret_pc rao) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR ra (Z_to_bv 64 (SP - 32)) gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 P) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                        s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   FR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x144))) fc None m (seg_rom psegsUS)).
Proof.
  intros Q P SP ERR m FR fc rao s0o s1o s2o ra gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 CE CF MI P0 P1 RE K.
  unfold GzStateP.c4 in CE.
  zstep. rewrite F_fmt_fp_lib.sx32_lit by lia.
  zstep. zstep. zstep. zstep. zstep.
  replace (SP - 32 + 32) with SP by lia.
  zstep. exact K.
Qed.

 
Lemma gsp_f0 : forall (Q : machine_state -> Prop) (R : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  mem_inv psegsUS m -> -2^31 <= R < 2^31 ->
  (R = -1 ->
     evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 R) s0 (Z_to_bv 64 (-1)) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                           s8 s9 s10 s11 t3 t4 t5 t6)
                      FR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x144))) fc None m (seg_rom psegsUS))) ->
  (R <> -1 ->
     evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 R) s0 (Z_to_bv 64 (-1)) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                           s8 s9 s10 s11 t3 t4 t5 t6)
                      FR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x104))) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 R) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                        t3 t4 t5 t6)
                   FR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xf8))) fc None m (seg_rom psegsUS)).
Proof.
  intros Q R m FR fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    MI RR KE KN.
  zstep. zstep. zstep.
  destruct (Z.eqb_spec R (-1)) as [E|E]; gsp_dec E.
  - apply KE. exact E.
  - apply KN. exact E.
Qed.

 
Lemma gsp_fc : forall (Q : machine_state -> Prop) (P : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  mem_inv psegsUS m -> 0 <= P -> P + 248 <= 2^64 ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x114))) sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (P + 136))
                        s1 s2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   FR (Z_to_bv 64 AddrUS.f_deflateParams) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 P) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                        t3 t4 t5 t6)
                   FR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x104))) fc None m (seg_rom psegsUS)).
Proof.
  intros Q P m FR fc ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    MI P0 P1 K.
  zstep. zstep. zstep. zstep.
  exact K.
Qed.

 
Lemma gsp_10c : forall (Q : machine_state -> Prop) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  mem_inv psegsUS m ->
  evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 s0 s2 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   FR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x120))) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   FR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x114))) fc None m (seg_rom psegsUS)).
Proof.
  intros Q m FR fc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 MI K.
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma gsp_118 : forall (Q : machine_state -> Prop) (P SP LV STG lvc stc : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (rao s0o s1o s2o ra gp tp t0 t1 t2 s0 s1 a0 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  rw_cells psegsUS m (P + 96) [GzStateP.c4 lvc; GzStateP.c4 stc] ->
  rw_cells psegsUS m (SP - 32) [C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
  mem_inv psegsUS m -> 0 <= P -> P + 104 <= SP - 32 -> SP <= 2^64 ->
  (forall m' : mem,
     rw_cells psegsUS m' (P + 96) [C4 (Z_to_bv 64 LV); C4 (Z_to_bv 64 STG)] ->
     munch [(P + 96, P + 104)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR rao (Z_to_bv 64 SP) gp tp t0 t1 t2 s0o s1o (Z_to_bv 64 0) (Z_to_bv 64 P) (Z_to_bv 64 STG)
                           (Z_to_bv 64 LV) a4 a5 a6 a7 s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      FR (ret_pc rao) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR ra (Z_to_bv 64 (SP - 32)) gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 P) (Z_to_bv 64 STG) (Z_to_bv 64 LV)
                        a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   FR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x120))) fc None m (seg_rom psegsUS)).
Proof.
  intros Q P SP LV STG lvc stc m FR fc rao s0o s1o s2o ra gp tp t0 t1 t2 s0 s1 a0 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 t3 t4 t5 t6 C CF MI P0 PB SPB K.
  unfold GzStateP.c4 in C.
  pose proof (munch_refl [(P + 96, P + 104)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. zstep. zstep.
   
  zstep. zstep. zstep. zstep. zstep.
  replace (SP - 32 + 32) with SP by lia.
  zstep. eapply K; [exact C | exact MU | exact WM | exact MI].
Qed.

 
Lemma word_of_signed_sp : forall (a : word) x, bv_signed a = x -> a = Z_to_bv 64 x.
Proof.
  intros a x H. rewrite zb_signed in H. pose proof (bv_unsigned_in_range 64 a) as R. unfold bv_modulus in R.
  change (2 ^ Z.of_N 64) with (2 ^ 64) in R.
  apply bv_eq. rewrite unsigned_lit_wrap.
  destruct (bv_unsigned a <? 2^63); subst x; Z.div_mod_to_equations; lia.
Qed.

 
Lemma gsp_call_err : forall (Q : machine_state -> Prop) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  mem_inv psegsUS m ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x80))) sp gp tp t0 t1 t2 s0 a1 s0 (Z_to_bv 64 0)
                        (Z_to_bv 64 0) a3 a4 a5 a6 a7 a2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   FR (Z_to_bv 64 AddrUS.f_gz_error) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   FR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x68))) fc None m (seg_rom psegsUS)).
Proof.
  intros Q m FR fc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 MI K.
  zstep. zstep. zstep. zstep. zstep. zstep.
  exact K.
Qed.

 
Lemma gsp_cmp78 : forall (Q : machine_state -> Prop) (P LV STG lvc stc : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  rw_cells psegsUS m (P + 96) [GzStateP.c4 lvc] -> rw_cells psegsUS m (P + 100) [GzStateP.c4 stc] ->
  mem_inv psegsUS m -> 0 <= P -> P + 248 <= 2^64 ->
  -2^31 <= LV < 2^31 -> -2^31 <= STG < 2^31 -> -2^31 <= lvc < 2^31 -> -2^31 <= stc < 2^31 ->
  (forall a0' : word, (LV =? lvc) && (STG =? stc) = true ->
     evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 P) (Z_to_bv 64 LV) a0' (Z_to_bv 64 P) (Z_to_bv 64 STG)
                           (Z_to_bv 64 LV) a4 a5 a6 a7 (Z_to_bv 64 STG) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      FR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x9c))) fc None m (seg_rom psegsUS))) ->
  (forall a0' : word, (LV =? lvc) && (STG =? stc) = false ->
     evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 P) (Z_to_bv 64 LV) a0' (Z_to_bv 64 P) (Z_to_bv 64 STG)
                           (Z_to_bv 64 LV) a4 a5 a6 a7 (Z_to_bv 64 STG) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      FR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xb8))) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 P) (Z_to_bv 64 LV) a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 STG)
                        s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   FR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x80))) fc None m (seg_rom psegsUS)).
Proof.
  intros Q P LV STG lvc stc m FR fc ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    CL CS MI P0 P1 RL RS RLC RSC KE KN.
  unfold GzStateP.c4 in *.
   
  zstep. zstep. zstep. zstep. rewrite F_fmt_fp_lib.sx32_lit by lia. zstep.
  destruct (Z.eqb_spec LV lvc) as [EL|EL]; gsp_dec EL.
  2: { apply KN. reflexivity. }
   
  zstep. rewrite F_fmt_fp_lib.sx32_lit by lia. zstep.
  destruct (Z.eqb_spec STG stc) as [ES|ES]; gsp_dec ES.
  - apply KE. reflexivity.
  - apply KN. reflexivity.
Qed.

 
Lemma gsp_ret94 : forall (Q : machine_state -> Prop) (SP : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (rao s0o s1o s2o ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  rw_cells psegsUS m (SP - 32) [C8 s2o; C8 s1o; C8 s0o; C8 rao] -> mem_inv psegsUS m ->
  evt psegsUS Q (MS (mkR rao (Z_to_bv 64 SP) gp tp t0 t1 t2 s0o s1o (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2o s3 s4 s5 s6 s7
                        s8 s9 s10 s11 t3 t4 t5 t6)
                   FR (ret_pc rao) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR ra (Z_to_bv 64 (SP - 32)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                        s11 t3 t4 t5 t6)
                   FR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x9c))) fc None m (seg_rom psegsUS)).
Proof.
  intros Q SP m FR fc rao s0o s1o s2o ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
    t5 t6 C MI K.
  zstep. zstep. zstep. zstep. zstep. zstep.
  replace (SP - 32 + 32) with SP by lia.
  zstep. exact K.
Qed.

 
 
 
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation HK0 := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation DSS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Definition gsp_rest (hk : GH) (lv stg : Z) (g : gzst) : ZIface.SM ZHooksS.zgS (Z * gzst) :=
  if (lv =? gz_level g) && (stg =? gz_strategy g) then ZIface.sret (ZIface.Z_OK, g)
  else
    ZIface.sbind (if gz_skip g =? 0 then ZIface.sret (0, g)
                  else GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g)
      (fun rz => let '(r1, g) := rz in
        if r1 =? -1 then ZIface.sret (gz_err g, g)
        else
          ZIface.sbind (if gz_size g =? 0 then ZIface.sret (0, g)
                        else if gz_avail_in g =? 0 then ZIface.sret (0, GzSetparamsM.params_step g lv stg)
                        else
                          ZIface.sbind (GzWrite_m.gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ZIface.Z_BLOCK)
                            (fun rc => let '(r2, g) := rc in
                               ZIface.sret (r2, if r2 =? -1 then g else GzSetparamsM.params_step g lv stg)))
            (fun rc => let '(r2, g) := rc in
               if r2 =? -1 then ZIface.sret (gz_err g, g)
               else ZIface.sret (ZIface.Z_OK, gz_set_strategy stg (gz_set_level lv g)))).

 
Definition gsp_tail (hk : GH) (lv stg : Z) (g : gzst) : ZIface.SM ZHooksS.zgS (Z * gzst) :=
  ZIface.sbind (if gz_size g =? 0 then ZIface.sret (0, g)
                else if gz_avail_in g =? 0 then ZIface.sret (0, GzSetparamsM.params_step g lv stg)
                else
                  ZIface.sbind (GzWrite_m.gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ZIface.Z_BLOCK)
                    (fun rc => let '(r2, g) := rc in
                       ZIface.sret (r2, if r2 =? -1 then g else GzSetparamsM.params_step g lv stg)))
    (fun rc => let '(r2, g) := rc in
       if r2 =? -1 then ZIface.sret (gz_err g, g)
       else ZIface.sret (ZIface.Z_OK, gz_set_strategy stg (gz_set_level lv g))).

 
Lemma gsp_rest_tail0 : forall (hk : GH) lv stg g,
  (lv =? gz_level g) && (stg =? gz_strategy g) = false -> gz_skip g = 0 ->
  gsp_rest hk lv stg g = gsp_tail hk lv stg g.
Proof.
  intros hk lv stg g NE SK. unfold gsp_rest. rewrite NE, (proj2 (Z.eqb_eq _ _) SK). reflexivity.
Qed.

 
Lemma gsp_rest_zero : forall (hk : GH) lv stg g,
  (lv =? gz_level g) && (stg =? gz_strategy g) = false -> gz_skip g <> 0 ->
  gsp_rest hk lv stg g
  = ZIface.sbind (GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g)
      (fun rz => let '(r1, g2) := rz in if r1 =? -1 then ZIface.sret (gz_err g2, g2) else gsp_tail hk lv stg g2).
Proof.
  intros hk lv stg g NE SK. unfold gsp_rest. rewrite NE, (proj2 (Z.eqb_neq _ _) SK). reflexivity.
Qed.



Lemma gsp_tail_comp : forall (hk : GH) lv stg g s a s1,
  gz_size g <> 0 -> gz_avail_in g <> 0 ->
  GzWrite_m.gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ZIface.Z_BLOCK s = Prog.MRet (a, s1) ->
  gsp_tail hk lv stg g s
  = ZIface.sbind (GzWrite_m.gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ZIface.Z_BLOCK)
      (fun rc => let '(r2, g2) := rc in
                 if r2 =? -1 then ZIface.sret (gz_err g2, g2)
                 else ZIface.sret (ZIface.Z_OK, gz_set_strategy stg (gz_set_level lv (GzSetparamsM.params_step g2 lv stg)))) s.
Proof.
  intros hk lv stg g s [r2 g2] s1 SZ AV E. unfold gsp_tail.
  rewrite (proj2 (Z.eqb_neq _ _) SZ), (proj2 (Z.eqb_neq _ _) AV).
  unfold ZIface.sbind. rewrite E. cbn. destruct (r2 =? -1); reflexivity.
Qed.

Lemma gsp_split : forall (hk : GH) g lv stg,
  negb (gz_mode g =? GZ_WRITE) || (negb (gz_err g =? ZIface.Z_OK) && (gz_again g =? 0)) || negb (gz_direct g =? 0) = false ->
  GzSetparamsM.gzsetparams_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g lv stg
  = ZIface.sbind (GzErrorS.gz_error_h hk g ZIface.Z_OK None) (fun g1 => gsp_rest hk lv stg g1).
Proof. intros hk g lv stg GU. unfold GzSetparamsM.gzsetparams_m. rewrite GU. reflexivity. Qed.

 
Lemma zliftS_run_eq_sp : forall {A} (m m' : GH -> ZIface.SM ZHooksS.zgS A) (d : DSS) (st : PState) Q ms,
  m HK0 (ZHooksS.gs0 d) = m' HK0 (ZHooksS.gs0 d) ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m' d) st Q ms ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m d) st Q ms.
Proof.
  intros A m m' d st Q ms E H. unfold ZHooksS.zliftS in *.
  apply ZcLift.implMD_get_l. apply ZcLift.implMD_get_r in H. cbv beta in *. rewrite E. exact H.
Qed.

 
Lemma zseq_sp : forall {A B} (m1 : GH -> ZIface.SM ZHooksS.zgS A) (m2 : A -> GH -> ZIface.SM ZHooksS.zgS B) (d : DSS)
    a1 t1 s1 e1 l1 a2 gh2 st Q1 Q ms,
  m1 HK0 (ZHooksS.gs0 d) = Prog.MRet (a1, ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l1) ->
  m2 a1 HK0 (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 []) = Prog.MRet (a2, gh2) ->
  ZHooksS.gs_sched32 gh2 = DState.d_sched32 d -> ZHooksS.gs_cfg gh2 = DState.d_cfg d ->
  GzRunFacts.gz_lfr ZHooksD.G0 (m2 a1) ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m1 d) st Q1 ms ->
  (forall d1 st1 ms1, Q1 (a1, d1) st1 ms1 -> DState.d_alloc_n d1 = t1 ->
     DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
     implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (m2 a1) d1) st1 Q ms1) ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) d)
    st Q ms.
Proof.
  intros A B m1 m2 d a1 t1 s1 e1 l1 a2 gh2 st Q1 Q ms E1 E2 S2 C2 LF H1 HC.
  destruct gh2 as [t2 sc2 cf2 s2 e2 l2]. cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg] in S2, C2. subst sc2 cf2.
  apply (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free psegsUS A B ZHooksD.G0 m1 m2 d a1 t1 s1 e1 l1 a2 t2 s2 e2 l2 st Q1 Q
           ms E1); [| exact H1 |].
  - intros l. exact (LF _ _ _ E2 l).
  - intros d1 st1 ms1 HQ HA HS HC' _ _. exact (HC d1 st1 ms1 HQ HA HS HC').
Qed.

 
Lemma gzerr_run_sp : forall g (d : DSS),
  (gz_err g = ZIface.Z_MEM_ERROR -> gz_msg g = GzNoMsg) -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  exists s1 e1 l1,
    GzErrorS.gz_error_h HK0 g ZIface.Z_OK None (ZHooksS.gs0 d)
    = Prog.MRet (gz_error_m g ZIface.Z_OK None None,
                 ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l1)
    /\ SysState.sys_wf s1.
Proof.
  intros g d HA SW.
  destruct (GzErrorRun.gz_error_none_runL ZHooksD.G0 g ZIface.Z_OK (gz_blks g) HA (Permutation_refl _) (ZHooksS.gs0 d) SW)
    as (a & gh' & es & E & L & S & C & EV & T & N & Q & P & SW' & (_ & EA)).
  subst a. destruct gh' as [t1 sc1 cf1 s1 e1 l1].
  cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs0] in S, C, T, SW'. subst sc1 cf1.
  assert (N0 : GzRunS.gz_ntick es = O) by lia.
  unfold GzRunFacts.gz_tick_end in T. rewrite N0 in T. cbn [ZLiftFacts.ticks] in T. subst t1.
  exists s1, e1, l1. split; [exact E | exact SW'].
Qed.

 
Lemma in_blk_in_sp : forall g b s, gz_in g = Some (b, s) -> In b (gz_blks g).
Proof. intros g b s H. unfold gz_blks. rewrite H. cbn [app]. right. right. left. reflexivity. Qed.

 
Lemma gz_error_m_none_fields : forall g e,
  gz_mode (gz_error_m g e None None) = gz_mode g /\ gz_have (gz_error_m g e None None) = gz_have g
  /\ gz_size (gz_error_m g e None None) = gz_size g /\ gz_in (gz_error_m g e None None) = gz_in g
  /\ gz_next_in (gz_error_m g e None None) = gz_next_in g.
Proof.
  intros g e. destruct (GzErrorRun.gz_error_m_errmsg g e None None) as (e' & m' & E & _). rewrite E.
  repeat split; reflexivity.
Qed.

 
Definition rets_sp {A} (P : A -> Prop) (m : ZIface.SM ZHooksS.zgS A) : Prop :=
  forall gh a gh', m gh = Prog.MRet (a, gh') -> P a.

Lemma rets_ret_sp : forall {A} (P : A -> Prop) a, P a -> rets_sp P (ZIface.sret a).
Proof. intros A P a H gh a' gh' E. unfold ZIface.sret in E. injection E as <- _. exact H. Qed.

Lemma rets_bind2_sp : forall {A B} (P1 : A -> Prop) (P : B -> Prop) (m : ZIface.SM ZHooksS.zgS A)
    (k : A -> ZIface.SM ZHooksS.zgS B),
  rets_sp P1 m -> (forall a, P1 a -> rets_sp P (k a)) -> rets_sp P (ZIface.sbind m k).
Proof.
  intros A B P1 P m k H1 H gh b gh' E. unfold ZIface.sbind in E.
  destruct (m gh) as [[a gh1]|bs k'|c|k'] eqn:E1; cbn [Prog.mbind fst snd] in E; try discriminate.
  exact (H a (H1 gh a gh1 E1) gh1 b gh' E).
Qed.

Lemma rets_bind_sp : forall {A B} (P : B -> Prop) (m : ZIface.SM ZHooksS.zgS A) (k : A -> ZIface.SM ZHooksS.zgS B),
  (forall a, rets_sp P (k a)) -> rets_sp P (ZIface.sbind m k).
Proof.
  intros A B P m k H. apply (rets_bind2_sp (fun _ => True)); [intros gh a gh' _; exact I | intros a _; exact (H a)].
Qed.

Lemma rets_if_sp : forall {A} (P : A -> Prop) (c : bool) (m1 m2 : ZIface.SM ZHooksS.zgS A),
  rets_sp P m1 -> rets_sp P m2 -> rets_sp P (if c then m1 else m2).
Proof. intros A P c m1 m2 H1 H2. destruct c; assumption. Qed.

#[local] Ltac rets_step leaf :=
  cbv beta iota zeta;
  first [ apply rets_ret_sp; first [left; reflexivity | right; reflexivity]
        | leaf
        | apply rets_bind_sp; intros ?
        | apply rets_if_sp
        | match goal with |- rets_sp _ (match ?x with _ => _ end) => destruct x end ].

Lemma gz_comp_tail_r01 : forall (hk : GH) g ext flush,
  rets_sp (fun r => fst (fst r) = 0 \/ fst (fst r) = -1)
    (GzWrite_m.gz_comp_tail hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ext flush).
Proof. intros hk g ext flush. unfold GzWrite_m.gz_comp_tail. repeat rets_step fail. Qed.

Lemma gz_comp_x_r01 : forall (hk : GH) g ext flush,
  rets_sp (fun r => fst (fst r) = 0 \/ fst (fst r) = -1)
    (GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ext flush).
Proof.
  intros hk g ext flush. unfold GzWrite_m.gz_comp_x.
  repeat rets_step ltac:(apply gz_comp_tail_r01).
Qed.

Lemma gz_comp_m_r01 : forall (hk : GH) g flush,
  rets_sp (fun r => fst r = 0 \/ fst r = -1) (GzWrite_m.gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g flush).
Proof.
  intros hk g flush. unfold GzWrite_m.gz_comp_m.
  apply (rets_bind2_sp (fun r => fst (fst r) = 0 \/ fst (fst r) = -1)); [apply gz_comp_x_r01 |].
  intros [[r g'] ext'] Hr. cbv beta iota. apply rets_ret_sp. exact Hr.
Qed.

Lemma zero_loop_r01 : forall (hk : GH) fuel first g,
  rets_sp (fun r => fst r = 0 \/ fst r = -1)
    (GzWrite_m.zero_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m fuel first g).
Proof.
  intros hk fuel. induction fuel as [|f IH]; intros first g; cbn [GzWrite_m.zero_loop].
  - apply rets_ret_sp. left. reflexivity.
  - repeat rets_step ltac:(apply IH).
Qed.

Lemma gz_zero_m_r01 : forall (hk : GH) g,
  rets_sp (fun r => fst r = 0 \/ fst r = -1) (GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g).
Proof. intros hk g. unfold GzWrite_m.gz_zero_m. repeat rets_step ltac:(apply zero_loop_r01). Qed.



Lemma rets_weaken_sp : forall {A} (P Q : A -> Prop) (m : ZIface.SM ZHooksS.zgS A), rets_sp P m ->
  (forall a, P a -> Q a) -> rets_sp Q m.
Proof. intros A P Q m H W gh a gh' E. exact (W a (H gh a gh' E)). Qed.

 
Lemma defl_step_dr : forall g ext flush, gz_direct (fst (fst (fst (GzWrite_m.defl_step g ext flush)))) = gz_direct g.
Proof.
  intros g ext flush. unfold GzWrite_m.defl_step.
  destruct (gz_strm g); [reflexivity | | reflexivity].
  match goal with |- context [DeflateGz.deflate_gm ?a ?b ?c ?d] => destruct (DeflateGz.deflate_gm a b c d) end.
  reflexivity.
Qed.

Lemma reset_strm_dr : forall g, gz_direct (GzWrite_m.reset_strm g) = gz_direct g.
Proof.
  intros g. unfold GzWrite_m.reset_strm.
  destruct (gz_strm g); [reflexivity | | reflexivity].
  match goal with |- context [Api14.deflateReset14_m ?a ?b] => destruct (Api14.deflateReset14_m a b) end.
  reflexivity.
Qed.

Lemma params_step_dr : forall g lv st, gz_direct (GzSetparamsM.params_step g lv st) = gz_direct g.
Proof.
  intros g lv st. unfold GzSetparamsM.params_step.
  destruct (gz_strm g); [reflexivity | | reflexivity].
  match goal with |- context [DeflateGz.deflateParams_pm ?a ?b ?c ?d ?e] => destruct (DeflateGz.deflateParams_pm a b c d e) end.
  reflexivity.
Qed.

 
Lemma gz_error_h_dr : forall (hk : GH) g e msg,
  rets_sp (fun g' => gz_direct g' = gz_direct g) (GzErrorS.gz_error_h hk g e msg).
Proof.
  intros hk g e msg. unfold GzErrorS.gz_error_h.
  apply rets_bind_sp; intros _.
  destruct msg as [s|].
  - destruct (e =? ZIface.Z_MEM_ERROR).
    + apply rets_ret_sp. destruct (GzErrorRun.gz_error_m_errmsg g e (Some s) None) as (e' & m' & E & _). rewrite E. reflexivity.
    + apply rets_bind_sp; intros r. apply rets_ret_sp.
      destruct (GzErrorRun.gz_error_m_errmsg g e (Some s) (option_map fst r)) as (e' & m' & E & _). rewrite E. reflexivity.
  - apply rets_ret_sp. destruct (GzErrorRun.gz_error_m_errmsg g e None None) as (e' & m' & E & _). rewrite E. reflexivity.
Qed.

Section DirectKeep.
  Variable hk : GH.
  Variable gzerr_m : gzst -> Z -> option (list Z) -> ZIface.SM ZHooksS.zgS gzst.
  Variable strerror_m : Z -> list Z.
  Hypothesis GE : forall g e msg, rets_sp (fun g' => gz_direct g' = gz_direct g) (gzerr_m g e msg).

  Lemma gzerr_then_dr : forall {B} (x : gzst) (e : Z) (msg : option (list Z)) (H : Z) (f : gzst -> B) (Q : B -> Prop),
    gz_direct x = H -> (forall g1, gz_direct g1 = H -> Q (f g1)) ->
    rets_sp Q (ZIface.sbind (gzerr_m x e msg) (fun g1 => ZIface.sret (f g1))).
  Proof using GE.
    intros B x e msg H f Q Hx HQ. apply (rets_bind2_sp (fun g1 => gz_direct g1 = gz_direct x)); [apply GE|].
    intros g1 H1. apply rets_ret_sp. apply HQ. rewrite H1. exact Hx.
  Qed.

  Lemma write0_dr : forall g bs, rets_sp (fun rg => gz_direct (snd rg) = gz_direct g) (GzWrite_m.write0 hk g bs).
  Proof using.
    intros g bs. unfold GzWrite_m.write0.
    apply rets_bind_sp; intros _. apply rets_bind_sp; intros r. apply rets_ret_sp. reflexivity.
  Qed.

  Lemma wr_direct_dr : forall fuel g ext,
    rets_sp (fun r => gz_direct (snd (fst r)) = gz_direct g) (GzWrite_m.wr_direct hk fuel g ext).
  Proof using.
    induction fuel as [|f IH]; intros g ext; cbn [GzWrite_m.wr_direct].
    - apply rets_ret_sp. reflexivity.
    - destruct (gz_avail_in g =? 0); [apply rets_ret_sp; reflexivity|].
      apply (rets_bind2_sp (fun rg => gz_direct (snd rg) = gz_direct g)); [apply write0_dr|].
      intros [r g1] H1. cbn [snd] in H1. cbv beta iota.
      destruct (r <? 0); [apply rets_ret_sp; exact H1|].
      unfold GzWrite_m.in_adv. cbv beta iota zeta.
      apply (rets_weaken_sp _ _ _ (IH _ _)). intros a Ha. rewrite Ha. exact H1.
  Qed.

  Lemma wr_out_dr : forall fuel g, rets_sp (fun r => gz_direct (snd r) = gz_direct g) (GzWrite_m.wr_out hk fuel g).
  Proof using.
    induction fuel as [|f IH]; intros g; cbn [GzWrite_m.wr_out].
    - apply rets_ret_sp. reflexivity.
    - cbv zeta. destruct (gz_next g <? GzWrite_m.ptr_off (gz_next_out g)); [|apply rets_ret_sp; reflexivity].
      apply (rets_bind2_sp (fun rg => gz_direct (snd rg) = gz_direct g)); [apply write0_dr|].
      intros [r g1] H1. cbn [snd] in H1. cbv beta iota.
      destruct (r <? 0); [apply rets_ret_sp; exact H1|].
      apply (rets_weaken_sp _ _ _ (IH _)). intros a Ha. rewrite Ha. exact H1.
  Qed.

  Lemma dloop_dr : forall fuel g ext flush ret,
    rets_sp (fun r => gz_direct (snd (fst r)) = gz_direct g) (GzWrite_m.dloop hk fuel g ext flush ret).
  Proof using.
    induction fuel as [|f IH]; intros g ext flush ret; cbn [GzWrite_m.dloop].
    - apply rets_ret_sp. reflexivity.
    - cbv zeta.
      apply (rets_bind2_sp (fun og => gz_direct (snd og) = gz_direct g)).
      { apply rets_if_sp; [apply wr_out_dr | apply rets_ret_sp; reflexivity]. }
      intros [ok g1] H1. cbn [snd] in H1. cbv beta iota.
      destruct (negb ok); [apply rets_ret_sp; exact H1|].
      match goal with |- context [GzWrite_m.defl_step ?x ext flush] =>
        assert (H2 : gz_direct x = gz_direct g) by (destruct (gz_avail_out g1 =? 0); exact H1);
        pose proof (defl_step_dr x ext flush) as H3;
        destruct (GzWrite_m.defl_step x ext flush) as [[[g3 ext3] rc] made] end.
      cbn [fst] in H3. cbv beta iota.
      destruct (rc =? GzWrite_m.ZW_STREAM_ERROR); [apply rets_ret_sp; exact (eq_trans H3 H2)|].
      destruct (made =? 0); [apply rets_ret_sp; exact (eq_trans H3 H2)|].
      apply (rets_weaken_sp _ _ _ (IH _ _ _ _)). intros a Ha. rewrite Ha. exact (eq_trans H3 H2).
  Qed.

  Lemma gz_init_dr : forall g, rets_sp (fun rg => gz_direct (snd rg) = gz_direct g) (GzWrite_m.gz_init_m hk gzerr_m g).
  Proof using GE.
    intros g. unfold GzWrite_m.gz_init_m. cbv zeta.
    apply rets_bind_sp; intros ri. cbv beta. destruct ri as [[bi fi]|].
    2: { apply (gzerr_then_dr g _ _ (gz_direct g) (fun g1 => (-1, g1))); [reflexivity | intros g1 H1; exact H1]. }
    destruct (negb (gz_direct g =? 0)); [apply rets_ret_sp; reflexivity|].
    apply rets_bind_sp; intros ro. cbv beta. destruct ro as [[bo fo]|].
    2: { apply rets_bind_sp; intros _.
         apply (gzerr_then_dr g _ _ (gz_direct g) (fun g1 => (-1, g1))); [reflexivity | intros g1 H1; exact H1]. }
    apply rets_bind_sp; intros [od zr]. cbv beta iota. destruct od as [ds|].
    - destruct (ZIface.zr_rc zr =? ZIface.Z_OK); [apply rets_ret_sp; reflexivity|].
      apply rets_bind_sp; intros _. apply rets_bind_sp; intros _.
      apply (gzerr_then_dr g _ _ (gz_direct g) (fun g1 => (-1, g1))); [reflexivity | intros g1 H1; exact H1].
    - apply rets_bind_sp; intros _. apply rets_bind_sp; intros _.
      apply (gzerr_then_dr g _ _ (gz_direct g) (fun g1 => (-1, g1))); [reflexivity | intros g1 H1; exact H1].
  Qed.

  Lemma gz_comp_tail_dr : forall g ext flush,
    rets_sp (fun r => gz_direct (snd (fst r)) = gz_direct g) (GzWrite_m.gz_comp_tail hk gzerr_m strerror_m g ext flush).
  Proof using GE.
    intros g ext flush. unfold GzWrite_m.gz_comp_tail.
    destruct (negb (gz_reset g =? 0) && (gz_avail_in g =? 0) && (flush =? GzWrite_m.ZW_NO_FLUSH)); [apply rets_ret_sp; reflexivity|].
    cbv zeta.
    match goal with |- rets_sp _ (ZIface.sbind (GzWrite_m.dloop hk _ ?x ext flush ZIface.Z_OK) _) =>
      assert (H0 : gz_direct x = gz_direct g) by (destruct (gz_reset g =? 0); [reflexivity | exact (reset_strm_dr g)]);
      apply (rets_bind2_sp (fun cg => gz_direct (snd (fst cg)) = gz_direct x)); [apply dloop_dr|] end.
    intros [[co g1] ext1] H1. cbn [fst snd] in H1. cbv beta iota.
    destruct co as [|ret|].
    - apply rets_ret_sp. cbn [fst snd]. destruct (flush =? GzWrite_m.ZW_FINISH); exact (eq_trans H1 H0).
    - apply rets_bind_sp; intros e. cbv beta.
      match goal with |- rets_sp _ (ZIface.sbind (gzerr_m ?x _ _) _) =>
        apply (gzerr_then_dr x _ _ (gz_direct g) (fun g4 => (-1, g4, ext1)));
          [destruct (e =? GzWrite_m.EAGAIN_W); destruct (flush =? GzWrite_m.ZW_FINISH); try destruct (ret =? GzWrite_m.ZW_STREAM_END);
           exact (eq_trans H1 H0) | intros g4 H4; exact H4] end.
    - apply (gzerr_then_dr g1 _ _ (gz_direct g) (fun g4 => (-1, g4, ext1))); [exact (eq_trans H1 H0) | intros g4 H4; exact H4].
  Qed.

  Lemma gz_comp_x_dr : forall g ext flush,
    rets_sp (fun r => gz_direct (snd (fst r)) = gz_direct g) (GzWrite_m.gz_comp_x hk gzerr_m strerror_m g ext flush).
  Proof using GE.
    intros g ext flush. unfold GzWrite_m.gz_comp_x.
    apply (rets_bind2_sp (fun rg => gz_direct (snd rg) = gz_direct g)).
    { apply rets_if_sp; [apply gz_init_dr | apply rets_ret_sp; reflexivity]. }
    intros [r0 g1] H1. cbn [snd] in H1. cbv beta iota.
    destruct (r0 =? -1); [apply rets_ret_sp; exact H1|].
    destruct (negb (gz_direct g1 =? 0)).
    - apply (rets_bind2_sp (fun og => gz_direct (snd (fst og)) = gz_direct g1)); [apply wr_direct_dr|].
      intros [[ok g2] ext2] H2. cbn [fst snd] in H2. cbv beta iota.
      destruct ok; [apply rets_ret_sp; exact (eq_trans H2 H1)|].
      unfold GzWrite_m.werr.
      apply (rets_bind2_sp (fun g3 => gz_direct g3 = gz_direct g)).
      + apply rets_bind_sp; intros e.
        apply (rets_weaken_sp _ _ _ (GE _ _ _)). intros g3 H3. rewrite H3.
        destruct (e =? GzWrite_m.EAGAIN_W); exact (eq_trans H2 H1).
      + intros g3 H3. apply rets_ret_sp. exact H3.
    - destruct (gz_finish g1 =? 0).
      + apply (rets_weaken_sp _ _ _ (gz_comp_tail_dr _ _ _)). intros a Ha. exact (eq_trans Ha H1).
      + cbv zeta.
        match goal with |- rets_sp _ (if ?c then _ else _) => destruct c end.
        * apply (rets_weaken_sp _ _ _ (gz_comp_tail_dr _ _ _)). intros a Ha. exact (eq_trans Ha H1).
        * match goal with |- rets_sp _ (ZIface.sbind (GzWrite_m.gz_comp_tail hk gzerr_m strerror_m ?x _ _) _) =>
            apply (rets_bind2_sp (fun rf => gz_direct (snd (fst rf)) = gz_direct x)); [apply gz_comp_tail_dr|] end.
          intros [[r1 g2] e2] H2. cbn [fst snd] in H2. cbv beta iota.
          destruct (r1 =? -1).
          -- apply rets_ret_sp. exact (eq_trans H2 H1).
          -- apply (rets_weaken_sp _ _ _ (gz_comp_tail_dr _ _ _)). intros a Ha. exact (eq_trans Ha (eq_trans H2 H1)).
  Qed.

  Lemma gz_comp_m_dr : forall g flush,
    rets_sp (fun r => gz_direct (snd r) = gz_direct g) (GzWrite_m.gz_comp_m hk gzerr_m strerror_m g flush).
  Proof using GE.
    intros g flush. unfold GzWrite_m.gz_comp_m.
    apply (rets_bind2_sp (fun r => gz_direct (snd (fst r)) = gz_direct g)); [apply gz_comp_x_dr|].
    intros [[r g1] e1] H1. apply rets_ret_sp. exact H1.
  Qed.

  Lemma zero_loop_dr : forall fuel first g,
    rets_sp (fun r => gz_direct (snd r) = gz_direct g) (GzWrite_m.zero_loop hk gzerr_m strerror_m fuel first g).
  Proof using GE.
    induction fuel as [|f IH]; intros first g; cbn [GzWrite_m.zero_loop].
    - apply rets_ret_sp. reflexivity.
    - cbv zeta.
      apply (rets_bind2_sp (fun rg => gz_direct (snd rg) = gz_direct g)).
      { apply (rets_weaken_sp _ _ _ (gz_comp_m_dr _ _)). intros a Ha. rewrite Ha. destruct first; reflexivity. }
      intros [r g1] H1. cbn [snd] in H1. cbv beta iota.
      destruct (r =? -1); [apply rets_ret_sp; exact H1|].
      match goal with |- rets_sp _ (if ?c then _ else _) => destruct c end; [apply rets_ret_sp; exact H1|].
      apply (rets_weaken_sp _ _ _ (IH _ _)). intros a Ha. exact (eq_trans Ha H1).
  Qed.

  Lemma gz_zero_m_dr : forall g,
    rets_sp (fun r => gz_direct (snd r) = gz_direct g) (GzWrite_m.gz_zero_m hk gzerr_m strerror_m g).
  Proof using GE.
    intros g. unfold GzWrite_m.gz_zero_m.
    apply (rets_bind2_sp (fun rg => gz_direct (snd rg) = gz_direct g)).
    { apply rets_if_sp; [apply gz_init_dr | apply rets_ret_sp; reflexivity]. }
    intros [r0 g1] H1. cbn [snd] in H1. cbv beta iota.
    destruct (r0 =? -1); [apply rets_ret_sp; exact H1|].
    apply (rets_bind2_sp (fun rg => gz_direct (snd rg) = gz_direct g1)).
    { apply rets_if_sp; [apply rets_ret_sp; reflexivity | apply gz_comp_m_dr]. }
    intros [r1 g2] H2. cbn [snd] in H2. cbv beta iota.
    destruct (r1 =? -1); [apply rets_ret_sp; exact (eq_trans H2 H1)|].
    apply (rets_weaken_sp _ _ _ (zero_loop_dr _ _ _)). intros a Ha. exact (eq_trans Ha (eq_trans H2 H1)).
  Qed.
End DirectKeep.

 
Lemma gsp_rest_lfr : GzWriteRun.gz_write_lfr_stmt -> forall lv stg g, GzRunFacts.gz_lfr ZHooksD.G0 (fun hk => gsp_rest hk lv stg g).
Proof.
  intros WL lv stg g. unfold gsp_rest.
  apply GzRunFacts.gz_lfr_if; [apply GzRunFacts.gz_lfr_ret |].
  apply GzRunFacts.gz_lfr_bind.
  { apply GzRunFacts.gz_lfr_if; [apply GzRunFacts.gz_lfr_ret | exact (proj1 (proj2 (proj2 (WL ZHooksD.G0 g 0 0 [] 0))))]. }
  intros [r1 g2]. cbv beta iota.
  apply GzRunFacts.gz_lfr_if; [apply GzRunFacts.gz_lfr_ret |].
  apply GzRunFacts.gz_lfr_bind.
  { apply GzRunFacts.gz_lfr_if; [apply GzRunFacts.gz_lfr_ret |].
    apply GzRunFacts.gz_lfr_if; [apply GzRunFacts.gz_lfr_ret |].
    apply GzRunFacts.gz_lfr_bind; [exact (proj1 (proj2 (WL ZHooksD.G0 g2 ZIface.Z_BLOCK 0 [] 0))) |].
    intros [r2 g3]. cbv beta iota. apply GzRunFacts.gz_lfr_ret. }
  intros [r2 g3]. cbv beta iota. apply GzRunFacts.gz_lfr_if; apply GzRunFacts.gz_lfr_ret.
Qed.

 
Lemma gsp_tail_lfr : GzWriteRun.gz_write_lfr_stmt -> forall lv stg g, GzRunFacts.gz_lfr ZHooksD.G0 (fun hk => gsp_tail hk lv stg g).
Proof.
  intros WL lv stg g2. unfold gsp_tail.
  apply GzRunFacts.gz_lfr_bind.
  { apply GzRunFacts.gz_lfr_if; [apply GzRunFacts.gz_lfr_ret |].
    apply GzRunFacts.gz_lfr_if; [apply GzRunFacts.gz_lfr_ret |].
    apply GzRunFacts.gz_lfr_bind; [exact (proj1 (proj2 (WL ZHooksD.G0 g2 ZIface.Z_BLOCK 0 [] 0))) |].
    intros [r2 g3]. cbv beta iota. apply GzRunFacts.gz_lfr_ret. }
  intros [r2 g3]. cbv beta iota. apply GzRunFacts.gz_lfr_if; apply GzRunFacts.gz_lfr_ret.
Qed.

Lemma gsp_zk_lfr : GzWriteRun.gz_write_lfr_stmt -> forall lv stg (rz : Z * gzst),
  GzRunFacts.gz_lfr ZHooksD.G0 (fun hk => let '(r1, g2) := rz in
                                  if r1 =? -1 then ZIface.sret (gz_err g2, g2) else gsp_tail hk lv stg g2).
Proof.
  intros WL lv stg [r1 g2]. cbv beta iota.
  apply GzRunFacts.gz_lfr_if; [apply GzRunFacts.gz_lfr_ret | exact (gsp_tail_lfr WL lv stg g2)].
Qed.

 
Lemma rw_cells_split_sp : forall m A l1 l2, rw_cells psegsUS m A (l1 ++ l2) ->
  rw_cells psegsUS m A l1 /\ rw_cells psegsUS m (A + Z.of_nat (cells_size l1)) l2.
Proof.
  intros m A l1 l2 [[W B] R].
  apply cells_wf_app in W as [W1 W2]. rewrite cells_bytes_app in B. apply bytes_at_app in B as [B1 B2].
  rewrite (cells_bytes_length l1 W1) in B2. rewrite cells_size_app in R.
  split; (split; [split; assumption |]); (eapply wr_at_sub; [exact R | lia | lia]).
Qed.

Lemma rw_cells_app_sp : forall m A l1 l2, rw_cells psegsUS m A l1 -> rw_cells psegsUS m (A + Z.of_nat (cells_size l1)) l2 ->
  rw_cells psegsUS m A (l1 ++ l2).
Proof.
  intros m A l1 l2 [[W1 B1] R1] [[W2 B2] R2].
  split; [split|].
  - apply cells_wf_app. split; assumption.
  - rewrite cells_bytes_app. apply bytes_at_app. split; [exact B1|]. rewrite (cells_bytes_length l1 W1). exact B2.
  - rewrite cells_size_app. destruct R1 as (Ra & Rb & Rc). destruct R2 as (Sa & Sb & Sc).
    split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z.lt_ge_cases i (Z.of_nat (cells_size l1))) as [L|G].
    + apply Rc. lia.
    + replace (A + i) with (A + Z.of_nat (cells_size l1) + (i - Z.of_nat (cells_size l1))) by lia. apply Sc. lia.
Qed.

 
Lemma gzrep_lvst_agree_sp : forall (m m' : mem) L p g lv st,
  GzStateP.gzrep psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m L p g -> gz_s32 lv -> gz_s32 st ->
  (forall a, GzStateP.gzfp L p g a -> ~ (p + 96 <= a < p + 104) -> m' (wa a) = m (wa a)) ->
  rw_cells psegsUS m' (p + 96) [GzStateP.c4 lv; GzStateP.c4 st] ->
  GzStateP.gzrep psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m' L p (gz_set_strategy st (gz_set_level lv g)).
Proof.
  intros m m' L p g lv st (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 &
                           zr1 & zr2 & Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap) Hv Hst Ha C.
  pose proof (rw_cells_bound psegsUS _ _ _ Hc) as [B0 B1].
  cbn [GzStateP.gz_cells cells_size csize GzStateP.c4 GzStateP.c8] in B1.
  assert (EB : forall b0, In b0 (GzStateP.gz_owned g) -> In b0 (gz_blks g)).
  { intros b0 H0. change (gz_blks g) with (gz_self g :: GzStateP.gz_owned g). right. exact H0. }
  assert (AW : forall b0 k a, In b0 (GzStateP.gz_owned g) -> L b0 = Some k ->
               blk_addr k <= a < blk_addr k + blk_size k -> m' (wa a) = m (wa a)).
  { intros b0 k a H0 Hk Hr2. destruct (Hap b0 k H0 Hk) as [A1|A1]; (apply Ha; [| lia]); right; exists b0, k.
    all: split; [exact (EB b0 H0)|]; split; [exact (GzStateP.owned_not_self L g p b0 Hap Hs H0)|];
         split; [exact Hk | exact Hr2]. }
  exists pa, ma, ia, oa, nx, st0, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
  split; [exact Hs|]. split.
  { unfold GzStateP.gz_cells in Hc |- *.
    apply (rw_cells_split_sp m p [_; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _] _) in Hc as [Hpre Hrest2].
    apply (rw_cells_split_sp m _ [_; _] _) in Hrest2 as [_ Hpost].
    apply (rw_cells_app_sp m' p [_; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _] (_ :: _ :: _)).
    - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsCFrame.rw_cells_agree_pw m m' p _ Hpre). intros a Hr2.
      cbn [cells_size csize GzStateP.c4 GzStateP.c8] in Hr2. apply Ha; [left | ]; lia.
    - apply (rw_cells_app_sp m' _ [_; _] _); [exact C |].
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsCFrame.rw_cells_agree_pw m m' _ _ Hpost). intros a Hr2.
      cbn [cells_size csize GzStateP.c4 GzStateP.c8 Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hr2 |- *.
      cbn [cells_size csize GzStateP.c4 GzStateP.c8 Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in B1.
      apply Ha; [left | ]; lia. }
  do 4 (split; [assumption|]). split.
  { revert Hr Hv Hst. unfold gz_ranges. cbn -[gz_u32 gz_s32 gz_s64]. tauto. }
  split.
  { change (GzStateP.gzrest psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m' L p g pa ma ia oa).
    destruct Hrest as (Hpb & Hpc & Hmsg & Hbuf & Hstr).
    split; [exact Hpb|].
    split.
    { destruct Hpb as (k & Hk & HA & Hn). apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsCFrame.rw_cells_agree_pw m m' pa _ Hpc). intros a Hr2.
      apply (AW _ k a (GzStateP.in_owned_path g) Hk). cbn [cells_size csize] in Hr2. lia. }
    split.
    { unfold GzStateP.msg_ok in *. destruct (gz_msg g) as [|b s] eqn:Em; [exact Hmsg|].
      destruct Hmsg as (He & (k & Hk & HA & Hn) & Hc2). split; [exact He|].
      split; [exists k; auto|].
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsCFrame.rw_cells_agree_pw m m' ma _ Hc2). intros a Hr2.
      apply (AW b k a (GzStateP.in_owned_msg g b s Em) Hk). cbn [cells_size csize] in Hr2. lia. }
    split.
    { intros Hb2. destruct (Hbuf Hb2) as [Hi Ho]. split.
      - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsCFrame.buf_ok_agree_pw m m' L L _ _ _ _ Hi); [intros; reflexivity |].
        intros b0 s0 k a E Hk Hr2. exact (AW b0 k a (GzStateP.in_owned_in g b0 s0 E) Hk Hr2).
      - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsCFrame.buf_ok_agree_pw m m' L L _ _ _ _ Ho); [intros; reflexivity |].
        intros b0 s0 k a E Hk Hr2. exact (AW b0 k a (GzStateP.in_owned_out g b0 s0 E) Hk Hr2). }
    { unfold GzStateP.gz_strm_ok in *. destruct (gz_strm g) as [|z ds|z st1] eqn:Es; [exact I| |].
      - destruct Hstr as [Hd Hk0]. split; [|exact Hk0].
        apply (GzReadFrameU.gz_defrepC_agree m m' L L (p + 136) z ds Hd); [intros; reflexivity |].
        intros a [Hz|(b0 & k & Hb0 & Hk2 & Hr2)].
        + apply Ha; [left | ]; lia.
        + assert (Ho : In b0 (GzStateP.gz_owned g)) by (apply GzStateP.in_owned_strm; rewrite Es; exact Hb0).
          exact (AW b0 k a Ho Hk2 Hr2).
      - apply (GzReadFrameU.gz_infrepC_agree m m' L L (p + 136) z st1 Hstr); [intros; reflexivity |].
        intros a [Hz|(b0 & k & Hb0 & Hk2 & Hr2)].
        + apply Ha; [left | ]; lia.
        + assert (Ho : In b0 (GzStateP.gz_owned g)) by (apply GzStateP.in_owned_strm; rewrite Es; exact Hb0).
          exact (AW b0 k a Ho Hk2 Hr2). } }
  split; [exact Hb|]. split; [exact Hm|]. exact Hap.
Qed.

 
Lemma gzrep_set_lvst_sp : forall m L p g lv st,
  GzStateP.gzrep psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m L p g -> gz_s32 lv -> gz_s32 st ->
  GzStateP.gzrep psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
    (write_to_mem (write_to_mem m (wa (p + 96)) (cbytes (GzStateP.c4 lv))) (wa (p + 100)) (cbytes (GzStateP.c4 st)))
    L p (gz_set_strategy st (gz_set_level lv g)).
Proof.
  intros m L p g lv st (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                        Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap) Hv Hst.
  pose proof (rw_cells_bound psegsUS _ _ _ Hc) as [B0 B1].
  cbn [GzStateP.gz_cells cells_size csize GzStateP.c4 GzStateP.c8] in B1.
  exists pa, ma, ia, oa, nx, st0, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
  split; [exact Hs|]. split.
  { pose proof (rw_cells_write psegsUS m p _ 96 (GzStateP.c4 (gz_level g)) (GzStateP.c4 lv) Hc eq_refl eq_refl I) as H1.
    exact (rw_cells_write psegsUS _ p _ 100 (GzStateP.c4 (gz_strategy g)) (GzStateP.c4 st) H1 eq_refl eq_refl I). }
  do 4 (split; [assumption|]). split.
  { revert Hr Hv Hst. unfold gz_ranges. cbn -[gz_u32 gz_s32 gz_s64]. tauto. }
  split.
  { refine (GzStateP.gzrest_frame psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC _ L p g pa ma ia oa (p + 100)
              (cbytes (GzStateP.c4 st)) GzReadFrameHU.grfh_def_frame_ok GzReadFrameHU.grfh_inf_frame_ok
              (GzStateP.gzrest_frame psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m L p g pa ma ia oa (p + 96)
                 (cbytes (GzStateP.c4 lv)) GzReadFrameHU.grfh_def_frame_ok GzReadFrameHU.grfh_inf_frame_ok Hrest Hap
                 _ _ _ _ _) Hap _ _ _ _ _);
      rewrite ?cbytes_length by exact I; cbn [csize GzStateP.c4]; try unfold GzStateP.gz_zs_free; lia. }
  split; [exact Hb|]. split; [exact Hm|]. exact Hap.
Qed.



Section RestRun.
  Hypothesis ZRF : GzWriteRun.gz_zero_run_fine_stmt.
  Hypothesis CRB : GzWriteRun.gz_comp_run_bufs_stmt.

  #[local] Ltac tail_tac g g2 kk lv st W2 P2 S2 :=
    let XB2 := fresh "XB2" in pose proof W2 as (_ & _ & XB2 & _);
    destruct (gz_size g2 =? 0) eqn:SZ;
    [ eapply (GzWriteRunPf.gz_runL_bindN 0 0 0 0) with (R1 := fun a k' => a = (0, g2) /\ k' = kk);
        [lia | lia | lia | apply GzRunFacts.gz_runL_ret; [lia | lia | split; reflexivity] |];
      intros ? ? (-> & ->); cbv beta iota; replace (0 =? -1) with false by reflexivity;
      apply GzRunFacts.gz_runL_ret; [lia | lia | split; [exact P2 | exact S2]]
    | destruct (gz_avail_in g2 =? 0) eqn:AV;
      [ eapply (GzWriteRunPf.gz_runL_bindN 0 0 0 0)
          with (R1 := fun a k' => a = (0, GzSetparamsM.params_step g2 lv st) /\ k' = kk);
          [lia | lia | lia | apply GzRunFacts.gz_runL_ret; [lia | lia | split; reflexivity] |];
        intros ? ? (-> & ->); cbv beta iota; replace (0 =? -1) with false by reflexivity;
        apply GzRunFacts.gz_runL_ret; [lia | lia |];
        let PB := fresh "PB" in let PS := fresh "PS" in
        destruct (GzSetparamsRunPf.params_step_blks g2 lv st (fun z ds E => proj1 (XB2 z ds E))) as [PB PS];
        split; cbn [snd];
        [ match goal with |- Permutation (gz_blks ?y) _ =>
            change (gz_blks y) with (gz_blks (GzSetparamsM.params_step g2 lv st)) end;
          rewrite PB; exact P2
        | match goal with |- gz_self ?y = _ =>
            change (gz_self y) with (gz_self (GzSetparamsM.params_step g2 lv st)) end;
          rewrite PS; exact S2 ]
      | eapply (GzWriteRunPf.gz_runL_bindN 1 1 0 0)
          with (R1 := fun a k' => Permutation (gz_blks (snd a)) k' /\ gz_self (snd a) = gz_self g);
          [lia | lia | lia | |];
        [ eapply (GzWriteRunPf.gz_runL_bindN 1 1 0 0); [lia | lia | lia | |];
          [ eapply GzSetparamsRunPf.runL_perm; [exact P2 | |
              apply CRB; [exact W2 | exact GzSetparamsRunPf.ZB5 | apply Z.eqb_neq; exact SZ]];
            intros ? ? ? Pk (Wa & Pa & Sa); split; [exact Wa | split; [eapply Permutation_trans; [exact Pa | exact Pk] | exact Sa]]
          | let r2 := fresh "r2" in let g3 := fresh "g3" in let k3 := fresh "k3" in
            let W3 := fresh "W3" in let P3 := fresh "P3" in let S3 := fresh "S3" in
            intros [r2 g3] k3 (W3 & P3 & S3 & _); cbn [snd] in W3, P3, S3; cbv beta iota;
            apply GzRunFacts.gz_runL_ret; [lia | lia |];
            let XB3 := fresh "XB3" in pose proof W3 as (_ & _ & XB3 & _);
            destruct (r2 =? -1); cbn [snd];
            [ split; [exact P3 | rewrite S3; exact S2]
            | let PB := fresh "PB" in let PS := fresh "PS" in
              destruct (GzSetparamsRunPf.params_step_blks g3 lv st (fun z ds E => proj1 (XB3 z ds E))) as [PB PS];
              split; [rewrite PB; exact P3 | rewrite PS, S3; exact S2] ] ]
        | let r2 := fresh "r2" in let g4 := fresh "g4" in let k4 := fresh "k4" in
          let P4 := fresh "P4" in let S4 := fresh "S4" in
          intros [r2 g4] k4 (P4 & S4); cbn [snd] in P4, S4; cbv beta iota;
          destruct (r2 =? -1); apply GzRunFacts.gz_runL_ret; [lia | lia | split; [exact P4 | exact S4]
                                                             | lia | lia | split; [exact P4 | exact S4]] ] ] ].

  Lemma gsp_rest_runL : forall g1 lv st, GzWriteRun.gz_wokw g1 ->
    GzRunFacts.gz_runL 9 9 ZHooksD.G0 (fun hk => gsp_rest hk lv st g1) (gz_blks g1)
      (fun r k => Permutation (gz_blks (snd r)) k /\ gz_self (snd r) = gz_self g1).
  Proof using ZRF CRB.
    intros g1 lv st W1. unfold gsp_rest.
    pose proof (Permutation_refl (gz_blks g1)) as P1.
    assert (S1 : gz_self g1 = gz_self g1) by reflexivity.
    destruct ((lv =? gz_level g1) && (st =? gz_strategy g1)).
    { apply GzRunFacts.gz_runL_ret; [lia | lia | split; [exact P1 | exact S1]]. }
    destruct (gz_skip g1 =? 0) eqn:SK.
    - eapply (GzWriteRunPf.gz_runL_bindN 0 0 1 1) with (R1 := fun a k => a = (0, g1) /\ k = gz_blks g1);
        [lia | lia | lia | apply GzRunFacts.gz_runL_ret; [lia | lia | split; reflexivity] |].
      intros a k (-> & ->). cbv beta iota. replace (0 =? -1) with false by reflexivity.
      eapply GzRunFacts.gz_runL_weaken with (n := if gz_size g1 =? 0 then 0 else 1) (j := 1);
        [destruct (gz_size g1 =? 0); lia | lia | intros a k HR; exact HR |].
      tail_tac g1 g1 (gz_blks g1) lv st W1 P1 S1.
    - pose proof W1 as ((_ & _ & _ & _ & SK1 & _) & _).
      eapply (GzRunFacts.gz_runLd_bind (fun r => if gz_size (snd r) =? 0 then 7 else 8)
                (fun r => if gz_size (snd r) =? 0 then 0 else 1) 8 1 9);
        [lia | intros a; destruct (gz_size (snd a) =? 0); lia | |].
      + eapply GzRunFacts.gz_runLd_perm with (R := GzWriteRun.wrel g1); [exact P1 | |].
        * intros a k k' Pk (Wa & Pa & Sa). split; [exact Wa | split; [eapply Permutation_trans; [exact Pa | exact Pk] | exact Sa]].
        * apply ZRF; [exact W1 | apply Z.eqb_neq in SK; lia].
      + intros [r1 g2] k2 (W2 & P2 & S2 & _). cbv beta iota. cbn [snd] in W2, P2, S2 |- *.
        destruct (r1 =? -1).
        * apply GzRunFacts.gz_runL_ret; [destruct (gz_size g2 =? 0); lia | lia | split; [exact P2 | exact S2]].
        * tail_tac g1 g2 k2 lv st W2 P2 S2.
  Qed.

   
  Lemma gsp_tail_runL : forall g2 lv st kk, GzWriteRun.gz_wokw g2 -> Permutation (gz_blks g2) kk ->
    GzRunFacts.gz_runL (if gz_size g2 =? 0 then 0 else 1) 1 ZHooksD.G0 (fun hk => gsp_tail hk lv st g2) kk
      (fun r k => Permutation (gz_blks (snd r)) k /\ gz_self (snd r) = gz_self g2).
  Proof using CRB.
    intros g2 lv st kk W2 P2. unfold gsp_tail.
    assert (S2 : gz_self g2 = gz_self g2) by reflexivity.
    tail_tac g2 g2 kk lv st W2 P2 S2.
  Qed.

   
  Lemma gzz_run_sp : forall g (d : DSS), GzWriteRun.gz_wokw g -> 0 < gz_skip g ->
    SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
    exists a t1 s1 e1 l1 es,
      GzWrite_m.gz_zero_m HK0 (GzErrorS.gz_error_h HK0) StrError.strerror_m g (ZHooksS.gs0 d)
      = Prog.MRet (a, ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l1)
      /\ SysState.sys_wf s1 /\ GzWriteRun.wrel g a (GzRunS.gz_kept (gz_blks g) es)
      /\ l1 = rev es /\ t1 = GzRunFacts.gz_tick_end (DState.d_alloc_n d) es
      /\ GzRunS.gz_events_ok (DState.d_alloc_n d) (gz_blks g) [] es
      /\ Z.of_nat (GzRunS.gz_ntick es) <= (if gz_size (snd a) =? 0 then 7 else 8).
  Proof using ZRF.
    intros g d W SK SW.
    destruct (ZRF g W SK (ZHooksS.gs0 d) SW) as (a & gh' & es & E & L & S & C & EV & T & N & _ & _ & SW' & R).
    destruct gh' as [t1 sc1 cf1 s1 e1 l1].
    cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs_log ZHooksS.gs0] in L, S, C, T, SW', EV.
    subst sc1 cf1. rewrite app_nil_r in L.
    exists a, t1, s1, e1, l1, es. split; [exact E |]. split; [exact SW' |]. split; [exact R |].
    split; [exact L |]. split; [exact T |]. split; [exact EV | exact N].
  Qed.

  

  Lemma gsp_zk_run_sp : forall lv stg r1 g2 gh, GzWriteRun.gz_wokw g2 -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
    exists a2 gh2, (if r1 =? -1 then ZIface.sret (gz_err g2, g2) else gsp_tail HK0 lv stg g2) gh = Prog.MRet (a2, gh2)
      /\ ZHooksS.gs_sched32 gh2 = ZHooksS.gs_sched32 gh /\ ZHooksS.gs_cfg gh2 = ZHooksS.gs_cfg gh.
  Proof using CRB.
    intros lv stg r1 g2 gh W2 SW. destruct (r1 =? -1).
    - exists (gz_err g2, g2), gh. split; [reflexivity | split; reflexivity].
    - destruct (gsp_tail_runL g2 lv stg (gz_blks g2) W2 (Permutation_refl _) gh SW) as (a & gh' & es & E & _ & S & C & _).
      exists a, gh'. split; [exact E | split; [exact S | exact C]].
  Qed.
End RestRun.

 
 
 
Lemma in_src_nil_sp : forall g, gz_avail_in g = 0 -> GzWrite_m.in_src g [] = [].
Proof. intros g A. unfold GzWrite_m.in_src, GzWrite_m.zfirst. rewrite A. destruct (gz_next_in g); reflexivity. Qed.

 
Lemma params_consumed0_sp : forall g z ds lv st, GzWrite_m.gz_wok g -> gz_strm g = GzDef z ds ->
  GzDinvDef.gz_dinv z ds -> gz_avail_in g = 0 ->
  ZIface.zr_consumed (snd (DeflateGz.deflateParams_pm GzHeader.gz_header_zero ds
                             (ZIface.mkZCall (GzWrite_m.in_src g []) (gz_avail_out g) z) lv st)) = 0.
Proof.
  intros g z ds lv st W ES DV A0.
  pose proof (GzDinvFacts.gz_dinv_call g [] z ds W ES DV (Forall_nil _) ltac:(unfold GzWrite_m.zlen; cbn; lia)) as ZC.
  rewrite (in_src_nil_sp g A0) in ZC |- *.
  pose proof (GzDinvFacts.gz_dinv_deflate z ds [] (gz_avail_out g) ZIface.Z_BLOCK DV (GzDinvFacts.wok_gzhead g z ds W ES) ZC
                ltac:(unfold ZIface.Z_BLOCK; lia)) as (_ & _ & C).
  rewrite GzDinvFacts.gm_split in C. cbn [snd] in C.
  unfold DeflateState.zret_of_cs in C. cbn [ZIface.zr_consumed] in C.
  unfold GzWrite_m.zlen in C. cbn [length Z.of_nat] in C.
  unfold DeflateGz.deflateParams_pm. cbv zeta.
  pose proof (GzDinvFacts.pcore_strm GzHeader.gz_header_zero
                (DeflateState.set_strm ds (DeflateState.cstrm_of_call (ZIface.mkZCall [] (gz_avail_out g) z))) lv st) as PO.
  destruct (DeflateGz.deflateParams_pcore GzHeader.gz_header_zero
              (DeflateState.set_strm ds (DeflateState.cstrm_of_call (ZIface.mkZCall [] (gz_avail_out g) z))) lv st)
    as [s1 rc0].
  cbn [fst snd] in PO |- *.
  unfold DeflateState.zret_of_cs. cbn [ZIface.zr_consumed].
  destruct PO as [E|E]; rewrite E; [reflexivity | lia].
Qed.

 
Lemma params_step_dupd_sp : forall g z ds lv st ds' zr, gz_strm g = GzDef z ds ->
  DeflateGz.deflateParams_pm GzHeader.gz_header_zero ds (ZIface.mkZCall (GzWrite_m.in_src g []) (gz_avail_out g) z) lv st
    = (ds', zr) ->
  GzSetparamsM.params_step g lv st
    = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflBridgeU.gz_dupd g (ZIface.zr_strm zr) ds' (ZIface.zr_output zr) (ZIface.zr_consumed zr).
Proof.
  intros g z ds lv st ds' zr ES EP. unfold GzSetparamsM.params_step. rewrite ES. cbv beta iota. rewrite EP.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflBridgeU.gz_dupd, GzWrite_m.in_adv. cbv beta iota zeta. cbn [fst]. reflexivity.
Qed.

 
Lemma gz_dupd_want_sp : forall g z' ds' o c, gz_want (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflBridgeU.gz_dupd g z' ds' o c) = gz_want g.
Proof. reflexivity. Qed.
Lemma gz_dupd_direct_sp : forall g z' ds' o c, gz_direct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflBridgeU.gz_dupd g z' ds' o c) = gz_direct g.
Proof. reflexivity. Qed.
Lemma gz_dupd_again_sp : forall g z' ds' o c, gz_again (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflBridgeU.gz_dupd g z' ds' o c) = gz_again g.
Proof. reflexivity. Qed.
Lemma gz_dupd_reset_sp : forall g z' ds' o c, gz_reset (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflBridgeU.gz_dupd g z' ds' o c) = gz_reset g.
Proof. reflexivity. Qed.
Lemma gz_dupd_finish_sp : forall g z' ds' o c, gz_finish (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflBridgeU.gz_dupd g z' ds' o c) = gz_finish g.
Proof. reflexivity. Qed.
Lemma gz_dupd_err_sp : forall g z' ds' o c, gz_err (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflBridgeU.gz_dupd g z' ds' o c) = gz_err g.
Proof. reflexivity. Qed.
Lemma gz_dupd_avail_in_sp : forall g z' ds' o c, gz_avail_in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflBridgeU.gz_dupd g z' ds' o c) = gz_avail_in g - c.
Proof. reflexivity. Qed.
Lemma gz_dupd_next_in_sp : forall g z' ds' o c,
  gz_next_in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflBridgeU.gz_dupd g z' ds' o c) = GzWrite_m.ptr_add (gz_next_in g) c.
Proof. reflexivity. Qed.
Lemma gz_dupd_avail_out_sp : forall g z' ds' o c,
  gz_avail_out (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflBridgeU.gz_dupd g z' ds' o c) = gz_avail_out g - GzWrite_m.zlen o.
Proof. reflexivity. Qed.

 
Lemma srep_hz_facts_sp : forall za zf hdr m L HA pv z ds, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRepU.srep_def_hz za zf hdr m L HA pv z ds ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiStmtU.rdi_r4 ds /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiDefU.dsk_rdi ds z.
Proof.
  intros za zf hdr m L HA pv z ds SD. destruct SD as (ds0 & _ & _ & R4 & LEG & SYM & RD). split; [| exact RD].
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiStmtU.rdi_r4.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRepU.dsk_ranges4,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRepU.dsk_legal,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRepU.dsk_sym in *. tauto.
Qed.

 
Lemma params_blk_sp : forall za zf hdr m L HA pv z ds out_cap lv st ds' zr,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRepU.srep_def_hz za zf hdr m L HA pv z ds -> GzDinvDef.gz_dinv z ds -> DeflateState.ds_gzhead ds = 0 ->
  DeflateHdrpDef.HDRP GzHeader.gz_header_zero ds -> 0 <= out_cap < 2^31 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiBlkDefU.dsk_blk ds ->
  DeflateGz.deflateParams_pm GzHeader.gz_header_zero ds (ZIface.mkZCall [] out_cap z) lv st = (ds', zr) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiBlkDefU.dsk_blk ds'.
Proof.
  intros za zf hdr m L HA pv z ds out_cap lv st ds' zr SD DV GH HP OC DB EP.
  destruct (srep_hz_facts_sp _ _ _ _ _ _ _ _ _ SD) as (R4 & RDI).
  destruct DV as (_ & _ & _ & (TI & TO & DT) & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Sites.blk_params_pm_r2_proof.blk_params_pm_r2_proof
                GzHeader.gz_header_zero ds z out_cap lv st R4 RDI TI TO DT OC HP
                (fun GN => False_ind _ (GN GH)) (fun GN => False_ind _ (GN GH)) DB) as BB.
  rewrite EP in BB. exact BB.
Qed.

Lemma ptr_add0_sp : forall x, GzWrite_m.ptr_add x 0 = x.
Proof. intros [q|a]; cbn [GzWrite_m.ptr_add]; f_equal; lia. Qed.



Lemma params_wokw_sp : forall g z ds lv st ds' zr,
  GzWriteRun.gz_wokw g -> gz_size g <> 0 -> gz_avail_in g = 0 -> gz_strm g = GzDef z ds ->
  DeflateGz.deflateParams_pm GzHeader.gz_header_zero ds (ZIface.mkZCall (GzWrite_m.in_src g []) (gz_avail_out g) z) lv st
    = (ds', zr) ->
  GzWrite_m.zlen (ZIface.zr_output zr) <= gz_avail_out g -> DeflateHdrpDef.HDRP GzHeader.gz_header_zero ds' ->
  GzWriteRun.gz_wokw (GzSetparamsM.params_step g lv st).
Proof.
  intros g z ds lv st ds' zr (WOK & WX) SZ A0 ES EP OL HD.
  pose proof WX as (WX1 & WX2 & WX3).
  destruct (WX2 z ds ES) as (CK & DV).
  pose proof (params_consumed0_sp g z ds lv st WOK ES DV A0) as C0. rewrite EP in C0. cbn [snd] in C0.
  pose proof (GzDinvFacts.HDPM_h g [] z ds lv st WOK ES DV (Forall_nil _) ltac:(unfold GzWrite_m.zlen; cbn; lia)) as OB.
  rewrite EP in OB. cbn [snd] in OB.
  pose proof (GzDinvFacts.gz_dinv_call g [] z ds WOK ES DV (Forall_nil _) ltac:(unfold GzWrite_m.zlen; cbn; lia)) as ZC.
  pose proof (GzDinvFacts.gz_dinv_params z ds _ _ lv st DV (GzDinvFacts.wok_gzhead g z ds WOK ES) ZC) as DV'.
  rewrite EP in DV'. cbn [fst snd] in DV'.
  pose proof (ZDefKeepG.deflateParams_pm_facts _ _ _ _ _ _ _ EP CK) as (BK & CK').
  pose proof (GzSizeInv.bk_wcfg _ _ BK) as WC. unfold GzSizeInv.gz_wcfg in WC. injection WC as EWS ELB.
  pose proof (ZtKeepD.dparams_gzhead _ _ _ _ _ _ _ EP) as GH'.
  rewrite (params_step_dupd_sp g z ds lv st ds' zr ES EP), C0.
  set (o := ZIface.zr_output zr) in *.
  pose proof WOK as (Mo & W2 & WB & Di & Sk & Ag & Rs & Fi & S0 & SN).
  destruct (SN SZ) as (Esz & (bi & bs & Ein & Lbs & Bbs) & AV & D1 & D0).
  assert (DZ : gz_direct g = 0)
    by (destruct Di as [Di|Di]; [exact Di | destruct (D1 Di) as (_ & E2); rewrite ES in E2; discriminate E2]).
  destruct (D0 DZ) as (bo & os & z0 & ds0 & q & Eo & Los & Bos & ES0 & GH & WS0 & LB0 & HP & Enx & N0 & Nq & Qs & Eao).
  rewrite ES in ES0. injection ES0 as <- <-.
  split.
  - unfold GzWrite_m.gz_wok.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflBridgeU.gz_dupd_mode, gz_dupd_want_sp, gz_dupd_direct_sp, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflBridgeU.gz_dupd_skip, gz_dupd_again_sp,
      gz_dupd_reset_sp, gz_dupd_finish_sp, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflBridgeU.gz_dupd_size, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflBridgeU.gz_dupd_in, gz_dupd_avail_in_sp,
      gz_dupd_next_in_sp, ptr_add0_sp, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflBridgeU.gz_dupd_out, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflBridgeU.gz_dupd_strm,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflBridgeU.gz_dupd_next_out, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflBridgeU.gz_dupd_next, gz_dupd_avail_out_sp.
    rewrite Eo, Enx. cbn [GzWrite_m.buf_set GzWrite_m.buf_bytes GzWrite_m.ptr_off].
    split; [exact Mo|]. split; [exact W2|]. split; [exact WB|]. split; [exact Di|]. split; [exact Sk|].
    split; [exact Ag|]. split; [exact Rs|]. split; [exact Fi|].
    split; [intros E; exfalso; exact (SZ E)|].
    intros _. split; [exact Esz|]. split; [exists bi, bs; split; [exact Ein|]; split; [exact Lbs | exact Bbs]|].
    split.
    { left. split; [lia|]. destruct AV as [(_ & AV)|(q0 & _ & _ & AP & _)]; [exact AV | lia]. }
    split; [intros E; exfalso; rewrite DZ in E; discriminate E|].
    intros _. exists bo, (GzWrite_m.splice os q o), (ZIface.zr_strm zr), ds', (q + GzWrite_m.zlen o).
    assert (LS : length (GzWrite_m.splice os q o) = length os)
      by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflBridgeU.splice_length_dU; [lia | unfold GzWrite_m.zlen in *; lia]).
    split; [reflexivity|].
    split; [unfold GzWrite_m.zlen in *; rewrite LS; exact Los|].
    split.
    { unfold GzWrite_m.byte_list, GzWrite_m.splice, GzWrite_m.zfirst, GzWrite_m.zskip in *.
      apply Forall_app; split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflBridgeU.Forall_firstn_dU; exact Bos|].
      apply Forall_app; split; [exact OB | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflBridgeU.Forall_skipn_dU; exact Bos]. }
    split; [reflexivity|]. split; [rewrite GH'; exact GH|].
    split; [rewrite EWS; exact WS0|]. split; [rewrite ELB; exact LB0|]. split; [exact HD|]. split; [reflexivity|].
    assert (ZO : 0 <= GzWrite_m.zlen o) by (unfold GzWrite_m.zlen; lia).
    split; [exact N0|]. split; [lia|]. split; [lia|]. lia.
  - split; [rewrite gz_dupd_err_sp, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflBridgeU.gz_dupd_msg; exact WX1|].
    split.
    { intros z1 ds1 E. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflBridgeU.gz_dupd_strm in E. injection E as <- <-. split; [exact CK' | exact DV']. }
    unfold GzPathS.gz_path_ok. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflBridgeU.gz_dupd_path. exact WX3.
Qed.

 
Lemma zs_cursors_cells_sp : forall m p ni ai no ao,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.zs_cursors m (p + 136) ni ai no ao ->
  rw_cells psegsUS m (p + 136) [C8 (Z_to_bv 64 ni)] /\ rw_cells psegsUS m (p + 144) [C4 (Z_to_bv 64 ai)]
  /\ rw_cells psegsUS m (p + 160) [C8 (Z_to_bv 64 no)] /\ rw_cells psegsUS m (p + 168) [C4 (Z_to_bv 64 ao)].
Proof.
  intros m p ni ai no ao (C1 & C2 & C3 & C4).
  rewrite Z.add_0_r in C1. replace (p + 136 + 8) with (p + 144) in C2 by lia.
  replace (p + 136 + 24) with (p + 160) in C3 by lia. replace (p + 136 + 32) with (p + 168) in C4 by lia.
  auto.
Qed.

 
Lemma outside_of_sp : forall W x, (forall iv, In iv W -> ~ (fst iv <= x < snd iv)) -> outside W x.
Proof.
  induction W as [|[l h] W IH]; intros x H; cbn [outside]; [exact I|]. split.
  - exact (H (l, h) (or_introl eq_refl)).
  - apply IH. intros iv Hiv. exact (H iv (or_intror Hiv)).
Qed.

 
Lemma in_or_outside_sp : forall (W : list (Z * Z)) x,
  (exists iv, In iv W /\ fst iv <= x < snd iv) \/ (forall iv, In iv W -> ~ (fst iv <= x < snd iv)).
Proof.
  induction W as [|iv W IH]; intros x; [right; intros ? [] |].
  destruct (IH x) as [(iv' & I' & H')|H].
  - left. exists iv'. split; [right; exact I' | exact H'].
  - destruct (Z_le_dec (fst iv) x) as [L|L]; [destruct (Z_lt_dec x (snd iv)) as [R|R] |].
    + left. exists iv. split; [left; reflexivity | lia].
    + right. intros iv0 [<-|I0]; [lia | exact (H iv0 I0)].
    + right. intros iv0 [<-|I0]; [lia | exact (H iv0 I0)].
Qed.

 
Lemma nodup_id_eq_sp : forall (L : list block) k1 k2, List.NoDup (map blk_id L) -> In k1 L -> In k2 L ->
  blk_id k1 = blk_id k2 -> k1 = k2.
Proof.
  induction L as [|k L IH]; intros k1 k2 ND I1 I2 E; [destruct I1|].
  cbn [map] in ND. apply NoDup_cons_iff in ND as [NI ND].
  destruct I1 as [<-|I1], I2 as [<-|I2]; [reflexivity | | | exact (IH k1 k2 ND I1 I2 E)].
  - exfalso. apply NI. rewrite E. apply in_map. exact I2.
  - exfalso. apply NI. rewrite <- E. apply in_map. exact I1.
Qed.

Section ClientRpres.
  Context {rc : runConstT}.

  Lemma img_lo_seg2_sp : AddrUS.img_lo <= AddrUS.seg2_lo.
  Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.

  Lemma img_hi_atop_sp : AddrUS.img_hi <= ATOP.
  Proof.
    pose proof (@ATOP_range rc) as R.
    assert (H : AddrUS.img_hi <= ATOP_MIN) by (apply Z.leb_le; vm_compute; reflexivity). lia.
  Qed.

  

  Lemma rpres_fresh_sp : forall st LB LBL LBL3 SP (X : Z -> Prop) (W : list (Z * Z)) (m2 m3 : mem),
    GzCallConcU.gzc_RHEAPU st (LB ++ LBL3) m2 ->
    (forall k, In k LBL -> In k LBL3 \/ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> X a)) ->
    ATOP <= SP ->
    (forall iv a, In iv W -> fst iv <= a < snd iv ->
       X a \/ (ATOP <= a < SP)
       \/ exists k, In k LBL3 /\ (In k (LB ++ LBL) -> X a) /\ blk_addr k <= a < blk_addr k + blk_size k) ->
    munch W m2 m3 -> wmono psegsUS m2 m3 ->
    GzCallConcU.gzc_rpresU (LB ++ LBL) SP X m2 m3.
  Proof.
    intros st LB LBL LBL3 SP X W m2 m3 RH LV AT WIN MU WM a Ha HC HX.
    destruct (in_or_outside_sp W a) as [(iv & Iv & Hv)|NO].
    - exfalso. destruct (WIN iv a Iv Hv) as [Xa|[Sa|(kf & If & Nf & Af)]]; [exact (HX Xa)| |].
      {  
        pose proof img_hi_atop_sp as IH.
        destruct HC as [HS|[((HI1 & HI2) & _)|(ke & Ie & Ae)]]; [clear - HS Sa; lia | clear - HI2 Sa IH; lia |].
        apply in_app_or in Ie as [Ie|Ie].
        - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ RH
                        (in_or_app _ _ _ (or_introl Ie))) as (_ & _ & _ & K2 & _).
          clear - K2 Ae Sa. lia.
        - destruct (LV ke Ie) as [Ie3|AllX]; [| exact (HX (AllX a Ae))].
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ RH
                        (in_or_app _ _ _ (or_intror Ie3))) as (_ & _ & _ & K2 & _).
          clear - K2 Ae Sa. lia. }
       
      assert (IfL : In kf (LB ++ LBL3)) by (apply in_or_app; right; exact If).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ RH IfL)
        as (F0 & _ & F1 & F2 & F3).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ RH) as ND.
      pose proof img_lo_seg2_sp as IS.
      destruct HC as [HS|[(HI1 & _)|(ke & Ie & Ae)]].
      + clear - HS Af F2 AT. lia.
      + clear - HI1 Af F3 IS. destruct F3; lia.
      + assert (IeL : In ke (LB ++ LBL3)).
        { apply in_app_or in Ie as [Ie|Ie]; [apply in_or_app; left; exact Ie |].
          destruct (LV ke Ie) as [Ie3|AllX]; [apply in_or_app; right; exact Ie3 | exfalso; exact (HX (AllX a Ae))]. }
        assert (NI : blk_id ke <> blk_id kf).
        { intros EI. pose proof (nodup_id_eq_sp _ ke kf ND IeL IfL EI) as EK. subst kf. exact (HX (Nf Ie)). }
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ ke kf RH IeL IfL NI)
          as [H|H]; clear - Ae Af H; lia.
    - split.
      + apply MU. rewrite (wa_unsigned a) by lia. exact (outside_of_sp W a NO).
      + apply WM.
  Qed.
End ClientRpres.



Section CompWin.
  Context {rc : runConstT}.

  Lemma bptr_eq_dec_sp : forall p q : bptr, {p = q} + {p <> q}.
  Proof.
    intros [[x1 y1] z1] [[x2 y2] z2].
    destruct (N.eq_dec x1 x2) as [E1|E1]; [| right; intros H; injection H as H1 _ _; exact (E1 H1)].
    destruct (Z.eq_dec y1 y2) as [E2|E2]; [| right; intros H; injection H as _ H2 _; exact (E2 H2)].
    destruct (Z.eq_dec z1 z2) as [E3|E3]; [left; subst; reflexivity | right; intros H; injection H as _ _ H3; exact (E3 H3)].
  Qed.

   
  Lemma comp_blk_fp_sp : forall st LB LBL LBL2 (m2 : mem) (bl : list (N * (bptr * Z))) (L0 : N -> option block) p g g1
      a ke b k',
    GzCallConcU.gzc_RHEAPU st (LB ++ LBL2) m2 ->
    (forall b k, In b (gz_blks g1) -> b <> gz_self g -> LibBlkMap.bmap bl LBL2 b = Some k ->
       In k (LB ++ LBL) -> forall a, blk_addr k <= a < blk_addr k + blk_size k -> GzStateP.gzfp L0 p g a) ->
    gz_self g1 = gz_self g ->
    In ke (LB ++ LBL2) -> In ke (LB ++ LBL) -> blk_addr ke <= a < blk_addr ke + blk_size ke ->
    In b (gz_blks g1) -> b <> gz_self g1 -> LibBlkMap.bmap bl LBL2 b = Some k' ->
    blk_addr k' <= a < blk_addr k' + blk_size k' ->
    GzStateP.gzfp L0 p g a.
  Proof.
    intros st LB LBL LBL2 m2 bl L0 p g g1 a ke b k' RH G1 FS Ie2 Ie Ae Ib Nb Lk Ak.
    assert (Ik : In k' (LB ++ LBL2)) by (apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Lk)).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ RH) as ND.
    destruct (bptr_eq_dec_sp (blk_id ke) (blk_id k')) as [EI|NI].
    - pose proof (nodup_id_eq_sp _ ke k' ND Ie2 Ik EI) as EK. subst ke.
      rewrite FS in Nb. exact (G1 b k' Ib Nb Lk Ie a Ak).
    - exfalso.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ ke k' RH Ie2 Ik NI)
        as [H|H]; clear - Ae Ak H; lia.
  Qed.

   
  Lemma comp_win_client_sp : forall st LB LBL LBL2 (m2 : mem) (bl : list (N * (bptr * Z))) (L0 : N -> option block) p g g1
      (XX : Z -> Prop) SP a,
    GzCallConcU.gzc_RHEAPU st (LB ++ LBL2) m2 ->
    (forall k, In k LBL -> In k LBL2 \/ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> XX a)) ->
    ATOP <= SP ->
    (forall b k, In b (gz_blks g1) -> b <> gz_self g -> LibBlkMap.bmap bl LBL2 b = Some k ->
       In k (LB ++ LBL) -> forall a, blk_addr k <= a < blk_addr k + blk_size k -> GzStateP.gzfp L0 p g a) ->
    gz_self g1 = gz_self g ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_addr (LB ++ LBL) SP a ->
    GzStateP.gzfp (LibBlkMap.bmap bl LBL2) p g1 a ->
    XX a \/ GzStateP.gzfp L0 p g a.
  Proof.
    intros st LB LBL LBL2 m2 bl L0 p g g1 XX SP a RH KL AT G1 FS HC [Pa|(b & k' & Ib & Nb & Lk & Ak)];
      [right; left; exact Pa|].
    assert (Ik : In k' (LB ++ LBL2)) by (apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Lk)).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ RH Ik)
      as (F0 & _ & F1 & F2 & F3).
    pose proof img_lo_seg2_sp as IS.
    destruct HC as [HS|[(HI1 & _)|(ke & Ie & Ae)]].
    - exfalso. clear - HS Ak F2 AT. lia.
    - exfalso. clear - HI1 Ak F3 IS. destruct F3; lia.
    - assert (Ie2 : In ke (LB ++ LBL2) \/ XX a).
      { apply in_app_or in Ie as [Ie|Ie]; [left; apply in_or_app; left; exact Ie|].
        destruct (KL ke Ie) as [I2|AX]; [left; apply in_or_app; right; exact I2 | right; exact (AX a Ae)]. }
      destruct Ie2 as [Ie2|Xa]; [right | left; exact Xa].
      exact (comp_blk_fp_sp st LB LBL LBL2 m2 bl L0 p g g1 a ke b k' RH G1 FS Ie2 Ie Ae Ib Nb Lk Ak).
  Qed.

   
  Lemma cpost_narrow_sp : forall (sp tp : word) LB LBL (X X' : Z -> Prop) lo (m : mem) st' d' (m' : mem) LBL' fc' B,
    GzCallP.gz_call_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
      GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
      sp tp LB LBL X lo m st' d' m' LBL' fc' B ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_addr (LB ++ LBL) (bv_unsigned sp) a ->
       X a -> X' a) ->
    GzCallP.gz_call_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
      GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
      sp tp LB LBL X' lo m st' d' m' LBL' fc' B.
  Proof.
    intros sp tp LB LBL X X' lo m st' d' m' LBL' fc' B
      ((MI & STK & RX & RH & LR & RP & SC & EC & SR & KP) & XP & ND & IDS) HX.
    split; [| exact (conj XP (conj ND IDS))].
    split; [exact MI|]. split; [exact STK|]. split; [exact RX|]. split; [exact RH|]. split; [exact LR|].
    split.
    { intros a Ha HC HN. apply (RP a Ha HC). intros [Xa|Sa]; apply HN; [left; exact (HX a HC Xa) | right; exact Sa]. }
    split; [exact SC|]. split; [exact EC|]. split; [exact SR|].
    intros k Hk. destruct (KP k Hk) as [I|A]; [left; exact I | right].
    intros a Aa. apply HX; [| exact (A a Aa)].
    right. right. exists k. split; [apply in_or_app; right; exact Hk | exact Aa].
  Qed.

   
  Lemma bkeep_trans_rel_sp : forall (d d1 d2 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (LBL LBL2 : list block)
      (X Y : Z -> Prop),
    GzCallP.gz_bkeep d d1 LBL X -> GzCallP.gz_lkeep GzCallConcU.gzc_bmapU d d1 LBL LBL2 ->
    GzCallP.gz_bkeep d1 d2 LBL2 Y -> LibBlkMap.lbl_rel (DState.d_blocks d) LBL -> List.NoDup (map blk_id LBL) ->
    (forall k a, In k LBL -> In k LBL2 -> blk_addr k <= a < blk_addr k + blk_size k -> Y a -> X a) ->
    GzCallP.gz_bkeep d d2 LBL X.
  Proof.
    intros d d1 d2 LBL LBL2 X Y B1 K1 B2 R ND YX x e Hd.
    destruct (B1 x e Hd) as [H1|H1]; [|right; exact H1].
    destruct (B2 x e H1) as [H2|H2]; [left; exact H2|].
    right. intros k Ik Idk a Ha.
    destruct (LibBlkMapKeep.lookup_bmap _ _ x e R Hd) as (k' & Bx & Ik' & _).
    assert (Ek : k' = k).
    { apply (LibBlkMapKeep.NoDup_map_eq_in _ blk_id LBL); [exact ND | exact (LibBlkMap.bmap_In _ _ _ _ Bx) | exact Ik |].
      rewrite Ik', Idk. reflexivity. }
    subst k'.
    pose proof (K1 x e k Hd H1 Bx) as Ik2.
    exact (YX k a Ik Ik2 Ha (H2 k Ik2 Idk a Ha)).
  Qed.
End CompWin.


 
Lemma gz_set_lvst_fields_sp : forall lv st g,
  gz_mode (gz_set_strategy st (gz_set_level lv g)) = gz_mode g /\ gz_have (gz_set_strategy st (gz_set_level lv g)) = gz_have g
  /\ gz_size (gz_set_strategy st (gz_set_level lv g)) = gz_size g /\ gz_in (gz_set_strategy st (gz_set_level lv g)) = gz_in g
  /\ gz_next_in (gz_set_strategy st (gz_set_level lv g)) = gz_next_in g
  /\ gz_blks (gz_set_strategy st (gz_set_level lv g)) = gz_blks g
  /\ gz_self (gz_set_strategy st (gz_set_level lv g)) = gz_self g.
Proof. intros lv st g. repeat split; reflexivity. Qed.

 
Lemma gz_in_heap_app_sp : forall L g LB0 LB, GzStateP.gz_in_heap L g LB -> GzStateP.gz_in_heap L g (LB0 ++ LB).
Proof.
  intros L g LB0 LB (ND & IN & ID). split; [exact ND|]. split; [| exact ID].
  intros b Hb. destruct (IN b Hb) as (k & Lk & Ik). exists k. split; [exact Lk | apply in_or_app; right; exact Ik].
Qed.

 
Lemma gzfp_in_blks_sp : forall L p g LB a, GzStateP.gz_in_heap L g LB -> GzStateP.blk_is L (gz_self g) p 248 ->
  GzStateP.gzfp L p g a -> GzCallP.gz_in_blks LB a.
Proof.
  intros L p g LB a (_ & IN & _) BIS [H|(b & k & Ib & _ & Hk & Hr)].
  - pose proof BIS as (ks & Hks & Aks & Nks). destruct (IN (gz_self g) ltac:(unfold gz_blks; left; reflexivity))
      as (ks' & Hks' & Iks). rewrite Hks in Hks'. injection Hks' as <-. exists ks. split; [exact Iks | lia].
  - destruct (IN b Ib) as (k' & Hk' & Ik'). rewrite Hk in Hk'. injection Hk' as <-. exists k. split; [exact Ik' | exact Hr].
Qed.

 
Lemma gz_error_m_none_more : forall g e,
  gz_out (gz_error_m g e None None) = gz_out g /\ gz_strm (gz_error_m g e None None) = gz_strm g
  /\ gz_self (gz_error_m g e None None) = gz_self g.
Proof.
  intros g e. destruct (GzErrorRun.gz_error_m_errmsg g e None None) as (e' & m' & E & _). rewrite E.
  repeat split; reflexivity.
Qed.

 
Lemma msg_freed_ne_sp : forall g x, (forall bm sm, gz_msg g = GzMsg bm sm -> x <> bm) -> gz_msg_freed g <> Some x.
Proof.
  intros g x NM E. unfold gz_msg_freed in E. destruct (gz_msg g) eqn:EM; try discriminate E.
  destruct (gz_err g =? Z_MEM_ERROR); [discriminate E|]. injection E as E. subst. exact (NM _ _ eq_refl eq_refl).
Qed.

 
Lemma bmap_fwd_sp : forall (d d1 : DSS) LBL LBL2 g x k,
  GzOpenS.gz_error_lookup_keep g d d1 ->
  GzCallP.gz_lkeep GzCallConcU.gzc_bmapU d d1 LBL LBL2 ->
  LibBlkMap.lbl_rel (DState.d_blocks d) LBL -> LibBlkMap.lbl_rel (DState.d_blocks d1) LBL2 -> List.NoDup (map blk_id LBL2) ->
  gz_msg_freed g <> Some x ->
  LibBlkMap.bmap (DState.d_blocks d) LBL x = Some k -> LibBlkMap.bmap (DState.d_blocks d1) LBL2 x = Some k.
Proof.
  intros d d1 LBL LBL2 g x k LK LKE R1 R2 ND NF H.
  pose proof (LibBlkMapKeep.bmap_lookup _ _ _ _ R1 H) as E.
  pose proof (LK x _ E NF) as E1.
  apply (GzCallConcU.gzc_bmap_keepU (DState.d_blocks d) LBL (DState.d_blocks d1) LBL2 x k R1 R2 ND H).
  - rewrite E1, E. reflexivity.
  - exact (LKE x _ k E E1 H).
Qed.



Lemma tl_fp_fwd_sp : forall LB0 L0 L1 p g x k,
  GzStateP.gz_in_heap L0 g LB0 ->
  (forall x k, In x (gz_blks g) -> x <> gz_self g -> gz_msg_freed g <> Some x -> L0 x = Some k -> L1 x = Some k) ->
  In x (tl (gz_blks g)) -> (forall bm sm, gz_msg g = GzMsg bm sm -> x <> bm) -> L1 x = Some k ->
  forall a, blk_addr k <= a < blk_addr k + blk_size k -> GzStateP.gzfp L0 p g a.
Proof.
  intros LB0 L0 L1 p g x k GIH0 FWD Hx NM Lx a Ak.
  pose proof GIH0 as (ND0' & HIN0 & _).
  assert (ND0 : List.NoDup (gz_blks g)) by (apply NoDup_ListNoDup; exact ND0').
  assert (NS : x <> gz_self g).
  { intros E. unfold gz_blks in ND0. cbn [app] in ND0. apply NoDup_cons_iff in ND0. destruct ND0 as [N _].
    apply N. rewrite <- E. unfold gz_blks in Hx. cbn [app tl] in Hx. exact Hx. }
  assert (Ix : In x (gz_blks g)) by (unfold gz_blks in Hx |- *; cbn [app tl] in Hx |- *; right; exact Hx).
  destruct (HIN0 x Ix) as (k0 & L0x & _).
  pose proof (FWD x k0 Ix NS (msg_freed_ne_sp g x NM) L0x) as L1x. rewrite Lx in L1x. injection L1x as <-.
  right. exists x, k. split; [exact Ix|]. split; [exact NS|]. split; [exact L0x | exact Ak].
Qed.

Lemma out_fp_fwd_sp : forall LB0 L0 L1 p g b s k,
  GzStateP.gz_in_heap L0 g LB0 ->
  (forall x k, In x (gz_blks g) -> x <> gz_self g -> gz_msg_freed g <> Some x -> L0 x = Some k -> L1 x = Some k) ->
  gz_out g = Some (b, s) -> L1 b = Some k ->
  forall a, blk_addr k <= a < blk_addr k + blk_size k -> GzStateP.gzfp L0 p g a.
Proof.
  intros LB0 L0 L1 p g b s k GIH0 FWD EOg Lk.
  pose proof GIH0 as (ND0' & _ & _).
  assert (ND0 : List.NoDup (gz_blks g)) by (apply NoDup_ListNoDup; exact ND0').
  apply (tl_fp_fwd_sp LB0 L0 L1 p g b k GIH0 FWD); [| | exact Lk].
  - unfold gz_blks. rewrite EOg. cbn [app tl]. right. apply in_or_app. right. left. reflexivity.
  - intros bm sm EM E. subst bm. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflBridgeU.blks_msg_ne_out_dU g b s b sm ND0 EOg EM eq_refl).
Qed.

Lemma strm_fp_fwd_sp : forall LB0 L0 L1 p g x k,
  GzStateP.gz_in_heap L0 g LB0 ->
  (forall x k, In x (gz_blks g) -> x <> gz_self g -> gz_msg_freed g <> Some x -> L0 x = Some k -> L1 x = Some k) ->
  In x (gz_strm_blks (gz_strm g)) -> L1 x = Some k ->
  forall a, blk_addr k <= a < blk_addr k + blk_size k -> GzStateP.gzfp L0 p g a.
Proof.
  intros LB0 L0 L1 p g x k GIH0 FWD Hs Lk.
  pose proof GIH0 as (ND0' & _ & _).
  assert (ND0 : List.NoDup (gz_blks g)) by (apply NoDup_ListNoDup; exact ND0').
  apply (tl_fp_fwd_sp LB0 L0 L1 p g x k GIH0 FWD); [| | exact Lk].
  - unfold gz_blks. cbn [app tl]. right. apply in_or_app. right. apply in_or_app. right. apply in_or_app. right. exact Hs.
  - intros bm sm EM E. subst x. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflBridgeU.msg_notin_strm_dU g bm sm ND0 EM Hs).
Qed.



Lemma dwin_in_fp_g : forall LBE LB2 L0 L1 p g g1 z ds bo os kout q ao a,
  (forall b s k, gz_out g1 = Some (b, s) -> L1 b = Some k ->
     In k LBE -> forall a, blk_addr k <= a < blk_addr k + blk_size k -> GzStateP.gzfp L0 p g a) ->
  (forall x k, In x (gz_strm_blks (gz_strm g1)) -> L1 x = Some k ->
     In k LBE -> forall a, blk_addr k <= a < blk_addr k + blk_size k -> GzStateP.gzfp L0 p g a) ->
  GzStateP.gz_in_heap L1 g1 LB2 -> GzStateP.blk_is L1 (gz_self g1) p 248 ->
  gz_strm g1 = GzDef z ds -> gz_out g1 = Some (bo, os) -> L1 bo = Some kout -> 0 <= q -> q + ao <= blk_size kout ->
  (exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.strm_ivls L1 (p + 136) ds
                     ++ [(blk_addr kout + q, blk_addr kout + q + ao)]) /\ fst iv <= a < snd iv) ->
  (GzStateP.gzfp L0 p g a
   \/ exists k, In k LB2 /\ (In k LBE -> GzStateP.gzfp L0 p g a) /\ blk_addr k <= a < blk_addr k + blk_size k)
  /\ GzCallP.gz_in_blks LB2 a.
Proof.
  intros LBE LB2 L0 L1 p g g1 z ds bo os kout q ao a EO ESt GIH1 BIS ES EOb LK Q0 QA (iv & Hiv & Ha).
  pose proof GIH1 as (_ & HIN1 & _).
  assert (BK : forall x k, In x (gz_blks g1) -> L1 x = Some k ->
                 (In k LBE -> forall a, blk_addr k <= a < blk_addr k + blk_size k -> GzStateP.gzfp L0 p g a) ->
                 blk_addr k <= a < blk_addr k + blk_size k ->
                 (GzStateP.gzfp L0 p g a
                  \/ exists k, In k LB2 /\ (In k LBE -> GzStateP.gzfp L0 p g a) /\ blk_addr k <= a < blk_addr k + blk_size k)
                 /\ GzCallP.gz_in_blks LB2 a).
  { intros x k Ix1 Lx H Ak. destruct (HIN1 x Ix1) as (k1 & L1x & Ik1). rewrite Lx in L1x. injection L1x as <-.
    split; [| exists k; split; [exact Ik1 | exact Ak]].
    right; exists k; split; [exact Ik1|]; split; [intros IE; exact (H IE a Ak) | exact Ak]. }
  apply in_app_or in Hiv. destruct Hiv as [Hiv|Hiv].
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.strm_ivls in Hiv. destruct Hiv as [<-|Hiv].
    + cbn [fst snd] in Ha. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZSTRM_SIZE in Ha.
      pose proof BIS as (ks & Lks & Aks & Nks).
      destruct (HIN1 (gz_self g1) ltac:(unfold gz_blks; left; reflexivity)) as (ks' & Lks' & Iks).
      rewrite Lks in Lks'. injection Lks' as <-.
      split; [left; left; lia|]. exists ks. split; [exact Iks | lia].
    + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.blk_ivls in Hiv. apply in_flat_map in Hiv.
      destruct Hiv as (x & Hx & Hiv). destruct (L1 x) as [kx|] eqn:Lx; [|destruct Hiv].
      destruct Hiv as [<-|[]]. cbn [fst snd] in Ha.
      assert (Ix1 : In x (gz_blks g1)) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflBridgeU.strm_in_blks_dU; rewrite ES; exact Hx).
      exact (BK x kx Ix1 Lx (ESt x kx ltac:(rewrite ES; exact Hx) Lx) ltac:(lia)).
  - destruct Hiv as [<-|[]]. cbn [fst snd] in Ha.
    assert (Ib1 : In bo (gz_blks g1)).
    { unfold gz_blks. rewrite EOb. apply in_or_app. right. apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
    exact (BK bo kout Ib1 LK (EO bo os kout EOb LK) ltac:(lia)).
Qed.

 


 


Lemma dpost_ext_sp_f {rc : runConstT} : forall (sp tp : word) (LB LBL : list block) (X1 X2 : Z -> Prop) (lo B : Z)
    (m1 m2 m3 : mem) (st : PState) (d : DSS) (LBL2 : list block),
  tp = Z_to_bv 64 GzCallConcU.gzc_RATPU -> ATOP <= lo -> lo <= bv_unsigned sp -> bv_unsigned sp <= B ->
  (forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP) ->
  GzCallP.gz_dpost GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
    GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
    sp tp LB LBL X1 lo m1 st d m2 LBL2 B ->
  (forall x : word, ~ (lo <= bv_unsigned x < bv_unsigned sp) ->
     ~ GzCallP.gz_in_blks (LB ++ LBL2) (bv_unsigned x) -> m3 x = m2 x) ->
  GzCallConcU.gzc_rpresU (LB ++ LBL) (bv_unsigned sp)
    (fun a => (X1 a \/ X2 a) \/ GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU tp a) m2 m3 ->
  Frame.wmono psegsUS m2 m3 -> mem_inv psegsUS m3 -> stk psegsUS m3 lo (bv_unsigned sp) ->
  GzCallP.gz_dpost GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
    GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
    sp tp LB LBL (fun a => X1 a \/ X2 a) lo m1 st d m3 LBL2 B.
Proof.
  intros sp tp LB LBL X1 X2 lo B m1 m2 m3 st d LBL2 TP ATL LOS SPB BLW POST MU RP3 WM MI3 STK3.
  destruct POST as (_ & _ & RX2 & RH2 & LR2 & RP2 & SC2 & EC2 & SR2 & KP2).
  assert (NB2 : forall a, GzCallP.gz_in_blks (LB ++ LBL2) a -> a < ATOP).
  { intros a (k & Hk & Ha). pose proof (GzCallConcU.gzc_rheap_belowU _ _ _ _ RH2 Hk). lia. }
  assert (AP2 : forall a, GzCallP.gz_in_blks (LB ++ LBL2) a ->
                  ~ GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU tp a).
  { intros a Ha. rewrite TP. exact (GzCallConcU.gzc_heap_apart_xsysU _ _ _ a RH2 Ha). }
  assert (TSB : forall a, GzCallP.gz_tsys GzCallConcU.gzc_SYS_BU tp a -> a < ATOP).
  { intros a Ha. rewrite TP in Ha. exact (GzCallConcU.gzc_tsys_belowU a Ha). }
  assert (MAG : DrvAgree.magree psegsUS
                  (fun a => ~ (lo <= a < bv_unsigned sp) /\ ~ GzCallP.gz_in_blks (LB ++ LBL2) a) m2 m3).
  { intros a Ha [P1 P2]. split; [| apply WM].
    apply MU; rewrite wa_unsigned by lia; [exact P1 | exact P2]. }
  split; [exact MI3|]. split; [exact STK3|].
  split.
  { apply (GzCallConcU.gzc_rauxv_hstoreU st (LB ++ LBL2) m2 m3 B RX2 RH2 WM). intros x [[Hx Hnb]|Hx].
    - apply MU; [lia | exact Hnb].
    - apply MU; [lia | intros H; pose proof (NB2 _ H); lia]. }
  split.
  { apply (GzCallConcU.gzc_rheap_hstoreU st (LB ++ LBL2) m2 m3 RH2 WM). intros x Hx Hnb.
    apply MU; [lia | exact Hnb]. }
  split; [exact LR2|].
  split.
  { apply (GzCallConcU.gzc_rpres_transU _ _ _ m1 m2 m3).
    - apply (GzCallConcU.gzc_rpres_weakenU _ _ _ _ _ _ m1 m2 RP2); [lia | intros b Hb; exact Hb |].
      intros a [Ha|Ha]; [left; left; exact Ha | right; exact Ha].
    - exact RP3. }
  split.
  { apply (SysCellsP.sys_cells_magree psegsUS GzCallConcU.gzc_SYS_BU _ m2 m3 _ MAG); [| exact SC2].
    intros a Ha. split.
    - pose proof (TSB a ltac:(left; exact Ha)). lia.
    - intros HB. apply (AP2 a HB). unfold GzCallP.gz_xsys. left. exact Ha. }
  split.
  { apply (DrvAgree.rw_cells_magree psegsUS _ m2 m3 _ _ MAG EC2).
    intros a Ha. cbn [cells_size csize] in Ha. split.
    - pose proof (TSB a ltac:(right; lia)). lia.
    - intros HB. apply (AP2 a HB). unfold GzCallP.gz_xsys. right. left. lia. }
  split.
  { apply (GzCallConcU.gzc_sched_frameU m2 m3 d SR2 WM). intros x Hx. pose proof (GzCallConcU.gzc_sched_belowU _ Hx).
    apply MU; [lia | intros HB; apply (AP2 _ HB); unfold GzCallP.gz_xsys; right; right; exact Hx]. }
  intros k Hk. destruct (KP2 k Hk) as [H|H]; [left; exact H | right; intros a Ha; left; exact (H a Ha)].
Qed.



Lemma bkeep_trans_sp : forall (d d1 d2 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (LBL LBL2 : list block)
    (X Y : Z -> Prop),
  GzCallP.gz_bkeep d d1 LBL X -> GzCallP.gz_lkeep GzCallConcU.gzc_bmapU d d1 LBL LBL2 ->
  GzCallP.gz_bkeep d1 d2 LBL2 Y -> LibBlkMap.lbl_rel (DState.d_blocks d) LBL -> List.NoDup (map blk_id LBL) ->
  (forall a, Y a -> X a) -> GzCallP.gz_bkeep d d2 LBL X.
Proof.
  intros d d1 d2 LBL LBL2 X Y B1 K1 B2 R ND YX x e Hd.
  destruct (B1 x e Hd) as [H1|H1]; [|right; exact H1].
  destruct (B2 x e H1) as [H2|H2]; [left; exact H2|].
  right. intros k Ik Idk a Ha.
  destruct (LibBlkMapKeep.lookup_bmap _ _ x e R Hd) as (k' & Bx & Ik' & _).
  assert (Ek : k' = k).
  { apply (LibBlkMapKeep.NoDup_map_eq_in _ blk_id LBL); [exact ND | exact (LibBlkMap.bmap_In _ _ _ _ Bx) | exact Ik |].
    rewrite Ik', Idk. reflexivity. }
  subst k'.
  exact (YX a (H2 k (K1 x e k Hd H1 Bx) Idk a Ha)).
Qed.

 
Lemma errnone_blks_sp : forall g e x, List.NoDup (gz_blks g) -> In x (gz_blks (gz_error_m g e None None)) ->
  In x (gz_blks g) /\ gz_msg_freed g <> Some x.
Proof.
  intros g e0 x ND Hx.
  destruct (GzErrorRun.gz_error_m_errmsg g e0 None None) as (e & m & E & _ & MB). rewrite E in Hx.
  assert (Em : m = GzNoMsg) by (destruct m as [|b s]; [reflexivity | discriminate (MB b s eq_refl)]). subst m.
  apply (Permutation_in _ (GzErrorRun.blks_errmsg e GzNoMsg g)) in Hx. cbn [GzErrorRun.msgblk app] in Hx.
  pose proof (GzErrorRun.gz_blks_msg g) as PM.
  split.
  - apply (Permutation_in _ (Permutation_sym PM)). apply in_or_app. right. exact Hx.
  - apply msg_freed_ne_sp. intros bm sm EM Ex. subst x.
    pose proof (Permutation_NoDup PM ND) as ND'. rewrite EM in ND'. cbn [GzErrorRun.msgblk app] in ND'.
    apply NoDup_cons_iff in ND'. destruct ND' as [N _]. exact (N Hx).
Qed.



Lemma gzfp_sub_sp : forall LB0 L0 L1 p g g1 a,
  GzStateP.gz_in_heap L0 g LB0 ->
  (forall x k, In x (gz_blks g) -> x <> gz_self g -> gz_msg_freed g <> Some x -> L0 x = Some k -> L1 x = Some k) ->
  gz_self g1 = gz_self g ->
  (forall x, In x (gz_blks g1) -> In x (gz_blks g) /\ gz_msg_freed g <> Some x) ->
  GzStateP.gzfp L1 p g1 a -> GzStateP.gzfp L0 p g a.
Proof.
  intros LB0 L0 L1 p g g1 a GIH0 FWD ES SUB [Ha|(b & k & Ib & Nb & Lb & Ab)]; [left; exact Ha|].
  destruct (SUB b Ib) as (Ib0 & Fb0).
  assert (Nb0 : b <> gz_self g) by (rewrite <- ES; exact Nb).
  pose proof GIH0 as (_ & HIN0 & _). destruct (HIN0 b Ib0) as (k0 & L0b & _).
  pose proof (FWD b k0 Ib0 Nb0 Fb0 L0b) as L1b. rewrite Lb in L1b. injection L1b as <-.
  right. exists b, k. split; [exact Ib0|]. split; [exact Nb0|]. split; [exact L0b | exact Ab].
Qed.

 
Lemma ntick0_granted_sp : forall es, GzRunS.gz_ntick es = O -> GzRunS.gz_granted es = [].
Proof.
  induction es as [|[b r|i|b] es IH]; cbn [GzRunS.gz_ntick GzRunS.gz_granted]; intros H;
    [reflexivity | discriminate H | discriminate H | exact (IH H)].
Qed.

Lemma granted_ge_sp : forall es t own gr b, 0 <= t -> t + Z.of_nat (GzRunS.gz_ntick es) <= 2^32 ->
  GzRunS.gz_events_ok t own gr es -> In b (GzRunS.gz_granted es) -> t <= Z.of_N b.
Proof.
  induction es as [|[b0 r|i|b0] es IH]; intros t own gr b T0 TB EV IB;
    cbn [GzRunS.gz_granted GzRunS.gz_events_ok GzRunS.gz_ntick] in IB, EV, TB.
  - destruct IB.
  - destruct EV as (E0 & EV). rewrite Nat2Z.inj_succ in TB.
    destruct IB as [<-|IB]; [subst b0; rewrite Z2N.id by lia; lia |].
    destruct (Z.eq_dec (t + 1) (2^32)) as [E|NE].
    + assert (N0 : GzRunS.gz_ntick es = O) by lia.
      rewrite (ntick0_granted_sp es N0) in IB. destruct IB.
    + assert (M : DslBytes.m32 (t + 1) = t + 1).
      { rewrite DslBytes.m32_mod. unfold DslBytes.two32. apply Z.mod_small. lia. }
      rewrite M in EV. pose proof (IH (t + 1) own (b0 :: gr) b ltac:(lia) ltac:(lia) EV IB). lia.
  - destruct EV as (E0 & EV). rewrite Nat2Z.inj_succ in TB.
    destruct (Z.eq_dec (t + 1) (2^32)) as [E|NE].
    + assert (N0 : GzRunS.gz_ntick es = O) by lia.
      rewrite (ntick0_granted_sp es N0) in IB. destruct IB.
    + assert (M : DslBytes.m32 (t + 1) = t + 1).
      { rewrite DslBytes.m32_mod. unfold DslBytes.two32. apply Z.mod_small. lia. }
      rewrite M in EV. pose proof (IH (t + 1) own gr b ltac:(lia) ltac:(lia) EV IB). lia.
  - destruct EV as (_ & EV). exact (IH t own gr b T0 TB EV IB).
Qed.

 
Lemma bmap_inj_sp : forall bl L x y k, LibBlkMap.lbl_rel bl L -> List.NoDup (map fst bl) -> List.NoDup (map blk_id L) ->
  LibBlkMap.bmap bl L x = Some k -> LibBlkMap.bmap bl L y = Some k -> x = y.
Proof.
  induction bl as [|[b [q n]] bl IH]; intros [|k0 L] x y k R NDb NDL Hx Hy; cbn in R, Hx, Hy;
    try contradiction; try discriminate.
  cbn [map] in NDb, NDL. apply NoDup_cons_iff in NDb as [Nb NDb]. apply NoDup_cons_iff in NDL as [Nk NDL].
  destruct (N.eqb b x) eqn:Ex; destruct (N.eqb b y) eqn:Ey.
  - apply N.eqb_eq in Ex, Ey. congruence.
  - injection Hx as <-. exfalso. apply Nk. apply in_map. exact (LibBlkMap.bmap_In _ _ _ _ Hy).
  - injection Hy as <-. exfalso. apply Nk. apply in_map. exact (LibBlkMap.bmap_In _ _ _ _ Hx).
  - exact (IH L x y k (proj2 (proj2 R)) NDb NDL Hx Hy).
Qed.

 
Lemma lbl_in_bmap_sp : forall bl L k, LibBlkMap.lbl_rel bl L -> List.NoDup (map fst bl) -> In k L ->
  exists x, LibBlkMap.bmap bl L x = Some k.
Proof.
  induction bl as [|[b [q n]] bl IH]; intros [|k0 L] k R NDb Ik; cbn in R; try contradiction; try solve [destruct Ik].
  cbn [map] in NDb. apply NoDup_cons_iff in NDb as [Nb NDb].
  destruct Ik as [<-|Ik].
  - exists b. cbn. rewrite N.eqb_refl. reflexivity.
  - destruct (IH L k (proj2 (proj2 R)) NDb Ik) as (x & Hx). exists x. cbn.
    destruct (N.eqb b x) eqn:E; [| exact Hx].
    apply N.eqb_eq in E. subst x. exfalso. apply Nb.
    exact (GzKeepSeqP.lookup_some_in_k _ _ _ (LibBlkMapKeep.bmap_lookup _ _ _ _ (proj2 (proj2 R)) Hx)).
Qed.

 
Lemma nodup_app_both_sp : forall (A : Type) (f : block -> A) (l1 l2 : list block) k,
  List.NoDup (map f (l1 ++ l2)) -> In k l1 -> In k l2 -> False.
Proof.
  intros A f l1 l2 k ND I1 I2. rewrite map_app in ND.
  induction l1 as [|c l1 IH]; [destruct I1|].
  cbn [app map] in ND. apply NoDup_cons_iff in ND as [N ND].
  destruct I1 as [<-|I1]; [apply N; apply in_or_app; right; apply in_map; exact I2 | exact (IH ND I1)].
Qed.



Lemma granted_blk_fp_sp {rc : runConstT} : forall (d d1 d2 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (LB LBL LBL3 : list block)
    (st3 : PState) (m3 : mem) p g x k,
  LibBlkMap.bmap (DState.d_blocks d2) LBL3 x = Some k -> DState.d_alloc_n d1 <= Z.of_N x ->
  LibBlkMap.lbl_rel (DState.d_blocks d) LBL -> List.NoDup (map fst (DState.d_blocks d)) ->
  Forall (fun e => Z.of_N (fst e) < DState.d_alloc_n d) (DState.d_blocks d) ->
  DState.d_alloc_n d <= DState.d_alloc_n d1 ->
  LibBlkMap.lbl_rel (DState.d_blocks d2) LBL3 -> List.NoDup (map fst (DState.d_blocks d2)) ->
  GzCallConcU.gzc_RHEAPU st3 (LB ++ LBL3) m3 ->
  GzCallP.gz_bkeep d d2 LBL (GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g) ->
  GzCallP.gz_lkeep GzCallConcU.gzc_bmapU d d2 LBL LBL3 ->
  In k (LB ++ LBL) ->
  forall a, blk_addr k <= a < blk_addr k + blk_size k -> GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a.
Proof.
  intros d d1 d2 LB LBL LBL3 st3 m3 p g x k Bx XG R0 ND0 LT0 TM R2 ND2 RH3 BK LK IkE a Ha.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ RH3) as NDB.
  assert (NDL3 : List.NoDup (map blk_id LBL3)) by (rewrite map_app in NDB; exact (NoDup_app_remove_l _ _ NDB)).
  assert (Ik3 : In k LBL3) by exact (LibBlkMap.bmap_In _ _ _ _ Bx).
  apply in_app_or in IkE as [IkB|IkL]; [exfalso; exact (nodup_app_both_sp _ blk_id LB LBL3 k NDB IkB Ik3) |].
  destruct (lbl_in_bmap_sp _ _ k R0 ND0 IkL) as (x' & Bx').
  pose proof (LibBlkMapKeep.bmap_lookup _ _ _ _ R0 Bx') as Lx'.
  destruct (BK x' _ Lx') as [Kept|InX]; [| exact (InX k IkL eq_refl a Ha)].
  exfalso.
  pose proof (LK x' _ k Lx' Kept Bx') as Ik3'.
  assert (Bx2 : LibBlkMap.bmap (DState.d_blocks d2) LBL3 x' = Some k).
  { apply (LibBlkMapKeep.bmap_keep _ _ _ _ x' k R0 R2 NDL3 Bx'); [rewrite Kept, Lx'; reflexivity | exact Ik3']. }
  pose proof (bmap_inj_sp _ _ x x' k R2 ND2 NDL3 Bx Bx2) as Exx. subst x'.
  pose proof (GzKeepSeqP.lookup_some_mem_k _ _ _ Lx') as Mx. rewrite Forall_forall in LT0.
  pose proof (LT0 _ Mx) as Hlt. cbn [fst] in Hlt. lia.
Qed.





Definition TREP_sp0U (m : mem) (t : DslZlibS.zt) (LA : list block) (HA : Z -> option Z) : Prop :=
  DslZlibS.zt_heads t = [] /\ (forall k a, 0 < k -> HA k = Some a -> False).

 
Lemma trep_sp0U_init : forall m LA, TREP_sp0U m DslZlibS.zt_init LA (fun _ => None).
Proof. intros m LA. split; [reflexivity | intros k a _ E; discriminate E]. Qed.

 
Lemma srep_def_zc0_ha0_spU : forall m L HA pv z ds,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc.ZcRep0U.srep_def_zc0 m L HA pv z ds ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc.ZcRep0U.srep_def_zc0 m L (fun _ => None) pv z ds.
Proof.
  intros m L HA pv z ds [SH G0]. split; [| exact G0].
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRepU.srep_def_h, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRepU.srep_def_hz in SH |- *.
  destruct SH as (ds' & DQ & (S & p & gh & SA) & RST).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdTwinU.DEQs_f _ _ DQ) as F.
  assert (G' : DeflateState.ds_gzhead ds' = 0).
  { destruct F as (_ & _ & _ & _ & _ & E & _). rewrite E. exact G0. }
  destruct SA as (A1 & A2 & A3 & A4 & A5 & GA & A7).
  exists ds'. split; [exact DQ|]. split; [| exact RST].
  exists S, p, gh. split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [exact A5|].
  split; [| exact A7].
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZRepU.gzh_addr in GA |- *. rewrite G' in GA |- *. exact GA.
Qed.

Definition GZSETPARAMS_STACK_SU : Z := 16672.

Lemma gzsetparams_stack_leU : 0 <= GZSETPARAMS_STACK_SU <= GzCloseS.GZCLOSE_STACK_S.
Proof. unfold GZSETPARAMS_STACK_SU, GzCloseS.GZCLOSE_STACK_S. lia. Qed.

Lemma gzzero_depthU : GzWriteDSU.GZZERO_DEPTH_U = 16640.
Proof. vm_compute. reflexivity. Qed.

Lemma gzcomp_depthU : GzWriteDSU.GZCOMP_DEPTH_U = 16592.
Proof. vm_compute. reflexivity. Qed.

Section GzSetparamsWalkU.
  Context {rc : runConstT}.
   
  Let GSS32 : 32 <= GZSETPARAMS_STACK_SU := ltac:(unfold GZSETPARAMS_STACK_SU; lia).
  Let GSSZ : 32 + 16640 <= GZSETPARAMS_STACK_SU := ltac:(unfold GZSETPARAMS_STACK_SU; lia).
  Let GSE : 0 <= 8240 <= GZSETPARAMS_STACK_SU - 32 := ltac:(unfold GZSETPARAMS_STACK_SU; lia).
   
  Hypothesis WLFR : GzWriteRun.gz_write_lfr_stmt.
  Hypothesis ZRF : GzWriteRun.gz_zero_run_fine_stmt.
  Hypothesis CRB : GzWriteRun.gz_comp_run_bufs_stmt.
  

  Hypothesis GZE : @GzOpenSU.gz_error_spec_sU_stmtD rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                     GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
                     GzCallConcU.gzc_rauxv_okU (fun _ _ => False) GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
                     GzCallConcU.gzc_rclientU AddrUS.f_gz_error GzCallConcU.gzc_bmapU
                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC 8240.
  

  Hypothesis GZZ : @GzWriteAtSU.zzero_at5U rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
                     GzCallConcU.gzc_bmapU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
                     GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC GzWriteDSU.GZZERO_DEPTH_U 15.
   
  Hypothesis GZC : @GzWriteAtSUc.zcomp_at5U_c rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
                     GzCallConcU.gzc_bmapU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
                     GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU
                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC GzWriteDSU.GZCOMP_DEPTH_U GzWriteDS.GZCOMP_TICKS_D.
  

  Hypothesis DPT : forall ni, @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsNiStmtU.deflateParams_stmtU_ni rc
                                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc.ZcRep0U.srep_def_zc0
                                TREP_sp0U ni.

  

  Lemma gsp_dp_walk : forall (a0x a2x a3x : word) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 raX a0X t0e t1e t2e a4e a5e a6e a7e
                                t3e t4e t5e t6e : word) (F : bvmap 5 word) (fc0 fc : bv 32) (m m1 m2 : mem)
                                (st st1 : PState) (d d1 : DSS) (LB LBL LBL2 : list block) (p : Z) (g g1 : gzst)
                                (lv stg lo B TK : Z) (XX : Z -> Prop),
    GzCallP.gz_call_pre GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_lbl_relU
      GzCallConcU.gzc_sched_repU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
      GZSETPARAMS_STACK_SU GzSetparamsS.GZSETPARAMS_TICKS m st d LB LBL ra sp tp fc0 lo B ->
    gz_s32 lv -> gz_s32 stg ->
    GzStateP.gz_apart (LibBlkMap.bmap (DState.d_blocks d) LBL) g p -> GzStateP.blk_is (LibBlkMap.bmap (DState.d_blocks d) LBL) (gz_self g) p 248 -> GzStateP.gz_in_heap (LibBlkMap.bmap (DState.d_blocks d) LBL) g LBL ->
    p + 248 <= ATOP ->
    munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m1 -> wmono psegsUS m m1 ->
    rw_cells psegsUS m2 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
    GzCallP.gz_call_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
      GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
      (Z_to_bv 64 (bv_unsigned sp - 32)) tp LB LBL XX lo m1 st1 d1 m2 LBL2 fc B ->
    (forall a, XX a -> GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a) ->
    GzCallP.gz_bkeep d d1 LBL (GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g) ->
    GzCallP.gz_lkeep GzCallConcU.gzc_bmapU d d1 LBL LBL2 ->
    (forall b s k, gz_out g1 = Some (b, s) -> LibBlkMap.bmap (DState.d_blocks d1) LBL2 b = Some k -> In k (LB ++ LBL) ->
       forall a, blk_addr k <= a < blk_addr k + blk_size k -> GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a) ->
    (forall x k, In x (gz_strm_blks (gz_strm g1)) -> LibBlkMap.bmap (DState.d_blocks d1) LBL2 x = Some k -> In k (LB ++ LBL) ->
       forall a, blk_addr k <= a < blk_addr k + blk_size k -> GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a) ->
    gz_self g1 = gz_self g ->
    gz_mode g1 = GZ_WRITE -> GzStateP.gzrep psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m2 (LibBlkMap.bmap (DState.d_blocks d1) LBL2) p g1 ->
    gz_have g1 = 0 -> GzCallP.gz_whinv psegsUS m2 (LibBlkMap.bmap (DState.d_blocks d1) LBL2) p g1 -> GzStateP.gz_in_heap (LibBlkMap.bmap (DState.d_blocks d1) LBL2) g1 LBL2 ->
    gz_direct g1 = 0 ->
    GzCallP.gz_call_pre GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_lbl_relU
      GzCallConcU.gzc_sched_repU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
      (GZSETPARAMS_STACK_SU - 32) TK m2 st1 d1 LB LBL2 raX (Z_to_bv 64 (bv_unsigned sp - 32))
      tp fc lo B ->
    gz_size g1 <> 0 -> gz_avail_in g1 = 0 ->
    evt psegsUS
      (GzSetparamsS.gzsetparams_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
           GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
           GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL (DState.d_blocks d) p g lo m B d
         ((ZIface.Z_OK, gz_set_strategy stg (gz_set_level lv (GzSetparamsM.params_step g1 lv stg))), d1) st1)
      (MS (mkR raX (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp t0e t1e t2e (Z_to_bv 64 p) (Z_to_bv 64 lv) a0x
               (Z_to_bv 64 p) a2x a3x a4e a5e a6e a7e (Z_to_bv 64 stg) s3 s4 s5 s6 s7 s8 s9 s10
               s11 t3e t4e t5e t6e)
          F (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x104))) fc None m2 (seg_rom psegsUS)).
  Proof.
    intros a0x a2x a3x ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 raX a0X t0e t1e t2e a4e a5e a6e a7e t3e t4e t5e t6e F fc0 fc
      m m1 m2 st st1 d d1 LB LBL LBL2 p g g1 lv stg lo B TK XX
      PRE LS32 SS32 GAP BIS GIH PB MU1 WM1 C2 CPOST XFP BKX LKX FOUTw FSTRw FSLF GW1 GR2 HVX WH2 GIH2 DZ1 CPNX SZ0 AV0.
    pose proof PRE as PRE'.
    destruct PRE' as ((HRH & LREL & HNDp & HAUX & HSPB & (HSYS & ST & LOD & MI & HSAP & HTP164) & HERRP & HSCH & HATOP
                       & HBRK) & (HTP & SP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS)).
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32)) = bv_unsigned sp - 32)
      by (rewrite unsigned_lit by lia; reflexivity).
    pose proof CPOST as ((MI2 & STK2 & RAUX2 & RH2 & LREL2 & RP2 & SYSC2 & ERRC2 & SCH2 & KEEPL2) & (FRM2 & BRK2)
                         & ND2 & IDS2).
    pose proof (gzrep_cells_sp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m2 _ p g1 GR2)
      as (_ & CSIZE2 & _ & _ & CLV2 & CST2 & _ & _ & CAIN2 & BIS2 & P0 & P248 & GRG2 & _).
    pose proof GRG2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RLV2 & RST2 & _).
    pose proof WH2 as (W1g & _).
    pose proof W1g as ((_ & WANT2 & WANT3 & _ & _ & _ & _ & _ & SZ0F & SZNF) & _).
    pose proof GRG2 as (_ & _ & _ & _ & RSZ2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RAV2 & _).
    assert (RSZ : -2^31 <= gz_size g1 < 2^31 /\ -2^31 <= gz_avail_in g1 < 2^31).
    { unfold gz_u32 in RSZ2, RAV2. destruct (Z.eq_dec (gz_size g1) 0) as [Z0|Z0].
      - destruct (SZ0F Z0) as (_ & _ & _ & A0'). clear - Z0 A0'. lia.
      - destruct (SZNF Z0) as (ES & _ & [(A0' & _) | (q & _ & Q0 & AP & QS)] & _);
          [clear - ES A0' WANT2 WANT3 | clear - ES Q0 AP QS WANT2 WANT3]; lia. }
    match goal with |- evt _ ?Q _ => set (QQ := Q) end.
        pose proof W1g as (WOK1 & WX1).
        pose proof WOK1 as (_ & WW2 & WW3 & _ & _ & _ & _ & _ & _ & SN1).
        destruct (SN1 SZ0) as (Esz1 & _ & _ & _ & D01).
        destruct (D01 DZ1) as (bo & os & z & ds & q & Eo & Los & Bos & ES & GH & WS0 & LB0 & HP & Enx & N0 & Nq & Qs & Eao).
        pose proof WX1 as (_ & WXD & _). destruct (WXD z ds ES) as (CK & DV).
        destruct (DeflateGz.deflateParams_pm GzHeader.gz_header_zero ds
                    (ZIface.mkZCall (GzWrite_m.in_src g1 []) (gz_avail_out g1) z) lv stg) as [ds' zr] eqn:EP.
        assert (EP0 : DeflateGz.deflateParams_pm GzHeader.gz_header_zero ds (ZIface.mkZCall [] (gz_avail_out g1) z) lv stg
                      = (ds', zr)) by (rewrite <- (in_src_nil_sp g1 AV0); exact EP).
        pose proof (params_consumed0_sp g1 z ds lv stg WOK1 ES DV AV0) as C0. rewrite EP in C0. cbn [snd] in C0.
         
         
        assert (EAO1 : gz_avail_out g1 = GzWrite_m.zlen os - q) by (clear - Eao Esz1 Los; lia).
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflBridgeU.gzrep_dcall_pre_dU m2 _ p g1 z ds bo os q GR2 GW1 SZ0 ES Eo Enx EAO1)
          as (ia & NI & kout & j2 & LK & (HA & SRD) & DB & CUR & _ & RO & Q0 & OSB & _).
        rewrite AV0 in CUR.
        assert (QA : q + gz_avail_out g1 <= blk_size kout) by (clear - EAO1 OSB; lia).
        assert (AO0 : 0 <= gz_avail_out g1) by (clear - Eao Qs; lia).
        assert (AO31 : gz_avail_out g1 < 2^31) by (clear - Eao Esz1 Q0 WW3; lia).
        assert (GIH2a : GzStateP.gz_in_heap (LibBlkMap.bmap (DState.d_blocks d1) LBL2) g1 (LB ++ LBL2))
          by exact (gz_in_heap_app_sp _ g1 LB LBL2 GIH2).
        pose proof GIH2 as (_ & GIN2 & _).
        assert (IBO : In bo (gz_blks g1))
          by (unfold gz_blks; rewrite Eo; apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; left;
              reflexivity).
        destruct (GIN2 bo IBO) as (ko & Lko & Iko). rewrite LK in Lko. injection Lko as <-.
        assert (Iko2 : In kout (LB ++ LBL2)) by (apply in_or_app; right; exact Iko).
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ RH2 Iko2) as (KA0 & _ & KN0 & KAT & KIMG).
        pose proof BIS2 as (ks2 & Hks2 & Aks2 & Nks2).
        destruct (GIN2 (gz_self g1) ltac:(unfold gz_blks; left; reflexivity)) as (ks2' & Hks2' & Iks2).
        rewrite Hks2 in Hks2'. injection Hks2' as <-.
        assert (Iks22 : In ks2 (LB ++ LBL2)) by (apply in_or_app; right; exact Iks2).
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ RH2 Iks22) as (SA0 & _ & SN0 & SAT & SIMG).
        assert (PIMG : p + 248 <= AddrUS.img_lo \/ AddrUS.img_hi <= p) by (clear - Aks2 Nks2 SIMG; lia).
        destruct (srep_hz_facts_sp _ _ _ _ _ _ _ _ _ SRD) as (R4 & RDI).
        pose proof (params_blk_sp _ _ _ _ _ _ _ _ _ _ _ _ _ _ SRD DV GH HP (conj AO0 AO31) DB EP0) as DB'.
        pose proof (ZDefKeepG.deflateParams_pm_facts _ _ _ _ _ _ _ EP CK) as (BK' & _).
        assert (EDB : gz_def_blks ds' = gz_def_blks ds).
        { unfold DeflInvBk.bk in BK'. injection BK' as B1 B2 B3 B4 B5 _ _ _. unfold gz_def_blks. rewrite B1, B2, B3, B4, B5.
          reflexivity. }
         
        assert (SPK16 : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32)) mod 16 = 0).
        { rewrite USP. replace (bv_unsigned sp - 32) with (bv_unsigned sp + (-2) * 16) by lia.
          rewrite Z_mod_plus_full. exact SP16. }
        assert (ZDP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.zd_pre m2 lo (Z_to_bv 64 (bv_unsigned sp - 32))
                        (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x114))) fc).
        { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.zd_pre,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZD_STACK_U.
          split; [exact MI2|]. split; [exact STK2|]. split; [rewrite USP; clear - LOD GSSZ; lia|].
          split; [exact SPK16|]. split; [vm_compute; reflexivity | exact FRM2]. }
        assert (PRL2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.ArmStmtSU.prelro_cells0 m2).
        { pose proof CPNX as (_ & (_ & _ & _ & _ & _ & PRX & _)). exact PRX. }
        assert (FLB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdNoGuardU.rdi_params_flush_ok
                         (DslZlib.hd_lookup (DslZlibS.zt_heads DslZlibS.zt_init) (DeflateState.ds_gzhead ds)) ds z lv stg
                         (gz_avail_out g1) RDI).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiBlkDefU.lf2_d2_false ds lv stg (proj1 DB)) as D2F.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiBlkDefU.symlo_c1_false ds lv stg (proj2 DB)) as C1F.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflBridgeU.gz_outp_below_dU st1 (LB ++ LBL2) m2 _ p g1 z ds bo os kout q (gz_avail_out g1)
                      GIH2a RH2 BIS2 ES Eo LK Q0 AO0 QA) as OBW.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflBridgeU.gz_stk_apart_dU st1 (LB ++ LBL2) m2 _ p g1 z ds lo (Z_to_bv 64 (bv_unsigned sp - 32))
                      GIH2a RH2 BIS2 ES HATOP) as SKA.
        pose proof (gzrep_apart_sp _ _ m2 _ p g1 GR2) as GAP2.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflBridgeU.gz_dwin_apart_dU st1 (LB ++ LBL2) m2 _ p g1 z ds bo os kout q (gz_avail_out g1) lo
                      (bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32))) GIH2a RH2 GAP2 BIS2 ES Eo LK Q0 AO0 QA HATOP)
          as (DJS & DJP & DJI & DJM & DJO).
         
        apply (gsp_fc QQ p m2 F fc raX (Z_to_bv 64 (bv_unsigned sp - 32))
                 gp tp t0e t1e t2e (Z_to_bv 64 p) (Z_to_bv 64 lv) a0x a2x a3x a4e a5e a6e a7e
                 (Z_to_bv 64 stg) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3e t4e t5e t6e MI2 P0 P248).
        eapply (evt_cut psegsUS).
        { exact (DPT NI _ (fun _ => None) [] DslZlibS.zt_init m2 F fc (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x114)))
                   (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp t0e t1e t2e (Z_to_bv 64 p) (Z_to_bv 64 lv) a3x
                   a4e a5e a6e a7e (Z_to_bv 64 stg) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3e t4e t5e t6e
                   lo (p + 136) lv stg (blk_addr kout + q) (gz_avail_out g1) z ds j2
                   (srep_def_zc0_ha0_spU _ _ _ _ _ _ (conj SRD GH)) (trep_sp0U_init m2 []) ZDP SKA PRL2 HATOP ltac:(clear - PIMG; lia) CUR RO (conj AO0 AO31)
                   ltac:(clear - KIMG Q0 QA; lia) ltac:(clear - KA0 Q0; lia) ltac:(right; clear - KAT QA HATOP; lia)
                   ltac:(unfold gz_s32 in LS32; exact LS32) ltac:(unfold gz_s32 in SS32; exact SS32)
                   FLB D2F C1F OBW ltac:(clear - HSPB HB47 USP; rewrite USP; lia)
                   ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZSTRM_SIZE; clear - P248 PB HA1; lia)
                   ltac:(clear - KAT QA HA1; lia)
                   (fun m' _ => trep_sp0U_init m' []) HP (fun GN => False_ind _ (GN GH))). }
        intros ms3 POST3.
        change (DslZlib.hd_lookup (DslZlibS.zt_heads DslZlibS.zt_init) (DeflateState.ds_gzhead ds)) with GzHeader.gz_header_zero
          in POST3.
        rewrite EP0 in POST3. cbv beta iota in POST3.
        destruct POST3 as (t0d & t1d & t2d & a1d & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d & fcd & m3 &
                           -> & FRM3 & RCR & MU3 & WM3 & MI3 & STK3 & (SRD3 & _) & CUR3 & (junk' & RO3) & OL3 & OB3 & HD3).
        rewrite <- app_assoc in MU3. cbn [app] in MU3.
        assert (OLz : GzWrite_m.zlen (ZIface.zr_output zr) <= gz_avail_out g1) by exact OL3.
         
        assert (WFP : forall iv a, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.strm_ivls
                                            (LibBlkMap.bmap (DState.d_blocks d1) LBL2) (p + 136) ds
                                          ++ [(blk_addr kout + q, blk_addr kout + q + gz_avail_out g1)]) ->
                        fst iv <= a < snd iv ->
                        (GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a
                         \/ exists k, In k LBL2 /\ (In k (LB ++ LBL) -> GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a)
                                      /\ blk_addr k <= a < blk_addr k + blk_size k)
                        /\ GzCallP.gz_in_blks LBL2 a).
        { intros iv a Hiv Ha.
          refine (dwin_in_fp_g (LB ++ LBL) LBL2 _ _ p g g1 z ds bo os kout q (gz_avail_out g1) a
                    FOUTw FSTRw GIH2 BIS2 ES Eo LK Q0 QA _).
          exists iv. split; [exact Hiv | exact Ha]. }
        assert (WBL : forall iv a, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.strm_ivls
                                            (LibBlkMap.bmap (DState.d_blocks d1) LBL2) (p + 136) ds
                                          ++ [(blk_addr kout + q, blk_addr kout + q + gz_avail_out g1)]) ->
                        fst iv <= a < snd iv -> a < ATOP).
        { intros iv a Hiv Ha. destruct (WFP iv a Hiv Ha) as (_ & (k & Ik & Hk)).
          pose proof (GzCallConcU.gzc_rheap_belowU _ _ _ _ RH2 (in_or_app _ _ _ (or_intror Ik))) as KB.
          clear - Hk KB. lia. }
         
        assert (CLS2 : rw_cells psegsUS m2 (p + 96) [GzStateP.c4 (gz_level g1); GzStateP.c4 (gz_strategy g1)]).
        { apply (rw_cells_app_sp m2 (p + 96) [GzStateP.c4 (gz_level g1)] [GzStateP.c4 (gz_strategy g1)] CLV2).
          replace (p + 96 + Z.of_nat (cells_size [GzStateP.c4 (gz_level g1)])) with (p + 100)
            by (cbn [cells_size csize GzStateP.c4 Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; lia).
          exact CST2. }
        assert (CLS3 : rw_cells psegsUS m3 (p + 96) [GzStateP.c4 (gz_level g1); GzStateP.c4 (gz_strategy g1)]).
        { eapply rw_cells_transport; [exact CLS2 | exact MU3 | exact WM3 |].
          cbn [cells_size csize GzStateP.c4 Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
          exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflBridgeU.disjoint_from_sub_dU _ p 136 (p + 96) 8 DJS ltac:(lia) ltac:(lia) ltac:(lia)). }
        assert (C3 : rw_cells psegsUS m3 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra]).
        { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsCFrame.rw_cells_agree_pw m2 m3 _ _ C2). intros a Ha.
          cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha.
          apply MU3. rewrite (wa_unsigned a) by (clear - Ha SPR LOD HATOP HA0 GSS32; lia).
          apply outside_of_sp. intros iv Hiv Hx. apply in_app_or in Hiv. destruct Hiv as [Hiv|Hiv].
          - pose proof (WBL iv a (in_or_app _ _ _ (or_introl Hiv)) Hx) as H. clear - Ha HATOP LOD GSS32 H. lia.
          - destruct Hiv as [<-|[<-|[]]].
            + pose proof (WBL _ a (in_or_app _ _ _ (or_intror (in_eq _ _))) Hx) as H.
              clear - Ha HATOP LOD GSS32 H. lia.
            + cbn [fst snd] in Hx. rewrite USP in Hx. clear - Ha Hx. lia. }
        pose proof (zs_cursors_cells_sp m3 p _ _ _ _ CUR3) as (CNI3 & CAI3 & CNO3 & CAO3).
         
        assert (GR3 : GzStateP.gzrep psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m3
                        (LibBlkMap.bmap (DState.d_blocks d1) LBL2) p (GzSetparamsM.params_step g1 lv stg)).
        { rewrite (params_step_dupd_sp g1 z ds lv stg ds' zr ES EP), C0.
          assert (CAI3' : rw_cells psegsUS m3 (p + 144) [C4 (Z_to_bv 64 (gz_avail_in g1 - 0))])
            by (rewrite AV0; exact CAI3).
          exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflBridgeU.gzrep_dupd_dU m2 m3 _ p g1 z ds (ZIface.zr_strm zr) ds' (ZIface.zr_output zr) 0 bo os q kout _ NI
                   junk' GR2 GW1 SZ0 ES Eo Enx EAO1 LK ltac:(rewrite AV0; lia) OLz OB3 EDB DB' MU3 WM3 PIMG
                   DJS DJP DJI DJM DJO (ex_intro _ (fun _ => None) SRD3) CNI3 CAI3' CNO3 CAO3
                   (fun H => False_ind _ (H ltac:(rewrite AV0; lia))) RO3). }
         
        replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x114))))
          with (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x114))) by (apply bv_eq; vm_compute; reflexivity).
        apply (gsp_10c QQ m3 F fcd (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x114))) (Z_to_bv 64 (bv_unsigned sp - 32))
                 gp tp t0d t1d t2d (Z_to_bv 64 p) (Z_to_bv 64 lv) (Z_to_bv 64 (ZIface.zr_rc zr)) a1d a2d a3d a4d a5d a6d a7d
                 (Z_to_bv 64 stg) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3d t4d t5d t6d MI3).
        apply (gsp_118 QQ p (bv_unsigned sp) lv stg (gz_level g1) (gz_strategy g1) m3 F fcd ra s0 s1 s2
                 (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x114))) gp tp t0d t1d t2d (Z_to_bv 64 p) (Z_to_bv 64 lv)
                 (Z_to_bv 64 (ZIface.zr_rc zr)) a4d a5d a6d a7d (Z_to_bv 64 stg) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3d t4d t5d t6d
                 CLS3 C3 MI3 P0); [clear - PB HATOP LOD GSS32; lia | clear - SPR; lia |].
        intros m4 CLS4 MU4 WM4 MI4.
        apply evt_done. unfold QQ.
         
        assert (C4m : rw_cells psegsUS m4 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra]).
        { eapply rw_cells_transport; [exact C3 | exact MU4 | exact WM4 |].
          cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. split; [| exact I].
          right. clear - PB HATOP LOD GSS32; lia. }
        pose proof (GzSetparamsRunPf.params_step_blks g1 lv stg ltac:(intros z1 ds1 EZ1; exact (proj1 (WXD z1 ds1 EZ1))))
          as (PBK & PSF).
        assert (AG4 : forall a, GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d1) LBL2) p (GzSetparamsM.params_step g1 lv stg) a ->
                        ~ (p + 96 <= a < p + 104) -> m4 (wa a) = m3 (wa a)).
        { intros a Ha Hn. apply MU4. cbn [outside]. split; [| exact I].
          destruct Ha as [Ha|(b & k & Ib & _ & Hk & Hr)].
          - rewrite wa_unsigned by (clear - Ha P0 P248; lia). exact Hn.
          - rewrite PBK in Ib. destruct (GIN2 b Ib) as (k' & Hk' & Ik'). rewrite Hk in Hk'. injection Hk' as <-.
            destruct (GzCallConcU.gzc_rheap_belowU st1 (LB ++ LBL2) m2 k RH2 (in_or_app _ _ _ (or_intror Ik')))
              as (K0 & KS & K1).
            rewrite wa_unsigned by (clear - Hr K0 KS K1 HA1; lia). exact Hn. }
        assert (GR4 : GzStateP.gzrep psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m4
                        (LibBlkMap.bmap (DState.d_blocks d1) LBL2) p
                        (gz_set_strategy stg (gz_set_level lv (GzSetparamsM.params_step g1 lv stg))))
          by exact (gzrep_lvst_agree_sp m3 m4 _ p _ lv stg GR3 LS32 SS32 AG4 CLS4).
        pose proof (gz_set_lvst_fields_sp lv stg (GzSetparamsM.params_step g1 lv stg))
          as (FMo & FHa & FSz & FIn & FNi & FBl & FSe).
        assert (WH4 : GzCallP.gz_whinv psegsUS m4 (LibBlkMap.bmap (DState.d_blocks d1) LBL2) p
                        (gz_set_strategy stg (gz_set_level lv (GzSetparamsM.params_step g1 lv stg)))).
        { split; [exact (params_wokw_sp g1 z ds lv stg ds' zr W1g SZ0 AV0 ES EP OLz HD3) |].
          intros _. destruct WH2 as (_ & W136'). destruct (W136' SZ0) as (b & s & k & IN & Lk & C136).
          exists b, s, k. rewrite FIn, FNi.
          rewrite (params_step_dupd_sp g1 z ds lv stg ds' zr ES EP), C0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflBridgeU.gz_dupd_in, gz_dupd_next_in_sp,
            ptr_add0_sp.
          split; [exact IN|]. split; [exact Lk|].
           
          pose proof (zs_cursors_cells_sp m2 p _ _ _ _ CUR) as (CNI2 & _ & _ & _).
          unfold GzStateP.c8 in C136.
          pose proof (rw_cells_C8_eq_sp _ _ _ _ CNI2 C136) as ENI.
          eapply rw_cells_transport; [| exact MU4 | exact WM4 |].
          - unfold GzStateP.c8. rewrite <- ENI. exact CNI3.
          - cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. split; [| exact I]. right. lia. }
        assert (FX : forall a, XX a \/
                               GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a ->
                               GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a).
        { intros a [Ha|Ha]; [exact (XFP a Ha) | exact Ha]. }
         
        assert (BLW0 : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
          by (intros k Hk; exact (proj2 (proj2 (GzCallConcU.gzc_rheap_belowU _ _ _ _ HRH Hk)))).
        assert (FR3 : forall x : word, ~ (lo <= bv_unsigned x < bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32))) ->
                        ~ GzCallP.gz_in_blks (LB ++ LBL2) (bv_unsigned x) -> m3 x = m2 x).
        { intros x H1 H2. apply MU3. apply outside_of_sp. intros iv Hiv Hx. apply in_app_or in Hiv.
          destruct Hiv as [Hiv|[<-|[<-|[]]]].
          - apply H2. destruct (WFP iv (bv_unsigned x) (in_or_app _ _ _ (or_introl Hiv)) Hx) as (_ & (k & Ik & Hk)).
            exists k; split; [apply in_or_app; right; exact Ik | exact Hk].
          - apply H2. destruct (WFP _ (bv_unsigned x) (in_or_app _ _ _ (or_intror (in_eq _ _))) Hx)
              as (_ & (k & Ik & Hk)).
            exists k; split; [apply in_or_app; right; exact Ik | exact Hk].
          - cbn [fst snd] in Hx. exact (H1 Hx). }
        

        assert (RP3 : GzCallConcU.gzc_rpresU (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32)))
                        (fun a => (XX a \/ GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a)
                                  \/ GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU tp a) m2 m3).
        { refine (rpres_fresh_sp st1 LB LBL LBL2 _ _ _ m2 m3 RH2 _ _ _ MU3 WM3).
          - intros k Hk. destruct (KEEPL2 k Hk) as [H|H]; [left; exact H | right; intros a Ha; left; left; exact (H a Ha)].
          - rewrite USP. clear - HATOP LOD GSSZ. lia.
          - intros iv a Hiv Ha. apply in_app_or in Hiv. destruct Hiv as [Hiv|[<-|[<-|[]]]].
            + destruct (WFP iv a (in_or_app _ _ _ (or_introl Hiv)) Ha) as ([F1|(kf & If & Ef & Af)] & _);
                [left; left; right; exact F1 |].
              right; right. exists kf. split; [exact If|]. split; [intros IE; left; right; exact (Ef IE) | exact Af].
            + destruct (WFP _ a (in_or_app _ _ _ (or_intror (in_eq _ _))) Ha) as ([F1|(kf & If & Ef & Af)] & _);
                [left; left; right; exact F1 |].
              right; right. exists kf. split; [exact If|]. split; [intros IE; left; right; exact (Ef IE) | exact Af].
            + cbn [fst snd] in Ha. right; left. split; [clear - Ha HATOP; lia | exact (proj2 Ha)]. }
        pose proof CPOST as (DP2 & (_ & BRK2') & ND2' & IDS2').
        assert (CP3 : GzCallP.gz_call_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                        GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
                        GzCallConcU.gzc_rauxv_okU (Z_to_bv 64 (bv_unsigned sp - 32)) tp LB LBL
                        (fun a => XX a
                                  \/ GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a)
                        lo m1 st1 d1 m3 LBL2 fcd B).
        { split; [| split; [split; [exact FRM3 | exact BRK2'] | split; [exact ND2' | exact IDS2']]].
          apply (dpost_ext_sp_f (Z_to_bv 64 (bv_unsigned sp - 32)) tp LB LBL _ _ lo B m1 m2 m3 st1 d1 LBL2 HTP HATOP
                   ltac:(rewrite USP; clear - LOD GSSZ; lia) ltac:(rewrite USP; clear - HSPB; lia) BLW0 DP2 FR3 RP3 WM3 MI3
                   STK3). }
        unfold GzSetparamsS.gzsetparams_post. cbv beta iota.
        do 14 eexists. exists F, fcd, m4, LBL2.
        split; [rewrite Z_to_bv_bv_unsigned; reflexivity |].
        split.
        { refine (GzDpostSeqP.gz_call_post_seq_wf GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                    GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
                    GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
                    GzCallConcU.gzc_rheap_hstoreU GzCallConcU.gzc_rheap_belowU GzCallConcU.gzc_rpres_xU
                    GzCallConcU.gzc_rauxv_hstoreU GzCallConcU.gzc_sched_frameU GzCallConcU.gzc_sched_belowU
                    GzCallConcU.gzc_heap_apart_xsysU GzCallConcU.gzc_rpres_transU GzCallConcU.gzc_rpres_weakenU
                    GzRpresLawsU.gz_rpres_shiftU
                    GZSETPARAMS_STACK_SU GzSetparamsS.GZSETPARAMS_TICKS m st d LB LBL ra sp
                    (Z_to_bv 64 (bv_unsigned sp - 32)) tp fc0 fcd lo B m1 m3 m4
                    (fun a => XX a
                              \/ GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a) _ st1 d1 LBL2 PRE
                    _ _ WM1 CP3 _ WM4 MI4 _ _).
          - rewrite USP. lia.
          - intros x Hx _. apply MU1. cbn [outside]. split; [rewrite USP in Hx; clear - Hx; lia | exact I].
          - intros x _ Hn. apply MU4. cbn [outside]. split; [| exact I]. intros Hin. apply Hn. split.
            + left. clear - Hin; lia.
            + exists ks2. split; [apply in_or_app; right; exact Iks2 | clear - Hin Aks2 Nks2; lia].
          - rewrite USP. pose proof (stk_of_rw_cells psegsUS m4 _ _ C4m) as H.
            cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H.
            replace (bv_unsigned sp - 32 + 32) with (bv_unsigned sp) in H by lia. exact H.
          - intros a Ha. left. exact (FX a Ha). }
        split.
        { exact BKX. }
        split; [exact LKX |].
        split.
        2: { unfold GzStateP.gz_in_heap. rewrite FBl, PBK. exact GIH2. }
        split; [exact GR4 |].
        split; [intros HR; exfalso; rewrite FMo, GzSetparamsRunPf.params_step_mode, GW1 in HR; discriminate HR |].
        intros _. split; [rewrite FHa, (params_step_dupd_sp g1 z ds lv stg ds' zr ES EP), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflBridgeU.gz_dupd_have;
                          exact HVX |].
        exact WH4.
  Qed.

  

  Lemma gsp_comp_walk : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 raX a0X t0e t1e t2e a4e a5e a6e a7e
                                t3e t4e t5e t6e : word) (F : bvmap 5 word) (fc0 fc : bv 32) (m m1 m2 : mem)
                                (st st1 : PState) (d d1 : DSS) (LB LBL LBL2 : list block) (p : Z) (g g1 : gzst)
                                (lv stg lo B TK : Z) (XX : Z -> Prop),
    GzCallP.gz_call_pre GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_lbl_relU
      GzCallConcU.gzc_sched_repU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
      GZSETPARAMS_STACK_SU GzSetparamsS.GZSETPARAMS_TICKS m st d LB LBL ra sp tp fc0 lo B ->
    gz_s32 lv -> gz_s32 stg ->
    GzStateP.gz_apart (LibBlkMap.bmap (DState.d_blocks d) LBL) g p -> GzStateP.blk_is (LibBlkMap.bmap (DState.d_blocks d) LBL) (gz_self g) p 248 -> GzStateP.gz_in_heap (LibBlkMap.bmap (DState.d_blocks d) LBL) g LBL ->
    p + 248 <= ATOP ->
    munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m1 -> wmono psegsUS m m1 ->
    rw_cells psegsUS m2 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
    GzCallP.gz_call_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
      GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
      (Z_to_bv 64 (bv_unsigned sp - 32)) tp LB LBL XX lo m1 st1 d1 m2 LBL2 fc B ->
    (forall a, XX a -> GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a) ->
    GzCallP.gz_bkeep d d1 LBL (GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g) ->
    GzCallP.gz_lkeep GzCallConcU.gzc_bmapU d d1 LBL LBL2 ->
    (forall b k, In b (gz_blks g1) -> b <> gz_self g -> LibBlkMap.bmap (DState.d_blocks d1) LBL2 b = Some k ->
       In k (LB ++ LBL) -> forall a, blk_addr k <= a < blk_addr k + blk_size k ->
       GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a) ->
    gz_self g1 = gz_self g ->
    gz_mode g1 = GZ_WRITE -> GzStateP.gzrep psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m2 (LibBlkMap.bmap (DState.d_blocks d1) LBL2) p g1 ->
    gz_have g1 = 0 -> GzCallP.gz_whinv psegsUS m2 (LibBlkMap.bmap (DState.d_blocks d1) LBL2) p g1 -> GzStateP.gz_in_heap (LibBlkMap.bmap (DState.d_blocks d1) LBL2) g1 LBL2 ->
    gz_direct g1 = 0 ->
    GzCallP.gz_call_pre GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_lbl_relU
      GzCallConcU.gzc_sched_repU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
      (GZSETPARAMS_STACK_SU - 32) TK m2 st1 d1 LB LBL2 raX (Z_to_bv 64 (bv_unsigned sp - 32))
      tp fc lo B ->
    DState.d_alloc_n d <= DState.d_alloc_n d1 -> 8 <= TK ->
    gz_size g1 <> 0 -> gz_avail_in g1 <> 0 ->
    GzRunFacts.gz_runL 1 1 ZHooksD.G0
      (fun hk => GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 [] ZIface.Z_BLOCK) (gz_blks g1)
      (fun r kept => GzWriteRun.wrel g1 (fst r) kept /\ gz_size (snd (fst r)) = gz_size g1) ->
    GzRunFacts.gz_runL 1 1 ZHooksD.G0
      (fun hk => GzWrite_m.gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 ZIface.Z_BLOCK) (gz_blks g1)
      (fun r kept => fst r <> -1 -> gz_avail_in (snd r) = 0) ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => gsp_tail hk lv stg g1) d1) st1
      (GzSetparamsS.gzsetparams_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
           GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
           GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL (DState.d_blocks d) p g lo m B d)
      (MS (mkR raX (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp t0e t1e t2e (Z_to_bv 64 p) (Z_to_bv 64 lv) a0X
               (Z_to_bv 64 p) (Z_to_bv 64 stg) (Z_to_bv 64 lv) a4e a5e a6e a7e (Z_to_bv 64 stg) s3 s4 s5 s6 s7 s8 s9 s10
               s11 t3e t4e t5e t6e)
          F (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xdc))) fc None m2 (seg_rom psegsUS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 raX a0X t0e t1e t2e a4e a5e a6e a7e t3e t4e t5e t6e F fc0 fc
      m m1 m2 st st1 d d1 LB LBL LBL2 p g g1 lv stg lo B TK XX
      PRE LS32 SS32 GAP BIS GIH PB MU1 WM1 C2 CPOST XFP BKX LKX G1FP FSLF GW1 GR2 HVX WH2 GIH2 DZ1 CPNX TM TK8 SZ0 AV0
      XRUN XDR.
    pose proof PRE as PRE'.
    destruct PRE' as ((HRH & LREL & HNDp & HAUX & HSPB & (HSYS & ST & LOD & MI & HSAP & HTP164) & HERRP & HSCH & HATOP
                       & HBRK) & (HTP & SP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS)).
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32)) = bv_unsigned sp - 32)
      by (rewrite unsigned_lit by lia; reflexivity).
    pose proof CPOST as ((MI2 & STK2 & RAUX2 & RH2 & LREL2 & RP2 & SYSC2 & ERRC2 & SCH2 & KEEPL2) & (FRM2 & BRK2)
                         & ND2 & IDS2).
    pose proof (gzrep_cells_sp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m2 _ p g1 GR2)
      as (_ & CSIZE2 & _ & _ & _ & _ & _ & _ & CAIN2 & BIS2 & P0 & P248 & GRG2 & _).
    pose proof WH2 as (W1g & _).
    pose proof W1g as ((_ & WANT2 & WANT3 & _ & _ & _ & _ & _ & SZ0F & SZNF) & _).
    pose proof GRG2 as (_ & _ & _ & _ & RSZ2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RAV2 & _).
    assert (RSZ : -2^31 <= gz_size g1 < 2^31 /\ -2^31 <= gz_avail_in g1 < 2^31).
    { unfold gz_u32 in RSZ2, RAV2. destruct (Z.eq_dec (gz_size g1) 0) as [Z0|Z0].
      - destruct (SZ0F Z0) as (_ & _ & _ & A0'). clear - Z0 A0'. lia.
      - destruct (SZNF Z0) as (ES & _ & [(A0' & _) | (q & _ & Q0 & AP & QS)] & _);
          [clear - ES A0' WANT2 WANT3 | clear - ES Q0 AP QS WANT2 WANT3]; lia. }
    pose proof CPNX as (_ & (_ & _ & _ & _ & _ & _ & _ & _ & HAN1 & HAT1 & _ & _)).
     
    assert (SW1 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1))) by exact (SysCellsP.sys_cells_wf psegsUS _ m2 _ SYSC2).
    destruct (XRUN (ZHooksS.gs0 d1) SW1)
      as ([[r2 g2] e2] & ghx & es & EX & LX & SX & CX & EVX & TX & NX & _ & _ & SWX & RX2).
    destruct ghx as [tx scx cfx sx ex lx].
    cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs_log ZHooksS.gs0] in LX, SX, CX, TX, SWX, EVX.
    subst scx cfx. rewrite app_nil_r in LX.
    destruct RX2 as (WRX & SZX). cbn [fst snd] in SZX.
    cbv beta in EX.
    assert (EMX : GzWrite_m.gz_comp_m HK0 (GzErrorS.gz_error_h HK0) StrError.strerror_m g1 ZIface.Z_BLOCK (ZHooksS.gs0 d1)
                  = Prog.MRet ((r2, g2), ZHooksS.mkGS tx (DState.d_sched32 d1) (DState.d_cfg d1) sx ex lx)).
    { cbv [GzWrite_m.gz_comp_m ZIface.sbind]. rewrite EX. reflexivity. }
    destruct (XDR (ZHooksS.gs0 d1) SW1) as (am & ghm & esm & EM & _ & _ & _ & _ & _ & _ & _ & _ & _ & DRM).
    cbv beta in EM. rewrite EMX in EM. injection EM as <- _. cbn [fst snd] in DRM.
     
    apply (zliftS_run_eq_sp _ (fun hk => ZIface.sbind
             (GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 [] ZIface.Z_BLOCK)
             (fun rx => let '(r, g', _) := rx in
                if r =? -1 then ZIface.sret (gz_err g', g')
                else ZIface.sret (ZIface.Z_OK, gz_set_strategy stg (gz_set_level lv (GzSetparamsM.params_step g' lv stg))))));
      [cbv beta; rewrite (gsp_tail_comp HK0 lv stg g1 (ZHooksS.gs0 d1) (r2, g2) _ SZ0 AV0 EMX);
       cbv [GzWrite_m.gz_comp_m ZIface.sbind]; rewrite EX; reflexivity |].
     
    apply (Monad.implM_evt psegsUS _ st1 _
             (fun ms' => ms' = MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xf8))) (Z_to_bv 64 (bv_unsigned sp - 32))
                                     gp tp t0e t1e t2e (Z_to_bv 64 p) (Z_to_bv 64 lv) (Z_to_bv 64 p) (Z_to_bv 64 5)
                                     (Z_to_bv 64 stg) (Z_to_bv 64 lv) a4e a5e a6e a7e (Z_to_bv 64 stg) s3 s4 s5 s6 s7 s8 s9
                                     s10 s11 t3e t4e t5e t6e)
                                F (Z_to_bv 64 AddrUS.f_gz_comp) fc None m2 (seg_rom psegsUS))).
    { apply (gsp_d4 _ p (gz_size g1) (gz_avail_in g1) m2 F fc raX (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp t0e t1e t2e
               (Z_to_bv 64 p) (Z_to_bv 64 lv) a0X (Z_to_bv 64 stg) (Z_to_bv 64 lv) a4e a5e a6e a7e (Z_to_bv 64 stg)
               s3 s4 s5 s6 s7 s8 s9 s10 s11 t3e t4e t5e t6e CSIZE2 CAIN2 MI2 P0 P248 (proj1 RSZ) (proj2 RSZ));
        [intros a0x SZE; exfalso; exact (SZ0 SZE) | intros a0x _ AVE; exfalso; exact (AV0 AVE) | intros _ _].
      apply evt_done. reflexivity. }
    intros ms4 ->.
    eapply (zseq_sp (fun hk => GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 [] ZIface.Z_BLOCK)
              (fun rx hk => let '(r, g', _) := rx in
                 if r =? -1 then ZIface.sret (gz_err g', g')
                 else ZIface.sret (ZIface.Z_OK, gz_set_strategy stg (gz_set_level lv (GzSetparamsM.params_step g' lv stg))))
              d1 (r2, g2, e2) tx sx ex lx
              (if r2 =? -1 then (gz_err g2, g2)
               else (ZIface.Z_OK, gz_set_strategy stg (gz_set_level lv (GzSetparamsM.params_step g2 lv stg))))
              (ZHooksS.mkGS tx (DState.d_sched32 d1) (DState.d_cfg d1) sx ex []));
      [ exact EX | cbv beta iota; destruct (r2 =? -1); reflexivity | reflexivity | reflexivity
      | cbv beta iota; destruct (r2 =? -1); apply GzRunFacts.gz_lfr_ret | | ].
    -  
      eapply (GzKeepSeqP.zliftS_oldkeep_runLd raw_malloc raw_free psegsUS _ ZHooksD.G0 _ (fun _ => 1) 1 d1 (gz_blks g1) _ 1
               st1 _ _ (GzRunFacts.gz_runLd_of_runL _ _ _ _ _ _ XRUN) SW1).
      + intros a. lia.
      + pose proof GIH2 as (NDg & _ & _). apply NoDup_ListNoDup. exact NDg.
      + intros x Hx. pose proof GIH2 as (_ & HIN2 & _). destruct (HIN2 x Hx) as (k & Lk & _).
        exact (GzKeepSeqP.lookup_some_in_k _ _ _ (LibBlkMapKeep.bmap_lookup _ _ _ _ LREL2 Lk)).
      + exact ND2.
      + exact (proj1 IDS2).
      + exact HAN1.
      + lia.
      + eapply GZC.
        * rewrite unsigned_lit by lia. reflexivity.
        * vm_compute. reflexivity.
        * cbv [ZIface.Z_BLOCK]. lia.
        * apply GzWriteS.gz_whandle_whandle_c.
          split; [exact GW1 |]. split; [exact GR2 |]. split; [exact HVX |]. split; [exact WH2 | exact GIH2].
        * intros a EN _. exfalso.
          pose proof W1g as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & ZNg) & _).
          destruct (ZNg SZ0) as (_ & _ & HP & _).
          destruct HP as [(A0 & _)|(q & Eq & _)]; [exact (AV0 A0) | rewrite EN in Eq; discriminate Eq].
        * intros _ a _ A0. exfalso. exact (AV0 A0).
        * intros _. reflexivity.
        * apply (cpre_ra_sp _ _ _ _ _ _ _ raX); [vm_compute; reflexivity |].
          apply (cpre_weaken_sp (GZSETPARAMS_STACK_SU - 32) TK);
            [rewrite gzcomp_depthU; lia | unfold GzWriteDS.GZCOMP_TICKS_D; lia | exact CPNX].
    -  
      intros d2 st2 ms5 (POSTC & OK12) AN2 SC2 CF2.
      cbn [snd] in OK12.
      destruct POSTC as (t0z & t1z & t2z & a1z & a2z & a3z & a4z & a5z & a6z & a7z & t3z & t4z & t5z & t6z & Fz & fcz & m3
                         & LBL3 & -> & CPZ & BKZ & LKZ & WHCZ & BUFK & WHK & AIL & NXB).
      replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xf8))))
        with (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xf8))) by (apply bv_eq; vm_compute; reflexivity).
      pose proof CPZ as ((MI3 & STK3 & RAUX3 & RH3 & LREL3 & RP3z & SYSC3 & ERRC3 & SCH3 & KEEPL3) & (FRM3 & BRK3)
                         & ND3 & IDS3).
      destruct (WHK ltac:(split; [exact GW1 |]; split; [exact GR2 |]; split; [exact HVX |]; split; [exact WH2 | exact GIH2]))
        as (GW2 & GR3 & HV2 & WH3 & GIH3).
      pose proof (gz_comp_x_r01 HK0 g1 [] ZIface.Z_BLOCK _ _ _ EX) as R01. cbn [fst] in R01.
      pose proof (gz_comp_x_dr HK0 (GzErrorS.gz_error_h HK0) StrError.strerror_m
                    (fun g0 e msg => gz_error_h_dr HK0 g0 e msg) g1 [] ZIface.Z_BLOCK _ _ _ EX) as DR2.
      cbn [fst snd] in DR2.
      assert (DZ2 : gz_direct g2 = 0) by (rewrite DR2; exact DZ1).
      pose proof WRX as (W2 & P2 & S2 & _).
      assert (FSLF2 : gz_self g2 = gz_self g) by (rewrite S2; exact FSLF).
       
      assert (NXS : forall a, bv_unsigned sp - 32 <= a < bv_unsigned sp ->
                      ~ GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU tp a)
        by exact (frame_not_xsys_sp _ _ m st d LB LBL ra sp tp fc0 lo B GSS32 PRE).
      assert (FPB1 : forall a, GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d1) LBL2) p g1 a -> a < ATOP).
      { intros a [Ha|(b & k & Ib & _ & Hk & Hr)]; [lia|].
        pose proof GIH2 as (_ & GIN2 & _). destruct (GIN2 b Ib) as (k' & Hk' & Ik'). rewrite Hk in Hk'. injection Hk' as <-.
        destruct (GzCallConcU.gzc_rheap_belowU st1 (LB ++ LBL2) m2 k RH2 (in_or_app _ _ _ (or_intror Ik'))) as (_ & _ & HB).
        lia. }
      pose proof RP3z as RP3u. rewrite USP in RP3u.
      assert (C3 : rw_cells psegsUS m3 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra]).
      { apply (keep_cells_sp _ _ _ m2 m3 _ _ RP3u); [| exact C2].
        cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. intros a Ha.
        split; [lia|]. split; [left; lia|]. intros [H|H]; [pose proof (FPB1 a H); lia | exact (NXS a ltac:(lia) H)]. }
       
      assert (CP13w : GzCallP.gz_call_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                        GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
                        GzCallConcU.gzc_rauxv_okU (Z_to_bv 64 (bv_unsigned sp - 32)) tp LB LBL
                        (fun a => XX a \/ GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d1) LBL2) p g1 a)
                        lo m1 st2 d2 m3 LBL3 fcz B).
      { pose proof CPOST as (DP2 & _). pose proof CPZ as (DPZ & XPZ & NDZ & IDZ).
        split; [| split; [exact XPZ | split; [exact NDZ | exact IDZ]]].
        exact (GzDpostSeqP.gz_dpost_trans GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                 GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
                 GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_rpres_transU GzCallConcU.gzc_rpres_weakenU
                 GzCallConcU.gzc_rpres_listU _ tp LB LBL LBL2 LBL3 _ _ lo B m1 m2 m3 st1 st2 d1 d2 DP2 DPZ KEEPL2). }
      assert (CP13 : GzCallP.gz_call_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                       GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
                       GzCallConcU.gzc_rauxv_okU (Z_to_bv 64 (bv_unsigned sp - 32)) tp LB LBL
                       (fun a => XX a \/ GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a)
                       lo m1 st2 d2 m3 LBL3 fcz B).
      { apply (cpost_narrow_sp _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP13w).
        intros a HC [Xa|Wa]; [left; exact Xa |].
        rewrite USP in HC.
        exact (comp_win_client_sp st1 LB LBL LBL2 m2 _ _ p g g1 XX (bv_unsigned sp - 32) a RH2 KEEPL2
                 ltac:(clear - HATOP LOD GSSZ; lia) G1FP FSLF HC Wa). }
      assert (XFP13 : forall a, XX a \/ GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a ->
                        GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a)
        by (intros a [Ha|Ha]; [exact (XFP a Ha) | exact Ha]).
       
      assert (NDL : List.NoDup (map blk_id LBL)).
      { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HRH) as H.
        rewrite map_app in H. exact (NoDup_app_remove_l _ _ H). }
      assert (NDL2 : List.NoDup (map blk_id LBL2)).
      { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ RH2) as H.
        rewrite map_app in H. exact (NoDup_app_remove_l _ _ H). }
      assert (BKX13 : GzCallP.gz_bkeep d d2 LBL (GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g)).
      { apply (bkeep_trans_rel_sp d d1 d2 LBL LBL2 _ _ BKX LKX BKZ LREL NDL).
        intros k a Ik Ik2 Ak Wa.
        destruct Wa as [Pa|(b & k' & Ib & Nb & Lk & Ak')]; [left; exact Pa |].
        exact (comp_blk_fp_sp st1 LB LBL LBL2 m2 _ _ p g g1 a k b k' RH2 G1FP FSLF
                 (in_or_app _ _ _ (or_intror Ik2)) (in_or_app _ _ _ (or_intror Ik)) Ak Ib Nb Lk Ak'). }
      assert (LKX13 : GzCallP.gz_lkeep GzCallConcU.gzc_bmapU d d2 LBL LBL3)
        by exact (GzKeepSeqP.gz_lkeep_trans d d1 d2 LBL LBL2 LBL3 LKX LKZ OK12 (proj1 HIDS) ltac:(lia)
                    LREL LREL2 NDL2).
      pose proof (gzrep_cells_sp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m3 _ p g2 GR3)
        as (_ & _ & _ & _ & _ & _ & _ & CERR3 & _ & BIS3 & _ & _ & GRG3 & _).
      pose proof GRG3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RER3 & _).
      destruct R01 as [R0|Rm1].
      2: {
         
        subst r2.
        apply (zliftS_run_eq_sp _ (fun _ => ZIface.sret (gz_err g2, g2))); [reflexivity |].
        apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS _ ZHooksD.G0 _ d2 st2 _ _)).
        apply DslMonad.implMD_ret.
        match goal with |- evt _ ?Q _ => set (QQ := Q) end.
        apply (gsp_f0 QQ (-1) m3 Fz fcz (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xf8))) (Z_to_bv 64 (bv_unsigned sp - 32))
                 gp tp t0z t1z t2z (Z_to_bv 64 p) (Z_to_bv 64 lv) a1z a2z a3z a4z a5z a6z a7z (Z_to_bv 64 stg) s3 s4 s5 s6 s7
                 s8 s9 s10 s11 t3z t4z t5z t6z MI3 ltac:(lia)); [| intros NE; exfalso; apply NE; reflexivity].
        intros _.
        apply (gsp_13c QQ p (bv_unsigned sp) (gz_err g2) m3 Fz fcz ra s0 s1 s2
                 (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xf8))) gp tp t0z t1z t2z (Z_to_bv 64 p) (Z_to_bv 64 lv)
                 (Z_to_bv 64 (-1)) (Z_to_bv 64 (-1)) a3z a4z a5z a6z a7z (Z_to_bv 64 stg) s3 s4 s5
                 s6 s7 s8 s9 s10 s11 t3z t4z t5z t6z CERR3 C3 MI3 P0 P248);
          [unfold gz_s32 in RER3; exact RER3 |].
        apply evt_done. unfold QQ.
        unfold GzSetparamsS.gzsetparams_post. cbv beta iota.
        do 14 eexists. exists Fz, fcz, m3, LBL3.
        split; [rewrite Z_to_bv_bv_unsigned; reflexivity |].
        split.
        { refine (GzDpostSeqP.gz_call_post_seq_wf GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                    GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
                    GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
                    GzCallConcU.gzc_rheap_hstoreU GzCallConcU.gzc_rheap_belowU GzCallConcU.gzc_rpres_xU
                    GzCallConcU.gzc_rauxv_hstoreU GzCallConcU.gzc_sched_frameU GzCallConcU.gzc_sched_belowU
                    GzCallConcU.gzc_heap_apart_xsysU GzCallConcU.gzc_rpres_transU GzCallConcU.gzc_rpres_weakenU
                    GzRpresLawsU.gz_rpres_shiftU
                    GZSETPARAMS_STACK_SU GzSetparamsS.GZSETPARAMS_TICKS m st d LB LBL ra sp
                    (Z_to_bv 64 (bv_unsigned sp - 32)) tp fc0 fcz lo B m1 m3 m3
                    (fun a => XX a \/ GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a) _ st2 d2 LBL3 PRE
                    _ _ WM1 CP13 _ (wmono_refl psegsUS m3) MI3 _ _).
          - rewrite USP. lia.
          - intros x Hx _. apply MU1. cbn [outside]. split; [rewrite USP in Hx; clear - Hx; lia | exact I].
          - intros x _ _. reflexivity.
          - rewrite USP. pose proof (stk_of_rw_cells psegsUS m3 _ _ C3) as H.
            cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H.
            replace (bv_unsigned sp - 32 + 32) with (bv_unsigned sp) in H by lia. exact H.
          - intros a Ha. left. exact (XFP13 a Ha). }
        split; [exact BKX13 |].
        split; [exact LKX13 |].
        split; [| exact GIH3].
        split; [exact GR3 |].
        split; [intros HR; exfalso; rewrite GW2 in HR; discriminate HR |].
        intros _. split; [exact HV2 | exact WH3]. }
       
      subst r2.
      assert (AV2 : gz_avail_in g2 = 0) by (apply DRM; intros E; discriminate E).
      assert (SZ2 : gz_size g2 <> 0) by (rewrite SZX; exact SZ0).
      assert (TK3 : DState.d_alloc_n d2 = DState.d_alloc_n d1 + Z.of_nat (GzRunS.gz_ntick es)).
      { rewrite AN2, TX. unfold GzRunFacts.gz_tick_end.
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq; [reflexivity | exact HAN1 | lia]. }
       
      assert (NDL3 : List.NoDup (map blk_id LBL3)).
      { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ RH3) as H.
        rewrite map_app in H. exact (NoDup_app_remove_l _ _ H). }
      assert (G2FP : forall b k, In b (gz_blks g2) -> b <> gz_self g -> LibBlkMap.bmap (DState.d_blocks d2) LBL3 b = Some k ->
                       In k (LB ++ LBL) -> forall a, blk_addr k <= a < blk_addr k + blk_size k ->
                       GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a).
      { intros b k Ib2 Nb Bk IkE a Ha.
        assert (Ik : In b (GzRunS.gz_kept (gz_blks g1) es)) by exact (Permutation_in _ P2 Ib2).
        destruct (GzRunFacts.gz_kept_incl es (gz_blks g1) b Ik) as [Ib1|IbG].
        - pose proof GIH2 as (_ & HIN2 & _). destruct (HIN2 b Ib1) as (k0 & L1b & _).
          pose proof (LibBlkMapKeep.bmap_lookup _ _ _ _ LREL3 Bk) as L2b.
          pose proof (LibBlkMapKeep.bmap_lookup _ _ _ _ LREL2 L1b) as L1e.
          assert (Old : Z.of_N b < DState.d_alloc_n d1).
          { pose proof (GzKeepSeqP.lookup_some_mem_k _ _ _ L1e) as M. pose proof (proj1 IDS2) as F2.
            rewrite Forall_forall in F2. exact (F2 _ M). }
          pose proof (OK12 b _ Old L2b) as L12.
          pose proof (LKZ b _ k0 L12 L2b L1b) as Ik03.
          assert (B2 : LibBlkMap.bmap (DState.d_blocks d2) LBL3 b = Some k0).
          { apply (LibBlkMapKeep.bmap_keep _ _ _ _ b k0 LREL2 LREL3 NDL3 L1b); [rewrite L2b, L12; reflexivity | exact Ik03]. }
          rewrite Bk in B2. injection B2 as <-.
          exact (G1FP b k Ib1 Nb L1b IkE a Ha).
        - assert (XG : DState.d_alloc_n d1 <= Z.of_N b).
          { apply (granted_ge_sp es (DState.d_alloc_n d1) (gz_blks g1) [] b); [lia | lia | exact EVX | exact IbG]. }
          exact (granted_blk_fp_sp d d1 d2 LB LBL LBL3 st2 m3 p g b k Bk XG LREL HNDp (proj1 HIDS) TM LREL3 ND3 RH3
                   BKX13 LKX13 IkE a Ha). }
      assert (TLS2 : forall x, In x (tl (gz_blks g2)) -> x <> gz_self g).
      { intros x Hx E. pose proof GIH3 as (N3 & _ & _). apply NoDup_ListNoDup in N3.
        unfold gz_blks in N3. cbn [app] in N3. apply NoDup_cons_iff in N3. destruct N3 as [N _].
        apply N. rewrite FSLF2, <- E. unfold gz_blks in Hx. cbn [app tl] in Hx. exact Hx. }
      assert (FOUTf : forall b s k, gz_out g2 = Some (b, s) -> LibBlkMap.bmap (DState.d_blocks d2) LBL3 b = Some k ->
                        In k (LB ++ LBL) -> forall a, blk_addr k <= a < blk_addr k + blk_size k ->
                        GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a).
      { intros b s k E Lk IkE a Ha. apply (G2FP b k); [| | exact Lk | exact IkE | exact Ha].
        - unfold gz_blks. rewrite E. apply in_or_app. right. apply in_or_app. right. apply in_or_app. left. left. reflexivity.
        - apply TLS2. unfold gz_blks. rewrite E. cbn [app tl]. right. apply in_or_app. right. left. reflexivity. }
      assert (FSTRf : forall x k, In x (gz_strm_blks (gz_strm g2)) -> LibBlkMap.bmap (DState.d_blocks d2) LBL3 x = Some k ->
                        In k (LB ++ LBL) -> forall a, blk_addr k <= a < blk_addr k + blk_size k ->
                        GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a).
      { intros x k Hs Lk IkE a Ha.
        assert (Itl : In x (tl (gz_blks g2))).
        { unfold gz_blks. cbn [app tl]. right. apply in_or_app. right. apply in_or_app. right. apply in_or_app. right. exact Hs. }
        apply (G2FP x k); [| exact (TLS2 x Itl) | exact Lk | exact IkE | exact Ha].
        unfold gz_blks in Itl |- *. cbn [app tl] in Itl |- *. right. exact Itl. }
       
      assert (CPNX3 : GzCallP.gz_call_pre GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                        GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
                        GzCallConcU.gzc_prelro0U (GZSETPARAMS_STACK_SU - 32) 0 m3 st2 d2 LB LBL3
                        (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xf8))) (Z_to_bv 64 (bv_unsigned sp - 32)) tp fcz lo B).
      { refine (GzDpostSeqP.gz_call_pre_next GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                  GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
                  GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU
                  GzCallConcU.gzc_prelro_rpresU GzCallConcU.gzc_rpres_clientU GzCallConcU.gzc_tls_clientU
                  (GZSETPARAMS_STACK_SU - 32) TK (GZSETPARAMS_STACK_SU - 32) 0
                  m2 st1 d1 LB LBL2 raX (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xf8))) (Z_to_bv 64 (bv_unsigned sp - 32))
                  tp fc lo B _ st2 d2 m3 LBL3 fcz CPNX CPZ _ _ _ _ _ _ _ _).
        - intros a Ha. exact (gzfp_in_blks_sp _ p g1 _ a (gz_in_heap_app_sp _ g1 LB LBL2 GIH2) BIS2 Ha).
        - intros i Hi Ha.
          pose proof (gzfp_in_blks_sp _ p g1 _ _ (gz_in_heap_app_sp _ g1 LB LBL2 GIH2) BIS2 Ha) as HB.
          pose proof (GzRpresLawsU.gz_rheap_tls_U st1 (LB ++ LBL2) m2 _ RH2 HB) as HT. rewrite HTP in HT. apply HT.
          clear - Hi. lia.
        - lia.
        - vm_compute. reflexivity.
        - exact SC2.
        - exact CF2.
        - rewrite TK3. lia.
        - rewrite TK3. lia. }
      apply (zliftS_run_eq_sp _ (fun _ => ZIface.sret (ZIface.Z_OK,
                                   gz_set_strategy stg (gz_set_level lv (GzSetparamsM.params_step g2 lv stg)))));
        [reflexivity |].
      apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS _ ZHooksD.G0 _ d2 st2 _ _)).
      apply DslMonad.implMD_ret.
      match goal with |- evt _ ?Q _ => set (QQ := Q) end.
      apply (gsp_f0 QQ 0 m3 Fz fcz (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xf8))) (Z_to_bv 64 (bv_unsigned sp - 32))
               gp tp t0z t1z t2z (Z_to_bv 64 p) (Z_to_bv 64 lv) a1z a2z a3z a4z a5z a6z a7z (Z_to_bv 64 stg) s3 s4 s5 s6 s7
               s8 s9 s10 s11 t3z t4z t5z t6z MI3 ltac:(lia)); [intros E; discriminate E |].
      intros _. unfold QQ.
      exact (gsp_dp_walk (Z_to_bv 64 0) (Z_to_bv 64 (-1)) a3z ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xf8))) a0X t0z t1z t2z a4z a5z a6z a7z t3z t4z t5z t6z
               Fz fc0 fcz m m1 m3 st st2 d d2 LB LBL LBL3 p g g2 lv stg lo B 0
               (fun a => XX a \/ GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a)
               PRE LS32 SS32 GAP BIS GIH PB MU1 WM1 C3 CP13 XFP13 BKX13 LKX13 FOUTf FSTRf FSLF2 GW2 GR3 HV2 WH3 GIH3 DZ2
               CPNX3 SZ2 AV2).
  Qed.

  Lemma gsp_tail_walk : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 raX a0X t0e t1e t2e a4e a5e a6e a7e
                                t3e t4e t5e t6e : word) (F : bvmap 5 word) (fc0 fc : bv 32) (m m1 m2 : mem)
                                (st st1 : PState) (d d1 : DSS) (LB LBL LBL2 : list block) (p : Z) (g g1 : gzst)
                                (lv stg lo B TK : Z) (XX : Z -> Prop),
    GzCallP.gz_call_pre GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_lbl_relU
      GzCallConcU.gzc_sched_repU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
      GZSETPARAMS_STACK_SU GzSetparamsS.GZSETPARAMS_TICKS m st d LB LBL ra sp tp fc0 lo B ->
    gz_s32 lv -> gz_s32 stg ->
    GzStateP.gz_apart (LibBlkMap.bmap (DState.d_blocks d) LBL) g p -> GzStateP.blk_is (LibBlkMap.bmap (DState.d_blocks d) LBL) (gz_self g) p 248 -> GzStateP.gz_in_heap (LibBlkMap.bmap (DState.d_blocks d) LBL) g LBL ->
    p + 248 <= ATOP ->
    munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m1 -> wmono psegsUS m m1 ->
    rw_cells psegsUS m2 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
    GzCallP.gz_call_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
      GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
      (Z_to_bv 64 (bv_unsigned sp - 32)) tp LB LBL XX lo m1 st1 d1 m2 LBL2 fc B ->
    (forall a, XX a -> GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a) ->
    GzCallP.gz_bkeep d d1 LBL (GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g) ->
    GzCallP.gz_lkeep GzCallConcU.gzc_bmapU d d1 LBL LBL2 ->
    (forall b k, In b (gz_blks g1) -> b <> gz_self g -> LibBlkMap.bmap (DState.d_blocks d1) LBL2 b = Some k ->
       In k (LB ++ LBL) -> forall a, blk_addr k <= a < blk_addr k + blk_size k ->
       GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a) ->
    gz_self g1 = gz_self g ->
    gz_mode g1 = GZ_WRITE -> GzStateP.gzrep psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m2 (LibBlkMap.bmap (DState.d_blocks d1) LBL2) p g1 ->
    gz_have g1 = 0 -> GzCallP.gz_whinv psegsUS m2 (LibBlkMap.bmap (DState.d_blocks d1) LBL2) p g1 -> GzStateP.gz_in_heap (LibBlkMap.bmap (DState.d_blocks d1) LBL2) g1 LBL2 ->
    gz_direct g1 = 0 ->
    GzCallP.gz_call_pre GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_lbl_relU
      GzCallConcU.gzc_sched_repU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
      (GZSETPARAMS_STACK_SU - 32) TK m2 st1 d1 LB LBL2 raX (Z_to_bv 64 (bv_unsigned sp - 32))
      tp fc lo B ->
    DState.d_alloc_n d <= DState.d_alloc_n d1 -> 8 <= TK ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => gsp_tail hk lv stg g1) d1) st1
      (GzSetparamsS.gzsetparams_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
           GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
           GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL (DState.d_blocks d) p g lo m B d)
      (MS (mkR raX (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp t0e t1e t2e (Z_to_bv 64 p) (Z_to_bv 64 lv) a0X
               (Z_to_bv 64 p) (Z_to_bv 64 stg) (Z_to_bv 64 lv) a4e a5e a6e a7e (Z_to_bv 64 stg) s3 s4 s5 s6 s7 s8 s9 s10
               s11 t3e t4e t5e t6e)
          F (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xdc))) fc None m2 (seg_rom psegsUS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 raX a0X t0e t1e t2e a4e a5e a6e a7e t3e t4e t5e t6e F fc0 fc
      m m1 m2 st st1 d d1 LB LBL LBL2 p g g1 lv stg lo B TK XX
      PRE LS32 SS32 GAP BIS GIH PB MU1 WM1 C2 CPOST XFP BKX LKX G1FP FSLF GW1 GR2 HVX WH2 GIH2 DZ1 CPNX TM TK8.
     
    assert (TLS1 : forall x, In x (tl (gz_blks g1)) -> x <> gz_self g).
    { intros x Hx E. pose proof GIH2 as (N2 & _ & _). apply NoDup_ListNoDup in N2.
      unfold gz_blks in N2. cbn [app] in N2. apply NoDup_cons_iff in N2. destruct N2 as [N _].
      apply N. rewrite FSLF, <- E. unfold gz_blks in Hx. cbn [app tl] in Hx. exact Hx. }
    assert (FOUTw : forall b s k, gz_out g1 = Some (b, s) -> LibBlkMap.bmap (DState.d_blocks d1) LBL2 b = Some k ->
                      In k (LB ++ LBL) -> forall a, blk_addr k <= a < blk_addr k + blk_size k ->
                      GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a).
    { intros b s k E Lk IkE a Ha. apply (G1FP b k); [| | exact Lk | exact IkE | exact Ha].
      - unfold gz_blks. rewrite E. apply in_or_app. right. apply in_or_app. right. apply in_or_app. left. left. reflexivity.
      - apply TLS1. unfold gz_blks. rewrite E. cbn [app tl]. right. apply in_or_app. right. left. reflexivity. }
    assert (FSTRw : forall x k, In x (gz_strm_blks (gz_strm g1)) -> LibBlkMap.bmap (DState.d_blocks d1) LBL2 x = Some k ->
                      In k (LB ++ LBL) -> forall a, blk_addr k <= a < blk_addr k + blk_size k ->
                      GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a).
    { intros x k Hs Lk IkE a Ha.
      assert (Itl : In x (tl (gz_blks g1))).
      { unfold gz_blks. cbn [app tl]. right. apply in_or_app. right. apply in_or_app. right. apply in_or_app. right. exact Hs. }
      apply (G1FP x k); [| exact (TLS1 x Itl) | exact Lk | exact IkE | exact Ha].
      unfold gz_blks in Itl |- *. cbn [app tl] in Itl |- *. right. exact Itl. }
    pose proof PRE as PRE'.
    destruct PRE' as ((HRH & LREL & HNDp & HAUX & HSPB & (HSYS & ST & LOD & MI & HSAP & HTP164) & HERRP & HSCH & HATOP
                       & HBRK) & (HTP & SP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS)).
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32)) = bv_unsigned sp - 32)
      by (rewrite unsigned_lit by lia; reflexivity).
    pose proof CPOST as ((MI2 & STK2 & RAUX2 & RH2 & LREL2 & RP2 & SYSC2 & ERRC2 & SCH2 & KEEPL2) & (FRM2 & BRK2)
                         & ND2 & IDS2).
    pose proof (gzrep_cells_sp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m2 _ p g1 GR2)
      as (_ & CSIZE2 & _ & _ & CLV2 & CST2 & _ & _ & CAIN2 & BIS2 & P0 & P248 & GRG2 & _).
    pose proof GRG2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RLV2 & RST2 & _).
    pose proof WH2 as (W1g & _).
    pose proof W1g as ((_ & WANT2 & WANT3 & _ & _ & _ & _ & _ & SZ0F & SZNF) & _).
    pose proof GRG2 as (_ & _ & _ & _ & RSZ2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RAV2 & _).
    assert (RSZ : -2^31 <= gz_size g1 < 2^31 /\ -2^31 <= gz_avail_in g1 < 2^31).
    { unfold gz_u32 in RSZ2, RAV2. destruct (Z.eq_dec (gz_size g1) 0) as [Z0|Z0].
      - destruct (SZ0F Z0) as (_ & _ & _ & A0'). clear - Z0 A0'. lia.
      - destruct (SZNF Z0) as (ES & _ & [(A0' & _) | (q & _ & Q0 & AP & QS)] & _);
          [clear - ES A0' WANT2 WANT3 | clear - ES Q0 AP QS WANT2 WANT3]; lia. }
    destruct (Z.eqb_spec (gz_size g1) 0) as [SZ0|SZ0].
    2: {
        destruct (Z.eqb_spec (gz_avail_in g1) 0) as [AV0|AV0].
        2: {  
             assert (XRUN : GzRunFacts.gz_runL 1 1 ZHooksD.G0
                              (fun hk => GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 []
                                           ZIface.Z_BLOCK) (gz_blks g1)
                              (fun r kept => GzWriteRun.wrel g1 (fst r) kept /\ gz_size (snd (fst r)) = gz_size g1)).
             { eapply GzRunFacts.gz_runL_weaken; [apply Z.le_refl | apply Z.le_refl | |
                 apply (GzCompRunCPf.gz_comp_run_bufs_c g1 [] ZIface.Z_BLOCK (GzWriteRun.gz_wokw_wokwc g1 W1g)
                          ltac:(cbv [ZIface.Z_BLOCK]; lia) SZ0)].
               - intros r kept (_ & WR & _ & _ & SZ & _). split; [exact (WR W1g) | exact SZ].
               - intros a EN. exfalso.
                 pose proof W1g as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & ZNg) & _).
                 destruct (ZNg SZ0) as (_ & _ & HP & _).
                 destruct HP as [(A0 & _)|(q & Eq & _)]; [exact (AV0 A0) | rewrite EN in Eq; discriminate Eq].
               - intros _. reflexivity. }
             assert (XDR : GzRunFacts.gz_runL 1 1 ZHooksD.G0
                             (fun hk => GzWrite_m.gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1
                                          ZIface.Z_BLOCK) (gz_blks g1)
                             (fun r kept => fst r <> -1 -> gz_avail_in (snd r) = 0)).
             { eapply GzRunFacts.gz_runL_weaken; [apply Z.le_refl | apply Z.le_refl | |
                 exact (GzCompRunBDr.gz_comp_blk_drain g1 W1g SZ0)].
               intros r kept (_ & DRr). exact DRr. }
             exact (gsp_comp_walk ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 raX a0X t0e t1e t2e a4e a5e a6e a7e
                      t3e t4e t5e t6e F fc0 fc m m1 m2 st st1 d d1 LB LBL LBL2 p g g1 lv stg lo B TK XX
                      PRE LS32 SS32 GAP BIS GIH PB MU1 WM1 C2 CPOST XFP BKX LKX G1FP FSLF GW1 GR2 HVX WH2 GIH2 DZ1 CPNX
                      TM TK8 SZ0 AV0 XRUN XDR). }
        apply (zliftS_run_eq_sp _ (fun _ => ZIface.sret (ZIface.Z_OK,
                                     gz_set_strategy stg (gz_set_level lv (GzSetparamsM.params_step g1 lv stg)))));
          [cbv beta; unfold gsp_tail;
           cbv beta iota delta [ZIface.sbind ZIface.sret Prog.mbind fst snd];
           rewrite (proj2 (Z.eqb_neq _ _) SZ0), (proj2 (Z.eqb_eq _ _) AV0); reflexivity |].
        apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS _ ZHooksD.G0 _ d1 st1 _ _)).
        apply DslMonad.implMD_ret.
        match goal with |- evt _ ?Q _ => set (QQ := Q) end.
        apply (gsp_d4 QQ p (gz_size g1) (gz_avail_in g1) m2 F fc raX
                 (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp t0e t1e t2e (Z_to_bv 64 p) (Z_to_bv 64 lv)
                 a0X (Z_to_bv 64 stg) (Z_to_bv 64 lv) a4e a5e a6e a7e (Z_to_bv 64 stg) s3 s4 s5 s6 s7
                 s8 s9 s10 s11 t3e t4e t5e t6e CSIZE2 CAIN2 MI2 P0 P248 (proj1 RSZ) (proj2 RSZ));
          [intros a0x SZE; exfalso; exact (SZ0 SZE) | | intros _ AVN; exfalso; exact (AVN AV0)].
        intros a0x _ _.
        unfold QQ.
        exact (gsp_dp_walk a0x (Z_to_bv 64 stg) (Z_to_bv 64 lv) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 raX a0X t0e t1e t2e a4e a5e a6e a7e
                 t3e t4e t5e t6e F fc0 fc m m1 m2 st st1 d d1 LB LBL LBL2 p g g1 lv stg lo B TK XX
                 PRE LS32 SS32 GAP BIS GIH PB MU1 WM1 C2 CPOST XFP BKX LKX FOUTw FSTRw FSLF GW1 GR2 HVX WH2 GIH2
                 DZ1 CPNX SZ0 AV0).
    }
        apply (zliftS_run_eq_sp _ (fun _ => ZIface.sret (ZIface.Z_OK, gz_set_strategy stg (gz_set_level lv g1))));
          [cbv beta; unfold gsp_tail;
           cbv beta iota delta [ZIface.sbind ZIface.sret Prog.mbind fst snd]; rewrite (proj2 (Z.eqb_eq _ _) SZ0);
           reflexivity |].
        apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS _ ZHooksD.G0 _ d1 st1 _ _)).
        apply DslMonad.implMD_ret.
        assert (CLS2 : rw_cells psegsUS m2 (p + 96) [GzStateP.c4 (gz_level g1); GzStateP.c4 (gz_strategy g1)]).
        { apply (rw_cells_app_sp m2 (p + 96) [GzStateP.c4 (gz_level g1)] [GzStateP.c4 (gz_strategy g1)] CLV2).
          replace (p + 96 + Z.of_nat (cells_size [GzStateP.c4 (gz_level g1)])) with (p + 100)
            by (cbn [cells_size csize GzStateP.c4 Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; lia).
          exact CST2. }
        match goal with |- evt _ ?Q _ => set (QQ := Q) end.
        apply (gsp_d4 QQ p (gz_size g1) (gz_avail_in g1) m2 F fc raX
                 (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp t0e t1e t2e (Z_to_bv 64 p) (Z_to_bv 64 lv)
                 a0X (Z_to_bv 64 stg) (Z_to_bv 64 lv) a4e a5e a6e a7e (Z_to_bv 64 stg) s3 s4 s5 s6 s7
                 s8 s9 s10 s11 t3e t4e t5e t6e CSIZE2 CAIN2 MI2 P0 P248 (proj1 RSZ) (proj2 RSZ));
          [| intros a0x SZN; exfalso; exact (SZN SZ0) | intros SZN; exfalso; exact (SZN SZ0)].
        intros a0x _.
        apply (gsp_118 QQ p (bv_unsigned sp) lv stg (gz_level g1) (gz_strategy g1) m2 F fc ra s0 s1 s2
                 raX gp tp t0e t1e t2e (Z_to_bv 64 p) (Z_to_bv 64 lv) a0x
                 a4e a5e a6e a7e (Z_to_bv 64 stg) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3e t4e t5e t6e CLS2 C2 MI2 P0);
          [clear - PB HATOP LOD GSS32; lia | clear - SPR; lia |].
        intros m3 CLS3 MU3 WM3 MI3.
        apply evt_done. unfold QQ.
         
        pose proof BIS2 as (ks2 & Hks2 & Aks2 & Nks2).
        pose proof GIH2 as (_ & GIN2 & _).
        destruct (GIN2 (gz_self g1) ltac:(left; reflexivity)) as (ks2' & Hks2' & Iks2).
        rewrite Hks2 in Hks2'. injection Hks2' as <-.
        assert (C3 : rw_cells psegsUS m3 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra]).
        { eapply rw_cells_transport; [exact C2 | exact MU3 | exact WM3 |].
          cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. split; [| exact I].
          right. clear - PB HATOP LOD GSS32; lia. }
        assert (AG3 : forall a, GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d1) LBL2) p g1 a ->
                        ~ (p + 96 <= a < p + 104) -> m3 (wa a) = m2 (wa a)).
        { intros a Ha Hn. apply MU3. cbn [outside]. split; [| exact I].
          destruct Ha as [Ha|(b & k & Ib & _ & Hk & Hr)].
          - rewrite wa_unsigned by (clear - Ha P0 P248; lia). exact Hn.
          - destruct (GIN2 b Ib) as (k' & Hk' & Ik'). rewrite Hk in Hk'. injection Hk' as <-.
            destruct (GzCallConcU.gzc_rheap_belowU st1 (LB ++ LBL2) m2 k RH2 (in_or_app _ _ _ (or_intror Ik')))
              as (K0 & KS & K1).
            rewrite wa_unsigned by (clear - Hr K0 KS K1 HA1; lia). exact Hn. }
        assert (GR3 : GzStateP.gzrep psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m3
                        (LibBlkMap.bmap (DState.d_blocks d1) LBL2) p (gz_set_strategy stg (gz_set_level lv g1)))
          by exact (gzrep_lvst_agree_sp m2 m3 _ p g1 lv stg GR2 LS32 SS32 AG3 CLS3).
        assert (WH3 : GzCallP.gz_whinv psegsUS m3 (LibBlkMap.bmap (DState.d_blocks d1) LBL2) p
                        (gz_set_strategy stg (gz_set_level lv g1))).
        { destruct WH2 as (WW & W136'). split; [exact WW |].
          intros SZ'. destruct (W136' SZ') as (b & s & k & IN & Lk & C136). exists b, s, k.
          split; [exact IN|]. split; [exact Lk|].
          eapply rw_cells_transport; [exact C136 | exact MU3 | exact WM3 |].
          cbn [disjoint_from cells_size csize GzStateP.c8 Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
          split; [| exact I]. right. lia. }
        unfold GzSetparamsS.gzsetparams_post. cbv beta iota.
        do 14 eexists. exists F, fc, m3, LBL2.
        split; [rewrite Z_to_bv_bv_unsigned; reflexivity |].
        split.
        { refine (GzDpostSeqP.gz_call_post_seq_wf GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                    GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
                    GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
                    GzCallConcU.gzc_rheap_hstoreU GzCallConcU.gzc_rheap_belowU GzCallConcU.gzc_rpres_xU
                    GzCallConcU.gzc_rauxv_hstoreU GzCallConcU.gzc_sched_frameU GzCallConcU.gzc_sched_belowU
                    GzCallConcU.gzc_heap_apart_xsysU GzCallConcU.gzc_rpres_transU GzCallConcU.gzc_rpres_weakenU
                    GzRpresLawsU.gz_rpres_shiftU
                    GZSETPARAMS_STACK_SU GzSetparamsS.GZSETPARAMS_TICKS m st d LB LBL ra sp
                    (Z_to_bv 64 (bv_unsigned sp - 32)) tp fc0 fc lo B m1 m2 m3
                    XX _ st1 d1 LBL2 PRE
                    _ _ WM1 CPOST _ WM3 MI3 _ _).
          - rewrite USP. lia.
          - intros x Hx _. apply MU1. cbn [outside]. split; [rewrite USP in Hx; clear - Hx; lia | exact I].
          - intros x _ Hn. apply MU3. cbn [outside]. split; [| exact I]. intros Hin. apply Hn. split.
            + left. clear - Hin; lia.
            + exists ks2. split; [apply in_or_app; right; exact Iks2 | clear - Hin Aks2 Nks2; lia].
          - rewrite USP. pose proof (stk_of_rw_cells psegsUS m3 _ _ C3) as H.
            cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H.
            replace (bv_unsigned sp - 32 + 32) with (bv_unsigned sp) in H by lia. exact H.
          - intros a Ha. left. exact (XFP a Ha). }
        split.
        { exact BKX. }
        split; [exact LKX |].
        split; [| exact GIH2].
        split; [exact GR3 |].
        split; [intros HR; exfalso; change (gz_mode g1 = GZ_READ) in HR; rewrite GW1 in HR; discriminate HR |].
        intros _. split; [exact HVX |].
        exact WH3.
  Qed.

  

  Lemma gsp_zero_walk : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 raX a0X t0e t1e t2e a4e a5e a6e a7e
                                t3e t4e t5e t6e : word) (F : bvmap 5 word) (fc0 fc : bv 32) (m m1 m2 : mem)
                                (st st1 : PState) (d d1 : DSS) (LB LBL LBL2 : list block) (p : Z) (g g1 : gzst)
                                (lv stg lo B : Z) (XX : Z -> Prop),
    GzCallP.gz_call_pre GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_lbl_relU
      GzCallConcU.gzc_sched_repU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
      GZSETPARAMS_STACK_SU GzSetparamsS.GZSETPARAMS_TICKS m st d LB LBL ra sp tp fc0 lo B ->
    gz_s32 lv -> gz_s32 stg ->
    GzStateP.gz_apart (LibBlkMap.bmap (DState.d_blocks d) LBL) g p -> GzStateP.blk_is (LibBlkMap.bmap (DState.d_blocks d) LBL) (gz_self g) p 248 -> GzStateP.gz_in_heap (LibBlkMap.bmap (DState.d_blocks d) LBL) g LBL ->
    p + 248 <= ATOP ->
    munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m1 -> wmono psegsUS m m1 ->
    rw_cells psegsUS m2 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
    GzCallP.gz_call_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
      GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
      (Z_to_bv 64 (bv_unsigned sp - 32)) tp LB LBL XX lo m1 st1 d1 m2 LBL2 fc B ->
    (forall a, XX a -> GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a) ->
    GzCallP.gz_bkeep d d1 LBL (GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g) ->
    GzCallP.gz_lkeep GzCallConcU.gzc_bmapU d d1 LBL LBL2 ->
    (forall x k, In x (gz_blks g) -> x <> gz_self g -> gz_msg_freed g <> Some x ->
       LibBlkMap.bmap (DState.d_blocks d) LBL x = Some k -> LibBlkMap.bmap (DState.d_blocks d1) LBL2 x = Some k) ->
    (forall x, In x (gz_blks g1) -> In x (gz_blks g) /\ gz_msg_freed g <> Some x) ->
    gz_self g1 = gz_self g ->
    gz_mode g1 = GZ_WRITE -> GzStateP.gzrep psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m2 (LibBlkMap.bmap (DState.d_blocks d1) LBL2) p g1 ->
    gz_have g1 = 0 -> GzCallP.gz_whinv psegsUS m2 (LibBlkMap.bmap (DState.d_blocks d1) LBL2) p g1 -> GzStateP.gz_in_heap (LibBlkMap.bmap (DState.d_blocks d1) LBL2) g1 LBL2 ->
    gz_direct g1 = 0 -> 0 < gz_skip g1 ->
    GzCallP.gz_call_pre GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_lbl_relU
      GzCallConcU.gzc_sched_repU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
      (GZSETPARAMS_STACK_SU - 32) GzSetparamsS.GZSETPARAMS_TICKS m1 st d LB LBL
      (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x80))) (Z_to_bv 64 (bv_unsigned sp - 32)) tp fc0 lo B ->
    DState.d_alloc_n d1 = DState.d_alloc_n d -> DState.d_sched32 d1 = DState.d_sched32 d ->
    DState.d_cfg d1 = DState.d_cfg d ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                    (fun hk => ZIface.sbind (GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1)
                                 (fun rz => let '(r1, g2) := rz in
                                    if r1 =? -1 then ZIface.sret (gz_err g2, g2) else gsp_tail hk lv stg g2)) d1) st1
      (GzSetparamsS.gzsetparams_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
           GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
           GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL (DState.d_blocks d) p g lo m B d)
      (MS (mkR raX (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp t0e t1e t2e (Z_to_bv 64 p) (Z_to_bv 64 lv) a0X
               (Z_to_bv 64 p) (Z_to_bv 64 stg) (Z_to_bv 64 lv) a4e a5e a6e a7e (Z_to_bv 64 stg) s3 s4 s5 s6 s7 s8 s9 s10
               s11 t3e t4e t5e t6e)
          F (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xb8))) fc None m2 (seg_rom psegsUS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 raX a0X t0e t1e t2e a4e a5e a6e a7e t3e t4e t5e t6e F fc0 fc
      m m1 m2 st st1 d d1 LB LBL LBL2 p g g1 lv stg lo B XX
      PRE LS32 SS32 GAP BIS GIH PB MU1 WM1 C2 CPOST XFP BKX LKX FWD SUB1 FSLF GW1 GR2 HV1 WH2 GIH2 DZ1 SKP CPB AN1 SC1 CF1.
    pose proof PRE as PRE'.
    destruct PRE' as ((HRH & LREL & HNDp & HAUX & HSPB & (HSYS & ST & LOD & MI & HSAP & HTP164) & HERRP & HSCH & HATOP
                       & HBRK) & (HTP & SP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS)).
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32)) = bv_unsigned sp - 32)
      by (rewrite unsigned_lit by lia; reflexivity).
    pose proof CPOST as ((MI2 & STK2 & RAUX2 & RH2 & LREL2 & RP2 & SYSC2 & ERRC2 & SCH2 & KEEPL2) & (FRM2 & BRK2)
                         & ND2 & IDS2).
    pose proof (gzrep_cells_sp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m2 _ p g1 GR2)
      as (_ & CSIZE2 & _ & _ & CLV2 & CST2 & CSKIP2 & CERR2 & CAIN2 & BIS2 & P0 & P248 & GRG2 & _).
    pose proof GRG2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RSK2 & _).
    pose proof WH2 as (W1g & _).
    unfold GzSetparamsS.GZSETPARAMS_TICKS in HANT.
     
    assert (XXB : forall a, XX a -> GzCallP.gz_in_blks (LB ++ LBL) a)
      by (intros a Ha; exact (gzfp_in_blks_sp _ p g _ a (gz_in_heap_app_sp _ g LB LBL GIH) BIS (XFP a Ha))).
    assert (XXT : forall i, 0 <= i < 8 -> ~ XX (bv_unsigned tp - 48 + i)).
    { intros i Hi Ha. pose proof (XXB _ Ha) as HB.
      pose proof (GzRpresLawsU.gz_rheap_tls_U st (LB ++ LBL) m _ HRH HB) as HT. rewrite HTP in HT. apply HT.
      clear - Hi. lia. }
    assert (CPZ0 : GzCallP.gz_call_pre GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                     GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
                     GzCallConcU.gzc_prelro0U GzWriteDSU.GZZERO_DEPTH_U 15 m2 st1 d1 LB LBL2
                     (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xc8))) (Z_to_bv 64 (bv_unsigned sp - 32)) tp fc lo B).
    { refine (GzDpostSeqP.gz_call_pre_next GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
                GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU
                GzCallConcU.gzc_prelro_rpresU GzCallConcU.gzc_rpres_clientU GzCallConcU.gzc_tls_clientU
                (GZSETPARAMS_STACK_SU - 32) GzSetparamsS.GZSETPARAMS_TICKS GzWriteDSU.GZZERO_DEPTH_U 15
                m1 st d LB LBL (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x80)))
                (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xc8))) (Z_to_bv 64 (bv_unsigned sp - 32)) tp fc0 lo B
                XX st1 d1 m2 LBL2 fc CPB CPOST XXB XXT _ _ SC1 CF1 _ _).
      - rewrite gzzero_depthU. lia.
      - vm_compute. reflexivity.
      - rewrite AN1. lia.
      - rewrite AN1. unfold GzSetparamsS.GZSETPARAMS_TICKS. lia. }
     
    apply (Monad.implM_evt psegsUS _ st1 _
             (fun ms' => ms' = MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xc8))) (Z_to_bv 64 (bv_unsigned sp - 32))
                                     gp tp t0e t1e t2e (Z_to_bv 64 p) (Z_to_bv 64 lv) (Z_to_bv 64 p) (Z_to_bv 64 p)
                                     (Z_to_bv 64 stg) (Z_to_bv 64 lv) a4e a5e a6e a7e (Z_to_bv 64 stg) s3 s4 s5 s6 s7 s8 s9
                                     s10 s11 t3e t4e t5e t6e)
                                F (Z_to_bv 64 AddrUS.f_gz_zero) fc None m2 (seg_rom psegsUS))).
    { apply (gsp_b0 _ p (gz_skip g1) m2 F fc raX (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp t0e t1e t2e (Z_to_bv 64 p)
               (Z_to_bv 64 lv) a0X (Z_to_bv 64 stg) (Z_to_bv 64 lv) a4e a5e a6e a7e (Z_to_bv 64 stg) s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3e t4e t5e t6e CSKIP2 MI2 P0 P248);
        [unfold gz_s64 in RSK2; clear - SKP RSK2; lia | intros SKZ; exfalso; lia | intros _].
      apply (gsp_call_zero _ m2 F fc raX (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp t0e t1e t2e (Z_to_bv 64 p)
               (Z_to_bv 64 lv) (Z_to_bv 64 (gz_skip g1)) (Z_to_bv 64 p) (Z_to_bv 64 stg) (Z_to_bv 64 lv) a4e a5e a6e a7e
               (Z_to_bv 64 stg) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3e t4e t5e t6e MI2).
      apply evt_done. reflexivity. }
    intros ms4 ->.
     
    assert (SW1 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1))) by exact (SysCellsP.sys_cells_wf psegsUS _ m2 _ SYSC2).
    destruct (gzz_run_sp ZRF g1 d1 W1g SKP SW1) as ([r1 g2] & tz & sz & ez & lz & es & EZ & SWZ & WRZ & LZ & TZ & EVZ & NTZ).
    pose proof WRZ as (W2 & P2 & S2 & _).
    destruct (gsp_zk_run_sp CRB lv stg r1 g2 (ZHooksS.mkGS tz (DState.d_sched32 d1) (DState.d_cfg d1) sz ez []) W2 SWZ)
      as (ak & ghk & EK & SK2 & CK2).
    eapply (zseq_sp (fun hk => GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1)
              (fun rz hk => let '(r1, g2) := rz in if r1 =? -1 then ZIface.sret (gz_err g2, g2) else gsp_tail hk lv stg g2)
              d1 (r1, g2) tz sz ez lz ak ghk);
      [ exact EZ | exact EK | exact SK2 | exact CK2 | exact (gsp_zk_lfr WLFR lv stg (r1, g2)) | | ].
    -  
      eapply (GzKeepSeqP.zliftS_oldkeep_runLd raw_malloc raw_free psegsUS _ ZHooksD.G0 _
               (fun r => if gz_size (snd r) =? 0 then 7 else 8) 8 d1 (gz_blks g1) (GzWriteRun.wrel g1) 8 st1 _ _
               (ZRF g1 W1g SKP) SW1).
      + intros a. destruct (gz_size (snd a) =? 0); lia.
      + pose proof GIH2 as (NDg & _ & _). apply NoDup_ListNoDup. exact NDg.
      + intros x Hx. pose proof GIH2 as (_ & HIN2 & _). destruct (HIN2 x Hx) as (k & Lk & _).
        exact (GzKeepSeqP.lookup_some_in_k _ _ _ (LibBlkMapKeep.bmap_lookup _ _ _ _ LREL2 Lk)).
      + exact ND2.
      + exact (proj1 IDS2).
      + rewrite AN1. exact HAN0.
      + rewrite AN1. lia.
      + eapply GZZ.
        * rewrite unsigned_lit by lia. reflexivity.
        * split; [exact GW1 |]. split; [exact GR2 |]. split; [exact HV1 |]. split; [exact WH2 | exact GIH2].
        * exact SKP.
        * exact CPZ0.
    -  
      intros d2 st2 ms5 (POSTZ & OK12) AN2 SC2 CF2.
      cbn [snd] in OK12.
      destruct POSTZ as (t0z & t1z & t2z & a1z & a2z & a3z & a4z & a5z & a6z & a7z & t3z & t4z & t5z & t6z & Fz & fcz & m3
                         & LBL3 & -> & CPZ & BKZ & LKZ & WHZ).
      replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xc8))))
        with (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xc8))) by (apply bv_eq; vm_compute; reflexivity).
      pose proof CPZ as ((MI3 & STK3 & RAUX3 & RH3 & LREL3 & RP3z & SYSC3 & ERRC3 & SCH3 & KEEPL3) & (FRM3 & BRK3)
                         & ND3 & IDS3).
      destruct WHZ as (GW2 & GR3 & HV2 & WH3 & GIH3).
      pose proof (gz_zero_m_r01 HK0 g1 _ _ _ EZ) as R01. cbn [fst] in R01.
      pose proof (gz_zero_m_dr HK0 (GzErrorS.gz_error_h HK0) StrError.strerror_m
                    (fun g0 e msg => gz_error_h_dr HK0 g0 e msg) g1 _ _ _ EZ) as DR2. cbn [snd] in DR2.
      assert (DZ2 : gz_direct g2 = 0) by (rewrite DR2; exact DZ1).
      assert (FSLF2 : gz_self g2 = gz_self g) by (rewrite S2; exact FSLF).
       
      assert (NXS : forall a, bv_unsigned sp - 32 <= a < bv_unsigned sp ->
                      ~ GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU tp a)
        by exact (frame_not_xsys_sp _ _ m st d LB LBL ra sp tp fc0 lo B GSS32 PRE).
      assert (FPB1 : forall a, GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d1) LBL2) p g1 a -> a < ATOP).
      { intros a [Ha|(b & k & Ib & _ & Hk & Hr)]; [lia|].
        pose proof GIH2 as (_ & GIN2 & _). destruct (GIN2 b Ib) as (k' & Hk' & Ik'). rewrite Hk in Hk'. injection Hk' as <-.
        destruct (GzCallConcU.gzc_rheap_belowU st1 (LB ++ LBL2) m2 k RH2 (in_or_app _ _ _ (or_intror Ik'))) as (_ & _ & HB).
        lia. }
      pose proof RP3z as RP3u. rewrite USP in RP3u.
      assert (C3 : rw_cells psegsUS m3 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra]).
      { apply (keep_cells_sp _ _ _ m2 m3 _ _ RP3u); [| exact C2].
        cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. intros a Ha.
        split; [lia|]. split; [left; lia|]. intros [H|H]; [pose proof (FPB1 a H); lia | exact (NXS a ltac:(lia) H)]. }
       
      assert (XZ : forall a, GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d1) LBL2) p g1 a ->
                     GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a)
        by (intros a Ha; exact (gzfp_sub_sp LBL _ _ p g g1 a GIH FWD FSLF SUB1 Ha)).
       
      assert (CP13 : GzCallP.gz_call_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                       GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
                       GzCallConcU.gzc_rauxv_okU (Z_to_bv 64 (bv_unsigned sp - 32)) tp LB LBL
                       (fun a => XX a \/ GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d1) LBL2) p g1 a)
                       lo m1 st2 d2 m3 LBL3 fcz B).
      { pose proof CPOST as (DP2 & _). pose proof CPZ as (DPZ & XPZ & NDZ & IDZ).
        split; [| split; [exact XPZ | split; [exact NDZ | exact IDZ]]].
        exact (GzDpostSeqP.gz_dpost_trans GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                 GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
                 GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_rpres_transU GzCallConcU.gzc_rpres_weakenU
                 GzCallConcU.gzc_rpres_listU _ tp LB LBL LBL2 LBL3 _ _ lo B m1 m2 m3 st1 st2 d1 d2 DP2 DPZ KEEPL2). }
      assert (XFP13 : forall a, XX a \/ GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d1) LBL2) p g1 a ->
                        GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a)
        by (intros a [Ha|Ha]; [exact (XFP a Ha) | exact (XZ a Ha)]).
       
      assert (NDL : List.NoDup (map blk_id LBL)).
      { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HRH) as H.
        rewrite map_app in H. exact (NoDup_app_remove_l _ _ H). }
      assert (NDL2 : List.NoDup (map blk_id LBL2)).
      { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ RH2) as H.
        rewrite map_app in H. exact (NoDup_app_remove_l _ _ H). }
      assert (BKX13 : GzCallP.gz_bkeep d d2 LBL (GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g))
        by exact (bkeep_trans_sp d d1 d2 LBL LBL2 _ _ BKX LKX BKZ LREL NDL XZ).
      assert (LKX13 : GzCallP.gz_lkeep GzCallConcU.gzc_bmapU d d2 LBL LBL3)
        by exact (GzKeepSeqP.gz_lkeep_trans d d1 d2 LBL LBL2 LBL3 LKX LKZ OK12 (proj1 HIDS) ltac:(rewrite AN1; lia)
                    LREL LREL2 NDL2).
      pose proof (gzrep_cells_sp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m3 _ p g2 GR3)
        as (_ & _ & _ & _ & _ & _ & _ & CERR3 & _ & BIS3 & _ & _ & GRG3 & _).
      pose proof GRG3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RER3 & _).
      destruct R01 as [R0|Rm1].
      2: {
         
        subst r1.
        apply (zliftS_run_eq_sp _ (fun _ => ZIface.sret (gz_err g2, g2))); [reflexivity |].
        apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS _ ZHooksD.G0 _ d2 st2 _ _)).
        apply DslMonad.implMD_ret.
        match goal with |- evt _ ?Q _ => set (QQ := Q) end.
        apply (gsp_c0 QQ (-1) m3 Fz fcz (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xc8))) (Z_to_bv 64 (bv_unsigned sp - 32))
                 gp tp t0z t1z t2z (Z_to_bv 64 p) (Z_to_bv 64 lv) a1z a2z a3z a4z a5z a6z a7z (Z_to_bv 64 stg) s3 s4 s5 s6 s7
                 s8 s9 s10 s11 t3z t4z t5z t6z MI3 ltac:(lia)); [| intros NE; exfalso; apply NE; reflexivity].
        intros _.
        apply (gsp_13c QQ p (bv_unsigned sp) (gz_err g2) m3 Fz fcz ra s0 s1 s2
                 (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xc8))) gp tp t0z t1z t2z (Z_to_bv 64 p) (Z_to_bv 64 lv)
                 (Z_to_bv 64 (-1)) (Z_to_bv 64 stg) (Z_to_bv 64 lv) (Z_to_bv 64 (-1)) a5z a6z a7z (Z_to_bv 64 stg) s3 s4 s5
                 s6 s7 s8 s9 s10 s11 t3z t4z t5z t6z CERR3 C3 MI3 P0 P248);
          [unfold gz_s32 in RER3; exact RER3 |].
        apply evt_done. unfold QQ.
         
        unfold GzSetparamsS.gzsetparams_post. cbv beta iota.
        do 14 eexists. exists Fz, fcz, m3, LBL3.
        split; [rewrite Z_to_bv_bv_unsigned; reflexivity |].
        split.
        { refine (GzDpostSeqP.gz_call_post_seq_wf GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                    GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
                    GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
                    GzCallConcU.gzc_rheap_hstoreU GzCallConcU.gzc_rheap_belowU GzCallConcU.gzc_rpres_xU
                    GzCallConcU.gzc_rauxv_hstoreU GzCallConcU.gzc_sched_frameU GzCallConcU.gzc_sched_belowU
                    GzCallConcU.gzc_heap_apart_xsysU GzCallConcU.gzc_rpres_transU GzCallConcU.gzc_rpres_weakenU
                    GzRpresLawsU.gz_rpres_shiftU
                    GZSETPARAMS_STACK_SU GzSetparamsS.GZSETPARAMS_TICKS m st d LB LBL ra sp
                    (Z_to_bv 64 (bv_unsigned sp - 32)) tp fc0 fcz lo B m1 m3 m3
                    (fun a => XX a \/ GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d1) LBL2) p g1 a) _ st2 d2 LBL3 PRE
                    _ _ WM1 CP13 _ (wmono_refl psegsUS m3) MI3 _ _).
          - rewrite USP. lia.
          - intros x Hx _. apply MU1. cbn [outside]. split; [rewrite USP in Hx; clear - Hx; lia | exact I].
          - intros x _ _. reflexivity.
          - rewrite USP. pose proof (stk_of_rw_cells psegsUS m3 _ _ C3) as H.
            cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H.
            replace (bv_unsigned sp - 32 + 32) with (bv_unsigned sp) in H by lia. exact H.
          - intros a Ha. left. exact (XFP13 a Ha). }
        split; [exact BKX13 |].
        split; [exact LKX13 |].
        split; [| exact GIH3].
        split; [exact GR3 |].
        split; [intros HR; exfalso; rewrite GW2 in HR; discriminate HR |].
        intros _. split; [exact HV2 | exact WH3]. }
       
      subst r1.
      apply (zliftS_run_eq_sp _ (fun hk => gsp_tail hk lv stg g2)); [reflexivity |].
      apply (Monad.implM_evt psegsUS _ st2 _
               (fun ms' => ms' = MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xc8))) (Z_to_bv 64 (bv_unsigned sp - 32))
                                       gp tp t0z t1z t2z (Z_to_bv 64 p) (Z_to_bv 64 lv) (Z_to_bv 64 0) (Z_to_bv 64 p)
                                       (Z_to_bv 64 stg) (Z_to_bv 64 lv) (Z_to_bv 64 (-1)) a5z a6z a7z (Z_to_bv 64 stg) s3 s4
                                       s5 s6 s7 s8 s9 s10 s11 t3z t4z t5z t6z)
                                  Fz (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xdc))) fcz None m3 (seg_rom psegsUS))).
      { apply (gsp_c0 _ 0 m3 Fz fcz (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xc8))) (Z_to_bv 64 (bv_unsigned sp - 32))
                 gp tp t0z t1z t2z (Z_to_bv 64 p) (Z_to_bv 64 lv) a1z a2z a3z a4z a5z a6z a7z (Z_to_bv 64 stg) s3 s4 s5 s6 s7
                 s8 s9 s10 s11 t3z t4z t5z t6z MI3 ltac:(lia));
          [intros E; discriminate E | intros _; apply evt_done; reflexivity]. }
      intros ms6 ->.
       
      assert (NT8 : Z.of_nat (GzRunS.gz_ntick es) <= 8)
        by (revert NTZ; match goal with |- context [if ?c then _ else _] => destruct c end; lia).
      assert (TK2 : DState.d_alloc_n d2 = DState.d_alloc_n d + Z.of_nat (GzRunS.gz_ntick es)).
      { rewrite AN2, TZ. unfold GzRunFacts.gz_tick_end. rewrite AN1.
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq; [reflexivity | exact HAN0 | lia]. }
       
      assert (NDL3 : List.NoDup (map blk_id LBL3)).
      { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ RH3) as H.
        rewrite map_app in H. exact (NoDup_app_remove_l _ _ H). }
      assert (G2FP : forall b k, In b (gz_blks g2) -> b <> gz_self g -> LibBlkMap.bmap (DState.d_blocks d2) LBL3 b = Some k ->
                       In k (LB ++ LBL) -> forall a, blk_addr k <= a < blk_addr k + blk_size k ->
                       GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a).
      { intros b k Ib2 Nb Bk IkE a Ha.
        assert (Ik : In b (GzRunS.gz_kept (gz_blks g1) es)) by exact (Permutation_in _ P2 Ib2).
        destruct (GzRunFacts.gz_kept_incl es (gz_blks g1) b Ik) as [Ib1|IbG].
        - destruct (SUB1 b Ib1) as (Ib0 & Fb0).
          pose proof GIH as (_ & HIN0 & _). destruct (HIN0 b Ib0) as (k0 & L0b & _).
          pose proof (FWD b k0 Ib0 Nb Fb0 L0b) as L1b.
          pose proof (LibBlkMapKeep.bmap_lookup _ _ _ _ LREL3 Bk) as L2b.
          pose proof (LibBlkMapKeep.bmap_lookup _ _ _ _ LREL2 L1b) as L1e.
          assert (Old : Z.of_N b < DState.d_alloc_n d1).
          { pose proof (GzKeepSeqP.lookup_some_mem_k _ _ _ L1e) as M. pose proof (proj1 IDS2) as F2.
            rewrite Forall_forall in F2. exact (F2 _ M). }
          pose proof (OK12 b _ Old L2b) as L12.
          pose proof (LKZ b _ k0 L12 L2b L1b) as Ik03.
          assert (B2 : LibBlkMap.bmap (DState.d_blocks d2) LBL3 b = Some k0).
          { apply (LibBlkMapKeep.bmap_keep _ _ _ _ b k0 LREL2 LREL3 NDL3 L1b); [rewrite L2b, L12; reflexivity | exact Ik03]. }
          rewrite Bk in B2. injection B2 as <-.
          right. exists b, k. split; [exact Ib0|]. split; [exact Nb|]. split; [exact L0b | exact Ha].
        - assert (XG : DState.d_alloc_n d1 <= Z.of_N b).
          { apply (granted_ge_sp es (DState.d_alloc_n d1) (gz_blks g1) [] b); [lia | lia | exact EVZ | exact IbG]. }
          exact (granted_blk_fp_sp d d1 d2 LB LBL LBL3 st2 m3 p g b k Bk XG LREL HNDp (proj1 HIDS) ltac:(lia) LREL3 ND3 RH3
                   BKX13 LKX13 IkE a Ha). }
       
      assert (CPNX2 : GzCallP.gz_call_pre GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                        GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
                        GzCallConcU.gzc_prelro0U (GZSETPARAMS_STACK_SU - 32) 8 m3 st2 d2 LB LBL3
                        (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xc8))) (Z_to_bv 64 (bv_unsigned sp - 32)) tp fcz lo B).
      { refine (GzDpostSeqP.gz_call_pre_next GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                  GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
                  GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU
                  GzCallConcU.gzc_prelro_rpresU GzCallConcU.gzc_rpres_clientU GzCallConcU.gzc_tls_clientU
                  (GZSETPARAMS_STACK_SU - 32) GzSetparamsS.GZSETPARAMS_TICKS (GZSETPARAMS_STACK_SU - 32) 8
                  m1 st d LB LBL (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x80)))
                  (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xc8))) (Z_to_bv 64 (bv_unsigned sp - 32)) tp fc0 lo B
                  _ st2 d2 m3 LBL3 fcz CPB CP13 _ _ _ _ _ _ _ _).
        - intros a Ha. exact (gzfp_in_blks_sp _ p g _ a (gz_in_heap_app_sp _ g LB LBL GIH) BIS (XFP13 a Ha)).
        - intros i Hi Ha.
          pose proof (gzfp_in_blks_sp _ p g _ _ (gz_in_heap_app_sp _ g LB LBL GIH) BIS (XFP13 _ Ha)) as HB.
          pose proof (GzRpresLawsU.gz_rheap_tls_U st (LB ++ LBL) m _ HRH HB) as HT. rewrite HTP in HT. apply HT.
          clear - Hi. lia.
        - lia.
        - vm_compute. reflexivity.
        - rewrite SC2. exact SC1.
        - rewrite CF2. exact CF1.
        - rewrite TK2. lia.
        - rewrite TK2. lia. }
      exact (gsp_tail_walk ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xc8))) (Z_to_bv 64 0) t0z t1z t2z (Z_to_bv 64 (-1)) a5z a6z a7z
               t3z t4z t5z t6z Fz fc0 fcz m m1 m3 st st2 d d2 LB LBL LBL3 p g g2 lv stg lo B 8
               (fun a => XX a \/ GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d1) LBL2) p g1 a)
               PRE LS32 SS32 GAP BIS GIH PB MU1 WM1 C3 CP13 XFP13 BKX13 LKX13 G2FP FSLF2 GW2 GR3 HV2 WH3 GIH3 DZ2
               CPNX2 ltac:(clear - TK2; lia) (Z.le_refl 8)).
  Qed.

  Lemma gzsetparams_walkU : @GzSetparamsSU.gzsetparams_stmtU rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                             GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
                             GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_bmapU
                             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC StrError.strerror_m AddrUS.f_gzsetparams
                             GZSETPARAMS_STACK_SU.
  Proof.
    unfold GzSetparamsSU.gzsetparams_stmtU.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL
      p g lv stg lo B A0 [PPOS P8] A1 LS32 A2 SS32 HND PRE.
    assert (A0W : a0 = Z_to_bv 64 p) by (rewrite <- A0; symmetry; apply Z_to_bv_bv_unsigned).
    subst a0.
    pose proof HND as ((GR & GRD & GWR) & GIH).
    pose proof (gzrep_cells_sp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m _ p g GR)
      as (CMODE & CSIZE & CDIR & CAGN & CLV & CST & CSKIP & CERR & CAIN & BIS & P0 & P248 & GRG & GMODE).
    unfold GzSetparamsS.gzsetparams_z.
    destruct (negb (gz_mode g =? GZ_WRITE) || (negb (gz_err g =? Z_OK) && (gz_again g =? 0)) || negb (gz_direct g =? 0))
      eqn:GU.
    {  
      assert (EM : GzSetparamsM.gzsetparams_m (ZHooksS.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0))
                     StrError.strerror_m g lv stg (ZHooksS.gs0 d) = Prog.MRet ((ZIface.Z_STREAM_ERROR, g), ZHooksS.gs0 d))
        by (unfold GzSetparamsM.gzsetparams_m; rewrite GU; reflexivity).
      apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsUS _ ZHooksD.G0 _ d _ _ st _ _ EM)).
      cbn [ZHooksS.gs_log ZHooksS.gs0 rev ZHooksD.replayD].
      match goal with |- implM _ _ _ ?Q0 ?ms0 =>
        change (implM psegsUS (DslMonad.bindD (DslMonad.modifyD (ZliftSKitP.zexit (ZHooksS.gs0 d)))
                                (fun _ => DslMonad.retD (ZIface.Z_STREAM_ERROR, g)) d) st Q0 ms0) end.
      apply ZcLift.implMD_modify_l. rewrite ZliftSKitP.zexit_gs0. apply DslMonad.implMD_ret.
       
      pose proof PRE as PRE'.
      destruct PRE' as ((HRH & LREL & _ & _ & _ & (_ & ST & LOD & MI & _) & _ & _ & HATOP & _) & (HTP & SP16 & HRA & _)).
      pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
      pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
      destruct GRG as (_ & _ & RMD & _ & _ & _ & RDR & _ & _ & RAG & _ & _ & _ & _ & _ & _ & _ & _ & RER & _ & _).
       
      assert (PB : p + 248 <= ATOP).
      { destruct BIS as (k & Hk & HA & Hn). destruct GIH as (_ & GIN & _).
        destruct (GIN (gz_self g) ltac:(left; reflexivity)) as (k' & Hk' & Ik').
        rewrite Hk in Hk'. injection Hk' as <-.
        destruct (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m k HRH (in_or_app _ _ _ (or_intror Ik'))) as (_ & _ & HB).
        lia. }
      assert (C32 : lo <= bv_unsigned sp - Z.of_nat 32) by (change (Z.of_nat 32) with 32; lia).
      destruct (stk_carve psegsUS m lo (bv_unsigned sp) 32 ST C32) as [ST32 (junk & FRJ)].
      change (Z.of_nat 32) with 32 in ST32, FRJ.
      match goal with |- evt _ ?Q _ => set (QQ := Q) end.
      assert (SPW : sp = Z_to_bv 64 (bv_unsigned sp)) by (symmetry; apply Z_to_bv_bv_unsigned).
      rewrite SPW.
      apply (gsp_pro QQ (bv_unsigned sp) junk m F fc ra gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
               s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FRJ MI); [rewrite A0; lia | rewrite A0; apply land7_mod8; [lia | exact P8] |].
      intros a3x m1 C1 MU1 WM1 MI1.
      assert (TR : forall a cs, rw_cells psegsUS m a cs -> a + Z.of_nat (cells_size cs) <= ATOP -> rw_cells psegsUS m1 a cs).
      { intros a cs H Ha. eapply rw_cells_transport; [exact H | exact MU1 | exact WM1 |].
        cbn [disjoint_from]. split; [| exact I]. left. lia. }
      apply (gsp_chk QQ p (gz_mode g) (gz_err g) (gz_again g) (gz_direct g) m1 F fc ra
               (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp t0 t1 t2 s1 (Z_to_bv 64 (-2)) a1 a2 a3x a4 a5 a6 a7 s2 s3 s4 s5 s6
               s7 s8 s9 s10 s11 t3 t4 t5 t6);
        [ apply TR; [exact CMODE | cbn [cells_size csize GzStateP.c4 Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; lia]
        | apply TR; [exact CERR | cbn [cells_size csize GzStateP.c4 Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; lia]
        | apply TR; [exact CAGN | cbn [cells_size csize GzStateP.c4 Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; lia]
        | apply TR; [exact CDIR | cbn [cells_size csize GzStateP.c4 Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; lia]
        | exact MI1 | exact P0 | exact P248 | exact RMD | exact RER | exact RAG | exact RDR | |].
      2: { intros a3' a4' GF. exfalso. unfold ZIface.Z_OK in GU. rewrite GU in GF. discriminate GF. }
      intros a3' a4' _.
      apply (gsp_ret48 QQ (bv_unsigned sp) m1 F fc ra s0 s1 s2 ra gp tp t0 t1 t2 (Z_to_bv 64 p) s1 (Z_to_bv 64 (-2)) a1 a2
               a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 C1 MI1).
      apply evt_done. unfold QQ.
      rewrite <- SPW.
       
      assert (ST1 : stk psegsUS m1 lo (bv_unsigned sp)).
      { pose proof (stk_release psegsUS m1 lo (bv_unsigned sp - 32) _
                      (stk_transport_disjoint psegsUS _ m m1 lo (bv_unsigned sp - 32) ST32 MU1 WM1
                         ltac:(cbn [disjoint_from]; split; [left; lia | exact I]))
                      C1 ltac:(lia)) as H.
        cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H.
        replace (bv_unsigned sp - 32 + 32) with (bv_unsigned sp) in H by lia. exact H. }
      unfold GzSetparamsS.gzsetparams_post. cbv beta iota.
      do 14 eexists. exists F, fc, m1, LBL.
      split; [reflexivity |].
      split.
      { exact (GzDpostSeqP.gz_call_post_frame GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                 GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
                 GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
                 GzCallConcU.gzc_rheap_frameU GzCallConcU.gzc_rheap_belowU GzCallConcU.gzc_rpres_stkU
                 GzCallConcU.gzc_rauxv_frameU GzCallConcU.gzc_sched_frameU GzCallConcU.gzc_sched_belowU
                 GZSETPARAMS_STACK_SU GzSetparamsS.GZSETPARAMS_TICKS m st d LB LBL ra sp tp fc lo B
                 (bv_unsigned sp - 32) m1 _ PRE ltac:(lia) MU1 WM1 MI1 ST1). }
      split; [intros x e H; left; exact H |].
      split; [intros x e k _ _ Hk; exact (LibBlkMap.bmap_In _ _ _ _ Hk) |].
      split; [| exact GIH].
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsCFrame.gz_handle_invC_frame m m1 _ p g (proj1 HND)).
      intros a (b & k & Ib & Hk & Ha).
      destruct GIH as (_ & GIN & _).
      destruct (GIN b Ib) as (k' & Hk' & Ik'). rewrite Hk in Hk'. injection Hk' as <-.
      destruct (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m k HRH (in_or_app _ _ _ (or_intror Ik'))) as (HB0 & _ & HB).
      apply MU1. cbn [outside]. split; [| exact I].
      first [ rewrite wa_unsigned by lia | rewrite unsigned_lit by lia | (unfold wa; rewrite unsigned_lit by lia) ].
      lia. }
     
    pose proof (word_of_signed_sp a1 lv A1) as A1W. pose proof (word_of_signed_sp a2 stg A2) as A2W. subst a1 a2.
    assert (GW : gz_mode g = GZ_WRITE).
    { destruct (Z.eqb_spec (gz_mode g) GZ_WRITE) as [E|E]; [exact E|]. discriminate GU. }
    destruct (GWR GW) as (HV0 & WOKW & W136).
    pose proof WOKW as (WOK & WMSG & WDEF & WPATH).
    pose proof PRE as PRE'.
    destruct PRE' as ((HRH & LREL & HNDp & HAUX & HSPB & (HSYS & ST & LOD & MI & HSAP & HTP164) & HERRP & HSCH & HATOP
                       & HBRK) & (HTP & SP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS)).
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof GRG as GRG'.
    destruct GRG' as (_ & _ & RMD & _ & _ & _ & RDR & _ & _ & RAG & _ & _ & _ & _ & _ & _ & _ & _ & RER & _ & _).
    pose proof (gzrep_apart_sp _ _ m _ p g GR) as GAP.
    assert (PB : p + 248 <= ATOP).
    { destruct BIS as (k & Hk & HA & Hn). destruct GIH as (_ & GIN & _).
      destruct (GIN (gz_self g) ltac:(left; reflexivity)) as (k' & Hk' & Ik').
      rewrite Hk in Hk'. injection Hk' as <-.
      destruct (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m k HRH (in_or_app _ _ _ (or_intror Ik'))) as (_ & _ & HB).
      lia. }
    assert (C32 : lo <= bv_unsigned sp - Z.of_nat 32) by (change (Z.of_nat 32) with 32; lia).
    destruct (stk_carve psegsUS m lo (bv_unsigned sp) 32 ST C32) as [ST32 (junk & FRJ)].
    change (Z.of_nat 32) with 32 in ST32, FRJ.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32)) = bv_unsigned sp - 32)
      by (rewrite unsigned_lit by lia; reflexivity).
     
    apply (Monad.implM_evt psegsUS _ st _
             (fun ms' => exists (m1 : mem) (a3' a4' : word),
                ms' = MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x80))) (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp
                              t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 lv) (Z_to_bv 64 p) (Z_to_bv 64 0) (Z_to_bv 64 0) a3' a4'
                              a5 a6 a7 (Z_to_bv 64 stg) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (Z_to_bv 64 AddrUS.f_gz_error) fc None m1 (seg_rom psegsUS)
                /\ rw_cells psegsUS m1 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra]
                /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m1 /\ wmono psegsUS m m1 /\ mem_inv psegsUS m1)).
    { match goal with |- evt _ ?Q _ => set (QQ := Q) end.
      assert (SPW : sp = Z_to_bv 64 (bv_unsigned sp)) by (symmetry; apply Z_to_bv_bv_unsigned).
      rewrite SPW.
      apply (gsp_pro QQ (bv_unsigned sp) junk m F fc ra gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) (Z_to_bv 64 lv)
               (Z_to_bv 64 stg) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FRJ MI); [rewrite A0; lia | rewrite A0; apply land7_mod8; [lia | exact P8] |].
      intros a3x m1 C1 MU1 WM1 MI1.
      assert (TR : forall a cs, rw_cells psegsUS m a cs -> a + Z.of_nat (cells_size cs) <= ATOP -> rw_cells psegsUS m1 a cs).
      { intros a cs H Ha. eapply rw_cells_transport; [exact H | exact MU1 | exact WM1 |].
        cbn [disjoint_from]. split; [| exact I]. left. lia. }
      apply (gsp_chk QQ p (gz_mode g) (gz_err g) (gz_again g) (gz_direct g) m1 F fc ra
               (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp t0 t1 t2 s1 (Z_to_bv 64 (-2)) (Z_to_bv 64 lv) (Z_to_bv 64 stg)
               a3x a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6);
        [ apply TR; [exact CMODE | cbn [cells_size csize GzStateP.c4 Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; lia]
        | apply TR; [exact CERR | cbn [cells_size csize GzStateP.c4 Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; lia]
        | apply TR; [exact CAGN | cbn [cells_size csize GzStateP.c4 Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; lia]
        | apply TR; [exact CDIR | cbn [cells_size csize GzStateP.c4 Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; lia]
        | exact MI1 | exact P0 | exact P248 | exact RMD | exact RER | exact RAG | exact RDR | |].
      - intros a3' a4' GT. exfalso. unfold ZIface.Z_OK in GU. rewrite GU in GT. discriminate GT.
      - intros a3' a4' _.
        apply (gsp_call_err QQ m1 F fc ra (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p) s1
                 (Z_to_bv 64 (-2)) (Z_to_bv 64 lv) (Z_to_bv 64 stg) a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 t3 t4 t5 t6 MI1).
        apply evt_done. unfold QQ. exists m1, a3', a4'.
        split; [reflexivity |]. split; [exact C1 |]. split; [exact MU1 |]. split; [exact WM1 | exact MI1]. }
    intros ms1 (m1 & a3' & a4' & -> & C1 & MU1 & WM1 & MI1).
     
    apply (zliftS_run_eq_sp _ (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g ZIface.Z_OK None)
                                           (fun g1 => gsp_rest hk lv stg g1)));
      [cbv beta; rewrite (gsp_split HK0 g lv stg GU); reflexivity |].
    assert (SW : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d))) by exact (SysCellsP.sys_cells_wf psegsUS _ m _ HSYS).
    destruct (gzerr_run_sp g d WMSG SW) as (s1g & e1g & l1g & E1 & SW1).
    pose proof (gz_error_m_none_fields g ZIface.Z_OK) as (FMD & FHV & FSZ & FIN & FNI).
    remember (gz_error_m g ZIface.Z_OK None None) as g1 eqn:EG1.
     
    assert (TR : forall a cs, rw_cells psegsUS m a cs -> a + Z.of_nat (cells_size cs) <= ATOP -> rw_cells psegsUS m1 a cs).
    { intros a cs H Ha. eapply rw_cells_transport; [exact H | exact MU1 | exact WM1 |].
      cbn [disjoint_from]. split; [| exact I]. left. lia. }
    assert (GHI1 : GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC
                     m1 (LibBlkMap.bmap (DState.d_blocks d) LBL) p g).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsCFrame.gz_handle_invC_frame m m1 _ p g (proj1 HND)).
      intros a (b & k & Ib & Hk & Ha).
      destruct GIH as (_ & GIN & _).
      destruct (GIN b Ib) as (k' & Hk' & Ik'). rewrite Hk in Hk'. injection Hk' as <-.
      destruct (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m k HRH (in_or_app _ _ _ (or_intror Ik'))) as (HB0 & _ & HB).
      apply MU1. cbn [outside]. split; [| exact I].
      first [ rewrite wa_unsigned by lia | rewrite unsigned_lit by lia | (unfold wa; rewrite unsigned_lit by lia) ].
      lia. }
    assert (ST1q : stk psegsUS m1 lo (bv_unsigned sp - 32)).
    { exact (stk_transport_disjoint psegsUS _ m m1 lo (bv_unsigned sp - 32) ST32 MU1 WM1
               ltac:(cbn [disjoint_from]; split; [left; lia | exact I])). }
    assert (CPB : GzCallP.gz_call_pre GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                    GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
                    GzCallConcU.gzc_prelro0U (GZSETPARAMS_STACK_SU - 32) GzSetparamsS.GZSETPARAMS_TICKS m1 st d LB LBL
                    (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x80))) (Z_to_bv 64 (bv_unsigned sp - 32)) tp fc lo B).
    { refine (GzDpostSeqP.gz_call_pre_push GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
                GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rheap_frameU GzCallConcU.gzc_rauxv_frameU
                GzCallConcU.gzc_sched_frameU GzCallConcU.gzc_sched_belowU GzCallConcU.gzc_prelro_frameU
                GzRpresLawsU.gz_tls_belowU GZSETPARAMS_STACK_SU GzSetparamsS.GZSETPARAMS_TICKS (GZSETPARAMS_STACK_SU - 32)
                GzSetparamsS.GZSETPARAMS_TICKS m m1 st d LB LBL ra (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x80))) sp
                tp fc (bv_unsigned sp - 32) lo B PRE _ _ _ _ _ _ _ MU1 WM1 MI1 ST1q); try lia.
      all: vm_compute; reflexivity. }
     
    assert (W1g : GzWriteRun.gz_wokw g1)
      by (rewrite EG1; exact (GzErrorRun.gz_error_m_wokw g ZIface.Z_OK None None WOKW)).
    destruct (gsp_rest_runL ZRF CRB g1 lv stg W1g
                (ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) s1g e1g []) SW1)
      as (ar & ghr & esr & ER & _ & SR & CR & _).
    eapply (zseq_sp (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_OK None) (fun a hk => gsp_rest hk lv stg a) d g1
              (DState.d_alloc_n d) s1g e1g l1g ar ghr);
      [ exact E1 | exact ER | exact SR | exact CR | exact (gsp_rest_lfr WLFR lv stg g1) | | ].
    -  
      eapply GZE;
        [ exact A0 | exact (conj PPOS P8) | vm_compute; reflexivity | unfold gz_s32, ZIface.Z_OK; lia
        | vm_compute; reflexivity | exact WPATH
        | exact (proj1 GHI1) | exact GIH | ].
      refine (cpre_weaken_sp (GZSETPARAMS_STACK_SU - 32) GzSetparamsS.GZSETPARAMS_TICKS 8240
                GzOpenS.GZERROR_TICKS m1 st d LB LBL _ _ tp fc lo B _ _ CPB);
        [lia | unfold GzOpenS.GZERROR_TICKS, GzSetparamsS.GZSETPARAMS_TICKS; lia].
    -  
      intros d1 st1 ms2 POSTE AN1 SC1 CF1.
      destruct POSTE as (Fe & fce & _ & POSTE & LKP). cbn [snd] in LKP.
       
      rename F into F0, fc into fc0, Fe into F, fce into fc.
      unfold GzOpenS.gz_error_post in POSTE.
      destruct POSTE as (t0e & t1e & t2e & a0e & a1e & a2e & a3e & a4e & a5e & a6e & a7e & t3e & t4e & t5e & t6e & m2
                         & LBL2 & -> & CPOST & BKE & LKE & GR2 & GIH2).
      pose proof CPOST as ((MI2 & STK2 & RAUX2 & RH2 & LREL2 & RP2 & SYSC2 & ERRC2 & SCH2 & KEEPL2) & (FRM2 & BRK2)
                           & ND2 & IDS2).
      replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x80))))
        with (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x80))) by (apply bv_eq; vm_compute; reflexivity).
      pose proof (gzrep_cells_sp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m2 _ p g1 GR2)
        as (_ & CSIZE2 & _ & _ & CLV2 & CST2 & CSKIP2 & _ & CAIN2 & BIS2 & _ & _ & GRG2 & _).
      pose proof GRG2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RLV2 & RST2 & _).
      assert (NXS : forall a, bv_unsigned sp - 32 <= a < bv_unsigned sp ->
                      ~ GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU tp a)
        by exact (frame_not_xsys_sp _ _ m st d LB LBL ra sp tp fc0 lo B GSS32 PRE).
      assert (ERRB : forall a, GzOpenS.gz_error_x (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a -> a < ATOP).
      { intros a Ha. destruct (errx_in_gzfp_sp _ p g a GAP BIS Ha) as [H|(b & k & Ib & _ & Hk & Hr)]; [lia|].
        destruct GIH as (_ & GIN & _). destruct (GIN b Ib) as (k' & Hk' & Ik'). rewrite Hk in Hk'. injection Hk' as <-.
        destruct (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m k HRH (in_or_app _ _ _ (or_intror Ik'))) as (_ & _ & HB).
        lia. }
      rewrite USP in RP2.
      assert (C2 : rw_cells psegsUS m2 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra]).
      { apply (keep_cells_sp _ _ _ m1 m2 _ _ RP2); [| exact C1].
        cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. intros a Ha.
        split; [lia|]. split; [left; lia|]. intros [H|H]; [pose proof (ERRB a H); lia | exact (NXS a ltac:(lia) H)]. }
       
      assert (WH2 : GzCallP.gz_whinv psegsUS m2 (LibBlkMap.bmap (DState.d_blocks d1) LBL2) p g1).
      { subst g1.
        split; [exact (GzErrorRun.gz_error_m_wokw g ZIface.Z_OK None None WOKW) |].
         
        intros SZ1. rewrite FSZ in SZ1. destruct (W136 SZ1) as (b & s & k & IN & Lb & C136).
        destruct (gzrep_in_sp _ _ m _ p g GR SZ1 b s IN) as (ia & k0 & C48 & Lk0 & Ak0).
        rewrite Lb in Lk0. injection Lk0 as <-.
        pose proof (in_blk_in_sp g b s IN) as IB.
        rewrite <- FIN in IN. rewrite <- FSZ in SZ1.
        destruct (gzrep_in_sp _ _ m2 _ p _ GR2 SZ1 b s IN) as (ia2 & k2 & C48' & Lk2 & Ak2).
        pose proof BIS as (ks & Hks & Aks & Nks).
        pose proof GIH as (_ & GIN & _).
        destruct (GIN (gz_self g) ltac:(left; reflexivity)) as (ks' & Hks' & Iks).
        rewrite Hks in Hks'. injection Hks' as <-.
        assert (KS : forall A cs, p <= A ->
                       A + Z.of_nat (cells_size cs) <= p + 120 \/ (p + 136 <= A /\ A + Z.of_nat (cells_size cs) <= p + 248) ->
                       rw_cells psegsUS m A cs -> rw_cells psegsUS m2 A cs).
        { intros A cs KA1 KA2 C. pose proof (TR A cs C ltac:(clear - KA1 KA2 PB; lia)) as C'.
          apply (keep_cells_sp _ _ _ m1 m2 _ _ RP2); [| exact C'].
          intros a Ha.
          assert (HAa : p <= a < p + 248 /\ ~ (p + 120 <= a < p + 124) /\ ~ (p + 128 <= a < p + 136))
            by (clear - Ha KA1 KA2; lia).
          assert (IBa : GzCallP.gz_in_blks (LB ++ LBL) a)
            by (exists ks; split; [apply in_or_app; right; exact Iks | clear - HAa Aks Nks; lia]).
          split; [clear - HAa P0 P248; lia|]. split; [right; exact IBa |].
          intros [H|H].
          - destruct HAa as (HA1' & HA2' & HA3'). exact (errx_off_state_sp _ p g a GAP HA1' HA2' HA3' H).
          - rewrite HTP in H. exact (GzCallConcU.gzc_heap_apart_xsysU st (LB ++ LBL) m a HRH IBa H). }
        assert (EIA : ia = ia2).
        { pose proof (KS (p + 48) [GzStateP.c8 ia] ltac:(lia)
                        ltac:(cbn [cells_size csize GzStateP.c8 Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; lia) C48) as C48m.
          unfold GzStateP.c8 in C48m, C48'. pose proof (rw_cells_C8_eq_sp _ _ _ _ C48m C48') as E.
          destruct (GIN b IB) as (kb & Hkb & Ikb). rewrite Lb in Hkb. injection Hkb as <-.
          destruct (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m k HRH (in_or_app _ _ _ (or_intror Ikb)))
            as (KB0 & KBS & KB1).
          pose proof GIH2 as (_ & GIN2 & _).
          destruct (GIN2 b (in_blk_in_sp _ b s IN)) as (kc & Hkc & Ikc). rewrite Lk2 in Hkc. injection Hkc as <-.
          destruct (GzCallConcU.gzc_rheap_belowU st1 (LB ++ LBL2) m2 k2 RH2 (in_or_app _ _ _ (or_intror Ikc)))
            as (KC0 & KCS & KC1).
          apply (f_equal bv_unsigned) in E.
          rewrite !unsigned_lit in E by (clear - Ak0 Ak2 KB0 KBS KB1 KC0 KCS KC1 HA1; lia). exact E. }
        exists b, s, k2. split; [exact IN |]. split; [exact Lk2 |].
        rewrite FNI, Ak2, <- EIA, <- Ak0.
        apply (KS (p + 136)); [lia | cbn [cells_size csize GzStateP.c8 Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; lia |
                               exact C136]. }
       
      apply (Monad.implM_evt psegsUS _ st1 _
               (fun ms' => exists a0' : word,
                  ((lv =? gz_level g1) && (stg =? gz_strategy g1) = true
                   /\ ms' = MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x80))) (Z_to_bv 64 (bv_unsigned sp - 32))
                                    gp tp t0e t1e t2e (Z_to_bv 64 p) (Z_to_bv 64 lv) a0' (Z_to_bv 64 p) (Z_to_bv 64 stg)
                                    (Z_to_bv 64 lv) a4e a5e a6e a7e (Z_to_bv 64 stg) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3e t4e
                                    t5e t6e)
                               F (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x9c))) fc None m2 (seg_rom psegsUS))
                  \/ ((lv =? gz_level g1) && (stg =? gz_strategy g1) = false
                   /\ ms' = MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x80))) (Z_to_bv 64 (bv_unsigned sp - 32))
                                    gp tp t0e t1e t2e (Z_to_bv 64 p) (Z_to_bv 64 lv) a0' (Z_to_bv 64 p) (Z_to_bv 64 stg)
                                    (Z_to_bv 64 lv) a4e a5e a6e a7e (Z_to_bv 64 stg) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3e t4e
                                    t5e t6e)
                               F (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xb8))) fc None m2 (seg_rom psegsUS)))).
      { apply (gsp_cmp78 _ p lv stg (gz_level g1) (gz_strategy g1) m2 F fc
                 (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x80))) (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp t0e t1e t2e
                 a0e a1e a2e a3e a4e a5e a6e a7e s3 s4 s5 s6 s7 s8 s9 s10 s11 t3e t4e t5e t6e CLV2 CST2 MI2 P0 P248 LS32
                 SS32 RLV2 RST2).
        - intros a0' EQ. apply evt_done. exists a0'. left. split; [exact EQ | reflexivity].
        - intros a0' NE. apply evt_done. exists a0'. right. split; [exact NE | reflexivity]. }
      intros ms3 (a0' & [(EQ & ->) | (NE & ->)]).
      2: {
         
        pose proof W1g as ((_ & WANT2 & WANT3 & _ & SKP & _ & _ & _ & SZ0F & SZNF) & _).
        pose proof GRG2 as (_ & _ & _ & _ & RSZ2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RSK2 & _ & RAV2 & _).
        assert (RSZ : -2^31 <= gz_size g1 < 2^31 /\ -2^31 <= gz_avail_in g1 < 2^31).
        { unfold gz_u32 in RSZ2, RAV2. destruct (Z.eq_dec (gz_size g1) 0) as [Z0|Z0].
          - destruct (SZ0F Z0) as (_ & _ & _ & A0'). clear - Z0 A0'. lia.
          - destruct (SZNF Z0) as (ES & _ & [(A0' & _) | (q & _ & Q0 & AP & QS)] & _);
              [clear - ES A0' WANT2 WANT3 | clear - ES Q0 AP QS WANT2 WANT3]; lia. }
         
        assert (XFPe : forall a, GzOpenS.gz_error_x (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a ->
                         GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a)
          by (intros a Ha; exact (errx_in_gzfp_sp _ p g a GAP BIS Ha)).
        assert (BKX : GzCallP.gz_bkeep d d1 LBL (GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g)).
        { intros x e Hx. destruct (BKE x e Hx) as [H|H]; [left; exact H | right].
          intros k Ik Hid a Ha. exact (XFPe a (H k Ik Hid a Ha)). }
        assert (NDL2 : List.NoDup (map blk_id LBL2)).
        { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ RH2) as H.
          rewrite map_app in H. exact (NoDup_app_remove_l _ _ H). }
        assert (FWD : forall x k, In x (gz_blks g) -> x <> gz_self g -> gz_msg_freed g <> Some x ->
                        LibBlkMap.bmap (DState.d_blocks d) LBL x = Some k ->
                        LibBlkMap.bmap (DState.d_blocks d1) LBL2 x = Some k)
          by (intros x k _ _ NF H; exact (bmap_fwd_sp d d1 LBL LBL2 g x k LKP LKE LREL LREL2 NDL2 NF H)).
        pose proof (gz_error_m_none_more g ZIface.Z_OK) as (FOUT & FSTR & FSLF).
        rewrite <- EG1 in FOUT, FSTR, FSLF.
        assert (GW1 : gz_mode g1 = GZ_WRITE) by (rewrite FMD; exact GW).
        assert (HV1 : gz_have g1 = 0) by (rewrite FHV; exact HV0).
        assert (DZ1 : gz_direct g1 = 0).
        { pose proof GU as GU'. apply Bool.orb_false_iff in GU' as [_ GD].
          apply Bool.negb_false_iff, Z.eqb_eq in GD. rewrite EG1. exact GD. }
        destruct (Z.eqb_spec (gz_skip g1) 0) as [SK0|SK0].
        2: {
         
        apply (zliftS_run_eq_sp _ (fun hk => ZIface.sbind (GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1)
                  (fun rz => let '(r1, g2) := rz in
                     if r1 =? -1 then ZIface.sret (gz_err g2, g2) else gsp_tail hk lv stg g2)));
          [cbv beta; rewrite (gsp_rest_zero HK0 lv stg g1 NE SK0); reflexivity |].
        assert (SUB1 : forall x, In x (gz_blks g1) -> In x (gz_blks g) /\ gz_msg_freed g <> Some x).
        { intros x Hx. pose proof GIH as (NDg & _ & _). apply NoDup_ListNoDup in NDg. rewrite EG1 in Hx.
          exact (errnone_blks_sp g ZIface.Z_OK x NDg Hx). }
        exact (gsp_zero_walk ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x80))) a0' t0e t1e t2e a4e a5e a6e a7e t3e t4e t5e t6e
                 F fc0 fc m m1 m2 st st1 d d1 LB LBL LBL2 p g g1 lv stg lo B
                 (GzOpenS.gz_error_x (LibBlkMap.bmap (DState.d_blocks d) LBL) p g)
                 PRE LS32 SS32 GAP BIS GIH PB MU1 WM1 C2 CPOST XFPe BKX LKE FWD SUB1 FSLF GW1 GR2 HV1 WH2 GIH2 DZ1
                 ltac:(lia) CPB AN1 SC1 CF1). }
         
        apply (zliftS_run_eq_sp _ (fun hk => gsp_tail hk lv stg g1));
          [cbv beta; rewrite (gsp_rest_tail0 HK0 lv stg g1 NE SK0); reflexivity |].
        apply (Monad.implM_evt psegsUS _ st1 _
                 (fun ms' => ms' = MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x80))) (Z_to_bv 64 (bv_unsigned sp - 32))
                                         gp tp t0e t1e t2e (Z_to_bv 64 p) (Z_to_bv 64 lv) (Z_to_bv 64 (gz_skip g1))
                                         (Z_to_bv 64 p) (Z_to_bv 64 stg) (Z_to_bv 64 lv) a4e a5e a6e a7e (Z_to_bv 64 stg)
                                         s3 s4 s5 s6 s7 s8 s9 s10 s11 t3e t4e t5e t6e)
                                    F (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0xdc))) fc None m2 (seg_rom psegsUS))).
        { apply (gsp_b0 _ p (gz_skip g1) m2 F fc (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x80)))
                   (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp t0e t1e t2e (Z_to_bv 64 p) (Z_to_bv 64 lv) a0'
                   (Z_to_bv 64 stg) (Z_to_bv 64 lv) a4e a5e a6e a7e (Z_to_bv 64 stg) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3e t4e
                   t5e t6e CSKIP2 MI2 P0 P248);
            [unfold gz_s64 in RSK2; clear - SKP RSK2; lia | | intros SKN; exfalso; exact (SKN SK0)].
          intros _. apply evt_done. reflexivity. }
        intros ms3 ->.
         
        assert (CPNX : GzCallP.gz_call_pre GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                         GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
                         GzCallConcU.gzc_prelro0U (GZSETPARAMS_STACK_SU - 32) GzSetparamsS.GZSETPARAMS_TICKS m2 st1 d1 LB LBL2
                         (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x80))) (Z_to_bv 64 (bv_unsigned sp - 32)) tp fc lo B).
        { refine (GzDpostSeqP.gz_call_pre_next GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                    GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
                    GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU
                    GzCallConcU.gzc_prelro_rpresU GzCallConcU.gzc_rpres_clientU GzCallConcU.gzc_tls_clientU
                    (GZSETPARAMS_STACK_SU - 32) GzSetparamsS.GZSETPARAMS_TICKS (GZSETPARAMS_STACK_SU - 32)
                    GzSetparamsS.GZSETPARAMS_TICKS m1 st d LB LBL (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x80)))
                    (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x80))) (Z_to_bv 64 (bv_unsigned sp - 32)) tp fc0 lo B
                    (GzOpenS.gz_error_x (LibBlkMap.bmap (DState.d_blocks d) LBL) p g) st1 d1 m2 LBL2 fc CPB CPOST
                    _ _ ltac:(lia) ltac:(vm_compute; reflexivity) SC1 CF1 ltac:(rewrite AN1; lia)
                    ltac:(rewrite AN1; exact HANT)).
          - intros a Ha. exact (gzfp_in_blks_sp _ p g _ a (gz_in_heap_app_sp _ g LB LBL GIH) BIS (XFPe a Ha)).
          - intros i Hi Ha.
            pose proof (gzfp_in_blks_sp _ p g _ _ (gz_in_heap_app_sp _ g LB LBL GIH) BIS (XFPe _ Ha)) as HB.
            pose proof (GzRpresLawsU.gz_rheap_tls_U st (LB ++ LBL) m _ HRH HB) as HT. rewrite HTP in HT. apply HT.
            clear - Hi. lia. }
         
        assert (G1FP : forall b k, In b (gz_blks g1) -> b <> gz_self g -> LibBlkMap.bmap (DState.d_blocks d1) LBL2 b = Some k ->
                         In k (LB ++ LBL) -> forall a, blk_addr k <= a < blk_addr k + blk_size k ->
                         GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a).
        { intros b k Ib Nb Lk _ a Ha.
          pose proof GIH as (NDg & HIN0 & _). apply NoDup_ListNoDup in NDg. rewrite EG1 in Ib.
          destruct (errnone_blks_sp g ZIface.Z_OK b NDg Ib) as (Ib0 & Fb0).
          destruct (HIN0 b Ib0) as (k0 & L0b & _).
          pose proof (FWD b k0 Ib0 Nb Fb0 L0b) as L1b. rewrite Lk in L1b. injection L1b as <-.
          right. exists b, k. split; [exact Ib0|]. split; [exact Nb|]. split; [exact L0b | exact Ha]. }
        assert (TM1 : DState.d_alloc_n d <= DState.d_alloc_n d1) by (rewrite AN1; apply Z.le_refl).
        assert (TK16 : 8 <= GzSetparamsS.GZSETPARAMS_TICKS) by (apply Z.leb_le; reflexivity).
        exact (gsp_tail_walk ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x80))) (Z_to_bv 64 (gz_skip g1)) t0e t1e t2e a4e a5e a6e a7e
                 t3e t4e t5e t6e F fc0 fc m m1 m2 st st1 d d1 LB LBL LBL2 p g g1 lv stg lo B GzSetparamsS.GZSETPARAMS_TICKS
                 (GzOpenS.gz_error_x (LibBlkMap.bmap (DState.d_blocks d) LBL) p g)
                 PRE LS32 SS32 GAP BIS GIH PB MU1 WM1 C2 CPOST XFPe BKX LKE G1FP FSLF
                 GW1 GR2 HV1 WH2 GIH2 DZ1 CPNX TM1 TK16).
        }
       
      apply (zliftS_run_eq_sp _ (fun _ => ZIface.sret (ZIface.Z_OK, g1)));
        [cbv beta; unfold gsp_rest; rewrite EQ; reflexivity |].
      apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS _ ZHooksD.G0 _ d1 st1 _ _)).
      apply DslMonad.implMD_ret.
      match goal with |- evt _ ?Q _ => set (QQ := Q) end.
      apply (gsp_ret94 QQ (bv_unsigned sp) m2 F fc ra s0 s1 s2 (Z_to_bv 64 (addr! (AddrUS.f_gzsetparams + 0x80))) gp tp
               t0e t1e t2e (Z_to_bv 64 p) (Z_to_bv 64 lv) a0' (Z_to_bv 64 p) (Z_to_bv 64 stg) (Z_to_bv 64 lv) a4e a5e
               a6e a7e (Z_to_bv 64 stg) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3e t4e t5e t6e C2 MI2).
      apply evt_done. unfold QQ.
       
      subst g1.
      unfold GzSetparamsS.gzsetparams_post. cbv beta iota.
      do 14 eexists. exists F, fc, m2, LBL2.
      split; [rewrite Z_to_bv_bv_unsigned; reflexivity |].
      split.
      { refine (GzDpostSeqP.gz_call_post_seq_wf GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                  GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
                  GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
                  GzCallConcU.gzc_rheap_hstoreU GzCallConcU.gzc_rheap_belowU GzCallConcU.gzc_rpres_xU
                  GzCallConcU.gzc_rauxv_hstoreU GzCallConcU.gzc_sched_frameU GzCallConcU.gzc_sched_belowU
                  GzCallConcU.gzc_heap_apart_xsysU GzCallConcU.gzc_rpres_transU GzCallConcU.gzc_rpres_weakenU
                  GzRpresLawsU.gz_rpres_shiftU
                  GZSETPARAMS_STACK_SU GzSetparamsS.GZSETPARAMS_TICKS m st d LB LBL ra sp
                  (Z_to_bv 64 (bv_unsigned sp - 32)) tp fc0 fc lo B m1 m2 m2
                  (GzOpenS.gz_error_x (LibBlkMap.bmap (DState.d_blocks d) LBL) p g) _ st1 d1 LBL2 PRE
                  _ _ WM1 CPOST _ (wmono_refl psegsUS m2) MI2 _ _).
        - rewrite USP. lia.
        - intros x Hx _. apply MU1. cbn [outside]. split; [rewrite USP in Hx; clear - Hx; lia | exact I].
        - intros x _ _. reflexivity.
        - rewrite USP. pose proof (stk_of_rw_cells psegsUS m2 _ _ C2) as H.
          cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H.
          replace (bv_unsigned sp - 32 + 32) with (bv_unsigned sp) in H by lia. exact H.
        - intros a Ha. left. exact (errx_in_gzfp_sp _ p g a GAP BIS Ha). }
      split.
      { intros x e Hx. destruct (BKE x e Hx) as [H|H]; [left; exact H | right].
        intros k Ik Hid a Ha. exact (errx_in_gzfp_sp _ p g a GAP BIS (H k Ik Hid a Ha)). }
      split; [exact LKE |].
      split; [| exact GIH2].
      split; [exact GR2 |].
      split; [intros HR; exfalso; rewrite FMD, GW in HR; discriminate HR |].
      intros _. split; [rewrite FHV; exact HV0 |].
      exact WH2.
  Qed.
End GzSetparamsWalkU.
