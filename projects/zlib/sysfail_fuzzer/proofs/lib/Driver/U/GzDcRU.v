(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateHead InflateSync GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarDef.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzDcRGU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC GzDcZU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ZCPREU rc D T :=
  (@GzCallP.gz_call_pre rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_lbl_relU
     GzCallConcU.gzc_sched_repU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U D T).

 
Lemma Forall_firstn_dU : forall (P : Z -> Prop) n (l : list Z), Forall P l -> Forall P (firstn n l).
Proof.
  intros P n; induction n as [|n IH]; intros l H; [constructor|].
  destruct l as [|x l]; [constructor|]. inversion H; subst. cbn [firstn]. constructor; [assumption| apply IH; assumption].
Qed.
Lemma Forall_skipn_dU : forall (P : Z -> Prop) n (l : list Z), Forall P l -> Forall P (skipn n l).
Proof.
  intros P n; induction n as [|n IH]; intros l H; [exact H|].
  destruct l as [|x l]; [constructor|]. inversion H; subst. cbn [skipn]. apply IH; assumption.
Qed.

 
Lemma rw_cells_split_dU : forall m A l1 l2, rw_cells psegsUS m A (l1 ++ l2) ->
  rw_cells psegsUS m A l1 /\ rw_cells psegsUS m (A + Z.of_nat (cells_size l1)) l2.
Proof.
  intros m A l1 l2 [[W B] R].
  apply cells_wf_app in W as [W1 W2]. rewrite cells_bytes_app in B. apply bytes_at_app in B as [B1 B2].
  rewrite (cells_bytes_length l1 W1) in B2. rewrite cells_size_app in R.
  split; (split; [split; assumption |]); (eapply wr_at_sub; [exact R | lia | lia]).
Qed.
Lemma rw_cells_mid_dU : forall m A pre c post,
  rw_cells psegsUS m A (pre ++ c :: post) -> rw_cells psegsUS m (A + Z.of_nat (cells_size pre)) [c].
Proof.
  intros m A pre c post H. destruct (rw_cells_split_dU m A pre (c :: post) H) as [_ H2].
  change (c :: post) with ([c] ++ post) in H2. exact (proj1 (rw_cells_split_dU m _ [c] post H2)).
Qed.

 
Lemma rw_cells_atU : forall (m : mem) A cs k, rw_cells psegsUS m A cs ->
  rw_cells psegsUS m (A + Z.of_nat (cells_size (firstn k cs))) (firstn 1 (skipn k cs)).
Proof.
  intros m A cs k H. rewrite <- (firstn_skipn k cs) in H.
  destruct (rw_cells_split_dU m A _ _ H) as [_ H2].
  rewrite <- (firstn_skipn 1 (skipn k cs)) in H2.
  exact (proj1 (rw_cells_split_dU m _ _ _ H2)).
Qed.

 
Lemma nodup_thirdU : forall (x y z w : N) (l : list N), NoDup (x :: y :: z :: l) -> In w l -> w <> z.
Proof.
  intros x y z w l H Hw E. subst w.
  inversion H as [|x' l1 _ H1]; subst.
  inversion H1 as [|y' l2 _ H2]; subst.
  inversion H2 as [|z' l3 NI _]; subst.
  apply NI. apply list_elem_of_In. exact Hw.
Qed.

 
Definition infl_XU (L : N -> option block) (HA : Z -> option Z) (pv : Z) (ist : inflate_state) (outp cap : Z)
    : inflate_state -> ZRet -> gz_header -> Z -> Prop :=
  fun _ _ hd' => ZiStmtHkU.zi2X_h (fun _ _ _ _ => False) ZiStmtHkU.HI_ZC L HA pv ist outp cap 0 hd'.

Definition infl_PU (HA : Z -> option Z) (pv inp : Z) (inb : list Z) (outp cap : Z) (ist : inflate_state)
    : inflate_state -> ZRet -> gz_header -> mem -> (N -> option block) -> list (N * (bptr * Z)) -> list N -> Prop :=
  fun ist' zr hd' m' L' nb fr =>
    fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist')
    /\ ZiRepU.srep_inf_h (ZiStmtHkU.hi_kind ZiStmtHkU.HI_ZC) m' L' HA pv (zr_strm zr) ist'
    /\ zi_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                     (outp + zlength (zr_output zr)) (cap - zlength (zr_output zr))
    /\ (exists junk', rw_cells psegsUS m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                            CB (Z.to_nat (cap - zlength (zr_output zr))) junk'])
    /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= cap
    /\ (0 <> 0 -> (fun _ _ _ _ => True) m' HA (is_head ist) hd')
    /\ Forall (fun b => 0 <= b < 256) (zr_output zr).

Section GzDcRU.
  Context {rc : runConstT}.

   
  Lemma infl_at_repU {POUT : Z -> Z -> Prop} : GzDcRGU.infl_stmt_gU POUT ->
    forall (D T : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo B p : Z) (g : GzStateS.gzst) (z : zstrm) (ist : inflate_state)
           (q inp outp cap : Z) (junk : list byte),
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
      0 < outp /\ POUT outp cap ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp cap -> outp + cap <= B ->
      (forall a, outp <= a < outp + cap ->
         ~ fp_strm (p + 136) a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a
         /\ ~ (inp - 4 <= a < inp + zlength (GzReadM.gz_in_bytes g)) /\ ~ ZiStmtHkU.hi_X ZiStmtHkU.HI_ZC a) ->
      exists HA : Z -> option Z,
        implM psegsUS (zliftZC raw_malloc raw_free (ZiStmtHkU.hi_req ZiStmtHkU.HI_ZC) G0
                        (fun hk => InflateHead.inflate_hm ivar_16 hk ist (mkZCall (GzReadM.gz_in_bytes g) cap z)
                                     Z_NO_FLUSH gz_header_zero) d) st
          (fun r st' ms' => let '(res, d') := r in let '(ir, hd') := res in let '(ist', zr) := ir in
             ZiStmtZcEQU.zi_hook_postEU (infl_XU (bmap (d_blocks d) LBL) HA (p + 136) ist outp cap ist' zr hd') d st LB
               LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B (zr_rc zr) d' st'
               (infl_PU HA (p + 136) inp (GzReadM.gz_in_bytes g) outp cap ist ist' zr hd') ms')
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (p + 136)) (Z_to_bv 64 Z_NO_FLUSH) a2 a3 a4 a5 a6 a7
                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              FR (Z_to_bv 64 U_INFLATE) fc None m (seg_rom psegsUS)).
  Proof using.
    intros INFQ D T m st d LB LBL ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc lo B p g z ist q inp outp cap junk PRE HD HT REP HEAP RH ESTRM HAI IN PAD PIMG PADAP CNO CAO OUTB HCAP HOUT1
      HOUT2 HOUT3 HOUTAP.
    destruct (GzDcZU.zi_pre_of_gzU D T m st d LB LBL ra sp tp fc lo B PRE HD HT) as [ZPRE CB0].
    pose proof PRE as [DP XP].
    destruct DP as (RHP & LR & ND & RA & HSB & SP & EP & SR & HAT & CB1).
    destruct XP as (Etp & S16 & Ra & F0 & B47 & PR & LOC & S32 & A0 & AT & CF & IDS).
    destruct SP as (SC & STK & LOD & MI & SAP & TP164).
    unfold ZI_STACK_U in HD.
     
    destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                     HS & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hbf0 & Hm & Hap).
    destruct Hrest as (_ & _ & _ & Hbuf & Hstrm).
    unfold GzStateP.gz_strm_ok in Hstrm. rewrite ESTRM in Hstrm. destruct Hstrm as (HA & SREP).
    exists HA.
     
    destruct RH as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19).
    destruct (R17 z ist ESTRM) as (CARi & _ & _ & HEAD0).
     
    destruct IN as (bi & ii & kin & Ein & Lbi & Enq & Einp).
    assert (Hne : GzStateS.gz_avail_in g <> 0) by lia.
    assert (Bf : GzStateP.gz_bufs g = true)
      by (unfold GzStateP.gz_bufs; apply negb_true_iff, Z.eqb_neq; lia).
    destruct (Hbuf Bf) as [Hbi _].
    unfold GzStateP.buf_ok in Hbi. rewrite Ein in Hbi.
    unfold GzStateS.gz_in_live in Hbi. rewrite Enq in Hbi. rewrite (proj2 (Z.eqb_neq _ _) Hne) in Hbi.
    cbn [fst snd] in Hbi.
    destruct Hbi as ((kin' & Lbi' & Eia & Hsz) & Hq0 & Hqhi & j1 & j2 & HinC).
    rewrite Lbi in Lbi'. injection Lbi' as <-.
    set (inb := GzReadM.gz_in_bytes g) in *.
    assert (Einb : inb = firstn (Z.to_nat (GzStateS.gz_avail_in g)) (skipn (Z.to_nat q) ii))
      by (unfold inb, GzReadM.gz_in_bytes; rewrite Ein, Enq; reflexivity).
    assert (Linb : zlength inb = GzStateS.gz_avail_in g).
    { rewrite Einb. unfold zlength. rewrite firstn_length_le; [lia|]. rewrite length_skipn. lia. }
     
    destruct HS as (k0 & Lself & Ek0 & Sk0).
    destruct HEAP as (NDb & INb & IDb).
    assert (Iself : In (GzStateS.gz_self g) (GzStateS.gz_blks g)) by (unfold GzStateS.gz_blks; left; reflexivity).
    destruct (INb _ Iself) as (k0' & Lk0' & Ik0). rewrite Lself in Lk0'. injection Lk0' as <-.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m k0 RHP Ik0) as RR0.
    unfold rblock_range in RR0. destruct RR0 as (P0 & _ & PS0 & PATOP & PIMG0).
    assert (Iin : In bi (GzStateS.gz_blks g))
      by (unfold GzStateS.gz_blks; rewrite Ein; cbn [app]; right; right; left; reflexivity).
    destruct (INb _ Iin) as (kin2 & Lkin2 & Ikin). rewrite Lbi in Lkin2. injection Lkin2 as <-.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m kin RHP Ikin) as RRi.
    unfold rblock_range in RRi. destruct RRi as (I0 & _ & IS0 & IATOP & IIMG).
     
    assert (NDX : forall b, In b (GzStateS.gz_inf_blks ist) -> b <> bi).
    { intros b Hb. pose proof NDb as NDb'. unfold GzStateS.gz_blks in NDb'. rewrite Ein, ESTRM in NDb'.
      cbn [app GzStateS.gz_strm_blks] in NDb'.
      apply (nodup_thirdU _ _ _ _ _ NDb'). apply in_or_app; right. apply in_or_app; right. exact Hb. }
    assert (ISB : forall b, In b (GzStateS.gz_inf_blks ist) -> In b (GzStateS.gz_blks g)).
    { intros b Hb. unfold GzStateS.gz_blks. rewrite ESTRM.
      apply in_or_app; right. apply in_or_app; right. apply in_or_app; right. apply in_or_app; right.
      cbn [GzStateS.gz_strm_blks]. exact Hb. }
     
    assert (NOSB : forall a, blk_addr kin <= a < blk_addr kin + blk_size kin ->
                     ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a).
    { intros a Ha (b & blk & Hb & Lb & Hab).
      assert (Hb' : In b (GzStateS.gz_inf_blks ist)) by exact Hb.
      pose proof (NDX b Hb') as Nb.
      destruct (INb b (ISB b Hb')) as (blk' & Lb' & Iblk). rewrite Lb in Lb'. injection Lb' as <-.
      assert (Hid : blk_id kin <> blk_id blk)
        by (intros E; apply Nb; exact (IDb b bi blk kin (ISB b Hb') Iin Lb Lbi (eq_sym E))).
      destruct (GzCallConcU.gzc_rheap_disjU st (LB ++ LBL) m kin blk RHP Ikin Iblk Hid); lia. }
    assert (SZ : Z.of_N SIZEOF_z_stream = 112) by reflexivity.
    assert (NOST : forall a, blk_addr kin <= a < blk_addr kin + blk_size kin -> ~ fp_strm (p + 136) a).
    { intros a Ha Hs. unfold fp_strm in Hs. rewrite SZ in Hs.
      destruct (Hap bi kin (GzStateP.in_owned_in g bi ii Ein) Lbi) as [A1|A1]; lia. }
     
    set (cs := GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) in Hc.
    pose proof (rw_cells_atU m p cs 26 Hc) as C26.
    pose proof (rw_cells_atU m p cs 27 Hc) as C27.
    assert (E26 : Z.of_nat (cells_size (firstn 26 cs)) = 136) by (unfold cs; reflexivity).
    assert (E27 : Z.of_nat (cells_size (firstn 27 cs)) = 144) by (unfold cs; reflexivity).
    assert (F26 : firstn 1 (skipn 26 cs)
                  = [GzStateP.c8 (if GzStateS.gz_avail_in g =? 0 then ni
                                  else GzStateP.gz_ptr_val ia (GzStateS.gz_next_in g))]) by (unfold cs; reflexivity).
    assert (F27 : firstn 1 (skipn 27 cs) = [GzStateP.c4 (GzStateS.gz_avail_in g)]) by (unfold cs; reflexivity).
    rewrite E26, F26 in C26. rewrite E27, F27 in C27.
    rewrite (proj2 (Z.eqb_neq _ _) Hne), Enq in C26. cbn [GzStateP.gz_ptr_val] in C26.
    unfold GzStateP.c8 in C26. unfold GzStateP.c4 in C27.
     
    pose proof (rw_cells_mid_dU m ia [CB (Z.to_nat q) j1] _ _ HinC) as HM.
    assert (EQ1 : Z.of_nat (cells_size [CB (Z.to_nat q) j1]) = q) by (cbn [cells_size csize]; lia).
    rewrite EQ1 in HM. apply rw_cells_bytes_at in HM. cbn [cells_bytes cbytes] in HM. rewrite app_nil_r in HM.
    assert (EB : to_bytes inb = GzStateP.zbytes (GzStateS.gz_slice ii q (q + GzStateS.gz_avail_in g))).
    { unfold to_bytes, GzStateP.zbytes, GzStateS.gz_slice. rewrite Einb.
      replace (q + GzStateS.gz_avail_in g - q) with (GzStateS.gz_avail_in g) by lia. reflexivity. }
     
    assert (FB : Forall (fun b => 0 <= b < 256) inb).
    { unfold GzStateS.gz_ranges in Hr.
      destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BO & _).
      unfold GzStateS.gz_bytes_ok in BO. destruct BO as (_ & _ & BI & _). rewrite Ein in BI.
      rewrite Einb. apply Forall_firstn_dU. apply Forall_skipn_dU. exact BI. }
    unfold infl_XU, infl_PU.
    refine (INFQ d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              FR fc lo B (p + 136) Z_NO_FLUSH inp outp cap (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) inb z ist
              gz_header_zero junk ZPRE CB0 eq_refl SREP _ _ _ _ _ _ CARi PR _ _ _ _ _ _ _ _ _ _ _ _ _ _ OUTB _ HOUT1
              HOUT2 HOUT3 _ _ _).
    -   unfold head_at. rewrite HEAD0. cbn. reflexivity.
    - intros H. exfalso. apply H. reflexivity.
    - intros H. exfalso. exact (H HEAD0).
    - intros H. exfalso. exact (H HEAD0).
    - intros H. exfalso. exact (H HEAD0).
    - intros H. exfalso. exact (H HEAD0).
    -   lia.
    -   unfold ZSTRM_SIZE'. destruct PIMG0; lia.
    -   unfold rclient_range. right; right. exists k0. split; [exact Ik0| unfold ZSTRM_SIZE'; lia].
    -   unfold ZSTRM_SIZE'. lia.
    -  
      unfold zi_cursors. split; [|split; [|split]].
      + replace (p + 136 + 0) with (p + 136) by lia. replace inp with (ia + q) by lia. exact C26.
      + replace (p + 136 + 8) with (p + 144) by lia. rewrite Linb. exact C27.
      + replace (p + 136 + 24) with (p + 160) by lia. exact CNO.
      + replace (p + 136 + 32) with (p + 168) by lia. exact CAO.
    -   rewrite EB. replace inp with (ia + q) by lia. exact HM.
    - exact FB.
    -   rewrite Linb. lia.
    - exact PAD.
    - exact PIMG.
    -  
      unfold rclient_range. right; right. exists kin. split; [exact Ikin| rewrite Linb; lia].
    -   intros Hs. exfalso. rewrite Linb in *. lia.
    -   rewrite Linb. lia.
    -  
      intros a Ha. destruct (Z.lt_ge_cases a inp) as [Lt|Ge].
      + apply PADAP. lia.
      + rewrite Linb in Ha. split; [apply NOST| apply NOSB]; lia.
    -   lia.
    -   unfold Z_NO_FLUSH, Z_TREES. lia.
    -  
      intros a Ha. destruct (HOUTAP a Ha) as (O1 & O2 & O3 & O4).
      split; [exact O1|]. split; [exact O2|]. split; [exact O3|].
      split; [intros H; exfalso; apply H; reflexivity| exact O4].
    -   intros E. exfalso. lia.
  Qed.
End GzDcRU.
