(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzReadM StrError GzErrorS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP GzCstoreP GzDpostSeqP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS TrampSysStmtSU StrErrorStmtSU GzHandleSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP ZliftThenP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzReadSUW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzKeepSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLdModelU GzLdLoopU GzLdRep2U GzLdCallPostU GzLdZlU GzLdCU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GZ_ERRNO_NONNULL_lawSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLdErrMsgU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRheapRoP GzBmapLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLdErrComU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzOpenSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GZ_STR_OUT_RO_lawSU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Notation SB := AddrUS.d_fabsent.

 
Lemma apart_of_pointwise : forall x n X Y, 0 < n -> X < Y -> (forall a, x <= a < x + n -> ~ (X <= a < Y)) ->
  GzLdLoopU.apartL x (x + n) X Y.
Proof.
  intros x n X Y Hn HXY H. unfold GzLdLoopU.apartL.
  destruct (Z_le_gt_dec (x + n) X) as [L1|L1]; [left; exact L1|].
  destruct (Z_le_gt_dec Y x) as [L2|L2]; [right; exact L2|].
  exfalso. apply (H (Z.max x X)); lia.
Qed.

 
Lemma apart_sub_block : forall blk bs b len X Y, 0 < bs -> blk <= b -> 0 <= len -> b + len <= blk + bs -> X < Y ->
  (forall a, blk <= a < blk + bs -> ~ (X <= a < Y)) -> GzLdLoopU.apartL b (b + len) X Y.
Proof.
  intros blk bs b len X Y Hbs H1 H0 H2 HXY H. unfold GzLdLoopU.apartL.
  destruct (Z_le_gt_dec (b + len) X) as [L1|L1]; [left; exact L1|].
  destruct (Z_le_gt_dec Y b) as [L2|L2]; [right; exact L2|].
  exfalso.
  destruct (Z_lt_le_dec 0 len) as [Lp|Lz].
  - apply (H (Z.max b X)); lia.
  - destruct (Z_lt_le_dec blk b) as [Bb|Bb].
    + apply (H (b - 1)); lia.
    + apply (H b); lia.
Qed.

Lemma apartL_sym : forall a e a' e', GzLdLoopU.apartL a e a' e' -> GzLdLoopU.apartL a' e' a e.
Proof. unfold GzLdLoopU.apartL. intros. lia. Qed.

 
Lemma in_msg_ne : forall (g : gzst) (bi : N) (s : list Z) (b : N) (s' : list Z),
  NoDup (gz_blks g) -> gz_in g = Some (bi, s) -> gz_msg g = GzMsg b s' -> bi <> b.
Proof.
  intros g bi s b s' ND Hi Hm E. subst b. unfold gz_blks in ND. rewrite Hi, Hm in ND.
  cbn [app] in ND.
  apply list_relations.list.NoDup_cons_1_2 in ND. apply list_relations.list.NoDup_cons_1_2 in ND.
  apply (list_relations.list.NoDup_cons_1_1 _ _ ND). apply list_elem_of_In.
  apply in_or_app. right. left. reflexivity.
Qed.

 
Lemma in_out_ne : forall (g : gzst) (bi : N) (s : list Z) (bo : N) (oo : list Z),
  NoDup (gz_blks g) -> gz_in g = Some (bi, s) -> gz_out g = Some (bo, oo) -> bi <> bo.
Proof.
  intros g bi s bo oo ND Hi Ho E. subst bo. unfold gz_blks in ND. rewrite Hi, Ho in ND.
  cbn [app] in ND.
  apply list_relations.list.NoDup_cons_1_2 in ND. apply list_relations.list.NoDup_cons_1_2 in ND.
  apply (list_relations.list.NoDup_cons_1_1 _ _ ND). apply list_elem_of_In. left. reflexivity.
Qed.

 
Lemma out_msg_ne : forall (g : gzst) (bi : N) (s : list Z) (bo : N) (oo : list Z) (bm : N) (sm : list Z),
  NoDup (gz_blks g) -> gz_in g = Some (bi, s) -> gz_out g = Some (bo, oo) -> gz_msg g = GzMsg bm sm -> bo <> bm.
Proof.
  intros g bi s bo oo bm sm ND Hi Ho Hm E. subst bm. unfold gz_blks in ND. rewrite Hi, Ho, Hm in ND.
  cbn [app] in ND.
  apply list_relations.list.NoDup_cons_1_2 in ND. apply list_relations.list.NoDup_cons_1_2 in ND.
  apply list_relations.list.NoDup_cons_1_2 in ND.
  apply (list_relations.list.NoDup_cons_1_1 _ _ ND). apply list_elem_of_In. left. reflexivity.
Qed.

 
Lemma wview_ext : forall segs (m m' : word -> option byte) (x : word), m x = m' x -> wview segs m x = wview segs m' x.
Proof. intros segs m m' x E. unfold wview. rewrite E. reflexivity. Qed.

 
Definition gz_blks_nomsg (g : gzst) : list N :=
  [gz_self g; gz_path_blk g] ++ (match gz_in g with Some (b0, _) => [b0] | None => [] end
  ++ (match gz_out g with Some (b0, _) => [b0] | None => [] end ++ gz_strm_blks (gz_strm g))).

 
Lemma gz_blks_set_errmsg : forall (g : gzst) e (m : gzmsg) b, In b (gz_blks (gz_set_errmsg e m g)) ->
  In b (gz_blks_nomsg g) \/ (exists s, m = GzMsg b s).
Proof.
  intros g e m b H.
  assert (E : gz_blks (gz_set_errmsg e m g) = [gz_self g; gz_path_blk g]
            ++ (match gz_in g with Some (b0, _) => [b0] | None => [] end
            ++ (match gz_out g with Some (b0, _) => [b0] | None => [] end
            ++ (match m with GzMsg b0 _ => [b0] | GzNoMsg => [] end ++ gz_strm_blks (gz_strm g))))) by reflexivity.
  rewrite E in H. unfold gz_blks_nomsg.
  apply in_app_or in H as [H|H]; [left; apply in_or_app; left; exact H|].
  apply in_app_or in H as [H|H]; [left; apply in_or_app; right; apply in_or_app; left; exact H|].
  apply in_app_or in H as [H|H];
    [left; apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; exact H|].
  apply in_app_or in H as [H|H].
  - right. destruct m as [|b1 s1]; [destruct H|]. destruct H as [E1|[]]. exists s1. rewrite E1. reflexivity.
  - left. apply in_or_app; right; apply in_or_app; right; apply in_or_app; right; exact H.
Qed.

 
Lemma msg_notin_nomsg : forall (g : gzst) (b : N) (s : list Z), NoDup (gz_blks g) -> gz_msg g = GzMsg b s ->
  ~ In b (gz_blks_nomsg g).
Proof.
  intros g b s ND Hm Hb. apply NoDup_ListNoDup in ND.
  assert (E : gz_blks g = ([gz_self g; gz_path_blk g] ++ match gz_in g with Some (b0, _) => [b0] | None => [] end
                          ++ match gz_out g with Some (b0, _) => [b0] | None => [] end) ++ b :: gz_strm_blks (gz_strm g)).
  { unfold gz_blks. rewrite Hm. rewrite <- !app_assoc. reflexivity. }
  assert (En : gz_blks_nomsg g = ([gz_self g; gz_path_blk g] ++ match gz_in g with Some (b0, _) => [b0] | None => [] end
                          ++ match gz_out g with Some (b0, _) => [b0] | None => [] end) ++ gz_strm_blks (gz_strm g)).
  { unfold gz_blks_nomsg. rewrite <- !app_assoc. reflexivity. }
  rewrite E in ND. rewrite En in Hb. exact (NoDup_remove_2 _ _ _ ND Hb).
Qed.

 
Lemma gz_error_m_blks : forall (g : gzst) err msg alloc b, In b (gz_blks (gz_error_m g err msg alloc)) ->
  In b (gz_blks_nomsg g) \/ alloc = Some b.
Proof.
  intros g err msg alloc b H. unfold gz_error_m in H.
  destruct msg as [s|].
  - destruct (err =? Z_MEM_ERROR).
    + destruct (gz_blks_set_errmsg _ _ _ _ H) as [H1|(s2 & Es)]; [left; exact H1 | discriminate Es].
    + destruct alloc as [b1|].
      * destruct (gz_blks_set_errmsg _ _ _ _ H) as [H1|(s2 & Es)]; [left; exact H1|].
        injection Es as E1 _. right. rewrite E1. reflexivity.
      * destruct (gz_blks_set_errmsg _ _ _ _ H) as [H1|(s2 & Es)]; [left; exact H1 | discriminate Es].
  - destruct (gz_blks_set_errmsg _ _ _ _ H) as [H1|(s2 & Es)]; [left; exact H1 | discriminate Es].
Qed.



Lemma gz_error_h_alloc : forall (g : gzst) err msg (gh : ZHooksS.zgS) g2 gh2,
  GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) g err msg gh = Prog.MRet (g2, gh2) ->
  exists alloc, g2 = gz_error_m g err msg alloc /\ (forall b, alloc = Some b -> b = Z.to_N (ZHooksS.gs_tick gh)).
Proof.
  intros g err msg gh g2 gh2 H.
  unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h, ZIface.sbind in H.
  assert (T : exists gh1, (match gz_msg_freed g with
                           | Some b => ZHooksS.gh_free (ZHooksS.hooksS ZHooksD.G0) b
                           | None => ZIface.sret tt end) gh = Prog.MRet (tt, gh1)
                         /\ ZHooksS.gs_tick gh1 = ZHooksS.gs_tick gh).
  { destruct (gz_msg_freed g); eexists; split; reflexivity. }
  destruct T as (gh1 & E1 & T1). rewrite E1 in H. cbn [Prog.mbind fst snd] in H.
  destruct msg as [s|].
  - destruct (err =? Z_MEM_ERROR) eqn:EM.
    + unfold ZIface.sret in H. injection H as <- _. exists None.
      split; [unfold gz_error_m; rewrite EM; reflexivity | discriminate].
    + unfold ZIface.sbind in H. cbn [ZHooksS.hooksS ZHooksS.gh_malloc] in H. unfold ZHooksS.tramp_alloc in H.
      cbv beta iota zeta in H.
      match type of H with context [if ?c then _ else _] => destruct c end;
        cbn [Prog.mbind fst snd option_map] in H; unfold ZIface.sret in H; injection H as <- _.
      * exists None. split; [unfold gz_error_m; rewrite EM; reflexivity | discriminate].
      * exists (Some (Z.to_N (ZHooksS.gs_tick gh1))).
        split; [unfold gz_error_m; rewrite EM; reflexivity|].
        intros b Eb. injection Eb as <-. rewrite T1. reflexivity.
  - unfold ZIface.sret in H. injection H as <- _. exists None. split; [reflexivity | discriminate].
Qed.

Section GzLoadPf.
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
  Variable D : Z.
  Hypothesis HD : 112 <= D.
   
  Hypothesis READ : TrampSysStmtSU.tramp_sys_readSU_stmt.
  Hypothesis STR : StrErrorStmtSU.strerrorSU_stmt.
   
  Hypothesis HC : GzCstoreP.GZ_RHEAP_CSTORE psegsUS SB RHEAP RATPS rclientS.
  Hypothesis HA : GzCstoreP.GZ_RAUXV_CSTORE psegsUS SB RHEAP rauxv_okS RATPS rclientS.
  Hypothesis HB : GzCstoreP.GZ_RCLIENT_BLK rclientS.
  Hypothesis HAB : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis HM : GzCallP.GZ_RCLIENT_MONO rclientS.
  Hypothesis HRX : GzCallP.GZ_RPRES_X psegsUS rpresS.
  Hypothesis HRB : GzCallP.GZ_RHEAP_BELOW RHEAP.
  Hypothesis HSF : GzCallP.GZ_SCHED_FRAME psegsUS sched_rep sched_fp.
  Hypothesis HSB : GzCallP.GZ_SCHED_BELOW sched_fp.
  Hypothesis HSD : GzCallP.GZ_SCHED_DSTATE sched_rep.
  Hypothesis HSAT : GzCallP.GZ_SCHED_APART_TSYS SB sched_fp RATPS.
  Hypothesis HTB : GzCallP.GZ_TSYS_BELOW SB RATPS.
  Hypothesis HAPX : GzCallP.GZ_HEAP_APART_XSYS SB RHEAP sched_fp RATPS.
  Hypothesis HTLSC : GzCallP.GZ_TLS_CLIENT SB sched_fp RATPS rclientS.
  Hypothesis HPOS : GzCallP.GZ_RHEAP_POS RHEAP.
  Hypothesis HDISJ : GzCallP.GZ_RHEAP_DISJ RHEAP.
  Hypothesis HRTLS : GzDpostSeqP.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis HTLSB : GzDpostSeqP.GZ_TLS_BELOW RATPS.
   
  Hypothesis GZ_ENN : GZ_ERRNO_NONNULL_lawSU.GZ_ERRNO_NONNULL RATPS.
  

  Variable str_out : Z -> Z -> Prop.
  Hypothesis GZ_SOR : GZ_STR_OUT_RO_lawSU.GZ_STR_OUT_RO str_out.
   
  Hypothesis HBIN : GzCallP.BMAP_IN bmapS.
   
  Hypothesis HNRO : GzRheapRoP.GZ_RHEAP_NOT_RO psegsUS RHEAP.
   
  Hypothesis HPRT : GzCallP.GZ_PRELRO_TSYS psegsUS SB RHEAP RATPS prelro0S.
   
  Hypothesis HRC : GzCallP.GZ_RPRES_CLIENT psegsUS rpresS rclientS.
  Hypothesis HRT : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis HRW : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
   
  Hypothesis HBLK : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Hypothesis HBKEEP : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis HNODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Variable GZERROR_STACK_SU : Z.
  Hypothesis HDE : 64 + GZERROR_STACK_SU <= D.
  Hypothesis HDE0 : 0 <= GZERROR_STACK_SU.
  Hypothesis GZERR : @GzOpenSU.gz_error_spec_sU_stmtD rc psegsUS SB RHEAP rpresS lbl_relS sched_rep sched_fp
                       rauxv_okS str_out RATPS prelro0S rclientS (addr! AddrUS.f_gz_error) bmapS gz_defrep gz_infrep
                       GZERROR_STACK_SU.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsUS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsUS gz_infrep.

  Lemma gz_load_in_B2K_proofSU : GzReadSUW.gz_load_in_B2K_stmtSU RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
                   bmapS gz_defrep gz_infrep D.
  Proof.
    unfold GzReadSUW.gz_load_in_B2K_stmtSU, GzReadPW2.rdo_contractBKDH.
    intros p g A1 A2 A3 bi ii hv Hin Hlen HA2 HX2 HA3 d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6
      a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo B Hargs Hpre Hrep Hheap Hhpre _ Hxpre HW HWc.
    destruct Hargs as (HA0 & -> & -> & ->).
    pose proof Hpre as HCPRE.
    destruct Hpre as (Hdpre & Hxp).
    destruct Hdpre as (HR & HL & HND & HAUX & HSPB & HSYSP & HERRP & HSCH & HATOP & HBRK).
    destruct HSYSP as (HSYS & HSTK & HLOD & HMI & HSAP & HTP).
    destruct Hxp as (HTPE & HSP16 & HRA2 & HFRM & HB47 & HPRL & HLOC & HSCHB & HAN0 & HANT & HCFG & HIDS).
    unfold GzReadP.rep in Hrep.
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 & HP).
    destruct Hhpre as (HPTR & HSZ & HPOK).
    destruct Hxpre as ((k & Hk & HAk & HPRE) & HEA4 & HHV4 & (w & HHV) & HHVA & HPRW).
    set (len := gz_size g - gz_avail_in g) in *.
     
    pose proof HP as (Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap).
    pose proof Hr as Hr0. unfold gz_ranges in Hr0.
    destruct Hr0 as (RH & RPOS & RMODE & RFD & RSZ & RWANT & RDIR & RJUNK & RHOW & RAG & RST & REOF & RPAST & RLV
                     & RSTR & RRS & RFN & RSK & RERR & RAV & RAO & RBY & RPB).
    unfold gz_u32, gz_s32 in RFD, RSZ, RAV.
    assert (BU : gz_bufs g = true).
    { destruct (gz_bufs g) eqn:E; [reflexivity|]. destruct (Hb eq_refl) as [Hn _]. rewrite Hin in Hn. discriminate Hn. }
    pose proof Hrest as (Hpb & Hpc & Hmsg & Hbuf & Hst).
    destruct (Hbuf BU) as [Hi Ho].
    pose proof Hi as Hi0. unfold buf_ok in Hi0. rewrite Hin in Hi0.
    destruct Hi0 as ((k' & Hk' & HAk' & Hnk) & Hlh & Hh & j1 & j2 & CIN).
    rewrite Hk in Hk'. injection Hk' as <-.
     
    assert (EBl : forall b0, In b0 (gz_owned g) -> In b0 (gz_blks g)).
    { intros b0 H0. change (gz_blks g) with (gz_self g :: gz_owned g). right. exact H0. }
    destruct Hs as (ks & Hks & HAs & Hns).
    pose proof Hheap as (HND0 & HH2 & HH3).
    destruct (HH2 (gz_self g) ltac:(change (gz_blks g) with (gz_self g :: gz_owned g); left; reflexivity))
      as (ks' & Hks' & KSIN). rewrite Hks in Hks'. injection Hks' as <-.
    destruct (HH2 bi (EBl bi (in_owned_in g bi ii Hin))) as (k2 & Hk2 & KIN). rewrite Hk in Hk2. injection Hk2 as <-.
    pose proof (HRB st (LB ++ LBL) m ks HR KSIN) as (KS0 & KS1 & KS2).
    pose proof (HRB st (LB ++ LBL) m k HR KIN) as (K0 & K1 & K2).
    pose proof (HPOS st (LB ++ LBL) m k HR KIN) as KPOS.
    pose proof (Z.mod_pos_bound (bv_unsigned A2) 4294967296 ltac:(lia)) as M2. rewrite HA2 in M2.
     
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR. cbn [Z.of_N] in SPR.
    pose proof (bv_unsigned_in_range _ tp) as TPR. unfold bv_modulus in TPR. cbn [Z.of_N] in TPR.
    pose proof (bv_unsigned_in_range _ A3) as A3R. unfold bv_modulus in A3R. cbn [Z.of_N] in A3R.
    pose proof (HPOS st (LB ++ LBL) m ks HR KSIN) as KSPOS.
    assert (G_p : 0 < p) by lia.
    assert (G_plo : p + 248 <= lo) by lia.
    assert (G_lo : lo <= (bv_unsigned sp - 64) - 48) by lia.
    assert (G_sp : (bv_unsigned sp - 64) + 64 < 2 ^ 64) by lia.
    assert (G_len : 0 <= len < 2 ^ 32) by lia.
    assert (G_b : 0 < bv_unsigned A1) by lia.
    assert (G_bl : bv_unsigned A1 + len < 2 ^ 64) by (unfold len; lia).
    assert (G_hv : 0 <= hv) by lia.
    assert (G_hv64 : hv + 4 < 2 ^ 64).
    { destruct (HW (hv + 3) ltac:(lia)) as [_ HB3]. lia. }
     
    assert (SELFIN : In (gz_self g) (gz_blks g)) by (change (gz_blks g) with (gz_self g :: gz_owned g); left; reflexivity).
    assert (BIIN : In bi (gz_blks g)) by exact (EBl bi (in_owned_in g bi ii Hin)).
    assert (BINS : bi <> gz_self g).
    { intros E. pose proof HND0 as N0. change (gz_blks g) with (gz_self g :: gz_owned g) in N0.
      apply (list_relations.list.NoDup_cons_1_1 _ _ N0). rewrite <- E. apply list_elem_of_In.
      exact (in_owned_in g bi ii Hin). }
    assert (KDS : blk_addr k + blk_size k <= blk_addr ks \/ blk_addr ks + blk_size ks <= blk_addr k).
    { apply (HDISJ st (LB ++ LBL) m k ks HR KIN KSIN). intros Eid. apply BINS.
      exact (HH3 bi (gz_self g) k ks BIIN SELFIN Hk Hks Eid). }
    assert (INFP : forall a, blk_addr k <= a < blk_addr k + blk_size k ->
                   GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g a).
    { intros a Ha. right. exists bi, k. split; [exact BIIN|]. split; [exact BINS|]. split; [exact Hk | exact Ha]. }
    assert (HXK : forall kk a, In kk (LB ++ LBL) -> blk_addr kk <= a < blk_addr kk + blk_size kk ->
                  ~ GzCallP.gz_xsys SB sched_fp tp a).
    { intros kk a Hkk Ha. rewrite HTPE. apply (HAPX st (LB ++ LBL) m a HR). exists kk. split; [exact Hkk | exact Ha]. }
    assert (PTSE : TrampSysStmt.PLAN_TAB SB < TrampSysStmt.SYS_END SB)
      by (unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia).
    pose proof HERRP as HE. unfold TrampSysStmt.errno_pre in HE. destruct HE as (HE1 & HE2 & HE3).
     
    assert (BK0 : 0 < blk_size k) by (clear - Hnk Hlen HSZ; lia).
    assert (BK1 : blk_addr k <= bv_unsigned A1) by (clear - HAk RAV; lia).
    assert (BK3 : bv_unsigned A1 + len <= blk_addr k + blk_size k) by (clear - HAk Hnk Hlen; unfold len; lia).
    assert (BS0 : 0 < blk_size ks) by (clear - Hns; lia).
    assert (BS1 : blk_addr ks <= p) by (clear - HAs; lia).
    assert (BS3 : p + 248 <= blk_addr ks + blk_size ks) by (clear - HAs Hns; lia).
    assert (L0 : 0 <= len) by (clear - M2; lia).
    assert (A_hp : GzLdLoopU.apartL hv (hv + 4) p (p + 248)).
    { apply apart_of_pointwise; [lia | lia |]. intros a Ha Hp. apply (proj1 (HHVA a Ha)). left. exact Hp. }
    assert (A_hu : GzLdLoopU.apartL hv (hv + 4) (bv_unsigned A1) (bv_unsigned A1 + len)).
    { apply apartL_sym. apply (apart_sub_block (blk_addr k) (blk_size k)); [exact BK0 | exact BK1 | exact L0 | exact BK3 |
        clear; lia |].
      intros a Ha Hh'. apply (proj1 (HHVA a Hh')). exact (INFP a Ha). }
    assert (A_he : GzLdLoopU.apartL hv (hv + 4) (bv_unsigned tp + -164) (bv_unsigned tp + -164 + 4)).
    { apply apart_of_pointwise; [lia | lia |]. intros a Ha He. apply (proj1 (proj2 (HHVA a Ha))). right; left.
      clear - He; lia. }
    assert (A_hr : GzLdLoopU.apartL hv (hv + 4) ((bv_unsigned sp - 64) - 48) ((bv_unsigned sp - 64) + 64)).
    { apply apart_of_pointwise; [lia | lia |]. intros a Ha Hr'. destruct (HW a Ha) as [[HL1|HL1] _];
        clear - HL1 Hr' HD; lia. }
    assert (A_hs : GzLdLoopU.apartL hv (hv + 4) (TrampSysStmt.PLAN_TAB SB) (TrampSysStmt.SYS_END SB)).
    { apply apart_of_pointwise; [lia | exact PTSE |]. intros a Ha Hs'. apply (proj1 (proj2 (HHVA a Ha))). left.
      exact Hs'. }
    assert (A_up : GzLdLoopU.apartL (bv_unsigned A1) (bv_unsigned A1 + len) p (p + 248)).
    { apply (apart_sub_block (blk_addr k) (blk_size k)); [exact BK0 | exact BK1 | exact L0 | exact BK3 | clear; lia |].
      intros a Ha Hp'. clear - KDS Ha Hp' BS1 BS3. destruct KDS; lia. }
    assert (A_ue : GzLdLoopU.apartL (bv_unsigned A1) (bv_unsigned A1 + len) (bv_unsigned tp + -164)
                     (bv_unsigned tp + -164 + 4)).
    { apply (apart_sub_block (blk_addr k) (blk_size k)); [exact BK0 | exact BK1 | exact L0 | exact BK3 | clear; lia |].
      intros a Ha He. apply (HXK k a KIN Ha). right; left. clear - He; lia. }
    assert (A_ur : GzLdLoopU.apartL (bv_unsigned A1) (bv_unsigned A1 + len) lo ((bv_unsigned sp - 64) + 64)).
    { unfold GzLdLoopU.apartL. left. clear - BK3 K2 HATOP. lia. }
    assert (A_us : GzLdLoopU.apartL (bv_unsigned A1) (bv_unsigned A1 + len) (TrampSysStmt.PLAN_TAB SB)
                     (TrampSysStmt.SYS_END SB)).
    { apply (apart_sub_block (blk_addr k) (blk_size k)); [exact BK0 | exact BK1 | exact L0 | exact BK3 | exact PTSE |].
      intros a Ha Hs'. apply (HXK k a KIN Ha). left. exact Hs'. }
    assert (A_ep : GzLdLoopU.apartL (bv_unsigned tp + -164) (bv_unsigned tp + -164 + 4) p (p + 248)).
    { apply apartL_sym. apply (apart_sub_block (blk_addr ks) (blk_size ks)); [exact BS0 | exact BS1 | clear; lia |
        exact BS3 | clear; lia |].
      intros a Ha He. apply (HXK ks a KSIN Ha). right; left. clear - He; lia. }
    assert (A_er : GzLdLoopU.apartL (bv_unsigned tp + -164) (bv_unsigned tp + -164 + 4) lo ((bv_unsigned sp - 64) + 64)).
    { unfold GzLdLoopU.apartL. left.
      pose proof (HTB (bv_unsigned tp + -164 + 3) ltac:(rewrite <- HTPE; right; clear; lia)) as T3.
      clear - T3 HATOP. lia. }
    assert (A_es : GzLdLoopU.apartL (bv_unsigned tp + -164) (bv_unsigned tp + -164 + 4) (TrampSysStmt.PLAN_TAB SB)
                     (TrampSysStmt.SYS_END SB)).
    { unfold GzLdLoopU.apartL. clear - HE3. lia. }
    assert (A_ps : GzLdLoopU.apartL p (p + 248) (TrampSysStmt.PLAN_TAB SB) (TrampSysStmt.SYS_END SB)).
    { apply (apart_sub_block (blk_addr ks) (blk_size ks)); [exact BS0 | exact BS1 | clear; lia | exact BS3 | exact PTSE |].
      intros a Ha Hs'. apply (HXK ks a KSIN Ha). left. exact Hs'. }
    assert (A_rs : GzLdLoopU.apartL (TrampSysStmt.PLAN_TAB SB) (TrampSysStmt.SYS_END SB) lo ((bv_unsigned sp - 64) + 64)).
    { unfold GzLdLoopU.apartL. left.
      pose proof (HTB (TrampSysStmt.SYS_END SB - 1) ltac:(rewrite <- HTPE; left; clear - PTSE; lia)) as T4.
      clear - T4 HATOP PTSE. lia. }
     
    assert (SPC : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp - 64)
      by (rewrite unsigned_lit by (clear - SPR HLOD HD K0 K1 K2 HATOP; lia); lia).
    set (lo0 := fst (gz_in_live g)) in *. set (hi0 := snd (gz_in_live g)) in *.
    set (E := j1 ++ zbytes (gz_slice ii lo0 hi0) ++ j2).
    pose proof CIN as [[CINW _] _]. cbn [cells_wf cell_wf] in CINW. destruct CINW as (CW1 & CW2 & CW3 & _).
    assert (EL : length E = length ii).
    { unfold E. rewrite !length_app, CW1, CW2, CW3. clear - Hlh Hh. lia. }
    assert (CE : rw_cells psegsUS m (blk_addr k) [CB (length ii) E]).
    { rewrite HAk'. apply (GzLdLoopU.rw_cells_rebytesL m ia _ _ CIN).
      - cbn [cells_wf cell_wf]. split; [exact EL | exact I].
      - cbn [cells_bytes cbytes]. unfold E. rewrite ?app_nil_r, <- ?app_assoc. reflexivity. }
    assert (BUF0 : rw_cells psegsUS m (bv_unsigned A1) [CB (Z.to_nat len) (skipn (Z.to_nat (gz_avail_in g)) E)]).
    { assert (CE2 : rw_cells psegsUS m (blk_addr k)
                      ([CB (Z.to_nat (gz_avail_in g)) (firstn (Z.to_nat (gz_avail_in g)) E)]
                       ++ [CB (Z.to_nat len) (skipn (Z.to_nat (gz_avail_in g)) E)])).
      { apply (GzLdLoopU.rw_cells_rebytesL m (blk_addr k) _ _ CE).
        - cbn [app cells_wf cell_wf]. rewrite length_firstn, length_skipn, EL.
          split; [clear - RAV Hlen M2; unfold len in *; lia|].
          split; [clear - RAV Hlen M2; unfold len in *; lia | exact I].
        - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. apply firstn_skipn. }
      destruct (GzLdLoopU.rw_cells_split2L m (blk_addr k) _ _ CE2) as [_ CE3].
      cbn [cells_size csize] in CE3. rewrite Nat.add_0_r in CE3. replace (blk_addr k + Z.of_nat (Z.to_nat (gz_avail_in g))) with (bv_unsigned A1)
        in CE3 by (clear - HAk RAV; lia). exact CE3. }
     
    assert (G_fd : - 2 ^ 31 <= gz_fd g < 2 ^ 31) by exact RFD.
    assert (E0 : 0 < bv_unsigned tp + -164).
    { pose proof GZ_ENN as EN. unfold GZ_ERRNO_NONNULL_lawSU.GZ_ERRNO_NONNULL in EN. rewrite <- HTPE in EN. clear - EN; lia. }
    pose proof HSYS as (_ & _ & _ & _ & _ & WF).
    destruct HPTR as (_ & P8).
    destruct HLOC as (H48 & L & c & HL48 & HLc & HROM).
    destruct (GzLdModelU.load_pure (S (Z.to_nat len)) (DslZlibS.zt_sys (DState.d_t d)) 0 (gz_fd g) len [])
      as [[[r bytes] s'] e'] eqn:LP.
    assert (DEC : (0 <= r \/ (e' = 11 /\ bytes <> [])) \/ ~ (0 <= r \/ (e' = 11 /\ bytes <> []))).
    { destruct (Z_le_gt_dec 0 r) as [Rr|Rr]; [left; left; exact Rr|].
      destruct (Z.eq_dec e' 11) as [Re|Re].
      - destruct bytes as [|b0 bs0].
        + right. intros [H|[_ H]]; [clear - H Rr; lia | apply H; reflexivity].
        + left. right. split; [exact Re | discriminate].
      - right. intros [H|[H _]]; [clear - H Rr; lia | exact (Re H)]. }
     
    assert (EA0 : a0 = Z_to_bv 64 p).
    { apply bv_eq. rewrite unsigned_lit by (clear - G_p G_plo G_lo SPR; lia). exact HA0. }
    assert (EA1 : A1 = Z_to_bv 64 (bv_unsigned A1)).
    { apply bv_eq. pose proof (bv_unsigned_in_range _ A1) as R1. unfold bv_modulus in R1. cbn [Z.of_N] in R1.
      rewrite unsigned_lit by (clear - R1; lia). reflexivity. }
    assert (EA3 : A3 = Z_to_bv 64 hv).
    { apply bv_eq. rewrite unsigned_lit by (clear - A3R HA3; lia). exact HA3. }
    pose proof (GzLdLoopU.gz_load_machine READ F fc (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp A2 s6 s7 s8 s9 s10 s11
      p hv (bv_unsigned A1) len lo (gz_set_again 0 g) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
      ra s0 s1 s2 s3 s4 s5 (skipn (Z.to_nat (gz_avail_in g)) E)
      G_fd G_p G_plo ltac:(rewrite SPC; exact G_lo) ltac:(rewrite SPC; exact G_sp) HTP G_len HA2 HX2 G_b G_bl G_hv
      G_hv64 A_hp A_hu A_he ltac:(rewrite SPC; exact A_hr) A_hs A_up A_ue ltac:(rewrite SPC; exact A_ur) A_us A_ep
      ltac:(rewrite SPC; exact A_er) A_es A_ps ltac:(rewrite SPC; exact A_rs) STR) as MACH0.
    pose proof (MACH0 (fun _ => True) m sp g t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d))) w L
                  (DslZlibS.zt_sys (DState.d_t d)) eq_refl ltac:(rewrite SPC; clear - SPR; lia) eq_refl HSTK HMI P8 Hc
                  E0 HEA4 HE1 HHV4 HHV HSYS WF BUF0) as MACHT.
    match type of MACHT with ?K -> _ => assert (KEEPL : K) end.
    {
     
    intros m' MU WM.
    pose proof HTLSB as TB. unfold GzDpostSeqP.GZ_TLS_BELOW in TB. rewrite <- HTPE in TB.
    assert (OUT : forall q : nat, (q < 8)%nat ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside
                (GzLdLoopU.WENTRY (Z_to_bv 64 (bv_unsigned sp + -64)) tp p hv ++
                             GzLdLoopU.WALL (Z_to_bv 64 (bv_unsigned sp + -64)) tp p hv (bv_unsigned A1) len)
                (bv_unsigned tp - 48 + Z.of_nat q)).
    { intros q Hq.
      assert (Ia : bv_unsigned tp - 48 <= bv_unsigned tp - 48 + Z.of_nat q < bv_unsigned tp - 40)
        by (clear - Hq; lia).
      assert (NKS : ~ (blk_addr ks <= bv_unsigned tp - 48 + Z.of_nat q < blk_addr ks + blk_size ks)).
      { intros Hq1. apply (HRTLS st (LB ++ LBL) m (bv_unsigned tp - 48 + Z.of_nat q) HR);
          [exists ks; split; [exact KSIN | exact Hq1] | rewrite <- HTPE; exact Ia]. }
      assert (NK : ~ (blk_addr k <= bv_unsigned tp - 48 + Z.of_nat q < blk_addr k + blk_size k)).
      { intros Hq1. apply (HRTLS st (LB ++ LBL) m (bv_unsigned tp - 48 + Z.of_nat q) HR);
          [exists k; split; [exact KIN | exact Hq1] | rewrite <- HTPE; exact Ia]. }
      assert (NH : ~ (hv <= bv_unsigned tp - 48 + Z.of_nat q < hv + 4)).
      { intros Hq2. exact (proj2 (proj2 (HHVA _ Hq2)) Ia). }
      assert (NS : ~ (TrampSysStmt.PLAN_TAB SB <= bv_unsigned tp - 48 + Z.of_nat q < TrampSysStmt.SYS_END SB)).
      { intros Hq3. destruct (HTLSC (LB ++ LBL) (bv_unsigned sp) (Z.of_nat q) ltac:(clear - Hq; lia)) as (_ & HNX).
        apply HNX. left. rewrite <- HTPE. exact Hq3. }
      unfold GzLdLoopU.WENTRY, GzLdLoopU.WALL. cbn [app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. rewrite SPC.
      clear - Ia TB HATOP G_lo NKS NK NH NS BS1 BS3 BK1 BK3 L0.
      repeat split; lia. }
    split.
    - apply (GzDpostSeqP.gzpn_ro_cells_agree psegsUS m m' _ _ HL48). cbn [cells_size csize]. intros q Hq.
      apply MU. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa.
      rewrite unsigned_lit by (clear - H48 TPR Hq; lia). exact (OUT q Hq).
    - pose proof HLc as [HLcw (HLca & HLcb & _)].
      rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_bytes_length _ HLcw) in HLcb.
      cbn [cells_size csize] in HLcb.
      destruct (GzDpostSeqP.gzpn_ro_c8_rom psegsUS m' (bv_unsigned L + 40) HLca ltac:(clear - HLcb; lia) HROM)
        as (c' & HC').
      exists c'. exact HC'. }
    clear MACHT.
    destruct DEC as [HOK|HNOK].
    -  
      match goal with |- implM _ _ _ ?Q ?MS => pose proof (GzLdZlU.gz_load_ok_zl g len d st Q MS) as ZL end.
      rewrite LP in ZL. cbv beta iota zeta in ZL. apply (ZL HOK). clear ZL.
       
      match goal with |- evt _ ?Q _ => set (QQ := Q) end.
      rewrite EA0, EA3, EA1.
      change (GzReadP.wz (addr! AddrUS.f_gz_load)) with (Z_to_bv 64 (addr! AddrUS.f_gz_load)).
      pose proof (MACH0 QQ m sp g t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d))) w L
                    (DslZlibS.zt_sys (DState.d_t d)) eq_refl ltac:(rewrite SPC; clear - SPR; lia) eq_refl HSTK HMI P8 Hc
                    E0 HEA4 HE1 HHV4 HHV HSYS WF BUF0 KEEPL) as MACH.
      change (gz_fd (gz_set_again 0 g)) with (gz_fd g) in MACH. rewrite LP in MACH.
      cbv beta iota zeta in MACH. apply MACH; clear MACH.
      2: { intros m' t0' t1' t2' a2v a3' a4' a5' a6' a7' t3' t4' t5' t6' Hneg Hn11. exfalso.
           destruct HOK as [H|H]; [clear - H Hneg; lia | exact (Hn11 H)]. }
       
      intros m' t7 t8 t9 x1 x2 x3 x8 x9 x10 x11 t10 t11 t12 t13 HOK' MU WM INV.
      destruct INV as (SC' & WF' & EC' & ER' & STK' & MI' & PC' & HVC' & LEN' & BY' & REST' & (j1' & FRM')).
      rewrite SPC in STK', FRM'.
      assert (STKR : stk psegsUS m' lo (bv_unsigned sp)).
      { pose proof (Frame.stk_release psegsUS m' lo _ _ STK' FRM' ltac:(clear - G_lo; lia)) as S1.
        cbn [cells_size csize] in S1. replace (bv_unsigned sp - 64 + Z.of_nat (8 + 8 + 8 + 8 + 8 + 8 + 8 + 8))
          with (bv_unsigned sp) in S1 by (clear; lia). exact S1. }
      assert (SPE : Z_to_bv 64 (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) + 64) = sp).
      { rewrite SPC. replace (bv_unsigned sp - 64 + 64) with (bv_unsigned sp) by (clear; lia).
        apply bv_eq. rewrite unsigned_lit by (clear - SPR; lia). reflexivity. }
      rewrite SPE. unfold QQ. cbv beta iota.
      exists t7, t8, t9, x1, x2, x3, x8, x9, x10, x11, t10, t11, t12, t13, F, fc, m', LBL.
      split; [reflexivity|].
       
      split.
      { apply (GzLdCallPostU.call_post_stores RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
                 HC HA HB HAB HM HRX HRB HSF HSB HSD HSAT HTB D GzReadP.GZAVAIL_TICKS_S m st d LB LBL ra sp tp fc lo B
                 _ m' s' e' ltac:(clear - HD; lia) HCPRE WM MI' STKR SC' EC').
        intros x NC. apply MU. unfold GzLdCallPostU.chg in NC.
        unfold GzLdLoopU.WENTRY, GzLdLoopU.WALL.
        cbn [app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. rewrite SPC.
        set (a := bv_unsigned x) in *.
        repeat split.
        -  
          intros Hq4. apply NC. left. clear - HD Hq4; lia.
        -  
          intros Hq4. apply NC. right; right. split; [left; left; clear - Hq4; lia|].
          split; [right; exists ks; split; [exact KSIN | clear - Hq4 BS1 BS3; lia]|].
          split; [apply (HXK ks a KSIN); clear - Hq4 BS1 BS3; lia | clear - Hq4 KS2 BS3 HATOP HLOD HSPB HD; lia].
        -  
          intros Hq4. apply NC. right; left. unfold GzCallP.gz_tsys. right. exact Hq4.
        -  
          intros Hq4. apply NC. right; right. split; [right; exact Hq4|]. split; [left; exact (HWc a Hq4)|].
          split; [exact (proj1 (proj2 (HHVA a Hq4))) | exact (proj2 (HW a Hq4))].
        -  
          intros Hq4. apply NC. left. clear - HD Hq4; lia.
        -  
          intros Hq4. apply NC. right; left. unfold GzCallP.gz_tsys. left. exact Hq4.
        -  
          intros Hq4. apply NC. right; right. split; [left; exact (INFP a ltac:(clear - Hq4 BK1 BK3; lia))|].
          split; [right; exists k; split; [exact KIN | clear - Hq4 BK1 BK3; lia]|].
          split; [apply (HXK k a KIN); clear - Hq4 BK1 BK3; lia | clear - Hq4 BK3 K2 HATOP HLOD HSPB HD; lia].
        -  
          intros Hq4. apply NC. right; left. unfold GzCallP.gz_tsys. right. exact Hq4.
        -  
          intros Hq4. apply NC. right; right. split; [right; exact Hq4|]. split; [left; exact (HWc a Hq4)|].
          split; [exact (proj1 (proj2 (HHVA a Hq4))) | exact (proj2 (HW a Hq4))].
        -  
          intros Hq4. apply NC. right; right. split; [left; left; clear - Hq4; lia|].
          split; [right; exists ks; split; [exact KSIN | clear - Hq4 BS1 BS3; lia]|].
          split; [apply (HXK ks a KSIN); clear - Hq4 BS1 BS3; lia | clear - Hq4 KS2 BS3 HATOP HLOD HSPB HD; lia]. }
       
      pose proof (ZliftSKitP.zexit_fields (ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) s' e' [])
                    d) as (_ & _ & _ & ZB & _).
      rewrite ZB.
      assert (AI : 0 <= gz_avail_in g) by (clear - RAV; lia).
      assert (PEND : blk_addr k + gz_avail_in g <= blk_addr k + blk_size k) by (clear - HAk BK3 L0; lia).
      assert (AP_e : GzLdLoopU.apartL (blk_addr k) (blk_addr k + gz_avail_in g) (bv_unsigned tp + -164)
                       (bv_unsigned tp + -164 + 4)).
      { apply (apart_sub_block (blk_addr k) (blk_size k)); [exact BK0 | clear; lia | exact AI | exact PEND | clear; lia |].
        intros a Ha He. apply (HXK k a KIN Ha). right; left. clear - He; lia. }
      assert (AP_s : GzLdLoopU.apartL (blk_addr k) (blk_addr k + gz_avail_in g) (TrampSysStmt.PLAN_TAB SB)
                       (TrampSysStmt.SYS_END SB)).
      { apply (apart_sub_block (blk_addr k) (blk_size k)); [exact BK0 | clear; lia | exact AI | exact PEND | exact PTSE |].
        intros a Ha Hs'. apply (HXK k a KIN Ha). left. exact Hs'. }
      assert (AP_h : GzLdLoopU.apartL (blk_addr k) (blk_addr k + gz_avail_in g) hv (hv + 4)).
      { apply (apart_sub_block (blk_addr k) (blk_size k)); [exact BK0 | clear; lia | exact AI | exact PEND | clear; lia |].
        intros a Ha Hh'. apply (proj1 (HHVA a Hh')). exact (INFP a Ha). }
      unfold GzLdLoopU.apartL in AP_e, AP_s, AP_h.
      assert (PRE' : rw_cells psegsUS m' (blk_addr k)
                       [CB (Z.to_nat (gz_avail_in g)) (zbytes (firstn (Z.to_nat (gz_avail_in g)) ii))]).
      { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsUS _ m m' _ _ HPRE MU WM).
        cbn [cells_size csize]. rewrite ?Nat.add_0_r, Z2Nat.id by exact AI.
        unfold GzLdLoopU.WENTRY, GzLdLoopU.WALL.
        cbn [app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. rewrite SPC.
        clear - G_lo HATOP K2 BK3 L0 HAk KDS BS1 BS3 AP_e AP_s AP_h AI PEND.
        repeat split; lia. }
      assert (BY2 : rw_cells psegsUS m' (blk_addr k + gz_avail_in g) [CB (length bytes) (zbytes bytes)]).
      { rewrite <- HAk. exact BY'. }
      assert (HV2 : rw_cells psegsUS m' hv [C4 (GzReadP.wz (Z.of_nat (length bytes)))]).
      { apply (GzLdCU.hv_cell_swrap m' hv); [clear - LEN' G_len; lia | exact HVC']. }
      

      split.
      { unfold GzCallP.gz_lkeep. intros x e0 k0 _ _ Hk0. exact (HBIN _ _ _ _ Hk0). }
      cbn [fst snd].
      assert (GIX : gz_in (if r <? 0 then gz_set_again 1 (gz_set_again 0 g)
                           else if r =? 0 then gz_set_eof 1 (gz_set_again 0 g) else gz_set_again 0 g) = Some (bi, ii))
        by (destruct (r <? 0); [| destruct (r =? 0)]; exact Hin).
      assert (BLKX : gz_blks (gz_set_in (Some (bi, GzReadM.write_at ii (Z.to_nat (gz_avail_in g)) bytes))
                       (if r <? 0 then gz_set_again 1 (gz_set_again 0 g)
                        else if r =? 0 then gz_set_eof 1 (gz_set_again 0 g) else gz_set_again 0 g)) = gz_blks g).
      { rewrite (GzLdErrComU.gz_blks_set_in _ bi ii _ GIX). destruct (r <? 0); [| destruct (r =? 0)]; reflexivity. }
      split.
      { unfold GzStateP.gz_in_heap in *. rewrite BLKX. exact Hheap. }
      split; [exact I|].
       
      assert (KEEPFP : forall a, 0 <= a < 2 ^ 64 -> GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g a ->
                ~ (blk_addr k <= a < blk_addr k + Z.of_nat (length ii)) -> ~ (p + 76 <= a < p + 80) ->
                ~ (p + 88 <= a < p + 92) ->
                m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a)).
      { intros a Ha GF NK1 NP1 NP2. apply MU.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa. rewrite unsigned_lit by exact Ha.
        assert (GB : GzCallP.gz_in_blks (LB ++ LBL) a).
        { destruct GF as [GS | (b3 & k3 & B3 & _ & Hk3 & Ha3)].
          - exists ks. split; [exact KSIN | clear - GS BS1 BS3; lia].
          - destruct (HH2 b3 B3) as (k3' & Hk3' & K3IN). rewrite Hk3 in Hk3'. injection Hk3' as <-.
            exists k3. split; [exact K3IN | exact Ha3]. }
        assert (GA : a < ATOP).
        { destruct GB as (k4 & K4IN & Ha4). pose proof (HRB st (LB ++ LBL) m k4 HR K4IN) as (_ & _ & K42).
          clear - Ha4 K42; lia. }
        assert (GX : ~ GzCallP.gz_xsys SB sched_fp tp a).
        { destruct GB as (k4 & K4IN & Ha4). exact (HXK k4 a K4IN Ha4). }
        assert (GH : ~ (hv <= a < hv + 4)).
        { intros Hh'. exact (proj1 (HHVA a Hh') GF). }
        unfold GzLdLoopU.WENTRY, GzLdLoopU.WALL.
        cbn [app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. rewrite SPC.
        repeat split.
        - intros Hq5. clear - Hq5 GA HATOP G_lo; lia.
        - exact NP1.
        - intros Hq5. apply GX. right; left. exact Hq5.
        - exact GH.
        - intros Hq5. clear - Hq5 GA HATOP G_lo; lia.
        - intros Hq5. apply GX. left. exact Hq5.
        - intros Hq5. apply NK1. clear - Hq5 HAk Hlen RAV. unfold len in Hq5. lia.
        - intros Hq5. apply GX. right; left. exact Hq5.
        - exact GH.
        - exact NP2. }
       
      assert (OUTK : forall bo oo ko, gz_out g = Some (bo, oo) -> bmapS (DState.d_blocks d) LBL bo = Some ko ->
                In bo (gz_blks g) /\ bo <> gz_self g
                /\ (blk_addr ko + blk_size ko <= blk_addr k \/ blk_addr k + blk_size k <= blk_addr ko)
                /\ (blk_addr ko + blk_size ko <= blk_addr ks \/ blk_addr ks + blk_size ks <= blk_addr ko)
                /\ 0 <= blk_addr ko /\ blk_addr ko + blk_size ko <= ATOP).
      { intros bo oo ko Ho1 Hko.
        assert (BOIN : In bo (gz_blks g)) by exact (EBl bo (in_owned_out g bo oo Ho1)).
        assert (BONS : bo <> gz_self g).
        { intros Eso. pose proof HND0 as N0. change (gz_blks g) with (gz_self g :: gz_owned g) in N0.
          apply (list_relations.list.NoDup_cons_1_1 _ _ N0). rewrite <- Eso. apply list_elem_of_In.
          exact (in_owned_out g bo oo Ho1). }
        destruct (HH2 bo BOIN) as (ko' & Hko' & KOIN). rewrite Hko in Hko'. injection Hko' as <-.
        pose proof (HRB st (LB ++ LBL) m ko HR KOIN) as (KO0 & KO1 & KO2).
        split; [exact BOIN|]. split; [exact BONS|].
        split.
        { apply (HDISJ st (LB ++ LBL) m ko k HR KOIN KIN). intros Eid.
          apply (in_out_ne g bi ii bo oo HND0 Hin Ho1). symmetry. exact (HH3 bo bi ko k BOIN BIIN Hko Hk Eid). }
        split.
        { apply (HDISJ st (LB ++ LBL) m ko ks HR KOIN KSIN). intros Eid. apply BONS.
          exact (HH3 bo (gz_self g) ko ks BOIN SELFIN Hko Hks Eid). }
        split; [exact KO0 | exact KO2]. }
      split; [| split; [exists k; split; [exact Hk | split; [exact PRE' | exact BY2]]
                       | split; [exact HV2 | split; [| split]]]].
      2: {   intros b0 _ _. reflexivity. }
      2: {  
           intros a Ha. apply KEEPFP.
           - clear - Ha G_p G_plo G_lo SPR HD; lia.
           - left. clear - Ha; lia.
           - clear - Ha KDS BS1 BS3 Hnk Hlen HSZ; lia.
           - clear - Ha; lia.
           - clear - Ha; lia. }
      2: {  
           intros bo oo ko Ho1 Hko a Ha.
           destruct (OUTK bo oo ko Ho1 Hko) as (BOIN & BONS & DK & DS & KO0 & KO2).
           apply KEEPFP.
           - clear - Ha KO0 KO2 HATOP HLOD SPR HD; lia.
           - right. exists bo, ko. split; [exact BOIN|]. split; [exact BONS|]. split; [exact Hko | exact Ha].
           - clear - Ha DK Hnk Hlen HSZ; lia.
           - clear - Ha DS BS1 BS3; lia.
           - clear - Ha DS BS1 BS3; lia. }
       
      pose proof (GzLdBytesU.load_pure_bytes_wf (S (Z.to_nat len)) (DslZlibS.zt_sys (DState.d_t d)) 0 (gz_fd g) len WF)
        as BWF.
      rewrite LP in BWF. cbv beta iota zeta in BWF.
      eapply (GzLdRep2U.gz_load_rep_post psegsUS gz_defrep gz_infrep FDH FIH m m' (bmapS (DState.d_blocks d) LBL) p g _ bi
               ii bytes k pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 j1 j2 _ HP Hin Hk).
      +  
        destruct (r <? 0); [right; left; reflexivity|].
        destruct (r =? 0); [right; right; reflexivity | left; reflexivity].
      + exact PC'.
      + clear - LEN' Hlen RAV. unfold len in LEN'. lia.
      + exact BWF.
      + exact HND0.
      +  
        intros b2 k2 B2IN Hne Hk2.
        destruct (HH2 b2 B2IN) as (k2' & Hk2' & K2IN). rewrite Hk2 in Hk2'. injection Hk2' as <-.
        pose proof (HRB st (LB ++ LBL) m k2 HR K2IN) as (K20 & K21 & K22).
        split; [exact K20|]. split; [clear - K22 HATOP HLOD SPR HD; lia|].
        apply (HDISJ st (LB ++ LBL) m k2 k HR K2IN KIN). intros Eid. apply Hne.
        exact (HH3 b2 bi k2 k B2IN BIIN Hk2 Hk Eid).
      + exact WM.
      +  
        exact KEEPFP.
      + exact CW1.
      + exact EL.
      +  
        apply (GzLdLoopU.rw_cells_join2L m' (blk_addr k) [_] [_; _] PRE').
        cbn [cells_size csize]. rewrite ?Nat.add_0_r, Z2Nat.id by exact AI.
        apply (GzLdLoopU.rw_cells_join2L m' _ [_] [_] BY2).
        cbn [cells_size csize]. rewrite ?Nat.add_0_r.
        replace (blk_addr k + gz_avail_in g + Z.of_nat (length bytes)) with (bv_unsigned A1 + Z.of_nat (length bytes))
          by (clear - HAk; lia).
        replace (length ii - Z.to_nat (gz_avail_in g) - length bytes)%nat
          with (Z.to_nat (len - Z.of_nat (length bytes))) by (clear - LEN' Hlen RAV; unfold len in *; lia).
        exact REST'.
    -  
      match goal with |- implM _ ?C _ ?QP _ => set (CC := C); set (QPOST := QP) end.
      apply (implM_evt psegsUS CC st QPOST (fun ms1 => implM psegsUS CC st QPOST ms1)); [| intros ms1 H; exact H].
      rewrite EA0, EA3, EA1.
      change (GzReadP.wz (addr! AddrUS.f_gz_load)) with (Z_to_bv 64 (addr! AddrUS.f_gz_load)).
      pose proof (MACH0 (fun ms1 => implM psegsUS CC st QPOST ms1) m sp g t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6
                    (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d))) w L (DslZlibS.zt_sys (DState.d_t d)) eq_refl
                    ltac:(rewrite SPC; clear - SPR; lia) eq_refl HSTK HMI P8 Hc E0 HEA4 HE1 HHV4 HHV HSYS WF BUF0 KEEPL)
        as MACH.
      change (gz_fd (gz_set_again 0 g)) with (gz_fd g) in MACH. rewrite LP in MACH.
      cbv beta iota zeta in MACH. apply MACH; clear MACH.
      +  
        intros m' t7 t8 t9 x1 x2 x3 x8 x9 x10 x11 t10 t11 t12 t13 HOK'. exfalso. exact (HNOK HOK').
      +  
        intros m' t0' t1' t2' a2v a3' a4' a5' a6' a7' t3' t4' t5' t6' Hneg Hn11 MU WM INV EL1 EL2 BYS.
        apply evt_done.
        destruct INV as (SC' & WF' & EC' & ER' & STK' & MI' & PC' & HVC' & LEN' & BY' & REST' & (j1' & FRM')).
        

        assert (AI : 0 <= gz_avail_in g) by (clear - RAV; lia).
        assert (PEND : blk_addr k + gz_avail_in g <= blk_addr k + blk_size k) by (clear - HAk BK3 L0; lia).
        assert (AP_e : GzLdLoopU.apartL (blk_addr k) (blk_addr k + gz_avail_in g) (bv_unsigned tp + -164)
                         (bv_unsigned tp + -164 + 4)).
        { apply (apart_sub_block (blk_addr k) (blk_size k)); [exact BK0 | clear; lia | exact AI | exact PEND | clear; lia |].
          intros a Ha He. apply (HXK k a KIN Ha). right; left. clear - He; lia. }
        assert (AP_s : GzLdLoopU.apartL (blk_addr k) (blk_addr k + gz_avail_in g) (TrampSysStmt.PLAN_TAB SB)
                         (TrampSysStmt.SYS_END SB)).
        { apply (apart_sub_block (blk_addr k) (blk_size k)); [exact BK0 | clear; lia | exact AI | exact PEND | exact PTSE |].
          intros a Ha Hs'. apply (HXK k a KIN Ha). left. exact Hs'. }
        assert (AP_h : GzLdLoopU.apartL (blk_addr k) (blk_addr k + gz_avail_in g) hv (hv + 4)).
        { apply (apart_sub_block (blk_addr k) (blk_size k)); [exact BK0 | clear; lia | exact AI | exact PEND | clear; lia |].
          intros a Ha Hh'. apply (proj1 (HHVA a Hh')). exact (INFP a Ha). }
        unfold GzLdLoopU.apartL in AP_e, AP_s, AP_h.
        assert (PRE' : rw_cells psegsUS m' (blk_addr k)
                         [CB (Z.to_nat (gz_avail_in g)) (zbytes (firstn (Z.to_nat (gz_avail_in g)) ii))]).
        { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsUS _ m m' _ _ HPRE MU WM).
          cbn [cells_size csize]. rewrite ?Nat.add_0_r, Z2Nat.id by exact AI.
          unfold GzLdLoopU.WENTRY, GzLdLoopU.WALL.
          cbn [app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. rewrite SPC.
          clear - G_lo HATOP K2 BK3 L0 HAk KDS BS1 BS3 AP_e AP_s AP_h AI PEND.
          repeat split; lia. }
        assert (BY2 : rw_cells psegsUS m' (blk_addr k + gz_avail_in g) [CB (length bytes) (zbytes bytes)]).
        { rewrite <- HAk. exact BY'. }
        assert (STKR : stk psegsUS m' lo (bv_unsigned sp)).
        { rewrite SPC in STK', FRM'.
          pose proof (Frame.stk_release psegsUS m' lo _ _ STK' FRM' ltac:(clear - G_lo; lia)) as S1.
          cbn [cells_size csize] in S1. replace (bv_unsigned sp - 64 + Z.of_nat (8 + 8 + 8 + 8 + 8 + 8 + 8 + 8))
            with (bv_unsigned sp) in S1 by (clear; lia). exact S1. }
        assert (UCH : forall x : word,
                   ~ GzLdCallPostU.chg sched_fp rclientS D sp tp (LB ++ LBL)
                       (fun a => GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ (hv <= a < hv + 4)) B
                       (bv_unsigned x) -> m' x = m x).
        {  
          intros x NC. apply MU. unfold GzLdCallPostU.chg in NC.
          unfold GzLdLoopU.WENTRY, GzLdLoopU.WALL.
          cbn [app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. rewrite SPC.
          set (a := bv_unsigned x) in *.
          repeat split.
          - intros Hq4. apply NC. left. clear - HD Hq4; lia.
          - intros Hq4. apply NC. right; right. split; [left; left; clear - Hq4; lia|].
            split; [right; exists ks; split; [exact KSIN | clear - Hq4 BS1 BS3; lia]|].
            split; [apply (HXK ks a KSIN); clear - Hq4 BS1 BS3; lia | clear - Hq4 KS2 BS3 HATOP HLOD HSPB HD; lia].
          - intros Hq4. apply NC. right; left. unfold GzCallP.gz_tsys. right. exact Hq4.
          - intros Hq4. apply NC. right; right. split; [right; exact Hq4|]. split; [left; exact (HWc a Hq4)|].
            split; [exact (proj1 (proj2 (HHVA a Hq4))) | exact (proj2 (HW a Hq4))].
          - intros Hq4. apply NC. left. clear - HD Hq4; lia.
          - intros Hq4. apply NC. right; left. unfold GzCallP.gz_tsys. left. exact Hq4.
          - intros Hq4. apply NC. right; right. split; [left; exact (INFP a ltac:(clear - Hq4 BK1 BK3; lia))|].
            split; [right; exists k; split; [exact KIN | clear - Hq4 BK1 BK3; lia]|].
            split; [apply (HXK k a KIN); clear - Hq4 BK1 BK3; lia | clear - Hq4 BK3 K2 HATOP HLOD HSPB HD; lia].
          - intros Hq4. apply NC. right; left. unfold GzCallP.gz_tsys. right. exact Hq4.
          - intros Hq4. apply NC. right; right. split; [right; exact Hq4|]. split; [left; exact (HWc a Hq4)|].
            split; [exact (proj1 (proj2 (HHVA a Hq4))) | exact (proj2 (HW a Hq4))].
          - intros Hq4. apply NC. right; right. split; [left; left; clear - Hq4; lia|].
            split; [right; exists ks; split; [exact KSIN | clear - Hq4 BS1 BS3; lia]|].
            split; [apply (HXK ks a KSIN); clear - Hq4 BS1 BS3; lia | clear - Hq4 KS2 BS3 HATOP HLOD HSPB HD; lia]. }
         
        pose proof (GzLdModelU.gz_load_m_pure StrError.strerror_m (@GzErrorS.gz_error_h) ZHooksD.G0 g len
                      (ZHooksS.gs0 d)) as RUN0.
        cbn [ZHooksS.gs0 ZHooksS.gs_sys ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_log] in RUN0.
        rewrite LP in RUN0. cbv zeta in RUN0.
        assert (BF : ((e' =? 11) && negb (length bytes =? 0)%nat) = false).
        { destruct (Z.eqb_spec e' 11) as [He|He]; [| reflexivity].
          destruct bytes as [|b0 bs0]; [reflexivity|]. exfalso. apply Hn11. split; [exact He | discriminate]. }
        replace (r <? 0) with true in RUN0 by (symmetry; apply Z.ltb_lt; exact Hneg).
        rewrite BF in RUN0.
        set (g1 := if e' =? 11 then gz_set_again 1 (gz_set_again 0 g) else gz_set_again 0 g) in *.
        set (gh' := ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) s' e' []) in *.
         
        unfold ZIface.sbind in RUN0. cbv beta in RUN0.
        destruct (GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) g1 ZIface.Z_ERRNO (Some (StrError.strerror_m e')) gh')
          as [[g2 gh2]|x1 x2|x1|x1] eqn:RE.
        2-4: (unfold CC, ZHooksS.zliftS; apply ZcLift.implMD_get_l; cbv beta; rewrite RUN0; cbn [Prog.mbind];
              apply implM_unr).
        cbn [Prog.mbind fst snd] in RUN0. unfold ZIface.sret in RUN0.
         
        unfold CC.
        apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsUS _ ZHooksD.G0
                        (fun hk => GzReadM.gz_load_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g len) d
                        (-1, bytes, g2) gh2 st QPOST _ RUN0)).
        apply (ZliftSKitP.replayD_zexit raw_malloc raw_free psegsUS (rev (ZHooksS.gs_log gh2)) (-1, bytes, g2) gh' gh2 d
                 st QPOST _).
        set (d1 := ZliftSKitP.zexit gh' d).
        assert (GS1 : ZHooksS.gs0 d1 = gh') by (apply GzLdErrComU.gs0_zexit; reflexivity).
        pose (MERR := fun hk : ZHooksS.gzhooks ZHooksS.zgS =>
                      ZIface.sbind (GzErrorS.gz_error_h hk g1 ZIface.Z_ERRNO (Some (StrError.strerror_m e')))
                        (fun g3 => ZIface.sret (-1, bytes, g3))).
        assert (RUN2 : MERR (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d1) = Prog.MRet ((-1, bytes, g2), gh2)).
        { unfold MERR, ZIface.sbind. cbv beta. rewrite GS1, RE. reflexivity. }
        apply (proj1 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsUS _ ZHooksD.G0 MERR d1 (-1, bytes, g2) gh2 st
                        QPOST _ RUN2)).
         
        set (X := Some (bi, GzReadM.write_at ii (Z.to_nat (gz_avail_in g)) bytes)).
        set (g1' := gz_set_in X g1).
        eapply (ZliftThenP.zliftS_then raw_malloc raw_free psegsUS _ _ ZHooksD.G0 MERR
                  (fun hk => GzErrorS.gz_error_h hk g1' ZIface.Z_ERRNO (Some (StrError.strerror_m e')))
                  (fun r => Prog.MRet ((-1, bytes, gz_set_in (gz_in g1) (fst r)), snd r))
                  (fun g3 => (-1, bytes, gz_set_in (gz_in g1) g3)) d1 st _ QPOST _).
        *  
          unfold MERR, ZIface.sbind. cbv beta. rewrite GS1, RE. unfold g1'.
          rewrite GzLdErrComU.gz_error_h_set_in, RE. cbn [Prog.mbind fst snd]. unfold ZIface.sret.
          rewrite GzLdErrComU.gz_set_in_set_in, <- (GzLdErrComU.gz_error_h_in _ _ _ _ _ _ _ RE), GzLdErrComU.gz_set_in_self.
          reflexivity.
        * intros a3 g3. reflexivity.
        *  
          change (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                    (fun hk => GzErrorS.gz_error_h hk g1' ZIface.Z_ERRNO (Some (StrError.strerror_m e'))) d1)
            with (GzOpenS.gz_error_z g1' ZIface.Z_ERRNO (Some (StrError.strerror_m e')) d1).
          change (Z_to_bv 64 (addr! AddrUS.f_gz_error)) with (Z_to_bv 64 (addr! AddrUS.f_gz_error)).
          eapply (GZERR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m' st d1 LB LBL p g1'
                    ZIface.Z_ERRNO (Some (StrError.strerror_m e')) lo B).
          --   apply unsigned_lit. clear - G_p G_plo G_lo SPR. lia.
          -- exact (conj G_p P8).
          -- reflexivity.
          -- unfold gz_s32, ZIface.Z_ERRNO. lia.
          -- 

             apply (GzLdErrMsgU.strerror_msgD str_out GZ_SOR sched_fp rclientS (LB ++ LBL) _ tp _ p g1' m' e' _ MI' EL1 EL2 BYS).
             intros x GX. apply (HNRO st (LB ++ LBL) m x HR).
             destruct GX as [GX | [GX | (b & HBf & bq & kq & Hbq & Hkq & Haq)]].
             ++ exists ks. split; [exact KSIN | clear - GX BS1 BS3; lia].
             ++ exists ks. split; [exact KSIN | clear - GX BS1 BS3; lia].
             ++ destruct Hbq as [Ebq | []]. subst bq.
                unfold g1', X, g1 in HBf. rewrite GzLdErrComU.gz_msg_freed_set_in in HBf.
                change (DState.d_blocks d1) with (DState.d_blocks d) in Hkq.
                destruct (e' =? 11);
                  (rewrite ?GzLdErrComU.gz_msg_freed_set_again in HBf;
                   destruct (GzLdErrComU.msg_freed_in g b HBf) as (sq0 & EMq);
                   pose proof (EBl b (in_owned_msg g b sq0 EMq)) as BINq;
                   destruct (HH2 b BINq) as (kq2 & Hkq2 & Kq2IN);
                   rewrite Hkq2 in Hkq; injection Hkq as <-;
                   exists kq2; split; [exact Kq2IN | exact Haq]).
          --  
             unfold g1', X, g1. apply GzLdErrComU.gz_path_ok_set_in.
             destruct (e' =? 11); repeat apply GzLdErrComU.gz_path_ok_set_again; exact HPOK.
          --  
             rewrite SPC in STK', FRM'.
             change (DState.d_blocks d1) with (DState.d_blocks d).
             pose proof (GzLdBytesU.load_pure_bytes_wf (S (Z.to_nat len)) (DslZlibS.zt_sys (DState.d_t d)) 0 (gz_fd g) len WF)
               as BWF.
             rewrite LP in BWF. cbv beta iota zeta in BWF.
             unfold g1', X.
             eapply (GzLdRep2U.gz_load_rep_post psegsUS gz_defrep gz_infrep FDH FIH m m' (bmapS (DState.d_blocks d) LBL) p g _ bi
                      ii bytes k pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 j1 j2 _ HP Hin Hk).
             ++  
                unfold g1. destruct (e' =? 11); [right; left; reflexivity | left; reflexivity].
             ++ exact PC'.
             ++ clear - LEN' Hlen RAV. unfold len in LEN'. lia.
             ++ exact BWF.
             ++ exact HND0.
             ++ intros b2 k2 B2IN Hne Hk2.
                destruct (HH2 b2 B2IN) as (k2' & Hk2' & K2IN). rewrite Hk2 in Hk2'. injection Hk2' as <-.
                pose proof (HRB st (LB ++ LBL) m k2 HR K2IN) as (K20 & K21 & K22).
                split; [exact K20|]. split; [clear - K22 HATOP HLOD SPR HD; lia|].
                apply (HDISJ st (LB ++ LBL) m k2 k HR K2IN KIN). intros Eid. apply Hne.
                exact (HH3 b2 bi k2 k B2IN BIIN Hk2 Hk Eid).
             ++ exact WM.
             ++ intros a Ha GF NK1 NP1 NP2. apply MU.
                unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa. rewrite unsigned_lit by exact Ha.
                assert (GB : GzCallP.gz_in_blks (LB ++ LBL) a).
                { destruct GF as [GS | (b3 & k3 & B3 & _ & Hk3 & Ha3)].
                  - exists ks. split; [exact KSIN | clear - GS BS1 BS3; lia].
                  - destruct (HH2 b3 B3) as (k3' & Hk3' & K3IN). rewrite Hk3 in Hk3'. injection Hk3' as <-.
                    exists k3. split; [exact K3IN | exact Ha3]. }
                assert (GA : a < ATOP).
                { destruct GB as (k4 & K4IN & Ha4). pose proof (HRB st (LB ++ LBL) m k4 HR K4IN) as (_ & _ & K42).
                  clear - Ha4 K42; lia. }
                assert (GX : ~ GzCallP.gz_xsys SB sched_fp tp a).
                { destruct GB as (k4 & K4IN & Ha4). exact (HXK k4 a K4IN Ha4). }
                assert (GH : ~ (hv <= a < hv + 4)).
                { intros Hh'. exact (proj1 (HHVA a Hh') GF). }
                unfold GzLdLoopU.WENTRY, GzLdLoopU.WALL.
                cbn [app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. rewrite SPC.
                repeat split.
                ** intros Hq5. clear - Hq5 GA HATOP G_lo; lia.
                ** exact NP1.
                ** intros Hq5. apply GX. right; left. exact Hq5.
                ** exact GH.
                ** intros Hq5. clear - Hq5 GA HATOP G_lo; lia.
                ** intros Hq5. apply GX. left. exact Hq5.
                ** intros Hq5. apply NK1. clear - Hq5 HAk Hlen RAV. unfold len in Hq5. lia.
                ** intros Hq5. apply GX. right; left. exact Hq5.
                ** exact GH.
                ** exact NP2.
             ++ exact CW1.
             ++ exact EL.
             ++ apply (GzLdLoopU.rw_cells_join2L m' (blk_addr k) [_] [_; _] PRE').
                cbn [cells_size csize]. rewrite ?Nat.add_0_r, Z2Nat.id by exact AI.
                apply (GzLdLoopU.rw_cells_join2L m' _ [_] [_] BY2).
                cbn [cells_size csize]. rewrite ?Nat.add_0_r.
                replace (blk_addr k + gz_avail_in g + Z.of_nat (length bytes)) with (bv_unsigned A1 + Z.of_nat (length bytes))
                  by (clear - HAk; lia).
                replace (length ii - Z.to_nat (gz_avail_in g) - length bytes)%nat
                  with (Z.to_nat (len - Z.of_nat (length bytes))) by (clear - LEN' Hlen RAV; unfold len in *; lia).
                exact REST'.
          --  
             assert (BLK1 : gz_blks g1' = gz_blks g).
             { unfold g1', X, g1.
               destruct (e' =? 11);
                 (rewrite (GzLdErrComU.gz_blks_set_in _ bi ii) by (rewrite ?GzLdErrComU.gz_in_set_again; exact Hin);
                  rewrite ?GzLdErrComU.gz_blks_set_again; reflexivity). }
             change (DState.d_blocks d1) with (DState.d_blocks d).
             unfold GzStateP.gz_in_heap. rewrite BLK1.
             split; [exact HND0|]. split; [| exact HH3].
             intros b0 Hb0. destruct (HH2 b0 Hb0) as (k0 & Hk0 & _). exists k0. split; [exact Hk0|].
             exact (HBIN _ _ _ _ Hk0).
          --  
             unfold GzOpenS.cpre.
             apply (GzLdCallPostU.callee_pre_stores RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
                      HC HA HB HAB HM HRX HRB HSF HSB HSD HSAT HTB HTLSB HTLSC D GzReadP.GZAVAIL_TICKS_S GZERROR_STACK_SU
                      GzOpenS.GZERROR_TICKS m st d LB LBL ra (Z_to_bv 64 (addr! (AddrUS.f_gz_load + 0x100))) sp (Z_to_bv 64 (bv_unsigned sp + -64)) tp
                      fc lo B (fun a => GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ (hv <= a < hv + 4)) m' s' e'
                      ltac:(clear - HD; lia) HDE0 ltac:(rewrite SPC; clear - HDE; lia) ltac:(rewrite SPC; clear; lia)
                      ltac:(rewrite SPC, Zminus_mod, HSP16; reflexivity) ltac:(rewrite unsigned_lit by lia; reflexivity)
                      ltac:(unfold GzOpenS.GZERROR_TICKS, GzReadP.GZAVAIL_TICKS_S; lia)
                      HCPRE WM MI' STKR SC' EC').
             ++  
                exact UCH.
             ++  
                intros i Hiq [GF | HV].
                ** assert (GB : GzCallP.gz_in_blks (LB ++ LBL) (bv_unsigned tp - 48 + i)).
                   { destruct GF as [GS | (b3 & k3 & B3 & _ & Hk3 & Ha3)].
                     - exists ks. split; [exact KSIN | clear - GS BS1 BS3; lia].
                     - destruct (HH2 b3 B3) as (k3' & Hk3' & K3IN). rewrite Hk3 in Hk3'. injection Hk3' as <-.
                       exists k3. split; [exact K3IN | exact Ha3]. }
                   apply (HRTLS st (LB ++ LBL) m _ HR GB). rewrite <- HTPE. clear - Hiq; lia.
                ** exact (proj2 (proj2 (HHVA _ HV)) ltac:(clear - Hiq; lia)).
             ++ 

                set (m1 := fun x : word => if Z_le_dec hv (bv_unsigned x)
                                           then if Z_lt_dec (bv_unsigned x) (hv + 4) then m' x else m x else m x).
                assert (EWq : forall x : word, hv <= bv_unsigned x < hv + 4 -> m1 x = m' x).
                { intros x Hx. unfold m1. destruct (Z_le_dec hv (bv_unsigned x)); [| exfalso; lia].
                  destruct (Z_lt_dec (bv_unsigned x) (hv + 4)); [reflexivity | exfalso; lia]. }
                assert (ENq : forall x : word, ~ (hv <= bv_unsigned x < hv + 4) -> m1 x = m x).
                { intros x Hx. unfold m1. destruct (Z_le_dec hv (bv_unsigned x)); [| reflexivity].
                  destruct (Z_lt_dec (bv_unsigned x) (hv + 4)); [exfalso; apply Hx; lia | reflexivity]. }
                assert (Pq1 : prelro0S m1) by exact (HPRW m m1 HPRL ENq).
                assert (WMq1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsUS m m1).
                { intros x Hx. destruct (Z_le_dec hv (bv_unsigned x)) as [Lq1|Lq1];
                    [destruct (Z_lt_dec (bv_unsigned x) (hv + 4)) as [Lq2|Lq2]|].
                  - rewrite (wview_ext psegsUS m1 m' x (EWq x ltac:(first [clear - Lq1 Lq2; lia | clear - Lq1; lia | clear - Hx; lia]))). exact (WM x Hx).
                  - rewrite (wview_ext psegsUS m1 m x (ENq x ltac:(first [clear - Lq1 Lq2; lia | clear - Lq1; lia | clear - Hx; lia]))). exact Hx.
                  - rewrite (wview_ext psegsUS m1 m x (ENq x ltac:(first [clear - Lq1 Lq2; lia | clear - Lq1; lia | clear - Hx; lia]))). exact Hx. }
                assert (WMq2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsUS m1 m').
                { intros x Hx. destruct (Z_le_dec hv (bv_unsigned x)) as [Lq1|Lq1];
                    [destruct (Z_lt_dec (bv_unsigned x) (hv + 4)) as [Lq2|Lq2]|].
                  - rewrite <- (wview_ext psegsUS m1 m' x (EWq x ltac:(first [clear - Lq1 Lq2; lia | clear - Lq1; lia | clear - Hx; lia]))). exact Hx.
                  - rewrite (wview_ext psegsUS m1 m x (ENq x ltac:(first [clear - Lq1 Lq2; lia | clear - Lq1; lia | clear - Hx; lia]))) in Hx. exact (WM x Hx).
                  - rewrite (wview_ext psegsUS m1 m x (ENq x ltac:(first [clear - Lq1 Lq2; lia | clear - Lq1; lia | clear - Hx; lia]))) in Hx. exact (WM x Hx). }
                assert (Rq1 : RHEAP st (LB ++ LBL) m1).
                { apply (HC st (LB ++ LBL) (bv_unsigned sp) m m1 ltac:(clear - HATOP HLOD HD; lia) HR WMq1).
                  intros x NCq NTq. apply ENq. intros Hhq. apply NCq. exact (HWc _ Hhq). }
                apply (HPRT st (LB ++ LBL) m1 m' Pq1 Rq1 WMq2).
                intros x XAq NBq NTq.
                destruct (Z_le_dec hv (bv_unsigned x)) as [Lq1|Lq1];
                  [destruct (Z_lt_dec (bv_unsigned x) (hv + 4)) as [Lq2|Lq2]|].
                ** symmetry. exact (EWq x ltac:(first [clear - Lq1 Lq2; lia | clear - Lq1; lia | clear - Hx; lia])).
                ** rewrite (ENq x ltac:(first [clear - Lq1 Lq2; lia | clear - Lq1; lia | clear - Hx; lia])). apply MU.
                   unfold GzLdLoopU.WENTRY, GzLdLoopU.WALL.
                   cbn [app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. rewrite SPC.
                   set (a := bv_unsigned x) in *.
                   repeat split; intros Hq4.
                   all: first [ clear - Hq4 XAq HATOP G_lo; lia
                              | apply NBq; exists ks; split; [exact KSIN | clear - Hq4 BS1 BS3; lia]
                              | apply NBq; exists k; split; [exact KIN | clear - Hq4 BK1 BK3 HAk Hlen RAV; unfold len in Hq4; lia]
                              | apply NTq; subst tp; unfold GzCallP.gz_tsys; first [left; exact Hq4 | right; exact Hq4]
                              | clear - Hq4 Lq1 Lq2; lia ].
                ** rewrite (ENq x ltac:(first [clear - Lq1 Lq2; lia | clear - Lq1; lia | clear - Hx; lia])). apply MU.
                   unfold GzLdLoopU.WENTRY, GzLdLoopU.WALL.
                   cbn [app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. rewrite SPC.
                   set (a := bv_unsigned x) in *.
                   repeat split; intros Hq4.
                   all: first [ clear - Hq4 XAq HATOP G_lo; lia
                              | apply NBq; exists ks; split; [exact KSIN | clear - Hq4 BS1 BS3; lia]
                              | apply NBq; exists k; split; [exact KIN | clear - Hq4 BK1 BK3 HAk Hlen RAV; unfold len in Hq4; lia]
                              | apply NTq; subst tp; unfold GzCallP.gz_tsys; first [left; exact Hq4 | right; exact Hq4]
                              | clear - Hq4 Lq1; lia ].
        *  
          intros a1r g0r RUNE d0 s12 ms1 HPD.
          unfold GzOpenS.gz_error_postD, GzOpenS.gz_error_postC, GzOpenS.gz_error_post in HPD.
          cbv beta iota in HPD.
          destruct HPD as (F' & fc' & HF' & ((t0e & t1e & t2e & a0e & a1e & a2e & a3e & a4e & a5e & a6e & a7e & t3e & t4e & t5e
                           & t6e & m2 & LBL2 & EMS & CPE & BKE & LKE & REPE & HEAPE) & LKP)).
          subst ms1.
          assert (RP : ret_pc (Z_to_bv 64 (addr! (AddrUS.f_gz_load + 0x100))) = Z_to_bv 64 (addr! (AddrUS.f_gz_load + 0x100))) by (apply bv_eq; reflexivity).
          rewrite RP.
          apply GzLdPreU.gz_load_neg1.
           
          assert (XER : forall a, GzOpenS.gz_error_x (bmapS (DState.d_blocks d1) LBL) p g1' a ->
                          GzCallP.gz_in_blks (LB ++ LBL) a).
          { intros a GX. destruct GX as [GX | [GX | (bm & HBm & bq & kq & Hbq & Hkq & Haq)]].
            - exists ks. split; [exact KSIN | clear - GX BS1 BS3; lia].
            - exists ks. split; [exact KSIN | clear - GX BS1 BS3; lia].
            - destruct Hbq as [Ebq | []]. subst bq.
              unfold g1', X, g1 in HBm. rewrite GzLdErrComU.gz_msg_freed_set_in in HBm.
              change (DState.d_blocks d1) with (DState.d_blocks d) in Hkq.
              destruct (e' =? 11);
                (rewrite ?GzLdErrComU.gz_msg_freed_set_again in HBm;
                 destruct (GzLdErrComU.msg_freed_in g bm HBm) as (sq0 & EMq);
                 pose proof (EBl bm (in_owned_msg g bm sq0 EMq)) as BINq;
                 destruct (HH2 bm BINq) as (kq2 & Hkq2 & Kq2IN);
                 rewrite Hkq2 in Hkq; injection Hkq as <-;
                 exists kq2; split; [exact Kq2IN | exact Haq]). }
           
          pose proof CPE as CPE0. unfold GzOpenS.cpost, GzCallP.gz_call_post, GzCallP.gz_dpost in CPE0.
          destruct CPE0 as ((MI2 & STK2 & AUX2 & RH2 & LR2 & RPE & SC2 & EC2 & SCH2 & BL2) & XP2).
          assert (RBK : forall Pq : Z -> Prop,
                    (forall a, Pq a -> rclientS (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64))) a
                       /\ ~ GzOpenS.gz_error_x (bmapS (DState.d_blocks d1) LBL) p g1' a
                       /\ ~ GzCallP.gz_xsys SB sched_fp tp a) ->
                    DrvAgree.magree psegsUS Pq m' m2).
          { intros Pq HPq a Ha Hpa. destruct (HPq a Hpa) as (CL & NX & NS).
            apply (HRC (LB ++ LBL) _ _ m' m2 a RPE Ha CL). intros [Hx | Hx]; [exact (NX Hx) | exact (NS Hx)]. }
           
          assert (ABV : forall a, lo <= a ->
                    ~ GzOpenS.gz_error_x (bmapS (DState.d_blocks d1) LBL) p g1' a /\ ~ GzCallP.gz_xsys SB sched_fp tp a).
          { intros a Ha. split.
            - intros GX. destruct (XER a GX) as (k4 & K4IN & Ha4).
              pose proof (HRB st (LB ++ LBL) m k4 HR K4IN) as (_ & _ & K42). clear - Ha Ha4 K42 HATOP; lia.
            - intros GXS. assert (AT : a < ATOP).
              { unfold GzCallP.gz_xsys in GXS. destruct GXS as [G1 | [G1 | G1]].
                - apply HTB. rewrite <- HTPE. unfold GzCallP.gz_tsys. left. exact G1.
                - apply HTB. rewrite <- HTPE. unfold GzCallP.gz_tsys. right. exact G1.
                - exact (proj2 (HSB a G1)). }
              clear - Ha AT HATOP; lia. }
          assert (MF : DrvAgree.magree psegsUS (fun a => bv_unsigned sp - 64 <= a < bv_unsigned sp) m' m2).
          { apply RBK. intros a Ha. rewrite SPC. split; [apply HAB; lia|].
            apply ABV. clear - Ha HLOD HD; lia. }
          assert (FRM2 : rw_cells psegsUS m2 (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)))
                           [CB 8 j1'; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
          { apply (DrvAgree.rw_cells_magree psegsUS _ m' m2 _ _ MF FRM'). cbn [cells_size csize]. rewrite SPC.
            intros a Ha. clear - Ha; lia. }
          apply (GzLdPreU.gz_load_epi _ m2 F' fc' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                   ra s0 s1 s2 s3 s4 s5 j1' FRM2).
          assert (SPE : Z_to_bv 64 (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) + 64) = sp).
          { rewrite SPC. replace (bv_unsigned sp - 64 + 64) with (bv_unsigned sp) by (clear; lia).
            apply bv_eq. rewrite unsigned_lit by (clear - SPR; lia). reflexivity. }
          rewrite SPE. unfold QPOST. cbv beta iota.
          exists t0e, t1e, t2e, a1e, a2e, a3e, a4e, a5e, a6e, a7e, t3e, t4e, t5e, t6e, F', fc', m2, LBL2.
          split; [reflexivity|].
           
          assert (XEF : forall a, GzOpenS.gz_error_x (bmapS (DState.d_blocks d1) LBL) p g1' a ->
                          GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g a).
          { intros a GX. unfold GzStateP.gzfp.
            destruct GX as [GX | [GX | (bm & HBm & bq & kq & Hbq & Hkq & Haq)]].
            - left. clear - GX; lia.
            - left. clear - GX; lia.
            - destruct Hbq as [Ebq | []]. subst bq.
              unfold g1', X, g1 in HBm. rewrite GzLdErrComU.gz_msg_freed_set_in in HBm.
              change (DState.d_blocks d1) with (DState.d_blocks d) in Hkq.
              destruct (e' =? 11);
                (rewrite ?GzLdErrComU.gz_msg_freed_set_again in HBm;
                 destruct (GzLdErrComU.msg_freed_in g bm HBm) as (sq0 & EMq);
                 right; exists bm, kq; split; [exact (EBl bm (in_owned_msg g bm sq0 EMq))|];
                 split; [| split; [exact Hkq | exact Haq]];
                 intros Es; pose proof HND0 as N0; change (gz_blks g) with (gz_self g :: gz_owned g) in N0;
                 apply (list_relations.list.NoDup_cons_1_1 _ _ N0); rewrite <- Es; apply list_elem_of_In;
                 exact (in_owned_msg g bm sq0 EMq)). }
           
          assert (EINK : gz_in a1r = Some (bi, GzReadM.write_at ii (Z.to_nat (gz_avail_in g)) bytes)).
          { rewrite (GzLdErrComU.gz_error_h_in _ _ _ _ _ _ _ RUNE). unfold g1', X. apply GzLdErrComU.gz_in_set_in. }
          assert (GEX : gz_set_in (Some (bi, GzReadM.write_at ii (Z.to_nat (gz_avail_in g)) bytes))
                          (gz_set_in (gz_in g1) a1r) = a1r).
          { rewrite GzLdErrComU.gz_set_in_set_in, <- EINK, GzLdErrComU.gz_set_in_self. reflexivity. }
          assert (BLK1 : gz_blks g1' = gz_blks g).
          { unfold g1', X, g1.
            destruct (e' =? 11);
              (rewrite (GzLdErrComU.gz_blks_set_in _ bi ii) by (rewrite ?GzLdErrComU.gz_in_set_again; exact Hin);
               rewrite ?GzLdErrComU.gz_blks_set_again; reflexivity). }
          assert (MSG1 : gz_msg g1' = gz_msg g) by (unfold g1', X, g1; destruct (e' =? 11); reflexivity).
          assert (FRE1 : gz_msg_freed g1' = gz_msg_freed g).
          { unfold g1', X, g1. rewrite GzLdErrComU.gz_msg_freed_set_in.
            destruct (e' =? 11); rewrite ?GzLdErrComU.gz_msg_freed_set_again; reflexivity. }
           
          assert (MSGAP : forall bm b0 k0 km, gz_msg_freed g = Some bm -> In b0 (gz_blks g) -> b0 <> bm ->
                    bmapS (DState.d_blocks d) LBL b0 = Some k0 -> bmapS (DState.d_blocks d) LBL bm = Some km ->
                    blk_addr k0 + blk_size k0 <= blk_addr km \/ blk_addr km + blk_size km <= blk_addr k0).
          { intros bm b0 k0 km HBm B0 NE Hk0 Hkm.
            destruct (GzLdErrComU.msg_freed_in g bm HBm) as (sq0 & EMq).
            pose proof (EBl bm (in_owned_msg g bm sq0 EMq)) as BINq.
            destruct (HH2 b0 B0) as (k0' & Hk0' & K0IN). rewrite Hk0 in Hk0'. injection Hk0' as <-.
            destruct (HH2 bm BINq) as (km' & Hkm' & KMIN). rewrite Hkm in Hkm'. injection Hkm' as <-.
            apply (HDISJ st (LB ++ LBL) m k0 km HR K0IN KMIN). intros Eid.
            exact (NE (HH3 b0 bm k0 km B0 BINq Hk0 Hkm Eid)). }
           
          assert (KEEPFP2 : forall a, 0 <= a < 2 ^ 64 -> GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g a ->
                    ~ (blk_addr k <= a < blk_addr k + Z.of_nat (length ii)) -> ~ (p + 76 <= a < p + 80) ->
                    ~ (p + 88 <= a < p + 92) ->
                    m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a)).
          { intros a Ha GF NK1 NP1 NP2. apply MU.
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa. rewrite unsigned_lit by exact Ha.
            assert (GB : GzCallP.gz_in_blks (LB ++ LBL) a).
            { destruct GF as [GS | (b3 & k3 & B3 & _ & Hk3 & Ha3)].
              - exists ks. split; [exact KSIN | clear - GS BS1 BS3; lia].
              - destruct (HH2 b3 B3) as (k3' & Hk3' & K3IN). rewrite Hk3 in Hk3'. injection Hk3' as <-.
                exists k3. split; [exact K3IN | exact Ha3]. }
            assert (GA : a < ATOP).
            { destruct GB as (k4 & K4IN & Ha4). pose proof (HRB st (LB ++ LBL) m k4 HR K4IN) as (_ & _ & K42).
              clear - Ha4 K42; lia. }
            assert (GX : ~ GzCallP.gz_xsys SB sched_fp tp a).
            { destruct GB as (k4 & K4IN & Ha4). exact (HXK k4 a K4IN Ha4). }
            assert (GH : ~ (hv <= a < hv + 4)).
            { intros Hh'. exact (proj1 (HHVA a Hh') GF). }
            unfold GzLdLoopU.WENTRY, GzLdLoopU.WALL.
            cbn [app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. rewrite SPC.
            repeat split.
            - intros Hq5. clear - Hq5 GA HATOP G_lo; lia.
            - exact NP1.
            - intros Hq5. apply GX. right; left. exact Hq5.
            - exact GH.
            - intros Hq5. clear - Hq5 GA HATOP G_lo; lia.
            - intros Hq5. apply GX. left. exact Hq5.
            - intros Hq5. apply NK1. clear - Hq5 HAk Hlen RAV. unfold len in Hq5. lia.
            - intros Hq5. apply GX. right; left. exact Hq5.
            - exact GH.
            - exact NP2. }
          split; [| split; [| split; [| split; [exact I | split; [| split; [| split; [| split; [| split]]]]]]]].
          

          2: {   exact LKE. }
          2: {  
               cbn [fst snd]. rewrite GEX.
               destruct HEAPE as (NDa & INa & IDa). split; [exact NDa|]. split; [| exact IDa].
               intros b0 Hb0. destruct (INa b0 Hb0) as (k0 & Hk0 & K0IN).
               exists k0. split; [exact Hk0 | apply in_or_app; right; exact K0IN]. }
          5: { 

               rewrite GEX. intros b0 B0g B0a.
               destruct (HH2 b0 B0g) as (k0 & Hk0 & K0IN).
               assert (Hk0d1 : bmapS (DState.d_blocks d1) LBL b0 = Some k0) by exact Hk0.
               assert (ELd : ZHooksD.blk_lookup b0 (DState.d_blocks d1) = Some (blk_id k0, blk_size k0))
                 by exact (HBLK _ _ _ _ HL Hk0).
               assert (NMF : gz_msg_freed g1' <> Some b0).
               { intros HBm. rewrite FRE1 in HBm.
                 destruct (GzLdErrComU.msg_freed_in g b0 HBm) as (sq0 & EMq).
                 destruct (gz_error_h_alloc g1' _ _ _ _ _ RUNE) as (alloc & Ea & Fa).
                 rewrite Ea in B0a.
                 destruct (gz_error_m_blks _ _ _ _ _ B0a) as [Bn | Ba].
                 - apply (msg_notin_nomsg g1' b0 sq0); [rewrite BLK1; exact HND0 | rewrite MSG1; exact EMq | exact Bn].
                 - pose proof (Fa b0 Ba) as Eb0.
                   destruct HIDS as (HLT & _).
                   pose proof (GzKeepSeqP.lookup_some_in_k _ _ _ (HBLK _ _ _ _ HL Hk0)) as INF.
                   apply in_map_iff in INF. destruct INF as (x & Ex & Hx).
                   rewrite Forall_forall in HLT. pose proof (HLT x Hx) as LTx. rewrite Ex in LTx.
                   assert (TK : ZHooksS.gs_tick (ZHooksS.gs0 d1) = DState.d_alloc_n d) by reflexivity.
                   rewrite TK in Eb0. rewrite Eb0, Z2N.id in LTx by exact HAN0. lia. }
               pose proof (LKP b0 _ ELd NMF) as ELd0. cbn [snd] in ELd0.
               pose proof (LKE b0 _ k0 ELd ELd0 Hk0d1) as K2IN.
               pose proof (HNODUP _ _ _ RH2) as ND2. rewrite map_app in ND2. apply NoDup_app_remove_l in ND2.
               rewrite Hk0.
               apply (HBKEEP (DState.d_blocks d1) LBL (DState.d_blocks d0) LBL2 b0 k0 HL LR2 ND2 Hk0d1); [| exact K2IN].
               rewrite ELd0. exact (eq_sym ELd). }
          5: {  
               intros a Ha.
               assert (A64 : 0 <= a < 2 ^ 64) by (clear - Ha G_p G_plo G_lo SPR HD; lia).
               assert (CK : DrvAgree.magree psegsUS (fun a => p + 160 <= a < p + 172) m' m2).
               { apply RBK. intros y0 Ha0.
                 split; [apply HB; exists ks; split; [exact KSIN | clear - Ha0 BS1 BS3; lia]|].
                 split; [| exact (HXK ks y0 KSIN ltac:(clear - Ha0 BS1 BS3; lia))].
                 intros GX. destruct GX as [GX | [GX | (bm & HBm & bq & kq & Hbq & Hkq & Haq)]];
                   [clear - GX Ha0; lia | clear - GX Ha0; lia |].
                 destruct Hbq as [Ebq | []]. subst bq. rewrite FRE1 in HBm.
                 change (DState.d_blocks d1) with (DState.d_blocks d) in Hkq.
                 destruct (GzLdErrComU.msg_freed_in g bm HBm) as (sq0 & EMq).
                 assert (BMNS : gz_self g <> bm).
                 { intros Es. pose proof HND0 as N0. change (gz_blks g) with (gz_self g :: gz_owned g) in N0.
                   apply (list_relations.list.NoDup_cons_1_1 _ _ N0). rewrite Es. apply list_elem_of_In.
                   exact (in_owned_msg g bm sq0 EMq). }
                 destruct (MSGAP bm (gz_self g) ks kq HBm SELFIN BMNS Hks Hkq) as [Dq | Dq];
                   clear - Ha0 Haq Dq BS1 BS3; lia. }
               destruct (CK a A64 Ha) as (E2 & _). rewrite E2.
               apply KEEPFP2;
                 [exact A64 | left; clear - Ha; lia | clear - Ha KDS BS1 BS3 Hnk Hlen HSZ; lia
                 | clear - Ha; lia | clear - Ha; lia]. }
          5: {  
               intros bo oo ko Ho1 Hko a Ha.
               assert (BOIN : In bo (gz_blks g)) by exact (EBl bo (in_owned_out g bo oo Ho1)).
               assert (BONS : bo <> gz_self g).
               { intros Eso. pose proof HND0 as N0. change (gz_blks g) with (gz_self g :: gz_owned g) in N0.
                 apply (list_relations.list.NoDup_cons_1_1 _ _ N0). rewrite <- Eso. apply list_elem_of_In.
                 exact (in_owned_out g bo oo Ho1). }
               destruct (HH2 bo BOIN) as (ko' & Hko' & KOIN). rewrite Hko in Hko'. injection Hko' as <-.
               pose proof (HRB st (LB ++ LBL) m ko HR KOIN) as (KO0 & KO1 & KO2).
               assert (DK : blk_addr ko + blk_size ko <= blk_addr k \/ blk_addr k + blk_size k <= blk_addr ko).
               { apply (HDISJ st (LB ++ LBL) m ko k HR KOIN KIN). intros Eid.
                 apply (in_out_ne g bi ii bo oo HND0 Hin Ho1). symmetry. exact (HH3 bo bi ko k BOIN BIIN Hko Hk Eid). }
               assert (DS : blk_addr ko + blk_size ko <= blk_addr ks \/ blk_addr ks + blk_size ks <= blk_addr ko).
               { apply (HDISJ st (LB ++ LBL) m ko ks HR KOIN KSIN). intros Eid. apply BONS.
                 exact (HH3 bo (gz_self g) ko ks BOIN SELFIN Hko Hks Eid). }
               assert (A64 : 0 <= a < 2 ^ 64) by (clear - Ha KO0 KO2 HATOP HLOD SPR HD; lia).
               assert (CK : DrvAgree.magree psegsUS (fun a => blk_addr ko <= a < blk_addr ko + blk_size ko) m' m2).
               { apply RBK. intros y0 Ha0.
                 split; [apply HB; exists ko; split; [exact KOIN | exact Ha0]|].
                 split; [| exact (HXK ko y0 KOIN Ha0)].
                 intros GX. destruct GX as [GX | [GX | (bm & HBm & bq & kq & Hbq & Hkq & Haq)]];
                   [clear - GX Ha0 DS BS1 BS3; lia | clear - GX Ha0 DS BS1 BS3; lia |].
                 destruct Hbq as [Ebq | []]. subst bq. rewrite FRE1 in HBm.
                 change (DState.d_blocks d1) with (DState.d_blocks d) in Hkq.
                 destruct (GzLdErrComU.msg_freed_in g bm HBm) as (sq0 & EMq).
                 assert (BONM : bo <> bm) by exact (out_msg_ne g bi ii bo oo bm sq0 HND0 Hin Ho1 EMq).
                 destruct (MSGAP bm bo ko kq HBm BOIN BONM Hko Hkq) as [Dq | Dq]; clear - Ha0 Haq Dq; lia. }
               destruct (CK a A64 Ha) as (E2 & _). rewrite E2.
               apply KEEPFP2.
               - exact A64.
               - right. exists bo, ko. split; [exact BOIN|]. split; [exact BONS|]. split; [exact Hko | exact Ha].
               - clear - Ha DK Hnk Hlen HSZ; lia.
               - clear - Ha DS BS1 BS3; lia.
               - clear - Ha DS BS1 BS3; lia. }
          --  
             pose proof (GzLdCallPostU.call_post_stores RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                           rclientS HC HA HB HAB HM HRX HRB HSF HSB HSD HSAT HTB D GzReadP.GZAVAIL_TICKS_S m st d LB LBL ra
                           sp tp fc lo B (fun a => GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ (hv <= a < hv + 4))
                           m' s' e' ltac:(clear - HD; lia) HCPRE WM MI' STKR SC' EC' UCH) as CP1.
             unfold GzCallP.gz_call_post, GzCallP.gz_dpost in CP1.
             destruct CP1 as ((_ & _ & _ & _ & _ & RP1 & _) & _).
             assert (STKF : stk psegsUS m2 lo (bv_unsigned sp)).
             { rewrite SPC in STK2, FRM2.
               pose proof (Frame.stk_release psegsUS m2 lo _ _ STK2 FRM2 ltac:(clear - G_lo; lia)) as S1.
               cbn [cells_size csize] in S1. replace (bv_unsigned sp - 64 + Z.of_nat (8 + 8 + 8 + 8 + 8 + 8 + 8 + 8))
                 with (bv_unsigned sp) in S1 by (clear; lia). exact S1. }
             unfold GzCallP.gz_call_post, GzCallP.gz_dpost.
             split; [| exact XP2].
             split; [exact MI2|]. split; [exact STKF|]. split; [exact AUX2|]. split; [exact RH2|]. split; [exact LR2|].
             split.
             { apply (HRT (LB ++ LBL) (bv_unsigned sp) _ m m' m2 RP1).
               apply (HRW (LB ++ LBL) (LB ++ LBL) _ (bv_unsigned sp) _ _ m' m2 RPE);
                 [rewrite SPC; clear; lia | intros b0 H0; exact H0 |].
               intros a [GX | GS]; [left; left; exact (XEF a GX) | right; exact GS]. }
             split; [exact SC2|]. split; [exact EC2|]. split; [exact SCH2|].
             intros k0 K0IN. destruct (BL2 k0 K0IN) as [I2 | AX]; [left; exact I2|].
             right. intros a Ha. left. exact (XEF a (AX a Ha)).
          --  
             assert (EIN : gz_in a1r = Some (bi, GzReadM.write_at ii (Z.to_nat (gz_avail_in g)) bytes)).
             { rewrite (GzLdErrComU.gz_error_h_in _ _ _ _ _ _ _ RUNE). unfold g1', X. apply GzLdErrComU.gz_in_set_in. }
             rewrite GzLdErrComU.gz_set_in_set_in, <- EIN, GzLdErrComU.gz_set_in_self. exact REPE.
          -- 

             assert (Hk1 : bmapS (DState.d_blocks d1) LBL bi = Some k) by exact Hk.
             assert (ELd1 : ZHooksD.blk_lookup bi (DState.d_blocks d1) = Some (blk_id k, blk_size k))
               by exact (HBLK _ _ _ _ HL Hk).
             assert (NMF : gz_msg_freed g1' <> Some bi).
             { intros HBm. unfold g1', X, g1 in HBm. rewrite GzLdErrComU.gz_msg_freed_set_in in HBm.
               destruct (e' =? 11);
                 (rewrite ?GzLdErrComU.gz_msg_freed_set_again in HBm;
                  destruct (GzLdErrComU.msg_freed_in g bi HBm) as (sq0 & EMq);
                  exact (in_msg_ne g bi ii bi sq0 HND0 Hin EMq eq_refl)). }
             pose proof (LKP bi _ ELd1 NMF) as ELd0. cbn [snd] in ELd0.
             pose proof (LKE bi _ k ELd1 ELd0 Hk1) as K2IN.
             pose proof (HNODUP _ _ _ RH2) as ND2. rewrite map_app in ND2. apply NoDup_app_remove_l in ND2.
             assert (BM2 : bmapS (DState.d_blocks d0) LBL2 bi = Some k).
             { apply (HBKEEP (DState.d_blocks d1) LBL (DState.d_blocks d0) LBL2 bi k HL LR2 ND2 Hk1); [| exact K2IN].
               rewrite ELd0. exact (eq_sym ELd1). }
             assert (IBK : forall a, blk_addr k <= a < blk_addr k + blk_size k ->
                       rclientS (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64))) a
                       /\ ~ GzOpenS.gz_error_x (bmapS (DState.d_blocks d1) LBL) p g1' a
                       /\ ~ GzCallP.gz_xsys SB sched_fp tp a).
             { intros a Ha. split; [apply HB; exists k; split; [exact KIN | exact Ha]|].
               split; [| exact (HXK k a KIN Ha)].
               intros GX. destruct GX as [GX | [GX | (bm & HBm & bq & kq & Hbq & Hkq & Haq)]].
               - clear - GX Ha KDS BS1 BS3; lia.
               - clear - GX Ha KDS BS1 BS3; lia.
               - destruct Hbq as [Ebq | []]. subst bq.
                 unfold g1', X, g1 in HBm. rewrite GzLdErrComU.gz_msg_freed_set_in in HBm.
                 change (DState.d_blocks d1) with (DState.d_blocks d) in Hkq.
                 destruct (e' =? 11);
                   (rewrite ?GzLdErrComU.gz_msg_freed_set_again in HBm;
                    destruct (GzLdErrComU.msg_freed_in g bm HBm) as (sq0 & EMq);
                    pose proof (EBl bm (in_owned_msg g bm sq0 EMq)) as BINq;
                    destruct (HH2 bm BINq) as (kq2 & Hkq2 & Kq2IN);
                    rewrite Hkq2 in Hkq; injection Hkq as <-;
                    pose proof (in_msg_ne g bi ii bm sq0 HND0 Hin EMq) as NEb;
                    destruct (HDISJ st (LB ++ LBL) m k kq2 HR KIN Kq2IN
                                (fun Eid => NEb (HH3 bi bm k kq2 BIIN BINq Hk Hkq2 Eid))) as [Dq | Dq];
                    clear - Ha Haq Dq; lia). }
             exists k. split; [exact BM2|]. split.
             ++ apply (DrvAgree.rw_cells_magree psegsUS _ m' m2 _ _
                         (RBK (fun a => blk_addr k <= a < blk_addr k + blk_size k) IBK) PRE').
                cbn [cells_size csize]. rewrite ?Nat.add_0_r, Z2Nat.id by exact AI.
                intros a Ha. clear - Ha PEND; lia.
             ++ apply (DrvAgree.rw_cells_magree psegsUS _ m' m2 _ _
                         (RBK (fun a => blk_addr k <= a < blk_addr k + blk_size k) IBK) BY2).
                cbn [cells_size csize]. rewrite ?Nat.add_0_r.
                intros a Ha. clear - Ha LEN' BK3 HAk AI; lia.
          --  
             assert (HV2 : rw_cells psegsUS m' hv [C4 (GzReadP.wz (Z.of_nat (length bytes)))]).
             { apply (GzLdCU.hv_cell_swrap m' hv); [clear - LEN' G_len; lia | exact HVC']. }
             assert (IHV : forall a, hv <= a < hv + 4 ->
                       rclientS (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64))) a
                       /\ ~ GzOpenS.gz_error_x (bmapS (DState.d_blocks d1) LBL) p g1' a
                       /\ ~ GzCallP.gz_xsys SB sched_fp tp a).
             { intros a Ha. split.
               - apply (HM (LB ++ LBL) (LB ++ LBL) (bv_unsigned sp));
                   [exact (HWc a Ha) | rewrite SPC; clear; lia | intros Hq; exact Hq].
               - split; [intros GX; exact (proj1 (HHVA a Ha) (XEF a GX)) | exact (proj1 (proj2 (HHVA a Ha)))]. }
             apply (DrvAgree.rw_cells_magree psegsUS _ m' m2 _ _ (RBK (fun a => hv <= a < hv + 4) IHV) HV2).
             cbn [cells_size csize]. intros a Ha. clear - Ha; lia.
  Qed.

   
  Lemma gz_load_in_B2_proofSU : GzReadSUW.gz_load_in_B2_stmtSU RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                   prelro0S rclientS bmapS gz_defrep gz_infrep D.
  Proof.
    unfold GzReadSUW.gz_load_in_B2_stmtSU, GzReadP.rdo_contractB.
    intros p g A1 A2 A3 bi ii hv Hin Hlen HA2 HX2 HA3 d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6
      a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo B Hargs Hpre Hrep Hheap Hhpre Hxpre HW HWc.
    pose proof (gz_load_in_B2K_proofSU p g A1 A2 A3 bi ii hv Hin Hlen HA2 HX2 HA3 d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1
                  a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo B Hargs Hpre Hrep Hheap Hhpre
                  I Hxpre HW HWc) as K.
    eapply implM_mono; [exact K|].
    intros [res d'] st' ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                             & m' & LBL' & E & P & _ & _ & _ & Q).
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F', fc', m', LBL'.
    split; [exact E|]. split; [exact P|].
    destruct res as [[r0 bytes] g1]. cbv beta iota in Q |- *.
    destruct Q as (Q1 & Q2 & Q3 & _). exact (conj Q1 (conj Q2 Q3)).
  Qed.
End GzLoadPf.
