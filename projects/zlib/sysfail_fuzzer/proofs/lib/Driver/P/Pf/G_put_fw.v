(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzReadM GzPut_m GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS GzRunFacts GzErrorRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP AddrPS GzPutStmtPS GzDpostSeqP GzOpenS ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzFwriteWalkP G_put_jal G_gzrep_fields G_put_nr G_put_call G_put_post.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.
#[local] Ltac zs_idioms ::=
  match goal with
  | |- context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) by (first [lia | zrange_nonneg])
  end.
#[local] Ltac zs_idioms_in H ::=
  match type of H with
  | context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) in H by (first [lia | zrange_nonneg])
  end.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
Local Notation wz z := (Z_to_bv 64 z).

About G_put_call.pre_push.
About G_put_call.call_err0.
About G_put_post.above_magree.
About G_put_post.blk_magree.
About G_put_post.whinv_keep.
About GzDpostSeqP.gz_call_post_seq.
About GzOpenS.gz_error_x.

Lemma fw_z_len0 : forall (g : gzst) (buf : Z) (src : list Z) (size nitems : Z) (d : DS) (st : PState)
    (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  GzPut_m.gz_guard_w g = true -> size * nitems = 0 ->
  implM DPSImg.psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
    (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g Z_OK None) (fun a => ZIface.sret (0, a))) d) st Q ms ->
  implM DPSImg.psegsS (GzPutStmtPS.gzfwrite_z g buf src size nitems d) st Q ms.
Proof.
  intros g buf src size nitems d st Q ms HG LZ H.
  unfold GzPutStmtPS.gzfwrite_z, GzPut_m.gzfwrite_m. rewrite HG. rewrite LZ.
  destruct (size =? 0); exact H.
Qed.

Section PutFw.
  Context {rc : runConstT}.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable str_out : Z -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable GZERROR_STACK_S : Z.
  Hypothesis HERRD : @GzOpenS.gz_error_spec_s_stmtD rc DPSImg.psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep
    sched_fp rauxv_okS str_out RATPS prelro0S rclientS AddrPS.f_gz_error bmapS gz_defrep gz_infrep GZERROR_STACK_S.
  Hypothesis GE0 : 0 <= GZERROR_STACK_S.
  Hypothesis L1 : GzCallP.GZ_RHEAP_FRAME DPSImg.psegsS RHEAP.
  Hypothesis L2 : GzCallP.GZ_RHEAP_BELOW RHEAP.
  Hypothesis L3 : GzCallP.GZ_RPRES_STK DPSImg.psegsS rpresS.
  Hypothesis L4 : GzCallP.GZ_RAUXV_FRAME DPSImg.psegsS rauxv_okS.
  Hypothesis L5 : GzCallP.GZ_SCHED_FRAME DPSImg.psegsS sched_rep sched_fp.
  Hypothesis L6 : GzCallP.GZ_SCHED_BELOW sched_fp.
  Hypothesis PRF : GzCallP.GZ_PRELRO_FRAME DPSImg.psegsS prelro0S.
  Hypothesis TLSB : @GzDpostSeqP.GZ_TLS_BELOW rc RATPS.
  Hypothesis TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis WEAK : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis HAX : GzCallP.GZ_HEAP_APART_XSYS AddrPS.d_fabsent RHEAP sched_fp RATPS.
  Hypothesis RBLK : GzCallP.GZ_RPRES_BLK DPSImg.psegsS rpresS.
  Hypothesis RCL : GzCallP.GZ_RPRES_CLIENT DPSImg.psegsS rpresS rclientS.
  Hypothesis RCA : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis FDH : GzStateP.GZ_DEFREP_HEAP_FRAME DPSImg.psegsS gz_defrep.
  Hypothesis FIH : GzStateP.GZ_INFREP_HEAP_FRAME DPSImg.psegsS gz_infrep.

  Lemma rep_agree : forall m m' L L' p g,
    gzrep DPSImg.psegsS gz_defrep gz_infrep m L p g -> Frame.wmono DPSImg.psegsS m m' ->
    (forall b, In b (gz_blks g) -> L' b = L b) ->
    (forall a, gzfp L p g a -> m' (wa a) = m (wa a)) ->
    gzrep DPSImg.psegsS gz_defrep gz_infrep m' L' p g.
  Proof. intros m m' L L' p g H WM HL HK. eapply GzStateP.gzrep_agree; eassumption. Qed.

  Lemma fp_below : forall st LBs m L p g LBL,
    RHEAP st LBs m -> incl LBL LBs ->
    gzrep DPSImg.psegsS gz_defrep gz_infrep m L p g -> gz_in_heap L g LBL ->
    forall a, gzfp L p g a -> 0 <= a < ATOP.
  Proof.
    intros st LBs m L p g LBL HR HI Hrep (_ & HIN & _) a Ha.
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                      (k & Lk & Ak & Sk) & _).
    destruct Ha as [Ha | (b & k' & Hb & _ & Lk' & Hk')].
    - destruct (HIN (gz_self g)) as (k2 & Lk2 & Ik2).
      { unfold gz_blks. cbn. left. reflexivity. }
      rewrite Lk in Lk2. injection Lk2 as <-.
      destruct (L2 st LBs m k HR (HI _ Ik2)) as (B0 & B1 & B2). lia.
    - destruct (HIN b Hb) as (k2 & Lk2 & Ik2). rewrite Lk' in Lk2. injection Lk2 as <-.
      destruct (L2 st LBs m k' HR (HI _ Ik2)) as (B0 & B1 & B2). lia.
  Qed.

  Lemma fp_kept : forall (m m' : mem) L p g lo q SP,
    Frame.munch [(q, SP)] m m' -> ATOP <= lo -> lo <= q -> q <= SP -> SP <= 2^64 ->
    (forall a, gzfp L p g a -> 0 <= a < ATOP) ->
    forall a, gzfp L p g a -> m' (wa a) = m (wa a).
  Proof.
    intros m m' L p g lo q SP MU HA HL HQ HS HB a Ha. pose proof (HB a Ha) as Hr.
    apply MU. cbn [Frame.outside]. rewrite wa_unsigned by lia. split; [lia | exact I].
  Qed.

  Lemma msg_freed_owned : forall g b, gz_msg_freed g = Some b -> In b (gz_owned g).
  Proof.
    intros g b FB. unfold gz_msg_freed in FB. unfold gz_owned, gz_blks. cbn [tl].
    destruct (gz_msg g) eqn:GM; try discriminate FB.
    destruct (gz_err g =? Z_MEM_ERROR); [discriminate FB | injection FB as <-].
    apply in_cons. rewrite !in_app_iff. right. right. left. apply in_eq.
  Qed.

  Theorem gzfwrite_len0 : forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                                    : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
      (buf size nitems : Z) (src : list Z) (D TICKS lo B SP : Z),
    0 <= SP < 2^64 -> 48 + GZERROR_STACK_S <= D -> GzOpenS.GZERROR_TICKS <= TICKS ->
    GzPut_m.gz_guard_w g = true ->
    bv_unsigned a3 = p -> 0 < p -> bv_unsigned a0 = buf -> bv_unsigned a1 = size -> bv_unsigned a2 = nitems ->
    size * nitems = 0 ->
    gzrep DPSImg.psegsS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
    gz_in_heap (bmapS (DState.d_blocks d) LBL) g LBL ->
    (gz_mode g = GZ_WRITE -> gz_have g = 0 /\ GzCallP.gz_whinv DPSImg.psegsS m (bmapS (DState.d_blocks d) LBL) p g) ->
    @GzCallP.gz_call_pre rc DPSImg.psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D TICKS m st d
      LB LBL ra (wz SP) tp fc lo B ->
    implM DPSImg.psegsS (GzPutStmtPS.gzfwrite_z g buf src size nitems d) st
      (GzPutStmtPS.gzput_post RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep gz_infrep
         ra (wz SP) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL lo p B g m)
      (MS (mkR ra (wz SP) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrPS.f_gzfwrite) fc None m (seg_rom DPSImg.psegsS)).
  Proof.
    intros until SP. intros SPR DGE TKG HG Ha3 P0 Ha0 Ha1 Ha2 LZ Hrep Hheap Hw Hpre.
    assert (A3 : a3 = wz p) by (rewrite <- Ha3; symmetry; apply Z_to_bv_bv_unsigned).
    assert (A0 : a0 = wz buf) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    assert (A1 : a1 = wz size) by (rewrite <- Ha1; symmetry; apply Z_to_bv_bv_unsigned).
    assert (A2 : a2 = wz nitems) by (rewrite <- Ha2; symmetry; apply Z_to_bv_bv_unsigned).
    pose proof (zr_word a1) as R1. pose proof (zr_word a2) as R2. unfold inr64 in R1, R2.
    rewrite Ha1 in R1. rewrite Ha2 in R2. subst a0 a1 a2 a3.
    pose proof HG as HG0.
    unfold GzPut_m.gz_guard_w in HG. apply andb_prop in HG. destruct HG as (HM & HEA). apply Z.eqb_eq in HM.
    assert (ATOP0 : 0 <= ATOP) by (pose proof (@ATOP_lo rc) as A0; lia).
    assert (USP : bv_unsigned (wz SP) = SP) by (apply unsigned_lit; lia).
    pose proof Hpre as Hpre0.
    destruct Hpre as (Hdpre & Hxpre).
    pose proof Hdpre as Hdpre0.
    destruct Hdpre as (HR & _ & _ & _ & _ & (_ & HSTK & HLO & HMI & HSYS & _) & (_ & HEW & _) & _ & HATOP & _).
    destruct Hxpre as (HTP & _).
    rewrite USP in HSTK, HLO, HSYS, HEW.
    assert (U48 : bv_unsigned (wz (SP + -48)) = SP + -48) by (apply unsigned_lit; lia).
    pose proof (G_put_nr.gzrep_bounds _ _ _ _ _ _ Hrep) as (P0' & PB).
    destruct (G_gzrep_fields.gzrep_wfields gz_defrep gz_infrep _ _ _ _ Hrep) as (CM & CS & CA & CK & CE & CI & CP & RG).
    unfold gz_ranges, gz_s32 in RG.
    set (L := bmapS (DState.d_blocks d) LBL) in *.
    pose proof Hrep as Hrep1.
    destruct Hrep1 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                       HBI & _ & _ & _ & _ & _ & _ & _ & _ & _ & HAP).
    pose proof Hheap as Hheap1. destruct Hheap1 as (_ & HIN & _).
    assert (FPB : forall x, gzfp L p g x -> 0 <= x < ATOP)
      by (apply (fp_below st (LB ++ LBL) m L p g LBL HR (incl_appr LB (incl_refl LBL)) Hrep Hheap)).
    assert (PAT : p + 248 <= ATOP) by (pose proof (FPB (p + 247) ltac:(left; lia)); lia).
    destruct (Hw HM) as (HH & HWI).
    pose proof (proj1 HWI) as HWOK.
    assert (XINC : forall a, GzOpenS.gz_error_x L p g a -> gzfp L p g a).
    { intros a [Ha | [Ha | (b & FB & (b' & k' & Ib & Lk & Rk))]]; [left; lia | left; lia |].
      right. destruct Ib as [<- | []].
      pose proof (msg_freed_owned g b FB) as OW.
      exists b, k'. split; [apply in_cons; exact OW |]. split; [| split; [exact Lk | exact Rk]].
      eapply GzStateP.owned_not_self; [exact HAP | exact HBI | exact OW]. }
    assert (E5 : (0 <=? GzFwriteWalkP.FW_5c) && (GzFwriteWalkP.FW_5c <? 2^64) && (GzFwriteWalkP.FW_5c mod 2 =? 0) = true)
      by (vm_compute; reflexivity).
    apply andb_prop in E5. destruct E5 as (E5 & E5c). apply andb_prop in E5. destruct E5 as (E5a & E5b).
    apply Z.leb_le in E5a. apply Z.ltb_lt in E5b. apply Z.eqb_eq in E5c.
    assert (E5r : 0 <= GzFwriteWalkP.FW_5c < 2^64) by (split; assumption).
    apply fw_z_len0; [exact HG0 | exact LZ |].
    eapply implM_evt; [| intros ms' Hms; exact Hms].
    match goal with |- evt _ ?P _ =>
      assert (K24 : forall x14 x15 : word,
        evt DPSImg.psegsS P
          (MS (mkR ra (wz SP) gp tp t0 t1 t2 s0 s1 (wz buf) (wz size) (wz nitems) (wz p) x14 x15 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                   s10 s11 t3 t4 t5 t6)
              F (wz GzFwriteWalkP.FW_24) fc None m (seg_rom DPSImg.psegsS)))
    end.
    { intros x14 x15.
      apply (GzFwriteWalkP.fw_pro _ p buf size nitems SP lo); [exact HMI | exact HSTK | lia |].
      intros m1 j MU1 WM1 MI1 ST1 FR1.
      apply G_put_jal.fw_jal58. apply evt_done. cbv beta.
      assert (KEEP1 : forall x, gzfp L p g x -> m1 (wa x) = m (wa x))
        by (apply (fp_kept m m1 L p g lo (SP + -48) SP MU1 HATOP ltac:(lia) ltac:(lia) ltac:(lia) FPB)).
      eapply (G_put_call.call_err0 RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS
                gz_defrep gz_infrep GZERROR_STACK_S HERRD (Z * gzst) (fun a (_ : GH) => ZIface.sret (0, a)) 0 0
                (gz_blks (gz_error_m g Z_OK None None)) (fun _ _ => True)).
      - lia.
      - exact (proj1 (proj2 HWOK)).
      - exact (proj2 (proj2 (proj2 HWOK))).
      - exact (rep_agree m m1 L L p g Hrep WM1 (fun _ _ => eq_refl) KEEP1).
      - exact Hheap.
      - eapply (GzDpostSeqP.gz_call_pre_push DPSImg.psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep sched_fp rauxv_okS
                  RATPS prelro0S L1 L4 L5 L6 PRF TLSB D TICKS GZERROR_STACK_S GzOpenS.GZERROR_TICKS m m1 st d LB LBL ra
                  (wz GzFwriteWalkP.FW_5c) (wz SP) tp fc (SP + -48) lo B Hpre0).
        all: rewrite ?USP.
        all: try exact GE0; try exact TKG; try exact MU1; try exact WM1; try exact MI1; try exact ST1.
        all: try lia.
        all: rewrite unsigned_lit by exact E5r; exact E5c.
      - cbv beta. apply GzRunFacts.gz_runL_ret; [lia | lia | exact I].
      - cbv beta. apply GzRunFacts.gz_lfr_ret.
      -
        intros d1 st1 ms1 F1 fc1 _ HP.
        rename F into F0, fc into fc0. rename F1 into F, fc1 into fc. cbv beta.
        destruct HP as (HP & _).
        destruct HP as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & LBL1
                        & EMS & HCP & HBK1 & HLK1 & HREP1 & HHEAP1).
        subst ms1.
        apply G_put_nr.put_nr_implM with (r := (0, gz_error_m g Z_OK None None)); [reflexivity |].
        rewrite (MState.ret_pc_even GzFwriteWalkP.FW_5c E5r E5c).
        pose proof HCP as HCP0.
        destruct HCP as ((MI2 & STK2 & _ & _ & _ & RP2 & _ & _ & _) & _).
        rewrite U48 in STK2.
        assert (NXF : forall a, SP + -48 <= a < SP ->
                  ~ (GzOpenS.gz_error_x L p g a \/ GzCallP.gz_xsys AddrPS.d_fabsent sched_fp tp a)).
        { intros a Ha [X1 | X2].
          - pose proof (FPB a (XINC a X1)). lia.
          - unfold GzCallP.gz_xsys in X2. destruct X2 as [X2 | [X2 | X2]].
            + destruct HSYS; lia.
            + destruct HEW; lia.
            + pose proof (L6 a X2). lia. }
        assert (KF : magree DPSImg.psegsS (fun a => SP + -48 <= a < SP) m1 m2).
        { eapply (G_put_post.above_magree rpresS rclientS RCL RCA); [exact RP2 |].
          intros a Ha. split; [rewrite U48; lia | exact (NXF a Ha)]. }
        assert (FR2 : rw_cells DPSImg.psegsS m2 (SP + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
        { eapply rw_cells_magree; [exact KF | exact FR1 |]. intros a Ha. cbn [cells_size csize] in Ha. cbv beta. lia. }
        assert (NXC : forall a, (p + 48 <= a < p + 56 \/ p + 136 <= a < p + 144) ->
                  GzCallP.gz_in_blks (LB ++ LBL) a
                  /\ ~ (GzOpenS.gz_error_x L p g a \/ GzCallP.gz_xsys AddrPS.d_fabsent sched_fp tp a)).
        { intros a Ha.
          assert (IB : GzCallP.gz_in_blks (LB ++ LBL) a).
          { destruct HBI as (k0 & Lk0 & Ak0 & Sk0).
            destruct (HIN (gz_self g)) as (k & Lk & Ik).
            { unfold gz_blks. cbn. left. reflexivity. }
            rewrite Lk0 in Lk. injection Lk as <-.
            exists k0. split; [apply in_or_app; right; exact Ik | lia]. }
          split; [exact IB |]. intros [X1 | X2].
          - destruct X1 as [X1 | [X1 | (b & FB & (b' & k' & Ib & Lk & Rk))]]; [lia | lia |].
            destruct Ib as [<- | []]. pose proof (HAP b k' (msg_freed_owned g b FB) Lk). lia.
          - rewrite HTP in X2. exact (HAX st (LB ++ LBL) m a HR IB X2). }
        assert (KP1 : magree DPSImg.psegsS (fun a => p + 48 <= a < p + 56 \/ p + 136 <= a < p + 144) m m1).
        { intros a Ha Pa. apply (magree_of_munch DPSImg.psegsS _ _ _ MU1 WM1 a Ha). cbn [Frame.outside].
          split; [lia | exact I]. }
        assert (KP2 : magree DPSImg.psegsS (fun a => p + 48 <= a < p + 56 \/ p + 136 <= a < p + 144) m1 m2).
        { eapply (G_put_post.blk_magree rpresS RBLK); [exact RP2 |]. intros a Pa. exact (NXC a Pa). }
        pose proof (magree_trans DPSImg.psegsS _ m m1 m2 KP1 KP2) as KP.
        match goal with |- evt _ ?Q _ =>
          assert (Kb8 : forall a1'' a2'' : word,
            evt DPSImg.psegsS Q
              (MS (mkR (wz GzFwriteWalkP.FW_5c) (wz (SP + -48)) gp tp t0' t1' t2' (wz p) (wz buf) (wz 0) a1'' a2'' a3' a4'
                       a5' a6' a7' (wz size) (wz nitems) s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                  F (wz GzFwriteWalkP.FW_b8) fc None m2 (seg_rom DPSImg.psegsS)))
        end.
        { intros a1'' a2''.
          apply (GzFwriteWalkP.fw_epi _ SP lo j ra s0 s1 s2 s3 m2); [exact MI2 | exact STK2 | lia | exact FR2 |].
          intros ST3. apply evt_done. unfold GzPutStmtPS.gzput_post. cbv beta iota.
          exists t0', t1', t2', a1'', a2'', a3', a4', a5', a6', a7', t3', t4', t5', t6', F, fc, m2, LBL1.
          split; [reflexivity |].
          split.
          { eapply (GzDpostSeqP.gz_call_post_seq _ _ _ _ _ _ _ _ L1 L2 L3 L4 L5 L6 TRANS WEAK D m st d LB LBL (wz SP)
                      (wz (SP + -48)) tp lo B m1 m2 m2).
            - exact Hdpre0.
            - rewrite USP, U48. lia.
            - rewrite USP, U48. exact MU1.
            - exact WM1.
            - exact HCP0.
            - rewrite USP, U48. apply munch_refl.
            - apply wmono_refl.
            - exact MI2.
            - rewrite USP, U48. exact (proj2 (Frame.stk_split DPSImg.psegsS m2 lo (SP + -48) SP ST3 ltac:(lia))).
            - exact XINC. }
          split; [exact HLK1 |].
          split; [exact HREP1 |].
          split; [exact HHEAP1 |].
          split.
          - intros _. split; [exact HH |].
            apply (G_put_post.whinv_keep gz_defrep gz_infrep m m2 L _ p g _ HWI Hrep HREP1 eq_refl eq_refl eq_refl).
            + apply GzErrorRun.gz_error_m_wokw. exact HWOK.
            + exact KP.
          - intros HRd. exfalso. change (gz_mode g = GZ_READ) in HRd. rewrite HM in HRd.
            unfold GZ_WRITE, GZ_READ in HRd. discriminate HRd. }
        destruct (Z.eq_dec size 0) as [S0 | SN].
        + subst size. apply (GzFwriteWalkP.fw_chk0 _ p buf nitems).
          apply (GzFwriteWalkP.fw_len0 _ p buf 0 nitems); [lia | lia | lia | apply Kb8].
        + apply (GzFwriteWalkP.fw_chkN _ p buf size nitems); [lia | lia | rewrite LZ; lia |].
          apply (GzFwriteWalkP.fw_len0 _ p buf size nitems); [lia | lia | exact LZ | apply Kb8]. }
    destruct (Z.eq_dec (gz_err g) 0) as [E0 | EN].
    - rewrite HM in CM. unfold GZ_WRITE in CM. rewrite E0 in CE.
      apply (GzFwriteWalkP.fw_pass0 _ p); [exact P0 | exact PB | exact CM | exact CE | apply K24].
    - apply orb_prop in HEA. destruct HEA as [HE0 | HA0].
      { apply Z.eqb_eq in HE0. unfold Z_OK in HE0. contradiction. }
      apply negb_true_iff, Z.eqb_neq in HA0.
      rewrite HM in CM. unfold GZ_WRITE in CM.
      apply (GzFwriteWalkP.fw_pass1 _ p (gz_err g) (gz_again g)); try assumption; try lia. apply K24.
  Qed.
End PutFw.
