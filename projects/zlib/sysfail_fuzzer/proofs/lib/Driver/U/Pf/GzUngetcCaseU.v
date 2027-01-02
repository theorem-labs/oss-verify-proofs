(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel
  GzRdOpsM GzReadRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP TrampSysStmt SysCellsP GzDpostSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg DUSImgFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzErrorNullU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdSFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRdOpsP GzRclientLaws GzDpostNarrowP GzLoopAccP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzWalkKitP GzUngetcInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzUngetcRepU GzUngetcWalkU GzUngetcSlideU GzAvailPfU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

#[local] Abbreviation SB := AddrUS.d_fabsent.

Section CaseGU.
  Context {rc : runConstT}.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable GZUNGETC_DEPTH_SU : Z.
  Hypothesis HD32 : 32 <= GZUNGETC_DEPTH_SU.
  Hypothesis GZ_RHEAP_FRAME : @GzCallP.GZ_RHEAP_FRAME rc DUSImg.psegsUS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RPRES_STK : @GzCallP.GZ_RPRES_STK rc DUSImg.psegsUS rpresS.
  Hypothesis GZ_RAUXV_FRAME : @GzCallP.GZ_RAUXV_FRAME rc DUSImg.psegsUS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME DUSImg.psegsUS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME DUSImg.psegsUS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME DUSImg.psegsUS gz_infrep.
  Hypothesis BMAPIN : GzCallP.BMAP_IN bmapS.
  Hypothesis GZ_PRELRO_FRAME : @GzCallP.GZ_PRELRO_FRAME rc DUSImg.psegsUS prelro0S.
  Hypothesis TLSB0 : @GzCallP.GZ_TLS_BELOW rc RATPS.
  Hypothesis GZ_RHEAP_HSTORE : @GzCallP.GZ_RHEAP_HSTORE rc DUSImg.psegsUS RHEAP.
  Hypothesis GZ_RPRES_X : @GzCallP.GZ_RPRES_X rc DUSImg.psegsUS rpresS.
  Hypothesis GZ_RAUXV_HSTORE : @GzCallP.GZ_RAUXV_HSTORE rc DUSImg.psegsUS RHEAP rauxv_okS.
  Hypothesis GZ_HEAP_APART_XSYS : GzCallP.GZ_HEAP_APART_XSYS SB RHEAP sched_fp RATPS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis GZ_RHEAP_DISJ : GzCallP.GZ_RHEAP_DISJ RHEAP.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Hypothesis GZ_RPRES_NONCLIENT : GzRclientLaws.GZ_RPRES_NONCLIENT rpresS rclientS.
  Hypothesis GZ_RCLIENT_HEAP : GzRclientLaws.GZ_RCLIENT_HEAP RHEAP rclientS.
   
  Hypothesis GZ_RHEAP_POS : GzCallP.GZ_RHEAP_POS RHEAP.

   
  Definition ug_post (p : Z) (g : gzst) (d : DS) (LB LBL : list block) (m : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo B : Z)
      : (Z * gzst) * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => let '(res, d') := r in
      exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32)
             (m' : mem) (LBL' : list block),
        ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (GzReadP.wz (fst res)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6
                      s7 s8 s9 s10 s11 t3' t4' t5' t6')
                 F' (ret_pc ra) fc' None m' (seg_rom DUSImg.psegsUS)
        /\ GzCallP.gz_call_post DUSImg.psegsUS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL
             (fun a => gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ GzReadP.no_buf a) lo m st' d' m' LBL' fc' B
        /\ GzCallP.gz_lkeep bmapS d d' LBL LBL'
        /\ (GzRdOpsP.rdo_hpostWRK DUSImg.psegsUS gz_defrep gz_infrep snd p res m (bmapS (DState.d_blocks d) LBL) m'
              (bmapS (DState.d_blocks d') LBL')
            /\ (gz_size (snd res) = 0 -> gz_how (snd res) = LOOK /\ gz_again (snd res) = 0)).

   
  Lemma ug_frame_post : forall (D TICKS : Z) (m m' : mem) (st : PState) (d : DS) (LB LBL : list block) (ra tp : word)
      (fc : bv 32) (lo B q p v : Z) (g : gzst),
    0 <= q < 2^64 -> 32 <= D ->
    @GzCallP.gz_call_pre rc DUSImg.psegsUS SB RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D TICKS m st d LB LBL
      ra (Z_to_bv 64 q) tp fc lo B ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
    gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    GzReadM.gz_rhinv g -> GzReadRun.gz_rdW g -> (gz_how g = COPY -> gz_avail_in g = 0) ->
    Frame.munch [(q - 32, q)] m m' -> Frame.wmono DUSImg.psegsUS m m' -> mem_inv DUSImg.psegsUS m' ->
    stk DUSImg.psegsUS m' lo q ->
    GzCallP.gz_call_post DUSImg.psegsUS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS (Z_to_bv 64 q) tp LB LBL
        (fun a => gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ GzReadP.no_buf a) lo m st d m' LBL fc B
    /\ GzCallP.gz_lkeep bmapS d d LBL LBL
    /\ GzRdOpsP.rdo_hpostWRK DUSImg.psegsUS gz_defrep gz_infrep snd p (v, g) m (bmapS (DState.d_blocks d) LBL) m'
         (bmapS (DState.d_blocks d) LBL).
  Proof using GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW FDH FIH BMAPIN.
    intros D TICKS m m' st d LB LBL ra tp fc lo B q p v g Q64 HD Hpre Hrep HIH Hrh Hrdw Hcp MU WM MI' ST'.
    set (L := bmapS (DState.d_blocks d) LBL) in *.
    pose proof Hpre as Hpre0. destruct Hpre0 as (Hdpre & Hxpre).
    destruct Hdpre as (HR & HL & HND & HAUX & HSPB & HSYSP & HERRP & HSCH & HATOP & HBRK).
    destruct HSYSP as (HSYS & HSTK & HLOD & HMI & HSAP & HTP).
    destruct HERRP as (HERR & HEAP1 & HEAP2).
    destruct Hxpre as (_ & _ & _ & HFRM & _ & _ & _ & _ & _ & _ & _ & HIDS).
    rewrite !(unsigned_lit q) in * by lia.
    assert (Uq : forall x : word, (bv_unsigned x < q - 32 \/ q <= bv_unsigned x) -> m' x = m x)
      by (intros x Hx; exact (GzErrorNullU.munch1w m m' (q - 32) q x MU Hx)).
    assert (MA : DrvAgree.magree DUSImg.psegsUS (fun a => a < q - 32 \/ q <= a) m m')
      by exact (GzErrorNullU.magree1 m m' (q - 32) q MU WM).
    split; [|split].
    - unfold GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
      rewrite !(unsigned_lit q) by lia.
      split; [|exact (conj (conj HFRM HBRK) (conj HND HIDS))].
      split; [exact MI'|]. split; [exact ST'|].
      split; [apply (GZ_RAUXV_FRAME m m' B HAUX WM); intros x Hx; apply Uq; lia|].
      split; [apply (GZ_RHEAP_FRAME st (LB ++ LBL) m m' HR WM); intros x Hx; apply Uq; lia|].
      split; [exact HL|].
      split; [apply (GZ_RPRES_STK (LB ++ LBL) lo q _ m m' HATOP
                       (fun k Hk => proj2 (proj2 (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR Hk))) WM);
              intros x Hx; apply Uq; lia|].
      split; [apply (SysCellsP.sys_cells_magree DUSImg.psegsUS SB _ m m' _ MA); [| exact HSYS];
              intros a Ha; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *; lia|].
      split; [apply (DrvAgree.rw_cells_magree DUSImg.psegsUS _ m m' _ _ MA HERR); cbn [cells_size csize]; intros a Ha; lia|].
      split; [apply (GZ_SCHED_FRAME m m' d HSCH WM); intros x Hx; apply Uq; pose proof (GZ_SCHED_BELOW _ Hx); lia|].
      exact (fun k Hk => or_introl Hk).
    - unfold GzCallP.gz_lkeep. intros x e k _ _ Hk. exact (BMAPIN _ _ _ _ Hk).
    - unfold GzRdOpsP.rdo_hpostWRK. cbn [snd].
      assert (UFP : forall a, gzfp L p g a -> m' (wa a) = m (wa a)).
      { intros a Ha. apply Uq.
        destruct Ha as [Ha | (b & k & Hb & Hbs & Hk & Ha)].
        - pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
          destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                             & Hself & _).
          destruct HIH as (_ & HIN & _).
          destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k & Hk & Hin).
          destruct Hself as (k' & Hk' & Hka & Hksz). rewrite Hk in Hk'. injection Hk' as <-.
          pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR Hin) as (HA0 & _ & HBk).
          rewrite wa_unsigned by lia. lia.
        - destruct HIH as (_ & HIN & _). destruct (HIN b Hb) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
          pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR Hin) as (HA0 & HS0 & HBk).
          rewrite wa_unsigned by lia. lia. }
      split; [exact (gzrep_agree DUSImg.psegsUS gz_defrep gz_infrep m m' L L p g FDH FIH Hrep WM (fun _ _ => eq_refl) UFP)|].
      exact (conj Hrh (conj Hrdw Hcp)).
  Qed.

   
  Lemma ug_have_bound : forall g, GzReadM.gz_rhinv g -> 0 <= gz_have g <= 131072.
  Proof using.
    intros g Hrh.
    destruct Hrh as (_ & _ & _ & Hh0 & Hnx & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsize & _).
    destruct (Z.lt_ge_cases 0 (gz_have g)) as [H|H]; [specialize (Hnx H)|]; lia.
  Qed.

  Lemma ug_size_bound : forall g, GzReadM.gz_rhinv g -> gz_size g <= 65536.
  Proof using.
    intros g Hrh. destruct Hrh as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hw & _). lia.
  Qed.

   
  Lemma ug_serious_ne : forall g, GzReadM.gz_serious g = true -> gz_err g <> 0 /\ gz_err g <> -5.
  Proof using.
    intros g H. unfold GzReadM.gz_serious, ZIface.Z_OK, ZIface.Z_BUF_ERROR in H.
    destruct (Z.eqb_spec (gz_err g) 0); destruct (Z.eqb_spec (gz_err g) (-5)); cbn in H; try discriminate. lia.
  Qed.
  Lemma ug_serious_of : forall g, gz_err g <> 0 -> gz_err g <> -5 -> GzReadM.gz_serious g = true.
  Proof using.
    intros g N0 N5. unfold GzReadM.gz_serious, ZIface.Z_OK, ZIface.Z_BUF_ERROR.
    destruct (Z.eqb_spec (gz_err g) 0); [contradiction|]. destruct (Z.eqb_spec (gz_err g) (-5)); [contradiction|].
    reflexivity.
  Qed.


   
  Lemma ug_signed64 : forall x, -2^63 <= x < 2^63 -> bv_signed (Z_to_bv 64 x) = x.
  Proof using.
    intros x Hx. unfold bv_signed. rewrite Z_to_bv_unsigned. unfold bv_swrap, bv_wrap.
    change (bv_half_modulus 64) with 9223372036854775808. change (bv_modulus 64) with 18446744073709551616.
    rewrite Z.add_mod_idemp_l by lia. rewrite Z.mod_small by lia. lia.
  Qed.

  

  Lemma ug_model_cneg : forall (sf f : nat) (c : Z) (g : gzst) (gh : ZHooksS.zgS),
    gz_mode g = GZ_READ -> ((gz_how g =? LOOK) && (gz_have g =? 0)) = false ->
    (GzReadM.gz_serious g && (gz_again g =? 0) && (gz_size g =? 0)) = false ->
    gz_again g = 0 -> gz_skip g = 0 -> c < 0 ->
    GzRdOpsM.gzungetc_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
      (@GzReadFuel.rd_decomp StrError.strerror_m f) (ZHooksS.hooksS ZHooksD.G0) sf f c g gh = Prog.MRet ((-1, g), gh).
  Proof using.
    intros sf f c g gh Hm EL ES Hag Hsk Hc. unfold GzRdOpsM.gzungetc_m, GzRdOpsM.gz_again_clear.
    rewrite Hm, Z.eqb_refl. cbn [negb]. rewrite EL. cbv [ZIface.sbind ZIface.sret]. cbn [Prog.mbind fst snd].
    rewrite ES, Hag. cbn [Z.eqb negb Prog.mbind fst snd]. rewrite Hsk. cbn [Z.eqb negb Prog.mbind fst snd].
    replace (c <? 0) with true by (symmetry; apply Z.ltb_lt; exact Hc). reflexivity.
  Qed.

   
  Lemma ug_model_serious_nolook : forall (sf f : nat) (c : Z) (g : gzst) (gh : ZHooksS.zgS),
    gz_mode g = GZ_READ -> ((gz_how g =? LOOK) && (gz_have g =? 0)) = false ->
    (GzReadM.gz_serious g && (gz_again g =? 0) && (gz_size g =? 0)) = true ->
    GzRdOpsM.gzungetc_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
      (@GzReadFuel.rd_decomp StrError.strerror_m f) (ZHooksS.hooksS ZHooksD.G0) sf f c g gh = Prog.MRet ((-1, g), gh).
  Proof using.
    intros sf f c g gh Hm EL ES. unfold GzRdOpsM.gzungetc_m. rewrite Hm, Z.eqb_refl. cbn [negb].
    rewrite EL. cbv [ZIface.sbind ZIface.sret]. cbn [Prog.mbind fst snd]. rewrite ES. reflexivity.
  Qed.

  

  Lemma ug_fp_in_blks : forall (m : mem) (L : N -> option block) (p : Z) (g : gzst) (LBs : list block) (a : Z),
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m L p g -> gz_in_heap L g LBs -> gzfp L p g a ->
    GzCallP.gz_in_blks LBs a.
  Proof using.
    intros m L p g LBs a Hrep (_ & HIN & _) Ha.
    destruct Ha as [Ha | (b & k & Hb & _ & Hk & Ha)].
    - unfold GzReadP.rep, gzrep in Hrep. destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no
        & ao & pad1 & pad2 & zr1 & zr2 & Hself & _).
      destruct Hself as (k & Hk & Hka & Hks).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k' & Hk' & Hin).
      rewrite Hk in Hk'. injection Hk' as <-. exists k. split; [exact Hin | lia].
    - destruct (HIN b Hb) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
      exists k. split; [exact Hin | exact Ha].
  Qed.

   
  Lemma ug_store_post : forall (m m' : mem) (st : PState) (d : DS) (LB LBL : list block) (ra tp : word) (fc : bv 32)
      (lo B q p : Z) (g : gzst) (W : Z -> Prop),
    0 <= q < 2^64 ->
    @GzCallP.gz_call_pre rc DUSImg.psegsUS SB RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZUNGETC_DEPTH_SU
      GzRdOpsP.GZUNGETC_TICKS_W m st d LB LBL ra (Z_to_bv 64 q) tp fc lo B ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
    gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    (forall x : word, ~ (q - 32 <= bv_unsigned x < q) -> ~ W (bv_unsigned x) -> m' x = m x) ->
    (forall a, W a -> gzfp (bmapS (DState.d_blocks d) LBL) p g a) ->
    Frame.wmono DUSImg.psegsUS m m' -> mem_inv DUSImg.psegsUS m' -> stk DUSImg.psegsUS m' lo q ->
    GzCallP.gz_call_post DUSImg.psegsUS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS (Z_to_bv 64 q) tp LB LBL
      (fun a => gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ GzReadP.no_buf a) lo m st d m' LBL fc B.
  Proof using HD32 GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW
    GZ_PRELRO_FRAME TLSB0 GZ_RHEAP_HSTORE GZ_RPRES_X GZ_RAUXV_HSTORE GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN.
    intros m m' st d LB LBL ra tp fc lo B q p g W Q64 PRE Hrep HIH HST HWF WM MI' ST'.
    assert (USP : bv_unsigned (Z_to_bv 64 q) = q) by (rewrite unsigned_lit by lia; reflexivity).
    pose proof PRE as PRE0.
    destruct PRE0 as ((_ & _ & _ & _ & _ & (_ & HSTK & HLOD & HMI & _ & _) & _ & _ & HATOP & _)
                      & (_ & HSP16 & HRA & _ & _ & _ & _ & _ & _ & _ & _ & _)).
    rewrite USP in HSTK, HLOD, HSP16.
    pose proof (@ATOP_lo rc) as HA0.
    assert (USPK : bv_unsigned (Z_to_bv 64 (q - 32)) = q - 32) by (rewrite unsigned_lit by lia; reflexivity).
    assert (S16 : (q - 32) mod 16 = 0).
    { rewrite <- (Z.mod_add (q - 32) 2 16) by lia. replace (q - 32 + 2 * 16) with q by lia. exact HSP16. }
    destruct (Frame.stk_split DUSImg.psegsUS m lo (q - 32) q HSTK ltac:(lia)) as [STK1 _].
    assert (TW : 0 <= GzRdOpsP.GZUNGETC_TICKS_W) by (vm_compute; discriminate).
    assert (CPK : @GzCallP.gz_call_pre rc DUSImg.psegsUS SB RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S 0 0 m st d
                    LB LBL ra (Z_to_bv 64 (q - 32)) tp fc lo B).
    { pose proof (@GzWalkKitP.gzk_cpre_lower rc DUSImg.psegsUS SB RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS
                    prelro0S GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZUNGETC_DEPTH_SU
                    GzRdOpsP.GZUNGETC_TICKS_W 32 0 0 m m st d LB LBL ra ra (Z_to_bv 64 q) tp fc lo B
                    ltac:(lia) ltac:(lia) ltac:(lia) TW PRE (fun x _ => eq_refl)
                    (GzErrorNullU.magree1 _ _ _ _ (Frame.munch_refl _ _) (Frame.wmono_refl _ _))
                    (Frame.wmono_refl _ _) HMI) as CL.
      rewrite USP in CL. exact (CL STK1 S16 HRA). }
    pose proof (GzDpostSeqP.gz_call_post_frame DUSImg.psegsUS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                  RATPS prelro0S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW
                  0 0 m st d LB LBL ra (Z_to_bv 64 (q - 32)) tp fc lo B (q - 32) m (fun _ => False) CPK
                  ltac:(rewrite USPK; lia) (Frame.munch_refl _ _) (Frame.wmono_refl _ _) HMI
                  ltac:(rewrite USPK; exact STK1)) as CPF.
    refine (GzDpostSeqP.gz_call_post_seq_w DUSImg.psegsUS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
              prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME GZ_SCHED_BELOW
              GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZUNGETC_DEPTH_SU GzRdOpsP.GZUNGETC_TICKS_W m st d LB LBL
              ra (Z_to_bv 64 q) (Z_to_bv 64 (q - 32)) tp fc fc lo B m m m' (fun _ => False) _ st d LBL
              PRE _ _ (Frame.wmono_refl _ _) CPF _ WM MI' _ _).
    - rewrite USP, USPK. lia.
    - intros x _ _. reflexivity.
    - intros x H1 H2. rewrite USP, USPK in H1. apply (HST x H1).
      intros HW. apply H2. split; [left; exact (HWF _ HW)|].
      exact (ug_fp_in_blks m _ p g (LB ++ LBL) _ Hrep HIH (HWF _ HW)).
    - rewrite USP, USPK. exact (proj2 (Frame.stk_split DUSImg.psegsUS m' lo (q - 32) q ST' ltac:(lia))).
    - intros a [].
  Qed.
   
  Lemma ug_cb_byte : forall (m : mem) A n (j : list byte), rw_cells DUSImg.psegsUS m A [CB (S n) j] ->
    exists b, rw_cells DUSImg.psegsUS m A [C1 b].
  Proof using.
    intros m A n j H.
    pose proof (rw_cells_split_CB DUSImg.psegsUS m A [] (S n) j [] [1%nat; n] H ltac:(cbn; lia)) as H2.
    cbn [app mk_CB_cells] in H2.
    pose proof (proj1 (Malloc_ifaceP.rw_cells_app DUSImg.psegsUS m A [CB 1 (firstn 1 j)] _) H2) as [H3 _].
    destruct H as [[Hwf _] _]. cbn in Hwf. destruct j as [|b r]; [cbn in Hwf; lia|].
    exists b. cbn [firstn] in H3. destruct H3 as [[_ HB] HW]. split; [split; [cbn; tauto | exact HB] | exact HW].
  Qed.

  Lemma ug_cells_base : forall (m : mem) A B cs, rw_cells DUSImg.psegsUS m A cs -> A = B -> rw_cells DUSImg.psegsUS m B cs.
  Proof using. intros m A B cs H E. subst B. exact H. Qed.

   
  Lemma ug_buf_byte : forall (m : mem) L bo (oo : list Z) a k,
    buf_ok DUSImg.psegsUS m L (Some (bo, oo)) a 0 0 -> 0 <= k < Z.of_nat (length oo) ->
    exists b, rw_cells DUSImg.psegsUS m (a + k) [C1 b].
  Proof using.
    intros m L bo oo a k H Hk.
    pose proof (GzUngetcRepU.buf_empty_move m L bo oo a k H ltac:(lia)) as (_ & _ & _ & j1 & j2 & C).
    pose proof (proj1 (Malloc_ifaceP.rw_cells_app DUSImg.psegsUS m a [CB (Z.to_nat k) j1; CB (Z.to_nat (k - k))
                  (zbytes (gz_slice oo k k))] _) C) as [_ C3].
    apply ug_cells_base with (B := a + k) in C3; [| cbn [cells_size csize]; lia].
    replace (length oo - Z.to_nat k)%nat with (S (length oo - Z.to_nat k - 1)) in C3 by lia.
    exact (ug_cb_byte m (a + k) _ j2 C3).
  Qed.

   
  Lemma ug_handle_disj : forall st LBs (m : mem) L g, RHEAP st LBs m -> gz_in_heap L g LBs ->
    forall b1 b2 k1 k2, In b1 (gz_blks g) -> In b2 (gz_blks g) -> b1 <> b2 -> L b1 = Some k1 -> L b2 = Some k2 ->
      blk_addr k1 + blk_size k1 <= blk_addr k2 \/ blk_addr k2 + blk_size k2 <= blk_addr k1.
  Proof using GZ_RHEAP_DISJ.
    intros st LBs m L g HR (_ & HIN & INJ) b1 b2 k1 k2 I1 I2 NE L1 L2.
    destruct (HIN b1 I1) as (k1' & L1' & In1). rewrite L1 in L1'. injection L1' as <-.
    destruct (HIN b2 I2) as (k2' & L2' & In2). rewrite L2 in L2'. injection L2' as <-.
    apply (GZ_RHEAP_DISJ st LBs m k1 k2 HR In1 In2). intros E. exact (NE (INJ b1 b2 k1 k2 I1 I2 L1 L2 E)).
  Qed.

   
  Lemma ug_agree4w : forall (m m1 m' : mem) q p o1 o2 (x : word),
    Frame.munch [(q - 32, q)] m m1 ->
    Frame.munch [(q - 32, q); (p, p + 24); (p + 92, p + 96); (o1, o2)] m1 m' ->
    ~ (q - 32 <= bv_unsigned x < q) -> ~ (p <= bv_unsigned x < p + 24) -> ~ (p + 92 <= bv_unsigned x < p + 96) ->
    ~ (o1 <= bv_unsigned x < o2) -> m' x = m x.
  Proof using.
    intros m m1 m' q p o1 o2 x MU1 MU2 H1 H2 H3 H4. transitivity (m1 x).
    - apply MU2. cbn [Frame.outside]. repeat (split; [lia|]). exact I.
    - apply MU1. cbn [Frame.outside]. split; [lia | exact I].
  Qed.

  Lemma ug_agree4 : forall (m m1 m' : mem) q p o1 o2 a,
    Frame.munch [(q - 32, q)] m m1 ->
    Frame.munch [(q - 32, q); (p, p + 24); (p + 92, p + 96); (o1, o2)] m1 m' ->
    0 <= a < 2^64 -> ~ (q - 32 <= a < q) -> ~ (p <= a < p + 24) -> ~ (p + 92 <= a < p + 96) -> ~ (o1 <= a < o2) ->
    m' (wa a) = m (wa a).
  Proof using.
    intros m m1 m' q p o1 o2 a MU1 MU2 HR H1 H2 H3 H4.
    apply (ug_agree4w m m1 m' q p o1 o2 (wa a) MU1 MU2); rewrite Mem.wa_unsigned by lia; assumption.
  Qed.

   
  Lemma ug_model_push_empty : forall (sf f : nat) (c : Z) (g : gzst) (gh : ZHooksS.zgS),
    gz_mode g = GZ_READ -> ((gz_how g =? LOOK) && (gz_have g =? 0)) = false ->
    (GzReadM.gz_serious g && (gz_again g =? 0) && (gz_size g =? 0)) = false ->
    gz_again g = 0 -> gz_skip g = 0 -> 0 <= c -> gz_have g = 0 ->
    GzRdOpsM.gzungetc_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
      (@GzReadFuel.rd_decomp StrError.strerror_m f) (ZHooksS.hooksS ZHooksD.G0) sf f c g gh
    = Prog.MRet ((c, GzRdOpsM.gz_push_empty c g), gh).
  Proof using.
    intros sf f c g gh Hm EL ES Hag Hsk Hc Hh. unfold GzRdOpsM.gzungetc_m, GzRdOpsM.gz_again_clear.
    rewrite Hm, Z.eqb_refl. cbn [negb]. rewrite EL. cbv [ZIface.sbind ZIface.sret]. cbn [Prog.mbind fst snd].
    rewrite ES, Hag. cbn [Z.eqb negb Prog.mbind fst snd]. rewrite Hsk. cbn [Z.eqb negb Prog.mbind fst snd].
    replace (c <? 0) with false by (symmetry; apply Z.ltb_ge; exact Hc). rewrite Hh. reflexivity.
  Qed.

   
  Lemma ug_blks_below : forall st LBs (m : mem) a, RHEAP st LBs m -> GzCallP.gz_in_blks LBs a -> a < ATOP.
  Proof using GZ_RHEAP_BELOW.
    intros st LBs m a HR (k & Ik & Hk). destruct (GZ_RHEAP_BELOW st LBs m k HR Ik) as (_ & _ & H). lia.
  Qed.

  

  Lemma ug_fold : forall (m_pre m m1 m' : mem) (st : PState) (d : DS) (LB LBL : list block) (ra tp : word) (fc : bv 32)
      (lo B q p : Z) (g : gzst) (st1 : PState) (d1 : DS) (LBL1 : list block) (fc1 : bv 32) (g1 : gzst)
      (W2 : Z -> Prop),
    0 <= q < 2^64 ->
    @GzCallP.gz_call_pre rc DUSImg.psegsUS SB RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZUNGETC_DEPTH_SU
      GzRdOpsP.GZUNGETC_TICKS_W m_pre st d LB LBL ra (Z_to_bv 64 q) tp fc lo B ->
    Frame.munch [(q - 32, q)] m_pre m -> Frame.wmono DUSImg.psegsUS m_pre m ->
    GzLoopAccP.acc DUSImg.psegsUS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS (Z_to_bv 64 (q - 32))
      tp LB LBL lo B p (fun _ => False) m d g st1 d1 m1 LBL1 fc1 g1 ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1 ->
    gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 (LB ++ LBL1) ->
    (forall a, W2 a -> gzfp (bmapS (DState.d_blocks d1) LBL1) p g1 a) ->
    (forall x : word, ~ (q - 32 <= bv_unsigned x < q) -> ~ W2 (bv_unsigned x) -> m' x = m1 x) ->
    Frame.wmono DUSImg.psegsUS m1 m' -> mem_inv DUSImg.psegsUS m' -> stk DUSImg.psegsUS m' lo q ->
    GzCallP.gz_call_post DUSImg.psegsUS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS (Z_to_bv 64 q) tp LB LBL
      (fun a => gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ GzReadP.no_buf a) lo m_pre st1 d1 m' LBL1 fc1 B.
  Proof using HD32 GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RHEAP_HSTORE GZ_RPRES_X GZ_RAUXV_HSTORE
    GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP.
    intros m_pre m m1 m' st d LB LBL ra tp fc lo B q p g st1 d1 LBL1 fc1 g1 W2 Q64 PRE MUp WMp ACC Hrep1 HIH1 HW2 HST
      WM1 MI' ST'.
    destruct ACC as (CP1 & _ & _ & FP & _).
    assert (USP : bv_unsigned (Z_to_bv 64 q) = q) by (rewrite unsigned_lit by lia; reflexivity).
    pose proof PRE as PRE0.
    destruct PRE0 as ((_ & _ & _ & _ & _ & (_ & _ & HLOD & _ & _ & _) & _ & _ & HATOP & _) & _).
    rewrite USP in HLOD.
    pose proof (@ATOP_lo rc) as HA0.
    assert (USPK : bv_unsigned (Z_to_bv 64 (q - 32)) = q - 32) by (rewrite unsigned_lit by lia; reflexivity).
    pose proof CP1 as CP0. destruct CP0 as ((_ & _ & _ & RH1 & _) & _).
    assert (SEQ : GzCallP.gz_call_post DUSImg.psegsUS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                    (Z_to_bv 64 q) tp LB LBL
                    (fun a => (gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ GzReadP.no_buf a) \/ W2 a)
                    lo m_pre st1 d1 m' LBL1 fc1 B).
    { refine (GzDpostSeqP.gz_call_post_seq_w DUSImg.psegsUS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME GZ_SCHED_BELOW
                GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZUNGETC_DEPTH_SU GzRdOpsP.GZUNGETC_TICKS_W m_pre st d
                LB LBL ra (Z_to_bv 64 q) (Z_to_bv 64 (q - 32)) tp fc fc1 lo B m m1 m' _ _ st1 d1 LBL1
                PRE _ _ WMp CP1 _ WM1 MI' _ _).
      - rewrite USP, USPK. lia.
      - intros x H1 _. rewrite USP, USPK in H1. apply MUp. cbn [Frame.outside]. split; [lia | exact I].
      - intros x H1 H2. rewrite USP, USPK in H1. apply (HST x H1). intros HW. apply H2. split; [right; exact HW|].
        exact (ug_fp_in_blks m1 _ p g1 (LB ++ LBL1) _ Hrep1 HIH1 (HW2 _ HW)).
      - rewrite USP, USPK. exact (proj2 (Frame.stk_split DUSImg.psegsUS m' lo (q - 32) q ST' ltac:(lia))).
      - intros a [H | []]. left. left. exact H. }
    refine (GzDpostNarrowP.cpost_narrow DUSImg.psegsUS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS rclientS
              GZ_RPRES_NONCLIENT (Z_to_bv 64 q) tp LB LBL _ W2 lo m_pre st1 d1 m' LBL1 fc1 B SEQ _).
    intros a HW. pose proof (HW2 a HW) as HF.
    destruct (FP a HF) as [H0 | NI]; [left; left; exact H0 | right].
    pose proof (ug_fp_in_blks m1 _ p g1 (LB ++ LBL1) a Hrep1 HIH1 HF) as IB.
    pose proof (ug_blks_below st1 (LB ++ LBL1) m1 a RH1 IB) as LT.
    rewrite USP. exact (GzDpostNarrowP.narrow_fresh RHEAP rclientS GZ_RCLIENT_HEAP st1 (LB ++ LBL) (LB ++ LBL1) m1 q a
                          RH1 IB ltac:(lia) NI).
  Qed.
  #[local] Abbreviation ACC := (GzLoopAccP.acc DUSImg.psegsUS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                                 bmapS).

  

  Lemma ug_finish : forall (m_pre m m1 m' : mem) (st : PState) (d : DS) (LB LBL : list block) (ra0 tp : word)
      (fc : bv 32) (lo B q p : Z) (g : gzst) (st1 : PState) (d1 : DS) (LBL1 : list block) (fc1 : bv 32) (g1 h : gzst)
      (W2 : Z -> Prop) (v : Z),
    0 <= q < 2^64 ->
    @GzCallP.gz_call_pre rc DUSImg.psegsUS SB RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZUNGETC_DEPTH_SU
      GzRdOpsP.GZUNGETC_TICKS_W m_pre st d LB LBL ra0 (Z_to_bv 64 q) tp fc lo B ->
    Frame.munch [(q - 32, q)] m_pre m -> Frame.wmono DUSImg.psegsUS m_pre m ->
    ACC (Z_to_bv 64 (q - 32)) tp LB LBL lo B p (fun _ => False) m d g st1 d1 m1 LBL1 fc1 g1 ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1 ->
    gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 (LB ++ LBL1) ->
    (forall a, W2 a -> gzfp (bmapS (DState.d_blocks d1) LBL1) p g1 a) ->
    (forall x : word, ~ (q - 32 <= bv_unsigned x < q) -> ~ W2 (bv_unsigned x) -> m' x = m1 x) ->
    Frame.wmono DUSImg.psegsUS m1 m' -> mem_inv DUSImg.psegsUS m' -> stk DUSImg.psegsUS m' lo q ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m' (bmapS (DState.d_blocks d1) LBL1) p h ->
    GzReadM.gz_rhinv h -> GzReadRun.gz_rdW h -> (gz_how h = COPY -> gz_avail_in h = 0) ->
    (gz_size h = 0 -> gz_how h = LOOK /\ gz_again h = 0) ->
    GzCallP.gz_call_post DUSImg.psegsUS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS (Z_to_bv 64 q) tp LB LBL
      (fun a => gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ GzReadP.no_buf a) lo m_pre st1 d1 m' LBL1 fc1 B
    /\ GzCallP.gz_lkeep bmapS d d1 LBL LBL1
    /\ (GzRdOpsP.rdo_hpostWRK DUSImg.psegsUS gz_defrep gz_infrep snd p (v, h) m_pre (bmapS (DState.d_blocks d) LBL) m'
          (bmapS (DState.d_blocks d1) LBL1)
        /\ (gz_size (snd (v, h)) = 0 -> gz_how (snd (v, h)) = LOOK /\ gz_again (snd (v, h)) = 0)).
  Proof using HD32 GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RHEAP_HSTORE GZ_RPRES_X GZ_RAUXV_HSTORE
    GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP.
    intros m_pre m m1 m' st d LB LBL ra0 tp fc lo B q p g st1 d1 LBL1 fc1 g1 h W2 v Q64 PRE MUp WMp ACC1 Hrep1 HIH1 HW2
      HST WM1 MI' ST' Hreph Rh Rw Rc R0.
    split; [exact (ug_fold m_pre m m1 m' st d LB LBL ra0 tp fc lo B q p g st1 d1 LBL1 fc1 g1 W2 Q64 PRE MUp WMp ACC1
                     Hrep1 HIH1 HW2 HST WM1 MI' ST')|].
    split; [exact (proj1 (proj2 ACC1))|].
    cbn [snd]. split; [| exact R0]. unfold GzRdOpsP.rdo_hpostWRK. cbn [snd].
    exact (conj Hreph (conj Rh (conj Rw Rc))).
  Qed.

   
  Lemma ug_rep_frame : forall (m1 m' : mem) (st1 : PState) (LBs : list block) (L : N -> option block) (lo q p : Z)
      (g1 : gzst),
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m1 L p g1 -> gz_in_heap L g1 LBs -> RHEAP st1 LBs m1 ->
    ATOP <= lo -> lo <= q - 32 ->
    Frame.munch [(q - 32, q)] m1 m' -> Frame.wmono DUSImg.psegsUS m1 m' ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m' L p g1.
  Proof using GZ_RHEAP_BELOW FDH FIH.
    intros m1 m' st1 LBs L lo q p g1 Hrep HIH HR HA HL MU WM.
    apply (gzrep_agree DUSImg.psegsUS gz_defrep gz_infrep m1 m' L L p g1 FDH FIH Hrep WM (fun _ _ => eq_refl)).
    intros a Ha. pose proof (ug_fp_in_blks m1 L p g1 LBs a Hrep HIH Ha) as IB.
    pose proof (ug_blks_below st1 LBs m1 a HR IB) as LT.
    destruct IB as (k & Ik & Hk). destruct (GZ_RHEAP_BELOW st1 LBs m1 k HR Ik) as (K0 & _ & _).
    pose proof (@ATOP_hi rc) as HA1.
    apply MU. rewrite Mem.wa_unsigned by lia. cbn [Frame.outside]. split; [lia | exact I].
  Qed.

  

  Lemma ug_ret_U : forall (m_pre m m1 m2 : mem) (st : PState) (d : DS) (LB LBL : list block) (tp : word) (fc : bv 32)
      (lo B q p : Z) (g : gzst) (st1 : PState) (d1 : DS) (LBL1 : list block) (fc1 : bv 32) (g1 h : gzst)
      (W2 : Z -> Prop) (v : Z)
      (ra gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 : word)
      (F : bvmap 5 word),
    0 <= q < 2^64 ->
    @GzCallP.gz_call_pre rc DUSImg.psegsUS SB RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZUNGETC_DEPTH_SU
      GzRdOpsP.GZUNGETC_TICKS_W m_pre st d LB LBL ra0 (Z_to_bv 64 q) tp fc lo B ->
    Frame.munch [(q - 32, q)] m_pre m -> Frame.wmono DUSImg.psegsUS m_pre m ->
    ACC (Z_to_bv 64 (q - 32)) tp LB LBL lo B p (fun _ => False) m d g st1 d1 m1 LBL1 fc1 g1 ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1 ->
    gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 (LB ++ LBL1) ->
    (forall a, W2 a -> gzfp (bmapS (DState.d_blocks d1) LBL1) p g1 a) ->
    (forall x : word, ~ (q - 32 <= bv_unsigned x < q) -> ~ W2 (bv_unsigned x) -> m2 x = m1 x) ->
    Frame.wmono DUSImg.psegsUS m1 m2 -> mem_inv DUSImg.psegsUS m2 ->
    rw_cells DUSImg.psegsUS m2 (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] -> stk DUSImg.psegsUS m2 lo (q - 32) ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m2 (bmapS (DState.d_blocks d1) LBL1) p h ->
    GzReadM.gz_rhinv h -> GzReadRun.gz_rdW h -> (gz_how h = COPY -> gz_avail_in h = 0) ->
    (gz_size h = 0 -> gz_how h = LOOK /\ gz_again h = 0) ->
    evt DUSImg.psegsUS
      (ug_post p g d LB LBL m_pre ra0 (Z_to_bv 64 q) gp tp sv0 sv1 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B ((v, h), d1) st1)
      (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (GzReadP.wz v) s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrUS.f_gzungetc + 468)) fc1 None m2 (seg_rom DUSImg.psegsUS)).
  Proof using HD32 GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RHEAP_HSTORE GZ_RPRES_X GZ_RAUXV_HSTORE
    GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP.
    intros m_pre m m1 m2 st d LB LBL tp fc lo B q p g st1 d1 LBL1 fc1 g1 h W2 v ra gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5
      a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 F Q64 PRE MUp WMp ACC1 Hrep1 HIH1 HW2 HST WM2 MI2
      FR2 ST2 Hreph Rh Rw Rc R0.
    assert (USP : bv_unsigned (Z_to_bv 64 q) = q) by (rewrite unsigned_lit by lia; reflexivity).
    pose proof PRE as PRE0.
    destruct PRE0 as ((_ & _ & _ & _ & _ & (_ & _ & HLOD & _ & _ & _) & _ & _ & HATOP & _) & _).
    rewrite USP in HLOD.
    apply (GzUngetcWalkU.gzungetc_epi_U ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (GzReadP.wz v) s3 s4 s5 s6 s7
             s8 s9 s10 s11 t3 t4 t5 t6 F fc1 m2 q lo sv0 sv1 sv2 ra0); [exact FR2 | exact ST2 | lia | exact Q64
      | exact MI2 |].
    intros ST'.
    destruct (ug_finish m_pre m m1 m2 st d LB LBL ra0 tp fc lo B q p g st1 d1 LBL1 fc1 g1 h W2 v Q64 PRE MUp WMp ACC1
                Hrep1 HIH1 HW2 HST WM2 MI2 ST' Hreph Rh Rw Rc R0) as (PC & PK & PH).
    unfold ug_post. cbv beta iota.
    exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc1, m2, LBL1.
    split; [reflexivity|]. exact (conj PC (conj PK PH)).
  Qed.
  Lemma c1_cb1_U : forall (m : mem) A b, rw_cells DUSImg.psegsUS m A [C1 b] -> rw_cells DUSImg.psegsUS m A [CB 1 [b]].
  Proof using. intros m A b [[_ HB] HW]. split; [split; [cbn; tauto| exact HB]| exact HW]. Qed.

   
  Lemma ug_buf_before : forall (m : mem) L bo (oo : list Z) a lo hi,
    buf_ok DUSImg.psegsUS m L (Some (bo, oo)) a lo hi -> 0 < lo ->
    exists b, rw_cells DUSImg.psegsUS m (a + lo - 1) [C1 b].
  Proof using.
    intros m L bo oo a lo hi (_ & (L0 & _) & _ & j1 & j2 & C) Hlo.
    pose proof (proj1 (Malloc_ifaceP.rw_cells_app DUSImg.psegsUS m a [CB (Z.to_nat lo) j1] _) C) as [C1 _].
    destruct (GzAvailPfU.rw_cells_three m a (Z.to_nat lo) j1 (Z.to_nat lo - 1) C1 ltac:(lia)) as (_ & C2 & _).
    exists (nth (Z.to_nat lo - 1) j1 (Z_to_bv 8 0)).
    apply ug_cells_base with (A := a + Z.of_nat (Z.to_nat lo - 1)); [exact C2| lia].
  Qed.

   
  Lemma ug_buf_whole : forall (m : mem) L bo (oo : list Z) a lo hi,
    buf_ok DUSImg.psegsUS m L (Some (bo, oo)) a lo hi ->
    exists o, rw_cells DUSImg.psegsUS m a [CB (length oo) o] /\ length o = length oo.
  Proof using.
    intros m L bo oo a lo hi (_ & (L0 & LH) & HL & j1 & j2 & C).
    pose proof C as [[Hwf _] _]. cbn [cells_wf cell_wf] in Hwf. destruct Hwf as (W1 & W2 & W3 & _).
    exists (j1 ++ zbytes (gz_slice oo lo hi) ++ j2).
    assert (LE : length (j1 ++ zbytes (gz_slice oo lo hi) ++ j2) = length oo) by (rewrite !length_app; lia).
    split; [| exact LE].
    eapply GzAvailPfU.rw_cells_rebytes; [exact C| |].
    - cbn [cells_wf cell_wf]. split; [exact LE| exact I].
    - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
  Qed.

   
  Lemma ug_tail_pushe_U : forall (m_pre m m1 : mem) (st : PState) (d : DS) (LB LBL : list block) (tp : word)
      (fc : bv 32) (lo B q p c : Z) (g : gzst) (st1 : PState) (d1 : DS) (LBL1 : list block) (fc1 : bv 32) (g1 : gzst)
      (ra gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 : word)
      (F : bvmap 5 word),
    0 <= q < 2^64 ->
    @GzCallP.gz_call_pre rc DUSImg.psegsUS SB RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZUNGETC_DEPTH_SU
      GzRdOpsP.GZUNGETC_TICKS_W m_pre st d LB LBL ra0 (Z_to_bv 64 q) tp fc lo B ->
    Frame.munch [(q - 32, q)] m_pre m -> Frame.wmono DUSImg.psegsUS m_pre m ->
    ACC (Z_to_bv 64 (q - 32)) tp LB LBL lo B p (fun _ => False) m d g st1 d1 m1 LBL1 fc1 g1 ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1 ->
    gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 (LB ++ LBL1) ->
    GzUngetcInvP.INV g1 ->
    rw_cells DUSImg.psegsUS m1 (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] -> stk DUSImg.psegsUS m1 lo (q - 32) ->
    mem_inv DUSImg.psegsUS m1 ->
    GzHandleSU.gz_ptrU p -> 0 <= c < 2^31 -> 0 < gz_size g1 -> gz_have g1 = 0 ->
    evt DUSImg.psegsUS
      (ug_post p g d LB LBL m_pre ra0 (Z_to_bv 64 q) gp tp sv0 sv1 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B
         ((c, GzRdOpsM.gz_push_empty c g1), d1) st1)
      (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
               s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrUS.f_gzungetc + 176)) fc1 None m1
          (seg_rom DUSImg.psegsUS)).
  Proof using HD32 GZ_RHEAP_BELOW GZ_RHEAP_POS GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RHEAP_HSTORE GZ_RPRES_X
    GZ_RAUXV_HSTORE GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP FDH FIH
    GZ_RHEAP_DISJ.
    intros m_pre m m1 st d LB LBL tp fc lo B q p c g st1 d1 LBL1 fc1 g1 ra gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
      s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 F Q64 PRE MUp WMp ACC1 Hrep1 HIH1 HINV FR ST MI HPU Hcr Hsz
      Hhv.
    set (L1 := bmapS (DState.d_blocks d1) LBL1) in *.
    assert (USP : bv_unsigned (Z_to_bv 64 q) = q) by (rewrite unsigned_lit by lia; reflexivity).
    pose proof PRE as PRE0.
    destruct PRE0 as ((_ & _ & _ & _ & _ & (_ & _ & HLOD & _ & _ & _) & _ & _ & HATOP & _) & _).
    rewrite USP in HLOD.
    pose proof ACC1 as ACC0. destruct ACC0 as (((_ & _ & _ & RH1 & _) & _) & _).
    pose proof HINV as (Hrh & Hrdw & Hmok & Hcp & Hea & Hs0 & Hrg).
    pose proof Hrh as Hrh0. destruct Hrh0 as (Hm & _ & Hbuf & _).
    destruct Hbuf as [(E0 & _)|(_ & bi & ii & bo & oo & Hin0 & Hli & Hout & Hlo)]; [lia|].
    pose proof Hrep1 as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & Hcl & L1' & L2 & L3 & L4 & Hrg' & Hrest & _ & _ & Hap).
    pose proof HIH1 as (HND & HIN & HINJ).
    destruct Hself as (kS & LkS & AkS & SkS).
    destruct (HIN (gz_self g1) ltac:(unfold gz_blks; left; reflexivity)) as (kS' & LkS' & IkS).
    rewrite LkS in LkS'. injection LkS' as <-.
    pose proof (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 kS RH1 IkS) as (BS0 & BS1 & BS2).
    destruct Hrest as (_ & _ & _ & Hbo & _).
    assert (HB1 : gz_bufs g1 = true) by (unfold gz_bufs; apply negb_true_iff, Z.eqb_neq; lia).
    destruct (Hbo HB1) as [_ HBO]. rewrite Hout in HBO.
    unfold gz_out_live in HBO. rewrite Hm, Z.eqb_refl, Hhv in HBO. cbn [Z.ltb Z.compare fst snd] in HBO.
    pose proof HBO as HBO0. destruct HBO0 as ((kO & LkO & AkO & SkO) & _).
    pose proof (GzStateP.in_owned_out g1 bo oo Hout) as IOo.
    assert (IOb : In bo (gz_blks g1)) by exact (GzUngetcRepU.owned_blks g1 bo IOo).
    destruct (HIN _ IOb) as (kO' & LkO' & IkO). rewrite LkO in LkO'. injection LkO' as <-.
    pose proof (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 kO RH1 IkO) as (BO0 & BO1 & BO2).
    pose proof (GZ_RHEAP_POS st1 (LB ++ LBL1) m1 kO RH1 IkO) as BOP.
    pose proof (Hap bo kO IOo LkO) as APo.
    destruct (ug_buf_byte m1 L1 bo oo oa (2 * gz_size g1 - 1) HBO ltac:(lia)) as [bt Hbt].
    replace (oa + (2 * gz_size g1 - 1)) with (oa + 2 * gz_size g1 - 1) in Hbt by lia.
    assert (HNS : bo <> gz_self g1).
    { intros E. subst bo. rewrite LkS in LkO. injection LkO as <-. lia. }
    pose proof (ug_handle_disj st1 (LB ++ LBL1) m1 L1 g1 RH1 HIH1 bo (gz_self g1) kO kS IOb
                  ltac:(unfold gz_blks; left; reflexivity) HNS LkO LkS) as DJ.
    pose proof (GzUngetcRepU.ranges_facts g1 Hrg) as (RH0 & RP0 & _ & (_ & RPH) & _).
    pose proof (ug_size_bound g1 Hrh) as SZB.
    pose proof (@ATOP_lo rc) as HA0.
    eapply GzUngetcWalkU.gzungetc_have0_U; [exact Hm | exact Hhv | exact Hcl | exact L1' | exact L2 | exact L3
      | exact L4 |].
    intros a1z.
    assert (SZ : 0 < gz_size g1 <= 65536) by (clear - Hsz SZB; lia).
    assert (OA0 : 0 < oa) by (clear - BOP AkO; lia).
    assert (OAL : oa + 2 * gz_size g1 <= lo) by (clear - AkO SkO Hlo BO2 HATOP; lia).
    assert (POS : 0 <= gz_pos g1 < 2^63) by (clear - RP0 RPH Hhv; lia).
    assert (PL : p + 248 <= lo) by (clear - AkS SkS BS2 HATOP; lia).
    assert (LQ : lo <= q - 32) by (clear - HLOD HD32; lia).
    assert (DJ' : oa + 2 * gz_size g1 <= p \/ p + 248 <= oa + 2 * gz_size g1 - 1)
      by (clear - DJ AkO SkO Hlo AkS SkS Hsz; lia).
    eapply GzUngetcWalkU.gzungetc_pushe_U with (lo := lo) (q := q) (g := g1) (oa := oa);
      [exact Hm | exact Hhv | exact SZ | exact OA0 | exact OAL | exact POS | exact Hcr | exact HPU | exact PL | exact LQ
      | exact Q64 | exact DJ' | exact Hcl
      | exact L1' | exact L2 | exact L3 | exact L4 | exact (c1_cb1_U _ _ _ Hbt) | exact FR | exact ST | exact MI |].
    intros m' a0' a1' a2' a3' MU' WM' MI' ST' FR' Hc' Hby'.
    pose proof (GzUngetcInvP.ungetc_inv_push_empty c g1 Hcr HINV Hsz Hhv) as HINV'.
    destruct HINV' as (Rh' & Rw' & _ & Rc' & _ & R0' & _).
    assert (HSW : forall a, (p <= a < p + 248 \/ gz_blks_fp L1 (gz_owned g1) a) -> 0 <= a < ATOP).
    { intros a [Ha | (b & k & Ib & Lb & Hk)]; [clear - Ha AkS SkS BS0 BS2; lia|].
      destruct (HIN b (GzUngetcRepU.owned_blks g1 b Ib)) as (k' & Lk' & Ik). rewrite Lb in Lk'. injection Lk' as <-.
      destruct (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 k RH1 Ik) as (K0 & K1 & K2). clear - Hk K0 K1 K2; lia. }
    pose proof (@ATOP_hi rc) as AH.
    eapply (ug_ret_U m_pre m m1 m' st d LB LBL tp fc lo B q p g st1 d1 LBL1 fc1 g1 (GzRdOpsM.gz_push_empty c g1)
              (fun a => (p <= a < p + 4) \/ (p + 8 <= a < p + 24) \/ (p + 92 <= a < p + 96)
                        \/ (oa + 2 * gz_size g1 - 1 <= a < oa + 2 * gz_size g1)) c);
      [exact Q64 | exact PRE | exact MUp | exact WMp | exact ACC1 | exact Hrep1 | exact HIH1 | | | exact WM'
      | exact MI' | exact FR' | exact ST' | | exact Rh' | exact Rw' | exact Rc' | exact R0'].
    - intros a [Ha | [Ha | [Ha | Ha]]]; [left; clear - Ha; lia | left; clear - Ha; lia | left; clear - Ha; lia |].
      right. exists bo, kO. split; [exact IOb|]. split; [exact HNS|]. split; [exact LkO|].
      clear - Ha AkO SkO Hlo Hsz; lia.
    - intros x _ H2. apply MU'. cbn [Frame.outside]. repeat split; try exact I; clear - H2; lia.
    - apply (GzUngetcRepU.ungetc_rep_push_empty gz_defrep gz_infrep FDH FIH m1 m' L1 p g1 c pa ma ia oa nx nx st0 jk
               hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hrep1 Hcr HINV Hsz Hhv Hcl).
      + rewrite (GzUngetcRepU.ungetc_cells_push_empty c g1 pa ma ia oa nx st0 jk hw ef rs fn ni no ao
                   pad1 pad2 zr1 zr2 Hrg). exact Hc'.
      + lia.
      + exact Hby'.
      + intros a Ha Hw Hb. pose proof (HSW a Ha) as HA. unfold gz_state_w in Hw.
        apply MU'. rewrite Mem.wa_unsigned by (clear - HA AH; lia).
        cbn [Frame.outside]. repeat split; try exact I; clear - Hw Hb; lia.
      + exact WM'.
      + exact HND.
      + intros b1 b2 k1 k2 I1 I2 NE Lb1 Lb2.
        exact (ug_handle_disj st1 (LB ++ LBL1) m1 L1 g1 RH1 HIH1 b1 b2 k1 k2 I1 I2 NE Lb1 Lb2).
  Qed.

  

  Lemma ug_tail_push_U : forall (m_pre m m1 : mem) (st : PState) (d : DS) (LB LBL : list block) (tp : word)
      (fc : bv 32) (lo B q p c : Z) (g : gzst) (st1 : PState) (d1 : DS) (LBL1 : list block) (fc1 : bv 32) (g1 : gzst)
      (ra gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 : word)
      (F : bvmap 5 word),
    0 <= q < 2^64 ->
    @GzCallP.gz_call_pre rc DUSImg.psegsUS SB RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZUNGETC_DEPTH_SU
      GzRdOpsP.GZUNGETC_TICKS_W m_pre st d LB LBL ra0 (Z_to_bv 64 q) tp fc lo B ->
    Frame.munch [(q - 32, q)] m_pre m -> Frame.wmono DUSImg.psegsUS m_pre m ->
    ACC (Z_to_bv 64 (q - 32)) tp LB LBL lo B p (fun _ => False) m d g st1 d1 m1 LBL1 fc1 g1 ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1 ->
    gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 (LB ++ LBL1) ->
    GzUngetcInvP.INV g1 ->
    rw_cells DUSImg.psegsUS m1 (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] -> stk DUSImg.psegsUS m1 lo (q - 32) ->
    mem_inv DUSImg.psegsUS m1 ->
    GzHandleSU.gz_ptrU p -> 0 <= c < 2^31 -> 0 < gz_have g1 < 2 * gz_size g1 -> gz_next g1 <> 0 ->
    evt DUSImg.psegsUS
      (ug_post p g d LB LBL m_pre ra0 (Z_to_bv 64 q) gp tp sv0 sv1 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B
         ((c, GzRdOpsM.gz_push c g1), d1) st1)
      (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
               s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrUS.f_gzungetc + 176)) fc1 None m1
          (seg_rom DUSImg.psegsUS)).
  Proof using HD32 GZ_RHEAP_BELOW GZ_RHEAP_POS GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RHEAP_HSTORE GZ_RPRES_X
    GZ_RAUXV_HSTORE GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP FDH FIH
    GZ_RHEAP_DISJ.
    intros m_pre m m1 st d LB LBL tp fc lo B q p c g st1 d1 LBL1 fc1 g1 ra gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
      s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 F Q64 PRE MUp WMp ACC1 Hrep1 HIH1 HINV FR ST MI HPU Hcr Hhv
      Hnx.
    set (L1 := bmapS (DState.d_blocks d1) LBL1) in *.
    assert (USP : bv_unsigned (Z_to_bv 64 q) = q) by (rewrite unsigned_lit by lia; reflexivity).
    pose proof PRE as PRE0.
    destruct PRE0 as ((_ & _ & _ & _ & _ & (_ & _ & HLOD & _ & _ & _) & _ & _ & HATOP & _) & _).
    rewrite USP in HLOD.
    pose proof ACC1 as ACC0. destruct ACC0 as (((_ & _ & _ & RH1 & _) & _) & _).
    pose proof HINV as (Hrh & Hrdw & Hmok & Hcp & Hea & Hs0 & Hrg).
    pose proof Hrh as Hrh0. destruct Hrh0 as (Hm & _ & Hbuf & _).
    destruct Hbuf as [(E0 & _)|(_ & bi & ii & bo & oo & Hin0 & Hli & Hout & Hlo)]; [lia|].
    pose proof Hrep1 as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & Hcl & L1' & L2 & L3 & L4 & Hrg' & Hrest & _ & _ & Hap).
    pose proof HIH1 as (HND & HIN & HINJ).
    destruct Hself as (kS & LkS & AkS & SkS).
    destruct (HIN (gz_self g1) ltac:(unfold gz_blks; left; reflexivity)) as (kS' & LkS' & IkS).
    rewrite LkS in LkS'. injection LkS' as <-.
    pose proof (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 kS RH1 IkS) as (BS0 & BS1 & BS2).
    destruct Hrest as (_ & _ & _ & Hbo & _).
    assert (HB1 : gz_bufs g1 = true) by (unfold gz_bufs; apply negb_true_iff, Z.eqb_neq; lia).
    destruct (Hbo HB1) as [_ HBO]. rewrite Hout in HBO.
    unfold gz_out_live in HBO. rewrite Hm, Z.eqb_refl in HBO.
    replace (0 <? gz_have g1) with true in HBO by (symmetry; apply Z.ltb_lt; lia). cbn [fst snd] in HBO.
    pose proof HBO as HBO0. destruct HBO0 as ((kO & LkO & AkO & SkO) & (NX0 & NXH) & HIL & _).
    pose proof (GzStateP.in_owned_out g1 bo oo Hout) as IOo.
    assert (IOb : In bo (gz_blks g1)) by exact (GzUngetcRepU.owned_blks g1 bo IOo).
    destruct (HIN _ IOb) as (kO' & LkO' & IkO). rewrite LkO in LkO'. injection LkO' as <-.
    pose proof (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 kO RH1 IkO) as (BO0 & BO1 & BO2).
    pose proof (GZ_RHEAP_POS st1 (LB ++ LBL1) m1 kO RH1 IkO) as BOP.
    pose proof (Hap bo kO IOo LkO) as APo.
    assert (Hnx0 : 0 < gz_next g1) by (clear - NX0 Hnx; lia).
    destruct (ug_buf_before m1 L1 bo oo oa (gz_next g1) (gz_next g1 + gz_have g1) HBO Hnx0) as [bt Hbt].
    assert (HNS : bo <> gz_self g1).
    { intros E. subst bo. rewrite LkS in LkO. injection LkO as <-. lia. }
    pose proof (ug_handle_disj st1 (LB ++ LBL1) m1 L1 g1 RH1 HIH1 bo (gz_self g1) kO kS IOb
                  ltac:(unfold gz_blks; left; reflexivity) HNS LkO LkS) as DJ.
    pose proof (GzUngetcRepU.ranges_facts g1 Hrg) as (RH0 & RP0 & _ & (_ & RPH) & _).
    pose proof (ug_size_bound g1 Hrh) as SZB.
    pose proof (@ATOP_lo rc) as HA0.
    assert (SZ : 0 < gz_size g1 <= 65536) by (clear - Hhv SZB; lia).
    assert (HV : 0 < gz_have g1 < 2^31) by (clear - Hhv SZB; lia).
    assert (HNE : gz_have g1 <> 2 * gz_size g1) by (clear - Hhv; lia).
    assert (OA0 : 0 < oa) by (clear - BOP AkO; lia).
    assert (OAL : oa + gz_next g1 <= lo) by (clear - AkO SkO HIL NXH Hhv BO2 HATOP; lia).
    assert (POS : - 2^32 <= gz_pos g1 < 2^63) by (clear - RP0 RPH RH0; lia).
    assert (PL : p + 248 <= lo) by (clear - AkS SkS BS2 HATOP; lia).
    assert (LQ : lo <= q - 32) by (clear - HLOD HD32; lia).
    assert (DJ' : oa + gz_next g1 <= p \/ p + 248 <= oa + gz_next g1 - 1)
      by (clear - DJ AkO SkO HIL NXH Hhv AkS SkS Hnx0; lia).
    eapply GzUngetcWalkU.gzungetc_haveN_U; [exact Hm | exact HV | exact SZ | exact HNE | exact Hcl | exact L1' | exact L2
      | exact L3 | exact L4 |].
    intros a0z.
    eapply GzUngetcWalkU.gzungetc_push_U with (lo := lo) (q := q) (g := g1) (oa := oa);
      [exact Hm | exact HV | exact Hnx0 | exact OA0 | exact OAL | exact POS | exact Hcr | exact HPU | exact PL | exact LQ
      | exact Q64 | exact DJ' | exact Hcl
      | exact L1' | exact L2 | exact L3 | exact L4 | exact (c1_cb1_U _ _ _ Hbt) | exact FR | exact ST | exact MI |].
    intros m' a0' a1' a2' a3' MU' WM' MI' ST' FR' Hc' Hby'.
    pose proof (GzUngetcInvP.ungetc_inv_push c g1 Hcr HINV Hhv Hnx0) as HINV'.
    destruct HINV' as (Rh' & Rw' & _ & Rc' & _ & R0' & _).
    assert (HSW : forall a, (p <= a < p + 248 \/ gz_blks_fp L1 (gz_owned g1) a) -> 0 <= a < ATOP).
    { intros a [Ha | (b & k & Ib & Lb & Hk)]; [clear - Ha AkS SkS BS0 BS2; lia|].
      destruct (HIN b (GzUngetcRepU.owned_blks g1 b Ib)) as (k' & Lk' & Ik). rewrite Lb in Lk'. injection Lk' as <-.
      destruct (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 k RH1 Ik) as (K0 & K1 & K2). clear - Hk K0 K1 K2; lia. }
    pose proof (@ATOP_hi rc) as AH.
    eapply (ug_ret_U m_pre m m1 m' st d LB LBL tp fc lo B q p g st1 d1 LBL1 fc1 g1 (GzRdOpsM.gz_push c g1)
              (fun a => (p <= a < p + 4) \/ (p + 8 <= a < p + 24) \/ (p + 92 <= a < p + 96)
                        \/ (oa + gz_next g1 - 1 <= a < oa + gz_next g1)) c);
      [exact Q64 | exact PRE | exact MUp | exact WMp | exact ACC1 | exact Hrep1 | exact HIH1 | | | exact WM'
      | exact MI' | exact FR' | exact ST' | | exact Rh' | exact Rw' | exact Rc' | exact R0'].
    - intros a [Ha | [Ha | [Ha | Ha]]]; [left; clear - Ha; lia | left; clear - Ha; lia | left; clear - Ha; lia |].
      right. exists bo, kO. split; [exact IOb|]. split; [exact HNS|]. split; [exact LkO|].
      clear - Ha AkO SkO HIL NXH Hhv Hnx0; lia.
    - intros x _ H2. apply MU'. cbn [Frame.outside]. repeat split; try exact I; clear - H2; lia.
    - apply (GzUngetcRepU.ungetc_rep_push gz_defrep gz_infrep FDH FIH m1 m' L1 p g1 c pa ma ia oa nx nx st0 jk
               hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hrep1 Hcr HINV Hhv Hnx0 Hcl).
      + rewrite (GzUngetcRepU.ungetc_cells_push c g1 pa ma ia oa nx st0 jk hw ef rs fn ni no ao
                   pad1 pad2 zr1 zr2 Hrg). exact Hc'.
      + clear - OA0; lia.
      + exact Hby'.
      + intros a Ha Hw Hb. pose proof (HSW a Ha) as HA. unfold gz_state_w in Hw.
        apply MU'. rewrite Mem.wa_unsigned by (clear - HA AH; lia).
        cbn [Frame.outside]. repeat split; try exact I; clear - Hw Hb; lia.
      + exact WM'.
      + exact HND.
      + intros b1 b2 k1 k2 I1 I2 NE Lb1 Lb2.
        exact (ug_handle_disj st1 (LB ++ LBL1) m1 L1 g1 RH1 HIH1 b1 b2 k1 k2 I1 I2 NE Lb1 Lb2).
  Qed.

  

  Lemma ug_tail_slide_U : forall (m_pre m m1 : mem) (st : PState) (d : DS) (LB LBL : list block) (tp : word)
      (fc : bv 32) (lo B q p c : Z) (g : gzst) (st1 : PState) (d1 : DS) (LBL1 : list block) (fc1 : bv 32) (g1 : gzst)
      (ra gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 : word)
      (F : bvmap 5 word),
    0 <= q < 2^64 ->
    @GzCallP.gz_call_pre rc DUSImg.psegsUS SB RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZUNGETC_DEPTH_SU
      GzRdOpsP.GZUNGETC_TICKS_W m_pre st d LB LBL ra0 (Z_to_bv 64 q) tp fc lo B ->
    Frame.munch [(q - 32, q)] m_pre m -> Frame.wmono DUSImg.psegsUS m_pre m ->
    ACC (Z_to_bv 64 (q - 32)) tp LB LBL lo B p (fun _ => False) m d g st1 d1 m1 LBL1 fc1 g1 ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1 ->
    gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 (LB ++ LBL1) ->
    GzUngetcInvP.INV g1 ->
    rw_cells DUSImg.psegsUS m1 (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] -> stk DUSImg.psegsUS m1 lo (q - 32) ->
    mem_inv DUSImg.psegsUS m1 ->
    GzHandleSU.gz_ptrU p -> 0 <= c < 2^31 -> 0 < gz_have g1 < 2 * gz_size g1 -> gz_next g1 = 0 ->
    evt DUSImg.psegsUS
      (ug_post p g d LB LBL m_pre ra0 (Z_to_bv 64 q) gp tp sv0 sv1 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B
         ((c, GzRdOpsM.gz_push c (GzRdOpsM.gz_slide g1)), d1) st1)
      (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
               s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrUS.f_gzungetc + 176)) fc1 None m1
          (seg_rom DUSImg.psegsUS)).
  Proof using HD32 GZ_RHEAP_BELOW GZ_RHEAP_POS GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RHEAP_HSTORE GZ_RPRES_X
    GZ_RAUXV_HSTORE GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP FDH FIH
    GZ_RHEAP_DISJ.
    intros m_pre m m1 st d LB LBL tp fc lo B q p c g st1 d1 LBL1 fc1 g1 ra gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
      s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 F Q64 PRE MUp WMp ACC1 Hrep1 HIH1 HINV FR ST MI HPU Hcr Hhv
      Hnx.
    set (L1 := bmapS (DState.d_blocks d1) LBL1) in *.
    assert (USP : bv_unsigned (Z_to_bv 64 q) = q) by (rewrite unsigned_lit by lia; reflexivity).
    pose proof PRE as PRE0.
    destruct PRE0 as ((_ & _ & _ & _ & _ & (_ & _ & HLOD & _ & _ & _) & _ & _ & HATOP & _) & _).
    rewrite USP in HLOD.
    pose proof ACC1 as ACC0. destruct ACC0 as (((_ & _ & _ & RH1 & _) & _) & _).
    pose proof HINV as (Hrh & Hrdw & Hmok & Hcp & Hea & Hs0 & Hrg).
    pose proof Hrh as Hrh0. destruct Hrh0 as (Hm & _ & Hbuf & _).
    destruct Hbuf as [(E0 & _)|(_ & bi & ii & bo & oo & Hin0 & Hli & Hout & Hlo)]; [lia|].
    pose proof Hrep1 as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & Hcl & L1' & L2 & L3 & L4 & Hrg' & Hrest & _ & _ & Hap).
    pose proof HIH1 as (HND & HIN & HINJ).
    destruct Hself as (kS & LkS & AkS & SkS).
    destruct (HIN (gz_self g1) ltac:(unfold gz_blks; left; reflexivity)) as (kS' & LkS' & IkS).
    rewrite LkS in LkS'. injection LkS' as <-.
    pose proof (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 kS RH1 IkS) as (BS0 & BS1 & BS2).
    destruct Hrest as (_ & _ & _ & Hbo & _).
    assert (HB1 : gz_bufs g1 = true) by (unfold gz_bufs; apply negb_true_iff, Z.eqb_neq; lia).
    destruct (Hbo HB1) as [_ HBO]. rewrite Hout in HBO.
    unfold gz_out_live in HBO. rewrite Hm, Z.eqb_refl in HBO.
    replace (0 <? gz_have g1) with true in HBO by (symmetry; apply Z.ltb_lt; lia). cbn [fst snd] in HBO.
    pose proof HBO as HBO0. destruct HBO0 as ((kO & LkO & AkO & SkO) & (NX0 & NXH) & HIL & _).
    pose proof (GzStateP.in_owned_out g1 bo oo Hout) as IOo.
    assert (IOb : In bo (gz_blks g1)) by exact (GzUngetcRepU.owned_blks g1 bo IOo).
    destruct (HIN _ IOb) as (kO' & LkO' & IkO). rewrite LkO in LkO'. injection LkO' as <-.
    pose proof (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 kO RH1 IkO) as (BO0 & BO1 & BO2).
    pose proof (GZ_RHEAP_POS st1 (LB ++ LBL1) m1 kO RH1 IkO) as BOP.
    pose proof (Hap bo kO IOo LkO) as APo.
    destruct (ug_buf_whole m1 L1 bo oo oa (gz_next g1) (gz_next g1 + gz_have g1) HBO) as (o & Hold & Lo).
    assert (HNS : bo <> gz_self g1).
    { intros E. subst bo. rewrite LkS in LkO. injection LkO as <-. lia. }
    pose proof (ug_handle_disj st1 (LB ++ LBL1) m1 L1 g1 RH1 HIH1 bo (gz_self g1) kO kS IOb
                  ltac:(unfold gz_blks; left; reflexivity) HNS LkO LkS) as DJ.
    pose proof (GzUngetcRepU.ranges_facts g1 Hrg) as (RH0 & RP0 & _ & (_ & RPH) & _).
    pose proof (ug_size_bound g1 Hrh) as SZB.
    pose proof (@ATOP_lo rc) as HA0.
    set (w := length oo) in *. set (n := Z.to_nat (gz_have g1)) in *.
    assert (Hn : gz_have g1 = Z.of_nat n) by (subst n; clear - Hhv; lia).
    assert (Hw : 2 * gz_size g1 = Z.of_nat w) by (subst w; clear - Hlo; lia).
    assert (SZ : 0 < gz_size g1 <= 65536) by (clear - Hhv SZB; lia).
    assert (HV : 0 < gz_have g1 < 2^31) by (clear - Hhv SZB; lia).
    assert (HNE : gz_have g1 <> 2 * gz_size g1) by (clear - Hhv; lia).
    assert (N0 : (0 < n)%nat) by (clear - Hn Hhv; lia).
    assert (NW : (n < w)%nat) by (clear - Hn Hw Hhv; lia).
    assert (OA0 : 0 < oa) by (clear - BOP AkO; lia).
    assert (OAL : oa + Z.of_nat w <= lo) by (clear - AkO SkO BO2 HATOP; subst w; lia).
    assert (POS : - 2^32 <= gz_pos g1 < 2^63) by (clear - RP0 RPH RH0; lia).
    assert (PL : p + 248 <= lo) by (clear - AkS SkS BS2 HATOP; lia).
    assert (LQ : lo <= q - 32) by (clear - HLOD HD32; lia).
    assert (DJ' : oa + Z.of_nat w <= p \/ p + 248 <= oa) by (clear - DJ AkO SkO AkS SkS; subst w; lia).
    eapply GzUngetcWalkU.gzungetc_haveN_U; [exact Hm | exact HV | exact SZ | exact HNE | exact Hcl | exact L1' | exact L2
      | exact L3 | exact L4 |].
    intros a0z.
    eapply GzUngetcSlideU.gzungetc_slide_U with (lo := lo) (q := q) (g := g1) (oa := oa) (o := o) (w := w) (n := n);
      [exact Hm | exact Hn | exact Hw | exact N0 | exact NW | exact (proj2 SZ) | exact Hnx | exact Lo | exact OA0
      | exact OAL | exact POS | exact Hcr | exact HPU | exact PL | exact LQ | exact Q64 | exact DJ' | exact Hcl
      | exact L1' | exact L2 | exact L3 | exact L4 | exact Hold | exact FR | exact ST | exact MI |].
    intros m' a0' a1' a2' a3' a4' MU' WM' MI' ST' FR' Hc' Hnew.
    pose proof (GzUngetcInvP.ungetc_inv_slide_push c g1 Hcr HINV Hhv Hnx) as HINV'.
    destruct HINV' as (Rh' & Rw' & _ & Rc' & _ & R0' & _).
    assert (HSW : forall a, (p <= a < p + 248 \/ gz_blks_fp L1 (gz_owned g1) a) -> 0 <= a < ATOP).
    { intros a [Ha | (b & k & Ib & Lb & Hk)]; [clear - Ha AkS SkS BS0 BS2; lia|].
      destruct (HIN b (GzUngetcRepU.owned_blks g1 b Ib)) as (k' & Lk' & Ik). rewrite Lb in Lk'. injection Lk' as <-.
      destruct (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 k RH1 Ik) as (K0 & K1 & K2). clear - Hk K0 K1 K2; lia. }
    pose proof (@ATOP_hi rc) as AH.
    eapply (ug_ret_U m_pre m m1 m' st d LB LBL tp fc lo B q p g st1 d1 LBL1 fc1 g1
              (GzRdOpsM.gz_push c (GzRdOpsM.gz_slide g1))
              (fun a => (p <= a < p + 4) \/ (p + 8 <= a < p + 24) \/ (p + 92 <= a < p + 96)
                        \/ (oa <= a < oa + Z.of_nat w)) c);
      [exact Q64 | exact PRE | exact MUp | exact WMp | exact ACC1 | exact Hrep1 | exact HIH1 | | | exact WM'
      | exact MI' | exact FR' | exact ST' | | exact Rh' | exact Rw' | exact Rc' | exact R0'].
    - intros a [Ha | [Ha | [Ha | Ha]]]; [left; clear - Ha; lia | left; clear - Ha; lia | left; clear - Ha; lia |].
      right. exists bo, kO. split; [exact IOb|]. split; [exact HNS|]. split; [exact LkO|].
      clear - Ha AkO SkO; subst w; lia.
    - intros x _ H2. apply MU'. cbn [Frame.outside]. repeat split; try exact I; clear - H2; lia.
    - apply (GzUngetcRepU.ungetc_rep_slide_push gz_defrep gz_infrep FDH FIH m1 m' L1 p g1 c o w n pa ma ia oa nx nx
               st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hrep1 Hcr HINV Hhv Hnx Hn Hw Hcl).
      + rewrite (GzUngetcRepU.ungetc_cells_slide_push c g1 w n pa ma ia oa nx st0 jk hw ef rs fn ni no ao
                   pad1 pad2 zr1 zr2 Hrg Hn Hw ltac:(clear - NW; lia)). exact Hc'.
      + clear - OA0; lia.
      + exact Hold.
      + exact Hnew.
      + intros a Ha Hw' Hb. pose proof (HSW a Ha) as HA. unfold gz_state_w in Hw'.
        apply MU'. rewrite Mem.wa_unsigned by (clear - HA AH; lia).
        cbn [Frame.outside]. repeat split; try exact I; clear - Hw' Hb; lia.
      + exact WM'.
      + exact HND.
      + intros b1 b2 k1 k2 I1 I2 NE Lb1 Lb2.
        exact (ug_handle_disj st1 (LB ++ LBL1) m1 L1 g1 RH1 HIH1 b1 b2 k1 k2 I1 I2 NE Lb1 Lb2).
  Qed.

   
  Lemma ug_ret_same_U : forall (m_pre m m1 : mem) (st : PState) (d : DS) (LB LBL : list block) (tp : word)
      (fc : bv 32) (lo B q p : Z) (g : gzst) (st1 : PState) (d1 : DS) (LBL1 : list block) (fc1 : bv 32) (g1 : gzst)
      (v : Z)
      (ra gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 : word)
      (F : bvmap 5 word),
    0 <= q < 2^64 ->
    @GzCallP.gz_call_pre rc DUSImg.psegsUS SB RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZUNGETC_DEPTH_SU
      GzRdOpsP.GZUNGETC_TICKS_W m_pre st d LB LBL ra0 (Z_to_bv 64 q) tp fc lo B ->
    Frame.munch [(q - 32, q)] m_pre m -> Frame.wmono DUSImg.psegsUS m_pre m ->
    ACC (Z_to_bv 64 (q - 32)) tp LB LBL lo B p (fun _ => False) m d g st1 d1 m1 LBL1 fc1 g1 ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1 ->
    gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 (LB ++ LBL1) ->
    GzUngetcInvP.INV g1 ->
    rw_cells DUSImg.psegsUS m1 (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] -> stk DUSImg.psegsUS m1 lo (q - 32) ->
    mem_inv DUSImg.psegsUS m1 ->
    evt DUSImg.psegsUS
      (ug_post p g d LB LBL m_pre ra0 (Z_to_bv 64 q) gp tp sv0 sv1 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B ((v, g1), d1) st1)
      (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (GzReadP.wz v) s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrUS.f_gzungetc + 468)) fc1 None m1 (seg_rom DUSImg.psegsUS)).
  Proof using HD32 GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RHEAP_HSTORE GZ_RPRES_X GZ_RAUXV_HSTORE
    GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP.
    intros m_pre m m1 st d LB LBL tp fc lo B q p g st1 d1 LBL1 fc1 g1 v ra gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
      s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 F Q64 PRE MUp WMp ACC1 Hrep1 HIH1 HINV FR ST MI.
    pose proof HINV as (Hrh & Hrdw & Hmok & Hcp & Hea & Hs0 & Hrg).
    exact (ug_ret_U m_pre m m1 m1 st d LB LBL tp fc lo B q p g st1 d1 LBL1 fc1 g1 g1 (fun _ => False) v ra gp t0 t1 t2
             s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 F Q64 PRE MUp WMp
             ACC1 Hrep1 HIH1 (fun a H => match H with end) (fun x _ _ => eq_refl) (Frame.wmono_refl _ _) MI FR ST
             Hrep1 Hrh Hrdw Hcp Hs0).
  Qed.

   
  Lemma ug_tail_full_serious_U : forall (m_pre m m1 : mem) (st : PState) (d : DS) (LB LBL : list block) (tp : word)
      (fc : bv 32) (lo B q p : Z) (g : gzst) (st1 : PState) (d1 : DS) (LBL1 : list block) (fc1 : bv 32) (g1 : gzst)
      (ra gp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 : word)
      (F : bvmap 5 word),
    0 <= q < 2^64 ->
    @GzCallP.gz_call_pre rc DUSImg.psegsUS SB RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZUNGETC_DEPTH_SU
      GzRdOpsP.GZUNGETC_TICKS_W m_pre st d LB LBL ra0 (Z_to_bv 64 q) tp fc lo B ->
    Frame.munch [(q - 32, q)] m_pre m -> Frame.wmono DUSImg.psegsUS m_pre m ->
    ACC (Z_to_bv 64 (q - 32)) tp LB LBL lo B p (fun _ => False) m d g st1 d1 m1 LBL1 fc1 g1 ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1 ->
    gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 (LB ++ LBL1) ->
    GzUngetcInvP.INV g1 ->
    rw_cells DUSImg.psegsUS m1 (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] -> stk DUSImg.psegsUS m1 lo (q - 32) ->
    mem_inv DUSImg.psegsUS m1 ->
    0 < gz_size g1 -> gz_have g1 = 2 * gz_size g1 -> GzReadM.gz_serious g1 = true ->
    evt DUSImg.psegsUS
      (ug_post p g d LB LBL m_pre ra0 (Z_to_bv 64 q) gp tp sv0 sv1 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B
         ((-1, g1), d1) st1)
      (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (-1)) s3 s4
               s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrUS.f_gzungetc + 176)) fc1 None m1
          (seg_rom DUSImg.psegsUS)).
  Proof using HD32 GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RHEAP_HSTORE GZ_RPRES_X GZ_RAUXV_HSTORE
    GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP.
    intros m_pre m m1 st d LB LBL tp fc lo B q p g st1 d1 LBL1 fc1 g1 ra gp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3
      s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 F Q64 PRE MUp WMp ACC1 Hrep1 HIH1 HINV FR ST MI Hsz Hfull
      Hser.
    pose proof HINV as (Hrh & Hrdw & Hmok & Hcp & Hea & Hs0 & Hrg).
    pose proof Hrh as Hrh0. destruct Hrh0 as (Hm & _).
    destruct (ug_serious_ne g1 Hser) as [N0 N5].
    pose proof Hrep1 as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & Hcl & L1' & L2 & L3 & L4 & _).
    pose proof Hrg as Hrg0.
    destruct Hrg0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rer & _).
    unfold gz_s32 in Rer.
    pose proof (ug_size_bound g1 Hrh) as SZB.
    eapply GzUngetcWalkU.gzungetc_haveF_U; [exact Hm | clear - Hsz SZB; lia | exact Hfull | exact Hcl | exact L1'
      | exact L2 | exact L3 | exact L4 |].
    intros a0x a1x a3x.
    eapply GzUngetcWalkU.gzungetc_full_serious_U; [exact Hm | exact Rer | exact N0 | exact N5 | exact Hcl | exact L1'
      | exact L2 | exact L3 | exact L4 |].
    intros a0' a1'.
    exact (ug_ret_same_U m_pre m m1 st d LB LBL tp fc lo B q p g st1 d1 LBL1 fc1 g1 (-1) ra gp t0 t1 t2 (Z_to_bv 64 p)
             s1 a0' a1' a2 a3x a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 F Q64 PRE MUp WMp
             ACC1 Hrep1 HIH1 HINV FR ST MI).
  Qed.
End CaseGU.
