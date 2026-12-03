(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface RT_rep RT_artfacts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Arr FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzLibContractsB RtCalleesB IcptGz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import GzDeflCallsB GzWriteContractsB GzWriteCallsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzEnvB GzObsB GzZrdB GzZriB GzFkA GzStackB GzCalleesB GzFqB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require GzWriteB GzDRstB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzDeflB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require PGzinitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzI Require IInstance IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import GzCloseContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iclifts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Z_trees_iface Z_dresetA L_libA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Zlib_iface ZA_kit Z_dimgA Zg_defl_ifaceA Z_fwA Z_deflateA ZA_env Z_defl_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview ZG_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDAB Require Import DAB_Zrd DAB_Stmt4 DAB_Q2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDA Require Import Br_qzd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require GzDeflAM GzDInitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDAB Require DAB_DReset.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDAA Require DAA_DInit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Zg_dinit_ifaceGA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require F_achk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzWA Require Import WA_DInit2m.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzCalleeTabB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import ArtIsn I_rtaGz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_xfacts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Zg_defl_closedA Zg_defl_closed2A Z_trees_closedA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDAB Require DAB_TopHR DAB_TrAlign DAB_ParStmt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require PGz_errorB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import IcptSnB KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import GzLeafB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require GzCCalleesB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import ArtIsnSn.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section CompPrem.
Context {DS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Ceiling -> Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : Ceiling -> DS -> M GSt Z.
Variable i_init2 : Ceiling -> M GSt ((IRealS.istate gptr) + Z).
Variable i_inflate : (IRealS.istate gptr) -> list Z -> Z -> M GSt ((IRealS.istate gptr) * Z * list Z * Z * option (list Z)).
Variable i_reset : (IRealS.istate gptr) -> (IRealS.istate gptr).
Variable i_end : Ceiling -> (IRealS.istate gptr) -> M GSt Z.
Variable dx : DS -> deflate_state.
Variables (ds dw dp dh db : DS -> gptr).
Local Notation dinv := dinvq.
Variables (d_tin d_tout : DS -> Z).
Local Notation cstack_of := cstackA.
Local Notation crC := 1%Z.
Local Notation crK := 12%Z.
Local Notation crphi := (fun d : DS => Z.max 0 ((3 * WcA (dx d) + 16382) / 16383)).
Variable CE : Ceiling.
Local Notation cfk_of := cfkA.
Local Notation psi := (psiA dx crphi).
Local Notation KR := 9%Z.
Local Notation KP := 3%Z.
Local Ltac tab := vm_compute; first [ lia | discriminate | (intro; discriminate) | constructor ].

Local Notation GOPSC := (@gzops CE DS (IRealS.istate gptr) strerror vsnprintf (d_init2 CE) d_deflate d_reset d_params (d_end CE)
                           (i_init2 CE) i_inflate i_reset (i_end CE)).

(** ** The credit *)
Lemma CEQ1 : crC = 1.
Proof. reflexivity. Qed.
Lemma KP3 : 3 <= KP.
Proof. lia. Qed.

Lemma cp_psi_lo : forall d n f, crC * crphi d <= psi d n f.
Proof. intros d n f. unfold psiA. pose proof (fqx_rng (dx d) n f). lia. Qed.

Lemma cp_psi_hi : forall d n f, psi d n f <= crC * crphi d + KP.
Proof. intros d n f. unfold psiA. pose proof (fqx_rng (dx d) n f). lia. Qed.

Lemma KNUM : 0 <= KR /\ KP + KR <= crK.
Proof. lia. Qed.

(** ** WRA: the gz layer's write at the instance *)
Lemma WRW : write_icontract_fileW RTA.
Proof. exact rta_write_fileW. Qed.
Lemma WRIA : write_icontract_fileA RTA.
Proof. exact rta_write_fileA. Qed.
Lemma WRIANC : write_icontract_fileA_nc RTA.
Proof. exact rta_write_fileA_nc. Qed.

Lemma cp_wra : write_ok_specA GOPSC gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of wr_ok.
Proof.
  eapply GzWriteB.gA_write_ok_specA;
    first [ exact rta_art_facts | exact WRW | exact WRIANC | (intros; reflexivity) | reflexivity ].
Qed.

(** ** The stream record's facts (abstract here, as in the A text) *)
Variable sdx : DS -> deflate_state -> DS.
Hypothesis DX_SDX : forall d x, dx (sdx d x) = x.
Hypothesis PTR_SDX : forall d x, ds (sdx d x) = ds d /\ dw (sdx d x) = dw d /\ dp (sdx d x) = dp d
                                 /\ dh (sdx d x) = dh d /\ db (sdx d x) = db d.
Hypothesis DTIN : d_tin = d_tinA dx.
Hypothesis DTOUT : d_tout = d_toutA dx.
Hypothesis GRESET : forall d, gd_reset GOPSC d = GzDRstB.gd_reset_ofA dx sdx d.

(** ** DRESA: deflateReset at the instance (GzBInst/GzDRstB) *)
Lemma AXF : art_xfacts RTA.
Proof. exact rta_art_xfacts. Qed.
Lemma MSET : memset_icontract RTA e_asan_memset.
Proof. exact rta_asan_memset. Qed.
(** The runtime's contracts (the halts instance passes GzBT RcaR.RCA) *)
Variable RC : rt_contracts RTA.
Lemma TRINIT : Z_trees_iface.tr_init_cpsA RTA.
Proof. exact (Z_trees_closedA.tr_init_closedA RTA RC). Qed.
Lemma STKR : Z_dresetA.ZA_DR_STACK <= cstack_of CDeflateReset.
Proof. tab. Qed.
Lemma FKR : (ZA_FRAMES <= cfk_of CDeflateReset)%nat.
Proof. tab. Qed.
Lemma FKD : (ZA_FRAMES <= cfk_of CDeflate)%nat.
Proof. tab. Qed.
Lemma PHI : forall d, dinv (dx d) -> crphi d = (3 * WcA (dx d) + 16382) / 16383.
Proof.
  intros d HD. cbv beta. apply Z.max_r.
  destruct (GzDeflAM.m_dfld (dx d) HD) as (_ & HL & HS & HM).
  unfold WcA. pose proof (Z.div_pos (ds_sym_next (dx d)) 3 HS ltac:(lia)). apply Z.div_pos; lia.
Qed.

Lemma cp_hphi : forall d, 0 <= crphi d.
Proof. intro d. apply Z.le_max_l. Qed.
Lemma ENV_MI : forall c s m O sp tp lo, genvA c s m O sp tp lo -> mem_inv bsegs m.
Proof. intros c s m O sp tp lo H. destruct H as (_ & _ & _ & _ & MI & _). exact MI. Qed.
Lemma ENV_LIB : forall c s m O sp tp lo, genvA c s m O sp tp lo -> L_libA.LIB_A m.
Proof. exact gA_lib. Qed.

Lemma DR_GZ : forall x, dinv x -> ds_gzhead x = 0.
Proof. intros x [[[W _] _] _]. destruct W; assumption. Qed.

Local Ltac cpc :=
  first [ exact DX_SDX | exact PTR_SDX | exact GRESET | exact rta_art_facts | exact AXF | exact MSET | exact TRINIT
        | exact STKR | exact FKR | exact FKD | exact PHI | exact ENV_MI | exact ENV_LIB | exact DR_GZ
        | exact (proj1 KNUM) | exact DAB_DReset.dinvq_dr_ok | exact DAB_DReset.dinvq_reset_q
        | exact DAB_DReset.dinvq_reset_live | (eapply gA_law_A_keep; exact rta_art_facts)
        | exact gA_owned_align | exact gA_owned_align8
        | (intros; reflexivity) | reflexivity | lia ].

Lemma cp_dresa : dreset_cspecA GOPSC gaddr (zrdA gaddr dx ds dw dp dh db dinv) d_tin d_tout (dblocksA ds dw dp dh db)
  genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of cfk_of crC crphi KR.
Proof. rewrite DTIN, DTOUT. eapply GzDRstB.gA_dreset_cspecA_inst; cpc. Qed.

(** ** DEFLA: deflate at the instance (GzBInst/GzDeflB) *)
Hypothesis GDEFL : forall d inb ao flush, gd_deflate GOPSC d inb ao flush = gd_deflate_ofA dx sdx d inb ao flush.
Lemma DEFL_CPS : deflate_in_cpsG4 RTA.
Proof.
  (* f6n (after t26's red here): DAB_TopHR's B form takes no tr_flush_bits / memcpy (B's pending arm is G's cut_p1G) *)
  exact (DAB_TopHR.deflate_in_proofG4_hr RTA rta_art_facts (Zg_defl_closedA.fill_window_closedG RTA RC)
           (Z_trees_closedA.tr_flush_block_closedA RTA RC)
           (Zg_defl_closedA.flush_pending_closedG RTA RC) (Zg_defl_closedA.deflate_stored_closedG RTA RC)
           (Zg_defl_closed2A.deflate_fast_closedG RTA RC) (Zg_defl_closedA.deflate_slow_closedG RTA RC)
           (DAB_TrAlign.tr_align_specA RTA rta_art_facts) (Zg_defl_closedA.tr_stored_block_closedG RTA RC)
           (rc_asan_memset RTA RC)).
Qed.
(** deflateParams' machine statement at RTA, DEFL_CPS's twin *)
Lemma DPARAMS_CPS : DAB_ParStmt.deflateParams_cpsA RTA.
Proof.
  (* f6n: B deflateParams takes no art_xfacts either *)
  exact (DAB_TopHR.deflateParams_proofA_hr RTA rta_art_facts (Zg_defl_closedA.fill_window_closedG RTA RC)
           (Z_trees_closedA.tr_flush_block_closedA RTA RC)
           (Zg_defl_closedA.flush_pending_closedG RTA RC) (Zg_defl_closedA.deflate_stored_closedG RTA RC)
           (Zg_defl_closed2A.deflate_fast_closedG RTA RC) (Zg_defl_closedA.deflate_slow_closedG RTA RC)
           (DAB_TrAlign.tr_align_specA RTA rta_art_facts) (Zg_defl_closedA.tr_stored_block_closedG RTA RC)
           (rc_asan_memset RTA RC)).
Qed.
Lemma STKD : ZA_DEFL_STACK <= cstack_of CDeflate.
Proof. tab. Qed.
Hypothesis IO : forall (Σ : rts RTA) c s m O sp tp lo S ni no d (inb w : list Z),
  env_A gaddr genvA clA_live clA_frames RTA Σ c s m O sp tp lo -> ART RTA Σ m -> call_ok RTA Σ m sp lo ->
  lo <= bv_unsigned sp - cstack_of CDeflate -> 0 < zlen w < 2 ^ 31 -> zlen inb < 2 ^ 31 ->
  (inb = [] \/ ni + zlen inb <= no \/ no + zlen w <= ni) ->
  owned_in gaddr O ((S, S + ZSTREAM_SIZE) :: (no, no + zlen w) :: fp_of gaddr (dblocksA ds dw dp dh db d)) ->
  disjoint_from ((S, S + ZSTREAM_SIZE) :: fp_of gaddr (dblocksA ds dw dp dh db d)) no (zlen w) ->
  in_placeA gaddr (dblocksA ds dw dp dh db) O sp S ni d inb m ->
  dlay_below (dl_io (dlayI ds dw dp dh db S d) ni no) lo (bv_unsigned sp)
  /\ dio_sep haI (dl_io (dlayI ds dw dp dh db S d) ni no) (zlength (map (fun v => v mod 256) inb)) (Z.of_nat (length (gz_bytes w))) lo
       (bv_unsigned sp)
  /\ (map (fun v => v mod 256) inb = [] \/ in_chunk (rt_live RTA Σ) ni (zlength (map (fun v => v mod 256) inb))
      \/ in_stk RTA Σ (bv_unsigned sp) ni (zlength (map (fun v => v mod 256) inb)))
  /\ (gz_bytes w = [] \/ in_chunk (rt_live RTA Σ) no (Z.of_nat (length (gz_bytes w)))).

Local Ltac cpd :=
  first [ exact DX_SDX | exact PTR_SDX | exact GDEFL | exact DEFL_CPS | exact GzDeflAM.m_dpath | exact STKD | exact FKD
        | exact PHI | exact GzDeflAM.m_dzok | exact GzDeflAM.m_dfld | exact GzDeflAM.m_dcore | exact GzDeflAM.m_dlsf
        | exact rta_art_facts | exact ENV_MI | exact ENV_LIB | exact IO | exact GzDeflAM.m_dlive | exact GzDeflAM.m_dfin
        | exact GzDeflAM.m_drc | exact GzDeflAM.m_dall | exact GzDeflAM.m_dbuf
        | (eapply gA_law_A_keep; exact rta_art_facts) | exact gA_owned_align | exact gA_owned_align8
        | (intros; reflexivity) | reflexivity | lia ].

Lemma cp_defla : deflate_cspecA GOPSC gaddr (zrdA gaddr dx ds dw dp dh db dinv) d_tin d_tout (dblocksA ds dw dp dh db)
  genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of cfk_of crC psi.
Proof. rewrite DTIN, DTOUT. eapply gA_deflate_cspecA; cpd. Qed.

(** ** INITA: gz_init at the instance *)
Variables (i_tin i_tout : (IRealS.istate gptr) -> Z).
Variable xs : gz_xcA -> Z.
Local Notation crPHI0 := 0%Z.
Variable lv_of : gz_fn -> nat.
Variable CRD : Z.
Local Notation STK := (gstkA cstack_of xs).
Lemma HPHI0 : 0 <= crPHI0.
Proof. lia. Qed.
Hypothesis ZRDW : zrd_weak_law (zrdA gaddr dx ds dw dp dh db dinv).
Lemma MALLOCA : malloc_specA GOPSC gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of.
Proof.
  eapply gA_malloc_specA;
    first [ exact rta_art_facts | exact (rc_malloc RTA RC) | exact ArtIsn.rta_live_shadow | (intros; reflexivity)
          | reflexivity ].
Qed.
Lemma FREEA : free_specA GOPSC gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of.
Proof.
  eapply gA_free_specA; first [ exact rta_art_facts | exact (rc_free RTA RC) | (intros; reflexivity) | reflexivity ].
Qed.
Lemma MAL : malloc_contract RTA.
Proof. exact (rc_malloc RTA RC). Qed.
Lemma AF_LSH : forall Σ m p n, ART RTA Σ m -> In (p, n) (rt_live RTA Σ) ->
  p + n <= F_achk.SHADOW_LO \/ F_achk.SHADOW_HI <= p.
Proof. exact ArtIsn.rta_live_shadow. Qed.
Lemma AF_LHI : forall Σ m p n, ART RTA Σ m -> In (p, n) (rt_live RTA Σ) -> SEGTOP_A <= p.
Proof. exact ArtIsn.rta_live_segtop. Qed.
Variable mk : deflate_state -> gptr -> gptr -> gptr -> gptr -> gptr -> DS.
Hypothesis MK : forall x a b c e f, dx (mk x a b c e f) = x /\ ds (mk x a b c e f) = a /\ dw (mk x a b c e f) = b
  /\ dp (mk x a b c e f) = c /\ dh (mk x a b c e f) = e /\ db (mk x a b c e f) = f.
Hypothesis GINIT : forall level strategy, gd_init2 GOPSC level strategy = GzDInitB.gd_init2_ofA mk level strategy.
Lemma STKI : ZA_STACK <= cstack_of CDeflateInit2_.
Proof. tab. Qed.
Lemma FKI : (ZA_FRAMES <= cfk_of CDeflateInit2_)%nat.
Proof. tab. Qed.
Hypothesis CRD_GE : ZA_DINITG_COST <= CRD.
Hypothesis PHI_INIT : forall G lv st a b c e f, crphi (mk (dinitG2_of G lv st) a b c e f) <= crPHI0.

Lemma cp_dinv_init : forall G lv st, 0 <= lv <= 9 -> 0 <= st <= 4 -> dinv (dinitG2_of G lv st).
Proof. intros G lv st H1 H2. unfold dinitG2_of. apply DAA_DInit.dinvq_init; assumption. Qed.

Local Ltac cpi :=
  first [ exact rta_art_facts | exact AXF | exact MAL | exact MSET | exact TRINIT | exact AF_LSH | exact AF_LHI
        | exact gA_nstep_obs | exact MK | exact GINIT | exact cp_dinv_init | exact STKI | exact FKI | exact CRD_GE
        | exact PHI_INIT | exact ENV_LIB | (intros; reflexivity) | reflexivity | lia ].

Lemma cp_dinita : dinit2_cspecA GOPSC gaddr (zrdA gaddr dx ds dw dp dh db dinv) d_tin d_tout (dblocksA ds dw dp dh db)
  genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of cfk_of crphi CRD crPHI0.
Proof. rewrite DTIN, DTOUT. eapply GzDInitB.gA_dinit2_cspecA; cpi. Qed.

Hypothesis HCRE : mcost 1 <= cr_pcr FGz_error.
Hypothesis HLVE : (1 <= lv_of FGz_error)%nat.
Hypothesis SNP : snprintf3_cspecA gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of.
Lemma LITS : ro_litA RTA 0x21240 7 /\ ro_litA RTA 0x21260 3.
Proof.
  split; unfold ro_litA; (split; [lia|]); (split; [unfold SEGTOP_A; lia|]);
    intros Σ0 m0 HA0; pose proof (af_acc_lits RTA rta_art_facts Σ0 m0 HA0) as H; rewrite Forall_forall in H;
    first [ apply (H (0x21240, 7)) | apply (H (0x21260, 3)) ]; unfold ACC_LITS; repeat (first [left; reflexivity | right]).
Qed.
Hypothesis HRESI : (cfk_of CDeflateInit2_ <= fk_pcr FGz_init)%nat /\ (fk_pcr FGz_error <= fk_pcr FGz_init)%nat
                   /\ 0 <= CRD /\ 0 <= cr_pcr FGz_error
                   /\ 2 * 134217728 + CRD + cr_pcr FGz_error <= cr_pcr FGz_init
                   /\ (7 + lv_of FGz_error <= lv_of FGz_init)%nat.

Local Ltac stk3 :=
  cbn [gstkA];
  match goal with |- _ <= ?h _ _ => unfold h end; unfold frA, lmaxA; cbn [fold_right];
  pose proof (leafA_rt cstack_of xs);
  repeat match goal with
         | |- context [cstack_of ?c] =>
             lazymatch goal with
             | _ : cstack_of c <= leafA cstack_of xs |- _ => fail
             | _ => pose proof (leafA_cs cstack_of xs c)
             end
         end;
  lia.

Lemma ERRA : gz_error_stmtA GOPSC gpcA STK gaddr genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_of.
Proof.
  eapply PGz_errorB.gz_error_okA with (cpc_of := cpcA) (cstack_of := cstack_of) (client := gclientA);
  first [ exact HCRE | exact HLVE | exact SNP | exact LITS | exact MALLOCA | exact FREEA
        | (eapply GzCCalleesB.gA_strlen_cspecA; first [ exact rta_art_facts | exact rta_strlen | reflexivity ])
        | exact gA_env_laws | exact rta_art_facts | exact gA_nstep_obs | exact cstackA_nonneg
        | exact gA_owned_align | exact gA_owned_align8
        | (intros; reflexivity)
        | lazymatch goal with
          | |- _ = _ => reflexivity
          | |- _ <= _ => stk3
          end ].
Qed.

Local Ltac ci :=
  first [ exact MALLOCA | exact FREEA | exact cp_dinita | exact ERRA | exact HRESI | exact HPHI0 | exact ZRDW
        | exact gA_env_laws | exact (gA_zrd_keep gaddr dx ds dw dp dh db dinv) | exact rta_art_facts
        | exact gA_nstep_obs | exact gA_heap_below | exact gA_owned_align | (eapply gA_law_A_keep; exact rta_art_facts)
        | (apply gA_gfresh_specA; intros; reflexivity) | exact rta_asan_memset
        | exact gA_client_keep
        | (intros; reflexivity)
        | lazymatch goal with
          | |- _ = _ => reflexivity
          | |- _ /\ _ => repeat split; stk3
          | |- _ <= _ => stk3
          end ].

Lemma cp_inita : gz_init_stmtA GOPSC gpcA STK gaddr (zrdA gaddr dx ds dw dp dh db dinv) zriA d_tin d_tout i_tin i_tout
  (dblocksA ds dw dp dh db) IRealS.iblocks genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_of crphi
  crPHI0.
Proof.
  eapply PGzinitB.gz_init_okA with (cpc_of := cpcA) (cstack_of := cstack_of) (cfk_of := cfk_of) (client := gclientA)
    (CRD := CRD); ci.
Qed.

End CompPrem.

(** ** The instance's table rows for HCRE / HLVE / HRESI at this library's tables (GzBH/HarnessB's cr_pcr / fk_pcr / crd_A,
    GzBInst/GzFkA's lv_pd): the tops pass CRD := crd_A, lv_of := lv_pd. *)
Local Ltac rows := vm_compute; first [ lia | discriminate | (intro; discriminate) | constructor ].

Lemma cp_hcre : mcost 1 <= cr_pcr FGz_error.
Proof. rows. Qed.

Lemma cp_hlve : (1 <= lv_pd FGz_error)%nat.
Proof. rows. Qed.

Lemma cp_hresi : (cfkA CDeflateInit2_ <= fk_pcr FGz_init)%nat /\ (fk_pcr FGz_error <= fk_pcr FGz_init)%nat
  /\ 0 <= crd_A /\ 0 <= cr_pcr FGz_error
  /\ 2 * 134217728 + crd_A + cr_pcr FGz_error <= cr_pcr FGz_init
  /\ (7 + lv_pd FGz_error <= lv_pd FGz_init)%nat.
Proof. repeat split; rows. Qed.
