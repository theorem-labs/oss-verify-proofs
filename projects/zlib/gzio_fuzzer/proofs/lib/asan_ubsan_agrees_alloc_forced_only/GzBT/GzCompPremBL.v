(* SPDX-License-Identifier: MIT *)

                                                  
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import A.Shadow B.RT_iface B.RT_rep B.RT_artfacts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Arr FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzB.GzContractsB GzB.GzLibContractsB GzB.RtCalleesB GzB.IcptGz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBW.GzDeflCallsB GzBW.GzWriteContractsB GzBW.GzWriteCallsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBInst.GzEnvB GzBInst.GzObsB GzBInst.GzZrdB GzBInst.GzZriBL GzBInst.GzFkA GzBInst.GzStackB GzBInst.GzCalleesB GzBInst.GzFqB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzBInst.GzWriteB GzBInst.GzDRstB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBInst.GzDeflB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzBW.PGzinitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzI Require IInstance IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBH.HarnessB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBS.GzCloseContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import B.RT_iclifts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require B.Z_trees_iface B.Z_dresetA B.L_libA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import B.Zlib_iface B.ZA_kit A.ZG_dview A.ZG_drep B.Z_dimgA B.Zg_defl_ifaceA B.Z_fwA B.Z_deflateA B.ZA_env B.Z_defl_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzDAB.DAB_Zrd GzDAB.DAB_Stmt4 GzDAB.DAB_Q2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import Br_qzd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzBInst.GzDeflAM GzBInst.GzDInitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzDAB.DAB_DReset GzDAA.DAA_DInit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import B.Zg_dinit_ifaceGA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require B.F_achk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzWA Require Import WA_DInit2m.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBInst.GzCalleeTabB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzB.ArtIsn GzB.I_rtaGz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import B.RT_xfacts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require B.Zg_defl_closedA B.Zg_defl_closed2A B.Z_trees_closedA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzDAB.DAB_TopHR GzDAB.DAB_TrAlign.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzBS.PGz_errorB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzB.IcptSnB GzB.KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBS.GzLeafB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzBInst.GzCCalleesB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzB.ArtIsnSn.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzC3B.ISn GzC3B.ISnBr.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section CompPremL.
Context {DS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Ceiling -> Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : Ceiling -> DS -> M GSt Z.
Variable i_init2 : Ceiling -> M GSt (gptr + Z).
Variable i_inflate : gptr -> list Z -> Z -> M GSt (gptr * Z * list Z * Z * option (list Z)).   (* [gzat14] GzOps gi_inflate is monadic at the 1.4 model *)
Variable i_reset : gptr -> gptr.
Variable i_end : Ceiling -> gptr -> M GSt Z.
Variable dx : DS -> deflate_state.
Variables (ds dw dp dh db : DS -> gptr).
Local Notation dinv := dinvq.
Variables (d_tin d_tout : DS -> Z).
Local Notation cstack_of := cstackA.
(** The instance's credit numbers (GzDeflCallsB's header: C = 1, K = 12, PHI0 = 0; KP = 3, KR = 9) and the deflate
    credit that GzDeflB / GzDRstB take. *)
Local Notation crC := 1%Z.
Local Notation crK := 12%Z.
Local Notation crphi := (fun d : DS => Z.max 0 ((3 * WcA (dx d) + 16382) / 16383)).
Variable CE : Ceiling.
Local Notation cfk_of := cfkA.
Local Notation psi := (psiA dx crphi).
Local Notation KR := 9%Z.
Local Notation KP := 3%Z.
Local Ltac tab := vm_compute; first [ lia | discriminate | (intro; discriminate) | constructor ].

Local Notation GOPSC := (@gzops CE DS gptr strerror vsnprintf (d_init2 CE) d_deflate d_reset d_params (d_end CE)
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
Proof. exact (GzWriteB.gA_write_ok_specA RTA WRW WRIANC GOPSC (fun fd bs => eq_refl) cpcA cstack_of eq_refl). Qed.

(** ** The stream record's facts (at DInstance: its set_dx, gd_reset_of, gd_deflate_of, d_tin / d_tout, by
    conversion; abstract here) *)
Variable sdx : DS -> deflate_state -> DS.
Hypothesis DX_SDX : forall d x, dx (sdx d x) = x.
Hypothesis PTR_SDX : forall d x, ds (sdx d x) = ds d /\ dw (sdx d x) = dw d /\ dp (sdx d x) = dp d
                                 /\ dh (sdx d x) = dh d /\ db (sdx d x) = db d.
Hypothesis DTIN : d_tin = d_tinA dx.
Hypothesis DTOUT : d_tout = d_toutA dx.
Hypothesis GRESET : forall d, gd_reset GOPSC d = GzDRstB.gd_reset_ofA dx sdx d.

(** ** DRESA: deflateReset at the instance (GzBInst/GzDRstB); the walk's runtime facts, the table rows, phi's
    definition and the model facts at [dinv] stay open *)
Lemma AXF : art_xfacts RTA.
Proof. exact rta_art_xfacts. Qed.
Lemma MSET : memset_icontract RTA e_asan_memset.
Proof. exact rta_asan_memset. Qed.
(** The runtime's contracts (the halts instance: RCA (projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzHaltsA.v); the eq instance: GzBDrv/RcaEqW.RCA_eq) *)
Variable RC : rt_contracts RTA.
Lemma TRINIT : Z_trees_iface.tr_init_cpsA RTA.
Proof. exact (Z_trees_closedA.tr_init_closedA RTA RC). Qed.
Lemma STKR : Z_dresetA.ZA_DR_STACK <= cstack_of CDeflateReset.
Proof. vm_compute; first [ lia | discriminate | (intro; discriminate) | constructor ]. Qed.
Lemma FKR : (ZA_FRAMES <= cfk_of CDeflateReset)%nat.
Proof. vm_compute; first [ lia | discriminate | (intro; discriminate) | constructor ]. Qed.
Lemma FKD : (ZA_FRAMES <= cfk_of CDeflate)%nat.
Proof. vm_compute; first [ lia | discriminate | (intro; discriminate) | constructor ]. Qed.
Lemma PHI : forall d, dinv (dx d) -> crphi d = (3 * WcA (dx d) + 16382) / 16383.
Proof.
  intros d HD. cbv beta. apply Z.max_r.
  destruct (GzDeflAM.m_dfld (dx d) HD) as (_ & HL & HS & HM).
  unfold WcA. pose proof (Z.div_pos (ds_sym_next (dx d)) 3 HS ltac:(lia)). apply Z.div_pos; lia.
Qed.

(** The close's Hphi at the floored credit *)
Lemma cp_hphi : forall d, 0 <= crphi d.
Proof. intro d. apply Z.le_max_l. Qed.
Lemma ENV_MI : forall c s m O sp tp lo, genvA c s m O sp tp lo -> mem_inv bsegs m.
Proof. intros c s m O sp tp lo H. destruct H as (_ & _ & _ & _ & MI & _). exact MI. Qed.
(** genvA's lib cells (slot 2's ENV_LIB (a'), GzEnvB.gA_lib) *)
Lemma ENV_LIB : forall c s m O sp tp lo, genvA c s m O sp tp lo -> L_libA.LIB_A m.
Proof. exact gA_lib. Qed.

Lemma DR_GZ : forall x, dinv x -> ds_gzhead x = 0.
Proof. intros x [[[W _] _] _]. destruct W; assumption. Qed.

Lemma cp_dresa : dreset_cspecA GOPSC gaddr (zrdA gaddr dx ds dw dp dh db dinv) d_tin d_tout (dblocksA ds dw dp dh db)
  genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of cfk_of crC crphi KR.
Proof.
  rewrite DTIN, DTOUT.
  exact (GzDRstB.gA_dreset_cspecA_inst dx sdx ds dw dp dh db DX_SDX PTR_SDX GOPSC GRESET (fun _ _ => eq_refl) dinv
           genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of cfk_of crC crphi KR rta_art_facts AXF MSET TRINIT
           eq_refl STKR FKR FKD ltac:(lia) PHI (proj1 KNUM) ENV_MI ENV_LIB
           ltac:(eapply gA_law_A_keep; exact rta_art_facts) DAB_DReset.dinvq_dr_ok DAB_DReset.dinvq_reset_q DAB_DReset.dinvq_reset_live DR_GZ).
Qed.

(** ** DEFLA: deflate at the instance (GzBInst/GzDeflB); the machine statement, the path premise, the table rows,
    the IO facts and the model facts at [dinv] stay open *)
Hypothesis GDEFL : forall d inb ao flush, gd_deflate GOPSC d inb ao flush = gd_deflate_ofA dx sdx d inb ao flush.
Lemma DEFL_CPS : deflate_in_cpsG4 RTA.
Proof.
  exact (DAB_TopHR.deflate_in_proofG4_hr RTA rta_art_facts (Zg_defl_closedA.fill_window_closedG RTA RC)
           (Z_trees_closedA.tr_flush_block_closedA RTA RC)
           (Zg_defl_closedA.flush_pending_closedG RTA RC) (Zg_defl_closedA.deflate_stored_closedG RTA RC)
           (Zg_defl_closed2A.deflate_fast_closedG RTA RC) (Zg_defl_closedA.deflate_slow_closedG RTA RC)
           (DAB_TrAlign.tr_align_specA RTA rta_art_facts) (Zg_defl_closedA.tr_stored_block_closedG RTA RC)
           (rc_asan_memset RTA RC)).
Qed.
Lemma DPARAMS_CPS : DAB_ParStmt.deflateParams_cpsA RTA.
Proof.
  exact (DAB_TopHR.deflateParams_proofA_hr RTA rta_art_facts (Zg_defl_closedA.fill_window_closedG RTA RC)
           (Z_trees_closedA.tr_flush_block_closedA RTA RC)
           (Zg_defl_closedA.flush_pending_closedG RTA RC) (Zg_defl_closedA.deflate_stored_closedG RTA RC)
           (Zg_defl_closed2A.deflate_fast_closedG RTA RC) (Zg_defl_closedA.deflate_slow_closedG RTA RC)
           (DAB_TrAlign.tr_align_specA RTA rta_art_facts) (Zg_defl_closedA.tr_stored_block_closedG RTA RC)
           (rc_asan_memset RTA RC)).
Qed.
Lemma STKD : ZA_DEFL_STACK <= cstack_of CDeflate.
Proof. vm_compute; first [ lia | discriminate | (intro; discriminate) | constructor ]. Qed.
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

Lemma cp_defla : deflate_cspecA GOPSC gaddr (zrdA gaddr dx ds dw dp dh db dinv) d_tin d_tout (dblocksA ds dw dp dh db)
  genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of cfk_of crC psi.
Proof.
  rewrite DTIN, DTOUT.
  exact (gA_deflate_cspecA dx sdx ds dw dp dh db DX_SDX PTR_SDX GOPSC GDEFL dinv genvA gframeA clA_live clA_frames RTA
           gnstepA cpcA cstack_of cfk_of crC crphi DEFL_CPS GzDeflAM.m_dpath eq_refl STKD FKD ltac:(lia) PHI GzDeflAM.m_dzok GzDeflAM.m_dfld GzDeflAM.m_dcore GzDeflAM.m_dlsf
           rta_art_facts ENV_MI ENV_LIB IO (fun _ _ => eq_refl) GzDeflAM.m_dlive GzDeflAM.m_dfin GzDeflAM.m_drc GzDeflAM.m_dall GzDeflAM.m_dbuf
           ltac:(eapply gA_law_A_keep; exact rta_art_facts)).
Qed.

Variables (i_tin i_tout : gptr -> Z).
Variable xs : gz_xcA -> Z.
Local Notation crPHI0 := 0%Z.
Variable lv_of : gz_fn -> nat.
Variable CRD : Z.
Local Notation STK := (gstkA cstack_of xs).
Lemma HPHI0 : 0 <= crPHI0.
Proof. lia. Qed.
Hypothesis ZRDW : zrd_weak_law (zrdA gaddr dx ds dw dp dh db dinv).
Lemma MALLOCA : malloc_specA GOPSC gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of.
Proof. exact (GzCalleesB.gA_malloc_specA RTA rta_art_facts (rc_malloc RTA RC) rta_live_shadow gnstepA GOPSC
  (fun _ => eq_refl) cpcA cstack_of eq_refl). Qed.
Lemma FREEA : free_specA GOPSC gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of.
Proof. exact (GzCalleesB.gA_free_specA RTA rta_art_facts (rc_free RTA RC) gnstepA GOPSC (fun _ => eq_refl) cpcA
  cstack_of eq_refl). Qed.
(** DINITA at the instance (slot 3's GzBInst/GzDInitB); open: the runtime's malloc contract and two live-chunk
    facts, the stream record's constructor, deflateInit2_'s table rows, its cost and the credit at its state. *)
Lemma MAL : malloc_contract RTA.
Proof. exact (rc_malloc RTA RC). Qed.
Lemma AF_LSH : forall Σ m p n, ART RTA Σ m -> In (p, n) (rt_live RTA Σ) ->
  p + n <= OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B.F_achk.SHADOW_LO \/ OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B.F_achk.SHADOW_HI <= p.
Proof. exact rta_live_shadow. Qed.
Lemma AF_LHI : forall Σ m p n, ART RTA Σ m -> In (p, n) (rt_live RTA Σ) -> SEGTOP_A <= p.
Proof. exact rta_live_segtop. Qed.
Variable mk : deflate_state -> gptr -> gptr -> gptr -> gptr -> gptr -> DS.
Hypothesis MK : forall x a b c e f, dx (mk x a b c e f) = x /\ ds (mk x a b c e f) = a /\ dw (mk x a b c e f) = b
  /\ dp (mk x a b c e f) = c /\ dh (mk x a b c e f) = e /\ db (mk x a b c e f) = f.
Hypothesis GINIT : forall level strategy, gd_init2 GOPSC level strategy = GzDInitB.gd_init2_ofA mk level strategy.
Lemma STKI : ZA_STACK <= cstack_of CDeflateInit2_.
Proof. vm_compute; first [ lia | discriminate | (intro; discriminate) | constructor ]. Qed.
Lemma FKI : (ZA_FRAMES <= cfk_of CDeflateInit2_)%nat.
Proof. vm_compute; first [ lia | discriminate | (intro; discriminate) | constructor ]. Qed.
Hypothesis CRD_GE : ZA_DINITG_COST <= CRD.
Hypothesis PHI_INIT : forall G lv st a b c e f, crphi (mk (dinitG2_of G lv st) a b c e f) <= crPHI0.

Lemma cp_dinv_init : forall G lv st, 0 <= lv <= 9 -> 0 <= st <= 4 -> dinv (dinitG2_of G lv st).
Proof. intros G lv st H1 H2. unfold dinitG2_of. apply DAA_DInit.dinvq_init; assumption. Qed.

Lemma cp_dinita : dinit2_cspecA GOPSC gaddr (zrdA gaddr dx ds dw dp dh db dinv) d_tin d_tout (dblocksA ds dw dp dh db)
  genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of cfk_of crphi CRD crPHI0.
Proof.
  rewrite DTIN, DTOUT.
  exact (GzDInitB.gA_dinit2_cspecA RTA rta_art_facts AXF MAL MSET TRINIT AF_LSH AF_LHI gnstepA gA_nstep_obs GOPSC dx
           ds dw dp dh db mk MK GINIT dinv cp_dinv_init cpcA cstack_of cfk_of eq_refl STKI FKI crphi CRD crPHI0 CRD_GE
           PHI_INIT ENV_LIB).
Qed.
(** gz_error's open rows: its credit and live chunk (the table), snprintf and its two read-only literals. *)
Hypothesis HCRE : mcost 1 <= cr_pcr FGz_error.
Hypothesis HLVE : (1 <= lv_of FGz_error)%nat.
Lemma SNP : snprintf3_cspecA gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of.
Proof.
  eapply ISnBr.snprintf3_okA;
    first [ exact rta_art_facts | exact rta_shw_g | exact rta_live_shadow | exact rta_sn_consts | exact gA_env_laws
          | exact gA_owned_nodup | exact gA_owned_align8 | reflexivity | tab ].
Qed.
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
        | exact gA_env_laws | exact rta_art_facts | exact gA_nstep_obs | exact cstackA_nonneg | exact gA_owned_align | exact gA_owned_align8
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
        | exact (gA_gfresh_specA GOPSC gnstepA (fun _ _ => eq_refl)) | exact rta_asan_memset
        | (intros; reflexivity)
        | lazymatch goal with
          | |- _ = _ => reflexivity
          | |- _ /\ _ => repeat split; stk3
          | |- _ <= _ => stk3
          end ].

Lemma cp_inita : gz_init_stmtA GOPSC gpcA STK gaddr (zrdA gaddr dx ds dw dp dh db dinv) zriL d_tin d_tout i_tin i_tout
  (dblocksA ds dw dp dh db) IInstance.iblocks genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_of crphi
  crPHI0.
Proof.
  eapply PGzinitB.gz_init_okA with (cpc_of := cpcA) (cstack_of := cstack_of) (cfk_of := cfk_of) (client := gclientA)
    (CRD := CRD); ci.
Qed.

End CompPremL.

(** ** The instance's table rows for the section's HCRE / HLVE / HRESI, at tables (GzBH/HarnessB's cr_pcr /
    fk_pcr / crd_A, GzBInst/GzFkA's lv_pd): the tops pass CRD := crd_A, lv_of := lv_pd. *)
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
