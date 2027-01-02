(*         (ZD2_P, deflateSetDictionary,           ): the P twin of                    sd_twin, the whole call on a
   twin, as deflateSetDictionary_stmtP's evt with ZdRepP's srep_at in place of srep_def: the entry and the state check
   (ZdSetDictRawP.sd_entry), the argument checks with their Z_STREAM_ERROR return (sd_checks, sd_epi_P), then at
   wrap = 1 adler32 of the dictionary (sd_adler; the binary's adler is the model's on a canonical adler,
   ZdSetDictP5.adler_eq) and ZdSetDictP5.sd_succ1, at wrap <> 1 ZdSetDictP5.sd_succ0. The model is        's cut of
   Deflate.deflateSetDictionary_m (ZdDeqDictU4: sdm_eq, sd_mainp_eq). P's code needs no block_start bound. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz FillWinModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk Arr RunConst AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Ck Require CkLibP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Api14.   (* zlib 1.4: deflateSetDictionary14_m *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require SetDict6pD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import SetDict6uM SetDict6uN.   (* image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require LibRepP. (*    , multi-statement line missed by r39rewrite (             ): was D17b.DslSpec *) From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdRawU ZdModelU.   (* image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqDictU4.   (* image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP. (*    , multi-statement line missed by r39rewrite (             ): was D17b.DP.Zd *) From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmt2DP. (*    , multi-statement line missed by r39rewrite (             ): was D17b.DP.Zd *) From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdUpdP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdParamsP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdSetDictRawP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdSetDictP3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdSetDictP4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdSetDictP5.
Import ListNotations.
(*      (             ): qualified LibRepP.x written D17b.DP.Tr2.LibRepP.x in full, because a same-named twin is loaded later through another import; nothing else changed *)
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).

Local Ltac sdh_disj :=
  repeat match goal with H : ?A \/ ?B |- _ => change (ZdSetDictP4.sdh (A \/ B)) in H end.

(** setdict's 64-byte frame lies in the free stack (ZdParamsP.frame_sub is deflateParams' 48) *)
Lemma frame_sub64 : forall W lo (sp : word), lo + 64 <= bv_unsigned sp ->
  sub_fp [(bv_unsigned sp + -64, bv_unsigned sp)] (W ++ [(lo, bv_unsigned sp)]).
Proof.
  intros W lo sp H x Hx. apply ZdParamsP.outside_app_r in Hx. cbn [outside] in Hx |- *. destruct Hx as (Hx & _).
  split; [lia | exact I].
Qed.

Section Env.
Context {rc : runConstT}.

(** deflateSetDictionary on a twin [X] whose prev / head entries are u16 *)
Theorem sd_twin : forall (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv dp : Z) (d : list Z) (z : zstrm) (X : deflate_state) S p gh,
  ZdRepP.srep_at m L HA pv z X S p gh -> ZdStmt2DP.zd_pre m lo sp ra fc -> ZdStmt2DP.stk_apart L pv X lo sp ->
  ATOP <= lo -> (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv) ->
  bv_unsigned sp <= 2^63 -> pv + ZdStmtDP.ZSTRM_SIZE <= 2^63 ->
  bytes_at psegs m dp (Stdio.to_bytes d) -> Forall (fun b => 0 <= b < 256) d -> zlength d < 2^32 -> 0 < dp ->
  dp + zlength d <= lo ->
  (forall a, dp - 1 <= a < dp + zlength d -> ~ D17b.DP.Tr2.LibRepP.fp_strm pv a /\ ~ D17b.DP.Tr2.LibRepP.fp_blks L (LibInvD.def_blks X) a) ->
  Deflate.deflateStateCheck X = false ->
  (forall i, 0 <= i < ds_w_size X -> 0 <= arr_get (ds_prev X) i < 65536) ->
  (forall i, 0 <= i < ds_hash_size X -> 0 <= arr_get (ds_head X) i < 65536) ->
  -2^63 <= ds_block_start X < 2^63 ->   (* zlib 1.4: the wrap = 0 test loads block_start as a long *)
  (ds_wrap X = 1 -> AdlerModel.adler_canon (zs_adler z)) ->
  evt psegs
    (fun ms' => let '(ds', zr) := Api14.deflateSetDictionary14_m X (mkZCall [] 0 z) d in
       ZdStmt2DP.zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (ZdStmt2DP.strm_ivls L pv X) m (zr_rc zr)
         (fun m' => ZdRepP.srep_at m' L HA pv (zr_strm zr) ds' S p gh) ms')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 (zlength d)) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateSetDictionary) fc None m (seg_rom psegs)).
Proof.
  intros L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo pv dp d z X S p gh
    SA (MI & ST & LOSP & SP16 & RA2 & FRM) SAP ATL PVI SPH PVH2 BI DB DL DP0 DPL DFP CHK PB HB BSRg ADC.
  unfold ZdStmtDP.ZD_STACK_P in LOSP. unfold ZdStmtDP.ZSTRM_SIZE in PVH2.
  pose proof (proj1 ST) as LO0. pose proof (@ATOP_lo rc) as AL.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2^64) in SPR.
  pose proof (zlength_nonneg d) as DL0.
  pose proof SA as SA0.
  destruct SA0 as (ZS & PS & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & BA & BL & WR & AP0 & DI).
  pose proof ZS as ZS0. unfold zsrep, zsrep_hz in ZS0.
  destruct ZS0 as (ZST & ZAL & ZFR & _ & _ & _ & _ & _ & _ & _ & _ & _ & ADR & _ & PV0 & PV8 & PVH).
  pose proof (ZdUpdP.stk_apart_ranges L pv X S p lo sp BL SAP) as (PVS & SS & WS0 & PS0 & HS0 & BS0).
  pose proof RG as (STR & _ & _ & WRR & SSRg & _ & _ & _).
  pose proof DI as (_ & _ & _ & _ & _ & _ & _ & LAR & _).
  pose proof (proj1 (ZdModelU.deflateStateCheck_false X) CHK) as SOK.
  assert (LOSP64 : lo + 64 <= bv_unsigned sp) by lia.
  assert (DPS : dp + zlength d <= pv \/ pv + 112 <= dp).
  { apply (ZdSetDictP3.fp_disj (D17b.DP.Tr2.LibRepP.fp_strm pv) pv (pv + 112) dp (zlength d) DL0); [| | lia].
    - intros x Hx. exact (proj1 (DFP x Hx)).
    - intros x Hx. unfold D17b.DP.Tr2.LibRepP.fp_strm. exact Hx. }
  assert (LBI : Z.of_nat (length (Stdio.to_bytes d)) = zlength d) by (unfold Stdio.to_bytes; rewrite length_map; reflexivity).
  unfold DS6p.ds6p_SIZE in *.
  sdh_disj.
  (* the model, cut: zlib 1.4's row is 1.3.1's behind one more Z_STREAM_ERROR test (wrap = 0 with
     block_start <> strstart), which sd_checks' error exit covers *)
  unfold Api14.deflateSetDictionary14_m.
  rewrite ZdDeqDictU4.sdm_eq. cbv zeta.
  change (deflateStateCheck (set_strm X (cstrm_of_call (mkZCall [] 0 z)))) with (deflateStateCheck X). rewrite CHK.
  change (ds_wrap (set_strm X (cstrm_of_call (mkZCall [] 0 z)))) with (ds_wrap X).
  change (ds_status (set_strm X (cstrm_of_call (mkZCall [] 0 z)))) with (ds_status X).
  change (ds_lookahead (set_strm X (cstrm_of_call (mkZCall [] 0 z)))) with (ds_lookahead X).
  (* the entry: the null checks, the frame and the state checks *)
  pose proof (DS6p.ds6p_strm _ _ _ _ SC) as CSTRM. pose proof (DS6p.ds6p_status _ _ _ _ SC) as CST.
  rewrite PS in CSTRM. change (ds_status (set_gzhead X gh)) with (ds_status X) in CST.
  apply CellBridge.cell_ro_cells_C8 in CSTRM; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in CST; [|lia|lia].
  assert (ZAN : bv_unsigned (Z_to_bv 64 AddrP.f_fa_zalloc_hook) <> 0) by (vm_compute; discriminate).
  assert (ZFN : bv_unsigned (Z_to_bv 64 AddrP.f_fa_zfree_hook) <> 0) by (vm_compute; discriminate).
  eapply (ZdSetDictRawP.sd_entry _ m F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
            lo pv S (ds_status X) dp (zlength d) (Z_to_bv 64 AddrP.f_fa_zalloc_hook) (Z_to_bv 64 AddrP.f_fa_zfree_hook)
            MI ST LOSP64 PV0 PVH S0 SH PVS SS (proj1 ZAL) ZAN (proj1 ZFR) ZFN (proj1 ZST) CSTRM CST SOK).
  intros m0 a5' a6' MI0 ST0 FR0 MU0 WM0.
  assert (SA1 : ZdRepP.srep_at m0 L HA pv z X S p gh).
  { eapply ZdUpdP.srep_at_munch_off; [exact SA | exact MU0 | exact WM0 | ..].
    all: cbn [disjoint_from]; unfold DS6p.ds6p_SIZE; unfold ZdSetDictP4.sdh in *;
      clear - PVS SS WS0 PS0 HS0 BS0 LOSP; repeat split; lia. }
  pose proof SA1 as (ZS1 & _ & _ & _ & _ & _ & SC1 & _).
  pose proof (DS6p.ds6p_wrap _ _ _ _ SC1) as CW1. pose proof (DS6p.ds6p_lookahead _ _ _ _ SC1) as CL1.
  change (ds_wrap (set_gzhead X gh)) with (ds_wrap X) in CW1.
  change (ds_lookahead (set_gzhead X gh)) with (ds_lookahead X) in CL1.
  apply CellBridge.cell_ro_cells_C4 in CW1; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in CL1; [|lia|lia].
  (* zlib 1.4: the wrap = 0 test reads block_start and strstart *)
  pose proof (DS6p.ds6p_block_start _ _ _ _ SC1) as CBS1. pose proof (DS6p.ds6p_strstart _ _ _ _ SC1) as CSS1.
  change (ds_block_start (set_gzhead X gh)) with (ds_block_start X) in CBS1.
  change (ds_strstart (set_gzhead X gh)) with (ds_strstart X) in CSS1.
  apply CellBridge.cell_ro_cells_C8 in CBS1; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in CSS1; [|lia|lia].
  assert (BI0 : bytes_at psegs m0 dp (Stdio.to_bytes d)).
  { eapply bytes_at_transport; [exact BI | exact MU0 |]. rewrite LBI. cbn [disjoint_from]. split; [lia | exact I]. }
  assert (MU00 : munch ((bv_unsigned sp + -64, bv_unsigned sp)
                          :: (ZdStmt2DP.strm_ivls L pv X ++ [(lo, bv_unsigned sp + -64)])) m m0).
  { eapply munch_weaken; [| exact MU0]. intros x Hx. cbn [outside] in Hx |- *. split; [exact (proj1 Hx) | exact I]. }
  (* the three tests of 1.3.1's row, as one boolean; and 1.4's guard *)
  remember ((ds_wrap X =? 2) || ((ds_wrap X =? 1) && negb (ds_status X =? INIT_STATE)) || negb (ds_lookahead X =? 0))
    as c3 eqn:Ec3.
  remember ((ds_wrap X =? 0) && negb (ds_strstart X =? ds_block_start X)) as g14 eqn:Eg14.
  (* + 0x9c: the argument checks *)
  eapply (ZdSetDictRawP.sd_checks _ m0 F fc ra gp tp t0 t1 t2 s1 a5' a6' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
            (bv_unsigned sp + -64) S (ds_status X) dp (zlength d) pv (ds_wrap X) (ds_lookahead X) (ds_block_start X)
            (ds_strstart X) MI0 S0 SH ltac:(lia) STR WRR LAR BSRg SSRg CW1 CL1 CBS1 CSS1).
  - (* Z_STREAM_ERROR through the epilogue *)
    intros BADC a4' a5'' s4'.
    assert (EB : g14 = true \/ (g14 = false /\ c3 = true)).
    { destruct g14; [left; reflexivity | right; split; [reflexivity|]]. rewrite Ec3.
      destruct BADC as [E|[(E1 & E2)|[E|(E1 & E2)]]].
      - rewrite E. reflexivity.
      - rewrite E1. rewrite (proj2 (Z.eqb_neq (ds_status X) INIT_STATE) ltac:(unfold INIT_STATE; exact E2)).
        reflexivity.
      - rewrite (proj2 (Z.eqb_neq (ds_lookahead X) 0) E). cbn [negb]. rewrite Bool.orb_true_r. reflexivity.
      - exfalso. rewrite E1 in Eg14. cbn [Z.eqb andb] in Eg14.
        rewrite (proj2 (Z.eqb_neq (ds_strstart X) (ds_block_start X)) ltac:(clear - E2; lia)) in Eg14. discriminate Eg14. }
    destruct EB as [G|(G & C3)]; [rewrite G | rewrite G, C3].
    all: cbv beta iota.
    all: eapply evt_mono;
      [ exact (ZdSetDictRawP.sd_epi_P (fun m' => ZdRepP.srep_at m' L HA pv z (set_strm X (cstrm_of_call (mkZCall [] 0 z))) S p gh)
               m m0 F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 ra (Z_to_bv 64 S) s1
               (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 (zlength d)) a4' a5'' a6' a7 s2 (Z_to_bv 64 (ds_wrap X)) s4' s5 s6
               t3 t4 t5 t6 lo (-2) [] (ZdUpdP.srep_at_set_strm _ _ _ _ _ _ _ _ _ _ SA1) MI0 ST0 LOSP64 FR0 MU0 WM0
               ltac:(lia))
      | intros ms' H; eapply ZdSetDictP5.sdr_to_zd; [exact H | exact FRM | change (-2^31 <= -2 < 2^31); lia
                                    | apply frame_sub64; exact LOSP64 |];
        intros m' HP; cbn [zr_strm zret_of_cs]; rewrite ZdParamsP.zs_call_oc; exact HP ].
  - (* wrap = 1 at INIT_STATE: + 0xd0, adler32 of the dictionary, then + 0x120 *)
    intros W1 S42 L0z.
    replace g14 with false by (rewrite Eg14, W1; reflexivity).
    replace c3 with false by (rewrite Ec3, W1, S42, L0z; reflexivity).
    cbv beta iota.
    rewrite ZdDeqDictU4.sd_mainp_eq. cbv beta iota. cbn [zr_rc zr_strm zret_of_cs]. change Z_OK with 0.
    replace (Z_to_bv 64 (zlength d)) with (Z_to_bv 64 (Z.of_nat (length (Stdio.to_bytes d)))) by (rewrite LBI; reflexivity).
    pose proof ZS1 as (_ & _ & _ & _ & _ & _ & _ & CAD0 & _).
    eapply (ZdSetDictRawP.sd_adler _ m0 F fc ra gp tp t0 t1 t2 s1 (Z_to_bv 64 0) (Z_to_bv 64 42) a6' a7 s2
              (Z_to_bv 64 (S + 5932)) s5 s6
              s7 s8 s9 s10 s11 t3 t4 t5 t6 (bv_unsigned sp + -64) lo S dp pv (zs_adler z) (-2) (Stdio.to_bytes d)
              (@CkLibP.ck_libP (asan_ubsan_agrees.PropExec.mkFP F fc)) MI0 ST0 ltac:(lia) ltac:(lia) ltac:(lia) PV0 ltac:(lia)
              ltac:(unfold ZdSetDictP4.sdh in PVS; clear - PVS; lia) BI0 DP0
              ltac:(rewrite LBI; lia) ltac:(rewrite LBI; lia) CAD0 ADR).
    intros m1 ra'' t0' t1' t2' a4' a5''' a6'' a7' t3' t4' t5' t6' MI1 ST1 MU1 WM1 CAD1.
    pose proof (ZdSetDictP5.adler_eq (zs_adler z) d (ADC W1) DB) as EADL.
    rewrite EADL in CAD1 |- *.
    assert (ADLR : 0 <= adler32_upd (zs_adler z) d < 2 ^ 64).
    { pose proof (AdlerModel.adler32_model_canon (zs_adler z) d) as (AC0 & _). unfold adler32_upd. lia. }
    pose proof (ZdSetDictP5.zsrep_adler2 m0 m1 pv S z (adler32_upd (zs_adler z) d) (bv_unsigned sp + -64 - 32)
                  (bv_unsigned sp + -64) ZS1 MU1 WM1 ltac:(unfold ZdSetDictP4.sdh in PVS; clear - PVS LOSP; lia) CAD1 ADLR)
      as ZS2.
    pose proof (ZdSetDictP5.srep_zs2 m0 m1 L HA pv z (zs_set_adler (adler32_upd (zs_adler z) d) z) X S p gh (pv + 96) (pv + 96 + 8)
                  _ _ SA1 MU1 WM1 ltac:(lia) ltac:(lia)
                  ltac:(unfold ZdSetDictP4.sdh in SS; unfold DS6p.ds6p_SIZE; clear - SS LOSP; lia)
                  ltac:(unfold ZdSetDictP4.sdh in WS0; clear - WS0 LOSP; lia)
                  ltac:(unfold ZdSetDictP4.sdh in PS0; clear - PS0 LOSP; lia)
                  ltac:(unfold ZdSetDictP4.sdh in HS0; clear - HS0 LOSP; lia)
                  ltac:(unfold ZdSetDictP4.sdh in BS0; clear - BS0 LOSP; lia) ZS2) as SA2.
    assert (EP : ZdDeqDictU4.sd_pre (set_strm X (cstrm_of_call (mkZCall [] 0 z))) (ds_wrap X) d
                 = set_wrap (set_strm X (cstrm_of_call (mkZCall [] 0 (zs_set_adler (adler32_upd (zs_adler z) d) z)))) 0).
    { unfold ZdDeqDictU4.sd_pre. rewrite W1. reflexivity. }
    rewrite EP. rewrite LBI. rewrite W1.
    assert (FR1 : rw_cells psegs m1 (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { eapply rw_cells_transport; [exact FR0 | exact MU1 | exact WM1 |]. cbn [disjoint_from cells_size csize].
      unfold ZdSetDictP4.sdh in PVS. clear - PVS LOSP. repeat split; lia. }
    assert (BI1 : bytes_at psegs m1 dp (Stdio.to_bytes d)).
    { eapply bytes_at_transport; [exact BI0 | exact MU1 |]. rewrite LBI. cbn [disjoint_from].
      unfold ZdSetDictP4.sdh in DPS. clear - DPS DPL LOSP DL0. repeat split; lia. }
    assert (MU01 : munch ((bv_unsigned sp + -64, bv_unsigned sp)
                            :: (ZdStmt2DP.strm_ivls L pv X ++ [(lo, bv_unsigned sp + -64)])) m m1).
    { apply (munch_trans _ m m0 m1); [exact MU00|].
      eapply munch_weaken; [| exact MU1]. intros x Hx. cbn [outside] in Hx.
      destruct Hx as (H1 & H2). pose proof (ZdParamsP.outside_app_l _ _ _ H2) as H3. apply ZdParamsP.outside_app_r in H2.
      unfold ZdStmt2DP.strm_ivls in H3. cbn [outside] in H2, H3 |- *. destruct H3 as (H3 & _). destruct H2 as (H2 & _).
      unfold ZdStmtDP.ZSTRM_SIZE in H3. repeat split; lia. }
    exact (ZdSetDictP5.sd_succn F fc m m1 L HA pv (zs_set_adler (adler32_upd (zs_adler z) d) z) X S p gh d dp lo
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             ra'' t0' t1' t2' (Z_to_bv 64 dp) (Z_to_bv 64 (adler32_upd (zs_adler z) d)) a4' a5''' a6'' a7'
             (Z_to_bv 64 (zlength d)) (Z_to_bv 64 pv) s6 t3' t4' t5' t6' 1
             SA2 MI1 ST1 ltac:(lia) ATL FRM FR1 MU01 (wmono_trans psegs m m0 m1 WM0 WM1) SAP PVI DP0 DPL DFP
             SPH PVH2 BI1 DB DL W1 L0z PB HB ltac:(lia)).
  - (* any other wrap (not 0, 1, 2): + 0x120 *)
    intros W1n W2 W0n L0z.
    replace g14 with false by (rewrite Eg14, (proj2 (Z.eqb_neq _ _) W0n); reflexivity).
    replace c3 with false
      by (rewrite Ec3, L0z, (proj2 (Z.eqb_neq _ _) W2), (proj2 (Z.eqb_neq _ _) W1n); reflexivity).
    cbv beta iota.
    rewrite ZdDeqDictU4.sd_mainp_eq. cbv beta iota. cbn [zr_rc zr_strm zret_of_cs]. change Z_OK with 0.
    assert (EP : ZdDeqDictU4.sd_pre (set_strm X (cstrm_of_call (mkZCall [] 0 z))) (ds_wrap X) d
                 = set_wrap (set_strm X (cstrm_of_call (mkZCall [] 0 z))) 0).
    { unfold ZdDeqDictU4.sd_pre. rewrite (proj2 (Z.eqb_neq _ _) W1n). reflexivity. }
    rewrite EP.
    exact (ZdSetDictP5.sd_succn F fc m m0 L HA pv z X S p gh d dp lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             ra t0 t1 t2 s1 (Z_to_bv 64 (-2)) (Z_to_bv 64 0) (Z_to_bv 64 1) a6' a7 s2 s5 s6 t3 t4 t5 t6 (ds_wrap X)
             SA1 MI0 ST0 ltac:(lia) ATL FRM FR0 MU00 WM0 SAP PVI DP0 DPL DFP SPH PVH2 BI0 DB DL eq_refl L0z PB HB W0n).
  - (* zlib 1.4: wrap = 0 with block_start = strstart: + 0x24c *)
    intros W0 L0z BE a4' a5''.
    replace g14 with false by (rewrite Eg14, W0, BE, (Z.eqb_refl (ds_strstart X)); reflexivity).
    replace c3 with false by (rewrite Ec3, W0, L0z; reflexivity).
    cbv beta iota.
    rewrite ZdDeqDictU4.sd_mainp_eq. cbv beta iota. cbn [zr_rc zr_strm zret_of_cs]. change Z_OK with 0.
    assert (EP : ZdDeqDictU4.sd_pre (set_strm X (cstrm_of_call (mkZCall [] 0 z))) (ds_wrap X) d
                 = set_wrap (set_strm X (cstrm_of_call (mkZCall [] 0 z))) 0).
    { unfold ZdDeqDictU4.sd_pre. rewrite W0. reflexivity. }
    rewrite EP. rewrite W0.
    exact (ZdSetDictP5.sd_succz F fc m m0 L HA pv z X S p gh d dp lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             ra t0 t1 t2 s1 (Z_to_bv 64 (-2)) a4' a5'' a6' a7 s2 s5 s6 t3 t4 t5 t6
             SA1 MI0 ST0 ltac:(lia) ATL FRM FR0 MU00 WM0 SAP PVI DP0 DPL DFP SPH PVH2 BI0 DB DL W0 L0z PB HB).
Qed.

End Env.
