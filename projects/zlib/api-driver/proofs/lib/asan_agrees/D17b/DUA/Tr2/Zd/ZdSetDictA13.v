(*                        (              ; api r2         , ASan pin         , lps         ):
   D17b/DUA/Tr2/Zd/ZdSetDictA13.v =           's relabel_a1 + repath_a1 of the 11-15         D17b/DUA/Zd/ZdSetDictA13.v (0 replay lines;
   BYTECMP: the zlib functions of api-driver.asan are RELOC-UB, same size as 11-15), then            's substall
   hand rows (declines_a1's real rows),            and           ; the 11-15 AddrA sums are kept as written.
   No hand rows (declines_a1: only 65536 value bounds). Same names. *)
(*              (ASan deflate, deflateSetDictionary's whole call): sd_twinA, the whole call on a twin as
   deflateSetDictionary_stmtA's evtF with srep_defA_at_hz in place of srep_defA (U's ZdSetDictU6.sd_twin): the model's
   four paths (ZdSetDictA12: sdm_badA, sdm_ok1A, sdm_ok0A), each path's walk (ZdSetDictA10.sd_pathbA, A7.sd_path1A,
   A9.sd_path0cA, A5.sd_path0nA), and the common POST (zd_retA; the stack window's shadow is kept: the write set misses
   the shadow band, ZdSetDictA2.outside_bandA).
   zlib 1.4 (                  ): stated over Api14.deflateSetDictionary14_m (U's ZdSetDictU6.sd_twin does the
   same), whose first test refuses a raw stream with strstart <> block_start: a fifth path (ZdSetDictA10.sd_pathb0A,
   or sd_pathbA when lookahead is not 0 too); past it the 1.3.1 row, whose wrap = 0 paths get block_start =
   strstart. The stack is ZdStmtA.SD_STACK_A = 304 + 4416 (the frame is 304 bytes). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz FillWinModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Api14.   (* zlib 1.4: deflateSetDictionary14_m *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst FP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import DSLayout ZSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmt Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdStmtA ZdSetDictBrA ZdSetDictA2 ZdSetDictA3 ZdSetDictA4 ZdSetDictA5 ZdSetDictA7 ZdSetDictA9 ZdSetDictA10 ZdSetDictA12.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_drkStmt A_sdStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdModelU ZdParamsModelU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.

Section Twin.
Context {rc : runConstT}.

(** deflateSetDictionary on a twin [X] whose prev / head entries are u16 *)
Theorem sd_twinA : forall (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word)
    (fc : bv 32) (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv dp : Z) (d : list Z) (z : zstrm) (X : deflate_state) za zf hdr S p gh,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z X S p gh -> 0 <= hdr -> 0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 ->
  ZdStmtA.zd_preA m lo sp ra fc ZdStmtA.SD_STACK_A -> ZdStmtA.stk_apartA L pv X lo sp ->
  ZdStmtA.zd_fpA RNG m L pv X sp ZdStmtA.SD_STACK_A -> Ck6aStmt.ck_tabs_shz0 m ->
  bytes_at psegs m dp (Stdio.to_bytes d) -> Forall (fun b => 0 <= b < 256) d -> zlength d < 2 ^ 31 -> 0 < dp ->
  (dp + zlength d <= lo \/ bv_unsigned sp <= dp) ->
  (forall a, dp - 1 <= a < dp + zlength d -> ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA L (LibRepA.def_blksA X) a) ->
  ZdStmtA.slice_okA RNG m dp (Z.max 1 (zlength d)) ->
  deflateStateCheck X = false ->
  (forall i, 0 <= i < ds_w_size X -> 0 <= arr_get (ds_prev X) i < 65536) ->
  (forall i, 0 <= i < ds_hash_size X -> 0 <= arr_get (ds_head X) i < 65536) ->
  ds_block_start X <= ds_strstart X -> ds_strstart X - ds_block_start X <= 2 ^ 61 ->
  (ds_wrap X = 1 -> AdlerModel.adler_canon (zs_adler z)) ->
  evtF psegs RNG
    (fun ms' => let '(ds', zr) := Api14.deflateSetDictionary14_m X (mkZCall [] 0 z) d in
       ZdStmtA.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (ZdStmtA.strm_ivlsA L pv X)
         ZdStmtA.SD_STACK_A m (zr_rc zr) (fun m' => ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv (zr_strm zr) ds' S p gh)
         ms')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 (zlength d)) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 ZdStmtA.A_DEFLATESETDICTIONARY) fc None m (seg_rom psegs)).
Proof.
  intros RNG L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo pv dp d z X
    za zf hdr S p gh SA H0 ZA ZF (MI & RTC & ST & SPL & LIH & LHM & SP47 & SP16 & SSH & RA2 & FRM) SAP
    (RI & RS & RF & RV & RB) CKT BI DB DL DP0 DIL IAP RD CHK PB HB BSS BSR ADC.
  unfold ZdStmtA.stk_apartA in SAP.
  unfold ZdStmtA.SD_STACK_A in SPL, SSH, RF. change (304 + 4416) with 4720 in SPL, SSH, RF.
  set (spz := bv_unsigned sp) in *.
  assert (ESP : sp = Z_to_bv 64 spz) by (unfold spz; symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (proj1 (ZdModelU.deflateStateCheck_false X) CHK) as SOK.
  pose proof SA as SA0.
  destruct SA0 as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PBf & BL & WR & AP & DI & SH).
  pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                    & _ & _ & _ & _ & _ & _ & _ & _ & _ & STA & _ & _).
  rewrite PS in STA.
  pose proof (zlength_nonneg d) as DL0.
  destruct (ZdSetDictBrA.slice_atA RNG m dp _ RD ltac:(clear; lia)) as (_ & (DAM & _) & _).
  assert (DPB : dp + Z.max 1 (zlength d) + 8 <= 2 ^ 47) by (clear - DAM; unfold amem_rng, SHB, HIGHMEM_LO in DAM; lia).
  (* the common POST *)
  assert (POST : forall (m' : mem) (ds' : deflate_state) (zr : ZRet)
                        (u0 u1 u2 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6 : word),
    munch (ZdStmtA.strm_ivlsA L pv X ++ [(lo, spz)]) m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' ->
    stk psegs m' lo spz -> -2 ^ 31 <= zr_rc zr < 2 ^ 31 ->
    ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv (zr_strm zr) ds' S p gh ->
    ZdStmtA.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (ZdStmtA.strm_ivlsA L pv X)
      ZdStmtA.SD_STACK_A m (zr_rc zr) (fun m'' => ZdRepA.srep_defA_at_hz za zf hdr m'' L HA pv (zr_strm zr) ds' S p gh)
      (MS (mkR ra sp gp tp u0 u1 u2 s0 s1 (Z_to_bv 64 (zr_rc zr)) c1 c2 c3 c4 c5 c6 c7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               u3 u4 u5 u6) F (ret_pc ra) fc None m' (seg_rom psegs))).
  { intros m' ds' zr u0 u1 u2 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6 MU WM MI' RT' ST' RCR SR'.
    unfold ZdStmtA.zd_retA. exists u0, u1, u2, c1, c2, c3, c4, c5, c6, c7, u3, u4, u5, u6, fc, m'.
    change (bv_unsigned sp) with spz.
    split; [reflexivity|]. split; [exact FRM|]. split; [exact RCR|]. split; [exact MU|]. split; [exact WM|].
    split; [exact MI'|]. split; [exact RT'|]. split; [exact ST'|]. split; [| exact SR'].
    unfold stk_shz0, ZdStmtA.SD_STACK_A. change (304 + 4416) with 4720. unfold stk_shz0 in SSH.
    apply (A_u32.shz0_munch psegs (ZdStmtA.strm_ivlsA L pv X ++ [(lo, spz)]) m m');
      [clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear - SP47; lia | clear; lia
      | intros x Hx; exact (ZdSetDictA2.outside_bandA RNG m L pv X lo spz x STA LHM RB Hx) | exact SSH | exact MU]. }
  (* zlib 1.4's row (Api14.deflateSetDictionary14_m): one more Z_STREAM_ERROR test in front of 1.3.1's row, for a
     raw stream whose strstart is not block_start *)
  unfold Api14.deflateSetDictionary14_m.
  destruct ((ds_wrap X =? 0) && negb (ds_strstart X =? ds_block_start X)) eqn:G14.
  { apply Bool.andb_true_iff in G14 as [GW GS]. apply Z.eqb_eq in GW. apply Bool.negb_true_iff, Z.eqb_neq in GS.
    cbv beta iota.
    match goal with |- evtF _ _ ?Q0 _ => set (QQ := Q0) end. rewrite ESP.
    assert (KB : forall (m' : mem) (u0 c1 c2 c4 c5 c6 c7 : word),
               munch (ZdStmtA.strm_ivlsA L pv X ++ [(lo, spz)]) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
               rt_cellsA m' -> stk psegs m' lo spz -> ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z X S p gh ->
               QQ (MS (mkR ra (Z_to_bv 64 spz) gp tp u0 t1 t2 s0 s1 (Z_to_bv 64 (-2)) c1 c2 (Z_to_bv 64 (-2)) c4 c5 c6 c7
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom psegs))).
    { intros m' u0 c1 c2 c4 c5 c6 c7 MU WM MI' RT' ST' SR'.
      unfold QQ. rewrite <- ESP. cbv beta.
      apply (POST m' (set_strm X (cstrm_of_call (mkZCall [] 0 z))) (zret_of_cs (cstrm_of_call (mkZCall [] 0 z)) Z_STREAM_ERROR)
               u0 t1 t2 c1 c2 (Z_to_bv 64 (-2)) c4 c5 c6 c7 t3 t4 t5 t6 MU WM MI' RT' ST').
      + cbn [zr_rc zret_of_cs]. unfold Z_STREAM_ERROR. clear; lia.
      + cbn [zr_strm zret_of_cs]. rewrite ZdParamsModelU.zs_call_oc.
        exact (ZdSetDictA3.srep_set_strmA _ _ _ _ _ _ _ _ _ _ _ _ _ SR'). }
    destruct (Z.eq_dec (ds_lookahead X) 0) as [L0|L0].
    - exact (ZdSetDictA10.sd_pathb0A RNG F fc za zf hdr m L HA pv z X S p gh d dp lo spz QQ
               ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               SA H0 ZA ZF MI RTC ST ltac:(clear - SPL; lia) LIH LHM SP47 SP16 SAP RI
               ltac:(apply (rng_sub RNG (spz - 4720) 4720); [exact RF | clear; lia | clear; lia]) RV RB DL DP0 DPB SOK
               GW L0 ltac:(intros E; apply GS; symmetry; exact E) BSS BSR KB).
    - exact (ZdSetDictA10.sd_pathbA RNG F fc za zf hdr m L HA pv z X S p gh d dp lo spz QQ
               ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               SA H0 ZA ZF MI RTC ST ltac:(clear - SPL; lia) LIH LHM SP47 SP16 SAP RI
               ltac:(apply (rng_sub RNG (spz - 4720) 4720); [exact RF | clear; lia | clear; lia]) RV RB DL DP0 DPB SOK
               (or_intror (or_intror L0)) KB). }
  cbv beta iota.
  assert (BSE0 : ds_wrap X = 0 -> ds_block_start X = ds_strstart X).
  { intros W0. rewrite W0 in G14.
    change ((0 =? 0) && negb (ds_strstart X =? ds_block_start X)) with (negb (ds_strstart X =? ds_block_start X)) in G14.
    apply Bool.negb_false_iff, Z.eqb_eq in G14. symmetry. exact G14. }
  (* the model's four paths *)
  match goal with |- ?G =>
    assert (PBAD : (ds_wrap X = 2 \/ (ds_wrap X = 1 /\ ds_status X <> 42) \/ ds_lookahead X <> 0) -> G);
    [| assert (P0N : ds_wrap X <> 1 -> ds_wrap X <> 2 -> ds_lookahead X = 0 ->
                     (zlength d < ds_w_size X \/ ds_wrap X <> 0) -> G);
       [| assert (P0C : ds_wrap X = 0 -> ds_lookahead X = 0 -> ds_w_size X <= zlength d -> G);
          [| assert (P1 : ds_wrap X = 1 -> ds_status X = 42 -> ds_lookahead X = 0 -> G)]]]
  end.
  - (* the checks fail: Z_STREAM_ERROR, the state as the call left it *)
    intros BADC. rewrite (ZdSetDictA12.sdm_badA X z d CHK BADC). cbv beta iota.
    match goal with |- evtF _ _ ?Q0 _ => set (QQ := Q0) end. rewrite ESP.
    apply (ZdSetDictA10.sd_pathbA RNG F fc za zf hdr m L HA pv z X S p gh d dp lo spz QQ
             ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             SA H0 ZA ZF MI RTC ST ltac:(clear - SPL; lia) LIH LHM SP47 SP16 SAP RI
             ltac:(apply (rng_sub RNG (spz - 4720) 4720); [exact RF | clear; lia | clear; lia]) RV RB DL DP0 DPB SOK BADC).
    intros m' u0 c1 c2 c4 c5 c6 c7 MU WM MI' RT' ST' SR'.
    unfold QQ. rewrite <- ESP. cbv beta.
    apply (POST m' (set_strm X (cstrm_of_call (mkZCall [] 0 z))) (zret_of_cs (cstrm_of_call (mkZCall [] 0 z)) Z_STREAM_ERROR)
             u0 t1 t2 c1 c2 (Z_to_bv 64 (-2)) c4 c5 c6 c7 t3 t4 t5 t6 MU WM MI' RT' ST').
    + cbn [zr_rc zret_of_cs]. unfold Z_STREAM_ERROR. clear; lia.
    + cbn [zr_strm zret_of_cs]. rewrite ZdParamsModelU.zs_call_oc.
      exact (ZdSetDictA3.srep_set_strmA _ _ _ _ _ _ _ _ _ _ _ _ _ SR').
  - (* neither adler32 nor CLEAR_HASH *)
    intros W1 W2 L0 NCL. rewrite (ZdSetDictA12.sdm_ok0A X z d CHK W1 W2 L0). cbv beta iota.
    match goal with |- evtF _ _ ?Q0 _ => set (QQ := Q0) end. rewrite ESP.
    apply (ZdSetDictA5.sd_path0nA RNG F fc za zf hdr m L HA pv z X S p gh d dp lo spz QQ
             ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             SA H0 ZA ZF MI RTC CKT ST SPL LIH LHM SP47 SP16 SSH SAP RI RS RF RV RB BI DB DL DP0 DIL IAP RD SOK W1 W2 L0
             NCL PB HB BSS BSR BSE0).
    intros m' u0 u1 u2 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6 MU WM MI' RT' ST' SR'.
    unfold QQ. rewrite <- ESP. cbv beta.
    apply (POST m' (ZdSetDictA4.sd_FxA X z (ds_wrap X) d) (zret_of_cs (ds_strm (ZdSetDictA4.sd_FxA X z (ds_wrap X) d)) Z_OK) u0 u1 u2 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6 MU WM MI' RT' ST');
      [cbn [zr_rc zret_of_cs]; unfold Z_OK; clear; lia | exact SR'].
  - (* CLEAR_HASH: wrap 0, the dictionary at least w_size long *)
    intros W0 L0 WSD.
    rewrite (ZdSetDictA12.sdm_ok0A X z d CHK ltac:(clear - W0; lia) ltac:(clear - W0; lia) L0). rewrite W0.
    cbv beta iota.
    match goal with |- evtF _ _ ?Q0 _ => set (QQ := Q0) end. rewrite ESP.
    apply (ZdSetDictA9.sd_path0cA RNG F fc za zf hdr m L HA pv z X S p gh d dp lo spz QQ
             ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             SA H0 ZA ZF MI RTC CKT ST SPL LIH LHM SP47 SP16 SSH SAP RI RS RF RV RB BI DB DL DP0 DIL IAP RD SOK W0 L0
             WSD PB BSS BSR (BSE0 W0)).
    intros m' u0 u1 u2 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6 MU WM MI' RT' ST' SR'.
    unfold QQ. rewrite <- ESP. cbv beta.
    apply (POST m' (ZdSetDictA4.sd_FxA X z 0 d) (zret_of_cs (ds_strm (ZdSetDictA4.sd_FxA X z 0 d)) Z_OK) u0 u1 u2 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6 MU WM MI' RT' ST');
      [cbn [zr_rc zret_of_cs]; unfold Z_OK; clear; lia | exact SR'].
  - (* adler32 of the dictionary at wrap 1 *)
    intros W1 ST42 L0. rewrite (ZdSetDictA12.sdm_ok1A X z d CHK W1 ST42 L0). cbv beta iota.
    match goal with |- evtF _ _ ?Q0 _ => set (QQ := Q0) end. rewrite ESP.
    apply (ZdSetDictA7.sd_path1A RNG F fc za zf hdr m L HA pv z X S p gh d dp lo spz QQ
             ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             SA H0 ZA ZF MI RTC CKT ST SPL LIH LHM SP47 SP16 SSH SAP RI RS RF RV RB BI DB DL DP0 DIL IAP RD ST42 W1 L0
             (ADC W1) PB HB BSS BSR).
    intros m' u0 u1 u2 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6 MU WM MI' RT' ST' SR'.
    unfold QQ. rewrite <- ESP. cbv beta.
    apply (POST m' (ZdSetDictA4.sd_FxA X (zs_set_adler (adler32_upd (zs_adler z) d) z) 1 d) (zret_of_cs (ds_strm (ZdSetDictA4.sd_FxA X (zs_set_adler (adler32_upd (zs_adler z) d) z) 1 d)) Z_OK) u0 u1 u2 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6 MU WM MI' RT' ST');
      [cbn [zr_rc zret_of_cs]; unfold Z_OK; clear; lia | exact SR'].
  - destruct (Z.eq_dec (ds_wrap X) 2) as [W2|W2]; [apply PBAD; left; exact W2|].
    destruct (Z.eq_dec (ds_lookahead X) 0) as [L0|L0]; [|apply PBAD; right; right; exact L0].
    destruct (Z.eq_dec (ds_wrap X) 1) as [W1|W1].
    + destruct (Z.eq_dec (ds_status X) 42) as [ST42|ST42];
        [exact (P1 W1 ST42 L0) | apply PBAD; right; left; exact (conj W1 ST42)].
    + destruct (Z.eq_dec (ds_wrap X) 0) as [W0|W0].
      * destruct (Z_lt_le_dec (zlength d) (ds_w_size X)) as [LT|GE];
          [exact (P0N W1 W2 L0 (or_introl LT)) | exact (P0C W0 L0 GE)].
      * exact (P0N W1 W2 L0 (or_intror W0)).
Qed.

End Twin.
