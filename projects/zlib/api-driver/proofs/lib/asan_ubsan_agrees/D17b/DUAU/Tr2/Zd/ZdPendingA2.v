(*                                (                        ;                    assignment,        route   ; AU r2 = the
   ASan+UBSan pin, lps         ): D17b/DUAU/Tr2/Zd/ZdPendingA2.v = the AU RELABEL of the green ASan r2 text
                                 md5                                  (placed in      ) by                          
                 (                  ): path rewrites 13, AddrA. 2, DAImg. 0; REVIEW lines 0 (none). Walk-free: it names no zlib
   function (                     ,                           ). The deflatePending walk it uses is the AU Zd/ZdPendingA1W
   (this claim's Both-route port; the placed AU                is only the non-walk half of the 11-15 Both split and keeps the
   geometry / footprint definitions apdA_geo / apdA_fp used here). PROVISIONAL (    ) over          's published, unplaced AU
   Zd/ZdLiftKitA 249e2663 and Zd/ZdLiftKit2A 3d3f2b1c, and over the AU Zd/ZdPendingA1W of this claim. Hand edits after the
   relabel (proof only;                      ): (1) ZdPendingA1W added to the Zd Require line; (2) the walk call
   ZdPendingA1.apd_walkA -> ZdPendingA1W.apd_walkA. Statements kept word for word. Symbol plus offset only. *)
(*                          (                      ,                    an OPEN input of ZdGetDictA2; C5 group A10; api r2
            ASAN, pin         , lps         ): D17b/DUA/Tr2/Zd/ZdPendingA2.v = the r2 port of         D17b/DUA/Zd/ZdPendingA2.v
   (replay 0), names and statements kept. Base:           's               (no row) then              (23 From lines,
   1 qualified name), run by my                    ;                 no row. No hand edit. Symbol plus offset only. *)
(*              (ASan deflate): PENDING, ZdStmt2A.deflatePending_stmtA (r2) for srep_defA (U's ZdLiftU.deflatePending_lift
   over ZdPendU, on this image). apd_entryA: ZdPendingA1's geometry, footprint and cells from the representation and the
   statement's premises on the two targets; apd_twinA: the call on the twin at its witnesses (ZdPendingA1.apd_walkA;
   only the frame and the two u32 written, the representation kept: ZdLiftKitA.srep_keepA); the lift with        's
   ZdDeqSmallU.deq_pend_ok. srep_defA says the model state passes deflateStateCheck, so the rejected path never runs
   here. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst FP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a DS6a RtCellsA Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA ShadowKitA A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA ZdRepLawsA ZdDeflRepA ZdStmtA ZdStmt2A A_ckitF ZdPendingA1 ZdPendingA1W.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drkStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKitA.   (*         the general lemmas of the setdict lift texts *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKit2A.   (*         the general lemmas of the setdict lift texts *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdTwinU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdModelU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqSmallU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.

(** two intervals with no common point are apart *)
Lemma apart_ivA : forall a n b k, 0 < n -> 0 < k -> (forall x, a <= x < a + n -> b <= x < b + k -> False) ->
  a + n <= b \/ b + k <= a.
Proof.
  intros a n b k Hn Hk H.
  destruct (Z_le_gt_dec (a + n) b) as [E|E]; [left; exact E|].
  destruct (Z_le_gt_dec (b + k) a) as [E'|E']; [right; exact E'|].
  exfalso. apply (H (Z.max a b)); lia.
Qed.

(** a 4-byte target the statement's premises place: above the image, apart from the stream and every block *)
Lemma tgt_apartA : forall hdr L pv X S p c, 0 <= hdr ->
  ZdRepA.dsk_blocksA hdr L X S p ->
  (forall a, c <= a < c + 4 -> ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA L (LibRepA.def_blksA X) a) ->
  (c + 4 <= pv \/ pv + 112 <= c) /\ (c + 4 <= S \/ S + 5968 <= c).
Proof.
  intros hdr L pv X S p c H0 BL IAP.
  destruct BL as (GS & _).
  pose proof (ZdRepLawsA.in_def_blks X) as (IS & _).
  split.
  - apply apart_ivA; [lia | lia |]. intros x Hx Hv. apply (proj1 (IAP x Hx)). exact Hv.
  - apply apart_ivA; [lia | lia |]. intros x Hx Hs. apply (proj2 (IAP x Hx)).
    exact (ZdLiftKit2A.grant_fpA hdr L _ _ S _ x H0 IS GS Hs).
Qed.

Section PD.
Context {rc : runConstT}.

(** deflatePending on the twin [X] at its witnesses *)
Theorem apd_twinA : forall (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word)
    (fc : bv 32) (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv pendc bitsc : Z) (z : zstrm) (X : deflate_state) (jp jb : word) za zf hdr S p gh,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z X S p gh -> 0 <= hdr -> 0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 ->
  ZdStmtA.zd_preA m lo sp ra fc ZdStmt2A.PENDING_STACK_A -> ZdStmtA.stk_apartA L pv X lo sp ->
  ZdStmtA.zd_fpA RNG m L pv X sp ZdStmt2A.PENDING_STACK_A ->
  rw_cells psegs m pendc [C4 jp] -> rw_cells psegs m bitsc [C4 jb] -> pendc mod 4 = 0 -> bitsc mod 4 = 0 ->
  AddrAU.img_hi <= pendc -> AddrAU.img_hi <= bitsc ->
  (pendc + 4 <= lo \/ bv_unsigned sp <= pendc) -> (bitsc + 4 <= lo \/ bv_unsigned sp <= bitsc) ->
  (pendc + 4 <= bitsc \/ bitsc + 4 <= pendc) ->
  (forall a, (pendc <= a < pendc + 4 \/ bitsc <= a < bitsc + 4) ->
             ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA L (LibRepA.def_blksA X) a) ->
  ZdStmtA.slice_okA RNG m pendc 4 -> ZdStmtA.slice_okA RNG m bitsc 4 ->
  deflateStateCheck X = false ->
  evtF psegs RNG
    (fun ms' => let '(rcv, pending, bits) := deflatePending14_m X in
       ZdStmtA.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
         [(pendc, pendc + 4); (bitsc, bitsc + 4)] ZdStmt2A.PENDING_STACK_A m rcv
         (fun m' => ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z X S p gh /\ 0 <= pending < 2^32 /\ -2^31 <= bits < 2^31
                    /\ rw_cells psegs m' pendc [C4 (if rcv =? Z_STREAM_ERROR then jp else Z_to_bv 64 pending)]
                    /\ rw_cells psegs m' bitsc [C4 (if rcv =? Z_STREAM_ERROR then jb else Z_to_bv 64 bits)]) ms')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 pendc) (Z_to_bv 64 bitsc) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 ZdStmt2A.A_DEFLATEPENDING) fc None m (seg_rom psegs)).
Proof.
  intros RNG L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    lo pv pendc bitsc z X jp jb za zf hdr S p gh SA H0 ZA ZF (MI & RTC & ST & SPL & LIH & LHM & SP47 & SP16 & SSH & RA2 & FRM)
    SAP (RI & RS & RF & RV & RB) CPC CBC PC4 BC4 PCI BCI PCK0 BCK0 PCB IAP SLP SLB CHK.
  unfold ZdStmtA.stk_apartA in SAP.
  unfold ZdStmt2A.PENDING_STACK_A in SPL, SSH, RF.
  set (spz := bv_unsigned sp) in *.
  assert (ESP : sp = Z_to_bv 64 spz) by (unfold spz; symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (proj1 (ZdModelU.deflateStateCheck_false X) CHK) as SOK.
  (* the representation's parts *)
  pose proof SA as SA0.
  destruct SA0 as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof ZS as ZS0. destruct ZS0 as (CST & CZA & CZF & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
  pose proof DI as DI0.
  destruct DI0 as (_ & _ & BVR & _ & POR & POP & _ & _ & _ & _ & SIH & S47 & SAM & _ & _ & _ & _ & _ & _ & _ & _
                   & _ & _ & _ & _ & _ & _ & _ & _ & STI & STA & _ & _).
  rewrite PS in STI, STA.
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47, SAM.
  pose proof RG as (_ & PDR & _).
  pose proof DZ as (_ & HBr & _ & _ & _ & _ & _ & ELB & _ & _ & _ & _ & _ & EPBS).
  assert (LBB : ds_lit_bufsize X <= 2 ^ 15)
    by (rewrite ELB; replace (2 ^ 15) with (2 ^ (16 - 1)) by reflexivity; apply Z.pow_le_mono_r; clear - HBr; lia).
  pose proof BL as BL0. destruct BL0 as (GS & (bw & EBW & GW) & (bp & EBP & GP) & (bh & EBH & GH) & (bb & EBB & GB) & _).
  pose proof (ZdRepLawsA.in_def_blks X) as (IS & IW & IP & IH & IB).
  specialize (IW bw EBW). specialize (IP bp EBP). specialize (IH bh EBH). specialize (IB bb EBB).
  pose proof AP as AP0. unfold ZdRepA.dsk_apartA in AP0.
  change ZdRepA.DS_SIZE_A with 5968 in GS, AP0.
  cbn [ZdRepA.all_apartA] in AP0. destruct AP0 as (AV & _).
  apply Forall_cons_iff in AV as [AVS _]. cbn [fst snd] in AVS.
  pose proof (ZdLiftKit2A.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IS GS) as KS.
  pose proof (ZdLiftKit2A.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IW GW) as KW.
  pose proof (ZdLiftKit2A.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IP GP) as KP.
  pose proof (ZdLiftKit2A.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IH GH) as KH.
  pose proof (ZdLiftKit2A.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IB GB) as KB.
  assert (KV : pv >= spz \/ pv + 112 <= lo).
  { unfold ZdStmtA.strm_ivlsA in SAP. apply Forall_cons_iff in SAP as [SV _]. cbn [fst snd] in SV. exact SV. }
  (* the two targets against the stream, the struct and every block *)
  destruct (tgt_apartA hdr L pv X S p pendc H0 BL (fun a Ha => IAP a (or_introl Ha))) as (PCV & PCS).
  destruct (tgt_apartA hdr L pv X S p bitsc H0 BL (fun a Ha => IAP a (or_intror Ha))) as (BCV & BCS).
  assert (AXW : forall c b Y n, (forall a, c <= a < c + 4 -> ~ LibRepA.fp_blksA L (LibRepA.def_blksA X) a) ->
                  In b (LibRepA.def_blksA X) -> ZRepA.grant_atA hdr L b Y n -> 0 < n -> c + 4 <= Y \/ Y + n <= c).
  { intros c b Y n HF Hb G Hn. apply apart_ivA; [lia | exact Hn |]. intros x Hx Hy. apply (HF x Hx).
    exact (ZdLiftKit2A.grant_fpA hdr L _ b Y n x H0 Hb G Hy). }
  pose proof DZ as (WB & _ & EWS & _ & EHS & _ & _ & _ & _ & LW & LP & LH & LB & _).
  assert (WS9 : 512 <= ds_w_size X) by (rewrite EWS; change 512 with (2 ^ 9); apply Z.pow_le_mono_r; clear - WB; lia).
  assert (HS8 : 256 <= ds_hash_size X) by (rewrite EHS; change 256 with (2 ^ 8); apply Z.pow_le_mono_r; clear - HBr; lia).
  assert (LB0 : 0 < ds_lit_bufsize X) by (rewrite ELB; apply Z.pow_pos_nonneg; clear - HBr; lia).
  pose proof (fun c HF => AXW c _ _ _ HF IW GW ltac:(clear - LW WS9; lia)) as AXW_W.
  pose proof (fun c HF => AXW c _ _ _ HF IP GP ltac:(clear - LP WS9; lia)) as AXW_P.
  pose proof (fun c HF => AXW c _ _ _ HF IH GH ltac:(clear - LH HS8; lia)) as AXW_H.
  pose proof (fun c HF => AXW c _ _ _ HF IB GB ltac:(clear - LB LB0; lia)) as AXW_B.
  clear AXW.
  pose proof (AXW_W pendc (fun a Ha => proj2 (IAP a (or_introl Ha)))) as PCW.
  pose proof (AXW_P pendc (fun a Ha => proj2 (IAP a (or_introl Ha)))) as PCP.
  pose proof (AXW_H pendc (fun a Ha => proj2 (IAP a (or_introl Ha)))) as PCH.
  pose proof (AXW_B pendc (fun a Ha => proj2 (IAP a (or_introl Ha)))) as PCBB.
  pose proof (AXW_W bitsc (fun a Ha => proj2 (IAP a (or_intror Ha)))) as BCW.
  pose proof (AXW_P bitsc (fun a Ha => proj2 (IAP a (or_intror Ha)))) as BCP.
  pose proof (AXW_H bitsc (fun a Ha => proj2 (IAP a (or_intror Ha)))) as BCH.
  pose proof (AXW_B bitsc (fun a Ha => proj2 (IAP a (or_intror Ha)))) as BCBB.
  clear AXW_W AXW_P AXW_H AXW_B.
  (* the slices *)
  pose proof (ZdLiftKit2A.grant_sliceA RNG m hdr L _ _ S _ H0 GS IS RB) as SLS.
  destruct (ZdLiftKit2A.slice_atA RNG m S 5968 SLS ltac:(clear; lia)) as (_ & _ & RgS & WsS).
  destruct (ZdLiftKit2A.slice_atA RNG m pv 112 RV ltac:(clear; lia)) as (_ & _ & RgV & WsV).
  destruct (ZdLiftKit2A.slice_atA RNG m pendc 4 SLP ltac:(clear; lia)) as (ZPC & (PCM & _) & RgPC & WsPC).
  destruct (ZdLiftKit2A.slice_atA RNG m bitsc 4 SLB ltac:(clear; lia)) as (ZBC & (BCM & _) & RgBC & WsBC).
  destruct WR as (WRS & _ & _ & _ & _ & _).
  change ZdRepA.DS_SIZE_A with 5968 in WRS.
  assert (MS : MemRel.mapped m S 5968) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS | right; exact SIH]).
  assert (SB0 : 0 <= S /\ S + 5968 <= 2 ^ 47) by (clear - SAM; unfold amem_rng, SHB, HIGHMEM_LO in SAM; lia).
  (* the walk's premises *)
  assert (GEO : ZdPendingA1.apdA_geo spz lo pv S pendc bitsc).
  { unfold ZdPendingA1.apdA_geo. pose proof STA as STAu. pose proof PCM as PCMu. pose proof BCM as BCMu.
    unfold amem_rng, SHB in SAM, STAu, PCMu, BCMu |- *.
    split; [clear - SPL; lia|]. split; [exact SP16|]. split; [exact SP47|]. split; [clear - SPL LHM; lia|].
    split; [exact PV0|]. split; [exact PV8|]. split; [exact STAu|]. split; [clear - KV; lia|].
    split; [exact S0|]. split; [exact S8|]. split; [exact SAM|]. split; [clear - KS; lia|].
    split; [clear - AVS; lia|]. split; [exact SIH|]. split; [exact STI|]. split; [exact LIH|].
    split; [exact PCI|]. split; [exact PC4|]. split; [clear - PCMu; lia|]. split; [clear - PCK0 SPL; lia|].
    split; [exact PCV|]. split; [exact PCS|].
    split; [exact BCI|]. split; [exact BC4|]. split; [clear - BCMu; lia|]. split; [clear - BCK0 SPL; lia|].
    split; [exact BCV|]. split; [exact BCS | exact PCB]. }
  assert (FP : ZdPendingA1.apdA_fp RNG spz pv S pendc bitsc).
  { unfold ZdPendingA1.apdA_fp.
    split; [exact RI|]. split; [exact RF|]. split; [exact RgV|].
    split; [exact (ZdLiftKitA.wsr_shadowA RNG pv 112 WsV ltac:(clear - PV0; lia) PV8 ltac:(clear; lia) eq_refl)|].
    split; [exact RgS|].
    split; [exact (ZdLiftKitA.wsr_shadowA RNG S 5968 WsS ltac:(clear - S0; lia) S8 ltac:(clear; lia) eq_refl)|].
    assert (N1 : forall c, c mod 4 = 0 -> 0 <= c -> Z.of_nat (nshz c 4) = 1).
    { intros c C4 C0. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      clear - C4 C0. Z.div_mod_to_equations. lia. }
    split; [exact RgPC|].
    split; [rewrite <- (N1 pendc PC4 ltac:(clear - PCI; lia));
            exact (ZdLiftKitA.wsr_nshzA RNG pendc 4 WsPC ltac:(clear - PCI; lia) ltac:(clear; lia))|].
    split; [exact RgBC|].
    rewrite <- (N1 bitsc BC4 ltac:(clear - BCI; lia)).
    exact (ZdLiftKitA.wsr_nshzA RNG bitsc 4 WsBC ltac:(clear - BCI; lia) ltac:(clear; lia)). }
  assert (ZSc : rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)]).
  { apply A_ckitF.rw_cons; [exact CST|]. cbn [csize].
    apply A_ckitF.rw_cons; [eapply A_ckitF.rw_at_eq; [| exact CZA]; clear; lia|]. cbn [csize].
    eapply A_ckitF.rw_at_eq; [| exact CZF]; clear; lia. }
  pose proof (DS6a.ds6a_strm _ _ _ _ SC) as C0. pose proof (DS6a.ds6a_status _ _ _ _ SC) as C8s.
  pose proof (DS6a.ds6a_pending _ _ _ _ SC) as C40.
  pose proof (MemRel.fields_nth _ _ _ _ _ 57 5940 4%nat _ SC eq_refl eq_refl) as C5940.
  cbn [ds_bi_valid set_gzhead] in C5940.
  rewrite PS in C0.
  assert (SCc : rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 (ds_status X))]).
  { apply A_ckitF.rw_cons.
    - rewrite <- (Z.add_0_r S) at 1.
      apply A_ckitF.rw_of_cell8; [exact C0 | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia]
                                | clear - S0; lia | clear - SB0; lia].
    - cbn [csize]. eapply A_ckitF.rw_at_eq; [| apply A_ckitF.rw_of_cell4;
        [exact C8s | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia] | clear - S0; lia | clear - SB0; lia]];
        clear; lia. }
  assert (C40c : rw_cells psegs m (S + 40) [C8 (Z_to_bv 64 (ds_pending X))])
    by (apply A_ckitF.rw_of_cell8; [exact C40 | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia]
                                   | clear - S0; lia | clear - SB0; lia]).
  assert (C5940c : rw_cells psegs m (S + 5940) [C4 (Z_to_bv 64 (ds_bi_valid X))])
    by (apply A_ckitF.rw_of_cell4; [exact C5940 | eapply A_ckitF.mapped_sub'; [exact MS | clear; lia | clear; lia]
                                   | clear - S0; lia | clear - SB0; lia]).
  pose proof SH as (SHZ & SHS & _). rewrite PS in SHZ. change ZdRepA.DS_SIZE_A with 5968 in SHS.
  pose proof SAM as SAMu. pose proof STA as STAu. unfold amem_rng in SAMu, STAu.
  unfold stk_shz0 in SSH.
  assert (BANDW : forall x, SHB <= x < HIGHMEM_LO -> outside [(spz - 16, spz); (pendc, pendc + 4); (bitsc, bitsc + 4)] x).
  { intros x Hx. pose proof PCM as PCMu. pose proof BCM as BCMu. unfold amem_rng in PCMu, BCMu. cbn [outside].
    clear - Hx LHM SPL PCMu BCMu. repeat split; try exact I; lia. }
  (* the model: a legal stream. zlib 1.4 (      ): the 1.4 row deflatePending14_m is the 1.3.1 one when pending fits
     32 bits, which the representation gives *)
  assert (PFIT : 0 <= ds_pending X < 2 ^ 32) by (pose proof POP as POP'; rewrite EPBS in POP'; clear - PDR POR POP' LBB; lia).
  rewrite <- (deflatePending_m_14 X PFIT).
  unfold deflatePending_m. rewrite CHK.
  match goal with |- evtF _ _ ?Q0 _ => set (QQ := Q0) end. rewrite ESP.
  apply (ZdPendingA1W.apd_walkA RNG F fc spz lo pv S pendc bitsc QQ m za zf (ds_status X) (ds_pending X) (ds_bi_valid X)
           jp jb ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           GEO FP ST MI RTC ZSc SCc C40c C5940c CPC CBC SHZ
           ltac:(exact SHS) ZPC ZBC ZA ZF SOK ltac:(clear - BVR; lia)
           (* zlib 1.4 (      ): the walk's fit premise, 0 <= pending < 2^32 (the bound the post states below) *)
           ltac:(pose proof POP as POP'; rewrite EPBS in POP'; clear - PDR POR POP' LBB; lia)).
  intros m' y5 y11 y12 y13 y14 y15 y16 y17 MU WM MI' RT' ST' CPC' CBC'.
  unfold QQ. rewrite <- ESP. cbv beta iota.
  unfold ZdStmtA.zd_retA.
  exists y5, t1, t2, y11, y12, y13, y14, y15, y16, y17, t3, t4, t5, t6, fc, m'.
  change (bv_unsigned sp) with spz.
  split; [reflexivity|]. split; [exact FRM|]. split; [unfold Z_OK; clear; lia|].
  split.
  { eapply munch_weaken; [| exact MU]. intros x Hx. apply ZdLiftKitA.outside_appA in Hx as [Hx1 Hx2].
    cbn [outside] in Hx1, Hx2 |- *. destruct Hx1 as (Hp & Hb & _). destruct Hx2 as (Hl & _).
    clear - Hp Hb Hl SPL. repeat split; try exact I; lia. }
  split; [exact WM|]. split; [exact MI'|]. split; [exact RT'|]. split; [exact ST'|].
  split.
  { unfold stk_shz0, ZdStmt2A.PENDING_STACK_A.
    exact (A_u32.shz0_munch psegs _ m m' (spz - 16) 16 ltac:(clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia)
             ltac:(clear - SP47; lia) ltac:(clear; lia) BANDW SSH MU). }
  split.
  { apply (ZdLiftKitA.srep_keepA za zf hdr m m' L HA pv z X S p gh _ SA MU WM);
      [..| exact (ZdLiftKitA.dsk_shA_munchA m m' _ X X S p SH MU BANDW DI DZ eq_refl eq_refl eq_refl eq_refl)];
      cbn [disjoint_from];
      first [ (clear - KV PCV BCV SPL; repeat split; lia) | (clear - KS PCS BCS SPL; repeat split; lia)
            | (clear - KW PCW BCW SPL; repeat split; lia) | (clear - KP PCP BCP SPL; repeat split; lia)
            | (clear - KH PCH BCH SPL; repeat split; lia) | (clear - KB PCBB BCBB SPL; repeat split; lia) ]. }
  split; [rewrite EPBS in POP; clear - PDR POR POP LBB; lia|].
  split; [clear - BVR; lia|].
  change (Z_OK =? Z_STREAM_ERROR) with false. split; [exact CPC' | exact CBC'].
Qed.

(** the statement for srep_defA *)
Theorem deflatePending_stmtA_ok : ZdStmt2A.deflatePending_stmtA.
Proof.
  unfold ZdStmt2A.deflatePending_stmtA.
  intros RNG L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    lo pv pendc bitsc z ds jp jb SR ZP SAP FPA CPC CBC PC4 BC4 PCI BCI PCK BCK PCB IAP SLP SLB.
  destruct SR as (ds2 & DQ & (S & p & gh & SAt) & R4).
  pose proof R4 as (_ & (CHK & _) & _).
  assert (EST : ds_status ds2 = ds_status ds) by ZdTwinU.deq_eq DQ.
  (* zlib 1.4 (      ): the 1.4 row reads the same three fields as the 1.3.1 one (status, pending, bi_valid) *)
  assert (EPN : ds_pending ds2 = ds_pending ds) by ZdTwinU.deq_eq DQ.
  assert (EBV : ds_bi_valid ds2 = ds_bi_valid ds) by ZdTwinU.deq_eq DQ.
  assert (E14 : deflatePending14_m ds = deflatePending14_m ds2)
    by (unfold deflatePending14_m, deflateStateCheck; rewrite EST, EPN, EBV; reflexivity).
  rewrite E14.
  assert (EDB : LibRepA.def_blksA ds2 = LibRepA.def_blksA ds) by exact (ZdLiftKitA.def_blksA_deq _ _ DQ).
  assert (EIV : ZdStmtA.strm_ivlsA L pv ds2 = ZdStmtA.strm_ivlsA L pv ds)
    by (unfold ZdStmtA.strm_ivlsA; rewrite EDB; reflexivity).
  assert (SAPX : ZdStmtA.stk_apartA L pv ds2 lo sp) by (unfold ZdStmtA.stk_apartA in *; rewrite EIV; exact SAP).
  assert (FPX : ZdStmtA.zd_fpA RNG m L pv ds2 sp ZdStmt2A.PENDING_STACK_A)
    by (unfold ZdStmtA.zd_fpA in *; rewrite EDB; exact FPA).
  assert (CHKX : deflateStateCheck ds2 = false) by (unfold deflateStateCheck; rewrite EST; exact CHK).
  assert (IAPX : forall a, (pendc <= a < pendc + 4 \/ bitsc <= a < bitsc + 4) ->
                   ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA L (LibRepA.def_blksA ds2) a) by (rewrite EDB; exact IAP).
  assert (H0 : 0 <= ZRepA.hka_hdr ZRepA.HKA_FA) by (cbn; unfold A_hookStmt.HOOK_HDR_A; lia).
  assert (ZA : 0 < ZRepA.hka_za ZRepA.HKA_FA < 2 ^ 64) by (cbn; unfold A_hookStmt.A_FA_ZALLOC; lia).
  assert (ZF : 0 < ZRepA.hka_zf ZRepA.HKA_FA < 2 ^ 64) by (cbn; unfold A_hookStmt.A_FA_ZFREE; lia).
  eapply evtF_mono.
  { exact (apd_twinA RNG L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 lo pv pendc bitsc z ds2 jp jb _ _ _ S p gh SAt H0 ZA ZF ZP SAPX FPX CPC CBC PC4 BC4 PCI BCI
             PCK BCK PCB IAPX SLP SLB CHKX). }
  intros ms' H. cbv beta in H.
  destruct (deflatePending14_m ds2) as [[rcv pending] bits].
  eapply ZdLiftKitA.zd_retA_mono; [exact H |]. intros m' (SAm & REST).
  split; [| exact REST].
  exists ds2. split; [exact DQ|]. split; [exists S, p, gh; exact SAm | exact R4].
Qed.

End PD.
