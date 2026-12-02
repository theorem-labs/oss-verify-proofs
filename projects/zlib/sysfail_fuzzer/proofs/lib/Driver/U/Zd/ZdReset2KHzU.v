(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2 DeflateLz Trees TreeModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Api14.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS F_memset.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require DS6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RDriver_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Ck Require CkStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_zmisc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require Import ZdRawU ZdModelU ZdRepU ZdFrameU ZdSmallU ZdUpdU ZdCellsU ZdResetRawU ZdReset2RawU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdResetU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require Import ZdReset2U.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require Import ZdInitRstHzU ZdUpdHzU ZdUpd2HzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdResetHzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdResetKHzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmtKDU.
Import ListNotations.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.    
Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.
#[local] Abbreviation mem := (word -> option byte).



Local Lemma dfrom_sub_r2 : forall W a n a' n', disjoint_from W a n -> a <= a' -> a' + n' <= a + n -> disjoint_from W a' n'.
Proof.
  induction W as [|[lo hi] W IH]; cbn [disjoint_from]; intros a n a' n' D H1 H2; [exact I|].
  destruct D as [D1 D2]. split; [lia| exact (IH _ _ _ _ D2 H1 H2)].
Qed.
Local Lemma cell_munch_gap_r2 : forall W (m m' : mem) S g1 g2 o w v,
  munch W m m' -> disjoint_from W (S + g1) (g2 - g1) -> 0 <= S -> S + 5968 <= 2^64 ->
  ((0 <=? g1) && (g2 <=? 5968) && (g1 <=? o) && (o + Z.of_nat w <=? g2))%bool = true ->
  MemRel.cell psegsUS m (S + o) w v -> MemRel.cell psegsUS m' (S + o) w v.
Proof.
  intros W m m' S g1 g2 o w v MU D SG0 SGH B C.
  rewrite !Bool.andb_true_iff, !Z.leb_le in B. destruct B as (((B1 & B2) & B3) & B4).
  eapply cell_munch; [exact C | exact MU | lia | lia |]. eapply dfrom_sub_r2; [exact D | lia | lia].
Qed.
Local Fixpoint fupd_all_r2 (m m' : mem) (A : Z) (L : list (Z * nat)) (vs vs' : list Z) : Prop :=
  match L, vs, vs' with
  | [], [], [] => True
  | (o, w) :: L', v :: vs1, v' :: vs1' =>
      (MemRel.cell psegsUS m (A + o) w v -> MemRel.cell psegsUS m' (A + o) w v') /\ fupd_all_r2 m m' A L' vs1 vs1'
  | _, _, _ => False
  end.
Local Lemma fields_upd_all_r2 : forall (m m' : mem) A L vs vs',
  MemRel.fields psegsUS m A L vs -> fupd_all_r2 m m' A L vs vs' -> MemRel.fields psegsUS m' A L vs'.
Proof.
  intros m m' A L. induction L as [|[o w] L IH]; intros [|v vs] [|v' vs'] HF HU;
    cbn [MemRel.fields fupd_all_r2] in HF, HU |- *; try contradiction; try exact I.
  destruct HF as (C & HF). destruct HU as (U & HU). split; [exact (U C)| exact (IH vs vs' HF HU)].
Qed.

 
Local Ltac gapd MU Sv g1 g2 prover :=
  lazymatch type of MU with munch ?W _ _ =>
    let G := fresh "GAP" in assert (G : disjoint_from W (Sv + g1) (g2 - g1)) by prover end.
Local Ltac gap_cell MU SG0 SGH C :=
  match goal with G : disjoint_from _ (_ + ?g1) (?g2 - _) |- _ =>
    apply (cell_munch_gap_r2 _ _ _ _ g1 g2 _ _ _ MU G SG0 SGH); [reflexivity | exact C] end.
Local Ltac subo H := decompose [and] H; repeat match goal with |- _ /\ _ => split end; first [assumption | exact I].
Local Ltac hide_disj :=
  repeat match goal with H : (0 < ?X /\ ?A) \/ ?B |- _ =>
           let P := fresh "POS" in
           assert (P : 0 < X /\ dr_hide ((0 < X /\ A) \/ B)) by (split; [clear - H; lia| exact H]);
           clear H; rename P into H end;
  repeat match goal with H : ?A \/ ?B |- _ => change (dr_hide (A \/ B)) in H end.
Local Ltac dlia := try unfold dr_hide in *; lia.
Local Ltac rw4 F WS S := apply cell_rw_C4 with (S := S) in F; [|exact WS|lia|unfold DS6u.ds6u_SIZE; lia|lia].

Section Reset2Hz.
  Variables (za zf hdr : Z).
  Hypothesis ZA0 : bv_unsigned (Z_to_bv 64 za) <> 0.
  Hypothesis ZF0 : bv_unsigned (Z_to_bv 64 zf) <> 0.
  Hypothesis HDR0 : 0 <= hdr.
  Context {rc : runConstT}.
  Hypothesis CK : forall (F : bvmap 5 word) (fc : bv 32), @CkStmtDU.ck_libDU (OP.mkFP F fc).

   
  Lemma dr_lm_part_hz_k : forall (L : N -> option block) (HA : Z -> option Z) (m1 : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' : word)
      (lo pv : Z) (z1 : zstrm) (ds1 : deflate_state) (ni ai no ao : Z),
    (srep_def0_hz za zf hdr) m1 L HA pv z1 ds1 -> mem_inv psegsUS m1 -> stk psegsUS m1 lo (bv_unsigned sp + -32) -> lo + 32 <= bv_unsigned sp ->
    rw_cells psegsUS m1 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra] -> frm0 fc ->
    ZdStmt2DU.stk_apart L pv ds1 lo sp ->
    ro_cells psegsUS m1 AddrUS.d_configuration_table [CB 160 cfg_tab_bytes] ->
     
    ZdStmt2DU.zs_cursors m1 pv ni ai no ao ->
    evt psegsUS (ZdStmt2DU.zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (ZdStmt2DU.strm_ivls L pv ds1) m1 0
                 (fun m' => (srep_def0_hz za zf hdr) m' L HA pv z1 (lm_init14 ds1) /\ ZdStmt2DU.zs_cursors m' pv ni ai no ao))
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 pv) s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrUS.f_deflateReset + 0x1c))) fc None m1 (seg_rom psegsUS)).
  Proof.
    intros until ao. intros SR MI1 ST1 LOSP FR1 FRM SA CT1 CUR.
    unfold ZdStmt2DU.zs_cursors in CUR. destruct CUR as (CU1 & CU2 & CU3 & CU4).
    destruct SR as (S & p & gh & SAt). pose proof SAt as SAt0.
    destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
    pose proof ZS as ZS0. unfold zsrep_hz in ZS.
    destruct ZS as (ZST & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
    pose proof (proj1 ST1) as LO0.
    pose proof ((stk_apart_ranges_hz hdr HDR0) L pv ds1 S p lo sp BLK SA) as (PVS & SS & WS0 & PS0 & HS0 & BS0).
    destruct ((strm_ivls_explicit_hz hdr) L pv ds1 S p BLK)
      as (bs & bw & bp & bh & bb & ER & ES & ES' & EWp & EW' & EPp & EP' & EHp & EH' & EBp & EB').
    pose proof (dsk_apart_all pv S p ds1 APt) as AP. cbv zeta in AP.
    destruct AP as (A_zs & A_zw & A_zp & A_zh & A_zb & A_sw & A_sp & A_sh & A_sb & A_wp & A_wh & A_wb & A_ph & A_pb & A_hb).
    pose proof DIv as (WRR & LVR & BVR & BBR & POR & POP & STR0 & LAR & SLR & PM2 & HM2 & IS & SU & IW & WU & IP & PU & IH & HU
                       & IB & BU & HWR).
    pose proof DZ as (WBR & HBR & EWS & EWM & EHS & EHM & EHSh & ELB & EWSz & EWL & EPL & EHL & EBL & EPBS).
    destruct WRb as (WS1 & WW1 & WP1 & WH1 & WB1 & WZ1).
    unfold DS6u.ds6u_SIZE in *. hide_disj.
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2^64) in SPR.
    assert (WSR : 2^9 <= ds_w_size ds1 <= 2^15) by (rewrite EWS; split; apply Z.pow_le_mono_r; lia).
    assert (HSR : 2^8 <= ds_hash_size ds1 <= 2^16) by (rewrite EHS; split; apply Z.pow_le_mono_r; lia).
     
    pose proof (DS6u.ds6u_w_size _ _ _ _ SC) as CW. pose proof (DS6u.ds6u_hash_size _ _ _ _ SC) as CH.
    pose proof (DS6u.ds6u_head _ _ _ _ SC) as CHD. pose proof (DS6u.ds6u_level _ _ _ _ SC) as CLV.
    pose proof (DSLayout.dsl_window_size Segs6u.s6u_segs AddrUS.d_static_l_desc AddrUS.d_static_d_desc AddrUS.d_static_bl_desc
                  _ _ _ _ SC) as CWS.
    cbn [ds_w_size ds_hash_size ds_window_size ds_level set_gzhead] in CW, CH, CWS, CLV.
    unfold Segs6u.s6u_segs in CW, CH, CHD, CWS, CLV.
    apply CellBridge.cell_ro_cells_C4 in CW; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in CH; [|lia|lia].
    apply CellBridge.cell_ro_cells_C8 in CHD; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in CLV; [|lia|lia].
    apply cell_rw_C8 with (S := S) in CWS; [|exact WS1|lia|unfold DS6u.ds6u_SIZE; lia|lia].
    unfold DS6u.ds6u_headA, MemRel.cells, Segs6u.s6u_segs in HD.
    assert (CHL : rw_cells psegsUS m1 (DSLayout.p_head p + 2 * (ds_hash_size ds1 - 1))
                    [C2 (Z_to_bv 64 (arr_get (ds_head ds1) (ds_hash_size ds1 - 1)))]).
    { eapply cell_rw_C2_in; [apply HD; lia | exact WH1 | lia | lia | lia]. }
     
    eapply (dr_lm1 _ m1 F fc gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra'
              (bv_unsigned sp + -32) pv S (ds_w_size ds1) (ds_hash_size ds1) (DSLayout.p_head p)
              _ _ MI1 PV0 PVH PV8 S0 SH S8 ltac:(lia) ltac:(lia) ltac:(lia) HM2 ltac:(lia)
              ltac:(clear - A_sh EHL; dlia) (proj1 ZST) CW CH CHD CWS CHL).
    intros m2 a3' a4' a5' MI2 MU2 WM2 CWS2 CHL2.
     
    assert (HDP : MemRel.cells psegsUS m2 (DSLayout.p_head p) 2 2 (ds_hash_size ds1 - 1) (arr_get (ds_head ds1))).
    { intros i Hi. eapply cell_munch; [apply HD; clear - Hi EHL; lia | exact MU2 | clear - IH Hi; lia | clear - HU Hi EHL; lia |].
      cbn [disjoint_from]. clear - Hi A_sh EHL IH HU HSR. repeat split; dlia. }
    assert (HCB : rw_cells psegsUS m2 (bv_unsigned (Z_to_bv 64 (DSLayout.p_head p)))
                    [CB (Z.to_nat (bv_unsigned (Z_to_bv 64 (2 * (ds_hash_size ds1 - 1)))))
                        (u16_bytes (arr_get (ds_head ds1)) (Z.to_nat (ds_hash_size ds1 - 1)))]).
    { rewrite !unsigned_lit by lia. apply cells2_CB; [exact HDP | lia | lia | lia |].
      eapply wr_at_sub; [eapply wr_at_transport; [exact WH1 | exact WM2] | lia ..]. }
    eapply evt_cut; [eapply F_memset.memset_spec; [exact HCB | exact MI2] |].
    intros ms3 (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & m3 & E3 & MU3 & WM3 & MI3 & CB3).
    subst ms3. rewrite !unsigned_lit in MU3, CB3 by lia. change (0 mod 256) with 0 in CB3.
    rewrite ret_pc_even by (first [lia | reflexivity]).
     
    assert (MU13 : munch [(S + 104, S + 112);
                          (DSLayout.p_head p + 2 * (ds_hash_size ds1 - 1), DSLayout.p_head p + 2 * ds_hash_size ds1);
                          (DSLayout.p_head p, DSLayout.p_head p + 2 * (ds_hash_size ds1 - 1))] m1 m3).
    { apply (munch_trans _ m1 m2 m3).
      - eapply munch_weaken; [|exact MU2]. intros x Hx. cbn [outside] in Hx |- *. tauto.
      - eapply munch_weaken; [|exact MU3]. intros x Hx. cbn [outside] in Hx |- *. tauto. }
    pose proof (wmono_trans psegsUS m1 m2 m3 WM2 WM3) as WM13.
    pose proof (rw_cells_transport psegsUS _ m1 m3 _ _ FR1 MU13 WM13
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - SS HS0 EHL LOSP SPR HSR; repeat split; dlia)) as FR3.
    assert (ST3 : stk psegsUS m3 lo (bv_unsigned sp + -32)).
    { eapply stk_transport_disjoint; [exact ST1 | exact MU13 | exact WM13 |].
      cbn [disjoint_from]. clear - SS HS0 EHL LOSP HSR. repeat split; dlia. }
    pose proof (ro_cells_transport psegsUS _ m1 m3 _ _ CLV MU13
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - A_sh EHL S0 SH HSR; repeat split; dlia)) as CLV3.
    pose proof (ro_cells_transport psegsUS _ m1 m3 _ _ CT1 MU13
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - IS IH HSR EHL; repeat split; dlia)) as CT3.
    pose proof (wr_at_transport psegsUS m1 m3 _ _ WS1 WM13) as WS3.
     
    pose proof (DS6u.ds6u_insert _ _ _ _ SC) as F1. pose proof (DS6u.ds6u_lookahead _ _ _ _ SC) as F2.
    pose proof (DS6u.ds6u_prev_length _ _ _ _ SC) as F3. pose proof (DS6u.ds6u_max_chain_length _ _ _ _ SC) as F4.
    pose proof (DS6u.ds6u_max_lazy_match _ _ _ _ SC) as F5. pose proof (DS6u.ds6u_good_match _ _ _ _ SC) as F6.
    pose proof (DS6u.ds6u_nice_match _ _ _ _ SC) as F7. pose proof (DS6u.ds6u_ins_h _ _ _ _ SC) as F8.
    pose proof (DS6u.ds6u_block_start _ _ _ _ SC) as F9. pose proof (DS6u.ds6u_match_length _ _ _ _ SC) as F10.
    pose proof (DS6u.ds6u_match_available _ _ _ _ SC) as F11. pose proof (DS6u.ds6u_strstart _ _ _ _ SC) as F12.
     
    pose proof (MemRel.fields_nth Segs6u.s6u_segs m1 S _ _ 54 5928 4%nat _ SC eq_refl eq_refl) as F13.
    cbn [ds_matches set_gzhead] in F13.
    unfold Segs6u.s6u_segs in F1, F2, F3, F4, F5, F6, F7, F8, F9, F10, F11, F12, F13.
    assert (FS : forall o w v, MemRel.cell psegsUS m1 (S + o) w v -> 128 <= o -> o + Z.of_nat w <= 5968 ->
                   MemRel.cell psegsUS m3 (S + o) w v).
    { intros o w v C Ho Hw. eapply cell_munch; [exact C | exact MU13 | clear - S0 Ho; lia | clear - SH Hw Ho; lia |].
      cbn [disjoint_from]. clear - A_sh EHL S0 SH HSR Ho Hw. repeat split; dlia. }
    apply FS in F1; [|lia|lia]. apply FS in F2; [|lia|lia]. apply FS in F3; [|lia|lia]. apply FS in F4; [|lia|lia].
    apply FS in F5; [|lia|lia]. apply FS in F6; [|lia|lia]. apply FS in F7; [|lia|lia]. apply FS in F8; [|lia|lia].
    apply FS in F9; [|lia|lia]. apply FS in F10; [|lia|lia]. apply FS in F11; [|lia|lia]. apply FS in F12; [|lia|lia].
    apply FS in F13; [|lia|lia].
    rw4 F1 WS3 S. rw4 F2 WS3 S. rw4 F3 WS3 S. rw4 F4 WS3 S. rw4 F5 WS3 S. rw4 F6 WS3 S. rw4 F7 WS3 S. rw4 F8 WS3 S.
    rw4 F10 WS3 S. rw4 F13 WS3 S.
     
    assert (WSL : wr_at psegsUS m3 (S + 5960) 4) by (eapply wr_at_sub; [exact WS3 | lia ..]).
    destruct (junk_CB4 m3 (S + 5960) WSL ltac:(clear - IS; dlia)) as (jsl & HSL).
    apply cell_rw_C8 with (S := S) in F9; [|exact WS3|lia|unfold DS6u.ds6u_SIZE; lia|lia].
    replace (S + 172) with (S + 168 + 4) in F12 by lia.
    pose proof (two_C4_CB8 m3 (S + 168) _ _ F11 F12 ltac:(eapply wr_at_sub; [exact WS3 | lia ..]) ltac:(lia) ltac:(lia))
      as F1112.
     
    eapply evt_mono.
    { eapply (dr_lm2 m3 F fc ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (DSLayout.p_head p)) b1 b2 b3 b4 b5 b6 b7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' lo S (ds_level ds1)
                _ _ _ _ _ _ _ _ _ _ _ jsl _ MI3 ST3 LOSP FR3 S0 SH S8 ltac:(clear - SS; dlia) CLV3 ltac:(lia) CT3
                ltac:(clear - IS; dlia) F13 HSL F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F1112). }
    intros ms' P4. unfold dr_lm2_post in P4.
    destruct P4 as (c1 & c2 & c3 & c4 & c5 & c6 & c7 & m4 & E4 & MU4 & WM4 & MI4 & ST4
                    & GMT & GSL & G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11).
     
    assert (MU14 : munch [(S + 104, S + 112);
                          (DSLayout.p_head p + 2 * (ds_hash_size ds1 - 1), DSLayout.p_head p + 2 * ds_hash_size ds1);
                          (DSLayout.p_head p, DSLayout.p_head p + 2 * (ds_hash_size ds1 - 1));
                          (S + 128, S + 132); (S + 152, S + 156); (S + 152, S + 164); (S + 168, S + 176);
                          (S + 180, S + 196); (S + 204, S + 212); (S + 5928, S + 5936); (S + 5960, S + 5964)] m1 m4).
    { apply (munch_trans _ m1 m3 m4).
       
      - eapply munch_weaken; [|exact MU13]. intros x Hx. cbn [outside] in Hx |- *. decompose [and] Hx; repeat split; assumption.
      - eapply munch_weaken; [|exact MU4]. intros x Hx. cbn [outside] in Hx |- *. decompose [and] Hx; repeat split; assumption. }
    pose proof (wmono_trans psegsUS m1 m3 m4 WM13 WM4) as WM14.
    unfold ZdStmt2DU.zd_ret. exists t0', t1', t2', c1, c2, c3, c4, c5, c6, c7, t3', t4', t5', t6', fc, m4.
    split; [exact E4|]. split; [exact FRM|]. split; [lia|].
    split.
    { eapply munch_weaken; [|exact MU14]. rewrite ER. intros xa Hx. cbn [app outside] in Hx |- *.
      destruct Hx as (_ & H2 & _ & _ & H5 & _ & _ & _).
      clear - H2 H5 ES ES' EHp EH' EHL HSR HDR0. repeat split; dlia. }
    split; [exact WM14|]. split; [exact MI4|]. split; [exact ST4|].
    split; [| refine (conj (rw_cells_transport psegsUS _ m1 m4 _ _ CU1 MU14 WM14 _) (conj (rw_cells_transport psegsUS _ m1 m4 _ _ CU2 MU14 WM14 _) (conj (rw_cells_transport psegsUS _ m1 m4 _ _ CU3 MU14 WM14 _) (rw_cells_transport psegsUS _ m1 m4 _ _ CU4 MU14 WM14 _)))); cbn [disjoint_from]; simpl_sizes; clear - A_zs A_zh EHL HSR; repeat split; dlia].
     
     
    pose proof (rw_cells_transport psegsUS _ m2 m3 _ _ CWS2 MU3 WM3
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - A_sh EHL S0 SH HSR; repeat split; dlia)) as CWS3.
    pose proof (rw_cells_transport psegsUS _ m3 m4 _ _ CWS3 MU4 WM4
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - S0; repeat split; dlia)) as CWS4.
    apply rw_C8_cell in CWS4. apply rw_C4_cell in GMT, GSL, G1, G2, G3, G4, G5, G6, G7, G8, G10. apply rw_C8_cell in G9.
    apply C8z_two_cells in G11. destruct G11 as (G11 & G12). replace (S + 168 + 4) with (S + 172) in G12 by lia.
    pose proof (rw_cells_transport psegsUS _ m2 m3 _ _ CHL2 MU3 WM3
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - HSR; repeat split; dlia)) as CHL3.
    pose proof (rw_cells_transport psegsUS _ m3 m4 _ _ CHL3 MU4 WM4
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - A_sh EHL S0 SH HSR; repeat split; dlia)) as CHL4.
    pose proof (CB0_cells2 m3 (DSLayout.p_head p) (ds_hash_size ds1 - 1) CB3 ltac:(lia)) as Z3.
    rewrite lm_init14_set. exists S, p, gh.
    eapply ((srep_at_upd2_hz za zf hdr) m1 m4 L HA pv z1 z1 ds1 (lm_set14 ds1) S p gh _ SAt0 MU14 WM14).
    - cbn [disjoint_from]. clear - A_sw A_wh EHL HSR. repeat split; dlia.
    - cbn [disjoint_from]. clear - A_sp A_ph EHL HSR. repeat split; dlia.
    - eapply (zsrep_hz_munch za zf); [exact ZS0 | exact MU14 | exact WM14 |]. cbn [disjoint_from]. clear - A_zs A_zh EHL HSR.
      repeat split; dlia.
    -  
      clear - SC MU14 CWS4 GMT GSL G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 A_sh EHL S0 SH HSR.
      

      assert (SG0 : 0 <= S) by (clear - S0; lia). assert (SGH : S + 5968 <= 2^64) by (clear - SH; lia).
       
      gapd MU14 S 5964 5968 ltac:(cbn [disjoint_from]; clear - A_sh EHL S0 SH HSR; repeat split; dlia).
      gapd MU14 S 164 168 ltac:(cbn [disjoint_from]; clear - A_sh EHL S0 SH HSR; repeat split; dlia).
      gapd MU14 S 176 180 ltac:(cbn [disjoint_from]; clear - A_sh EHL S0 SH HSR; repeat split; dlia).
      gapd MU14 S 196 204 ltac:(cbn [disjoint_from]; clear - A_sh EHL S0 SH HSR; repeat split; dlia).
      gapd MU14 S 112 128 ltac:(cbn [disjoint_from]; clear - A_sh EHL S0 SH HSR; repeat split; dlia).
      gapd MU14 S 5936 5960 ltac:(cbn [disjoint_from]; clear - A_sh EHL S0 SH HSR; repeat split; dlia).
      gapd MU14 S 132 152 ltac:(cbn [disjoint_from]; clear - A_sh EHL S0 SH HSR; repeat split; dlia).
      gapd MU14 S 212 5928 ltac:(cbn [disjoint_from]; clear - A_sh EHL S0 SH HSR; repeat split; dlia).
      gapd MU14 S 0 104 ltac:(cbn [disjoint_from]; clear - A_sh EHL S0 SH HSR; repeat split; dlia).
      eapply fields_upd_all_r2; [exact SC |].
      cbn -[MemRel.cell psegsUS]. repeat match goal with |- _ /\ _ => split end.
      all: first [ exact I | intros C; first [ gap_cell MU14 SG0 SGH C | eapply cell_mod; [eassumption | reflexivity] ] ].
    - change (DS6u.ds6u_arrays m4 S ds1).
      eapply ds6u_arrays_munch; [exact AR | exact MU14 | | lia | lia]. cbn [disjoint_from]. clear - A_sh EHL S0 SH HSR.
      repeat split; dlia.
    - change (DS6u.ds6u_pendA m4 p ds1). unfold DS6u.ds6u_pendA in *.
      eapply arr_munch; [exact PB | exact MU14 | | lia | right; lia | reflexivity].
      rewrite Z.mul_1_l. cbn [disjoint_from]. clear - A_sb A_hb EHL HSR. repeat split; dlia.
    - unfold DS6u.ds6u_headA, MemRel.cells, psegsUS.
      change (ds_head (lm_set14 ds1)) with (arr_fill (arr_set (ds_head ds1) (ds_hash_size ds1 - 1) NIL) 0 (ds_hash_size ds1 - 1) 0).
      rewrite arr_len_fill, arr_len_set. intros i Hi.
      rewrite (clear_head_get (ds_head ds1) (ds_hash_size ds1) i ltac:(lia) ltac:(lia) ltac:(lia)).
      destruct (Z.lt_ge_cases i (ds_hash_size ds1 - 1)) as [Hl|Hg].
      + eapply cell_munch; [apply Z3; lia | exact MU4 | lia | lia |].
        cbn [disjoint_from]. clear - Hi Hl A_sh EHL S0 SH HSR IH HU. repeat split; dlia.
      + replace i with (ds_hash_size ds1 - 1) by lia. exact (rw_C2z_cell m4 _ CHL4).
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - change (ds_head (lm_set14 ds1)) with (arr_fill (arr_set (ds_head ds1) (ds_hash_size ds1 - 1) NIL) 0 (ds_hash_size ds1 - 1) 0).
      rewrite arr_len_fill, arr_len_set. reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - exact (tree_lens_lm14 ds1 TL).
    - unfold dsk_ranges in RG |- *. cbn -[arr_fill arr_set Z.pow]. lia.
    - unfold dsizesU. cbn -[arr_fill arr_set Z.pow]. rewrite arr_len_fill, arr_len_set.
      repeat match goal with |- _ /\ _ => split end; first [assumption | lia].
    - unfold dsk_bytes in DB8 |- *. cbn -[arr_fill arr_set Z.pow]. exact DB8.
    - unfold dsk_inv. cbn -[arr_fill arr_set Z.pow]. rewrite arr_len_fill, arr_len_set.
      repeat match goal with |- _ /\ _ => split end;
        first [assumption | lia | match goal with H : _ /\ dr_hide ?D |- ?D => exact (proj2 H) end].
  Qed.

  Theorem deflateReset_stmtU0_hz_k_ok : ZdStmtKDU.deflateReset_stmtU_k (srep_def0_hz za zf hdr).
  Proof.
    unfold ZdStmtKDU.deflateReset_stmtU_k, ZdStmt2DU.zd_pre, ZdStmt2DU.U_DEFLATERESET.
    intros L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      lo pv z ds ni ai no ao SR (MI & ST & LOSP & SP16 & RA2 & FRM) SA URO ATL PVI CUR.
    unfold ZdStmt2DU.zs_cursors in CUR. destruct CUR as (CU1 & CU2 & CU3 & CU4).
    unfold ZdStmtDU.ZD_STACK_U in LOSP.
    pose proof SR as SR0. destruct SR as (S & p & gh & SAt). pose proof SAt as SAt0.
    destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
    pose proof DIv as (WRR & LVR & BVR & BBR & POR & POP & STR0 & LAR & SLR & PM2 & HM2 & IS & SU & IW & WU & IP & PU & IH & HU
                       & IB & BU & HWR).
    pose proof ((stk_apart_ranges_hz hdr HDR0) L pv ds S p lo sp BLK SA) as (PVS & SS & WS0 & PS0 & HS0 & BS0).
    destruct ((strm_ivls_explicit_hz hdr) L pv ds S p BLK)
      as (bs & bw & bp & bh & bb & ER & ES & ES' & EWp & EW' & EPp & EP' & EHp & EH' & EBp & EB').
    pose proof (proj1 ST) as LO0. pose proof (@ATOP_lo rc) as AL.
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2^64) in SPR.
    unfold DS6u.ds6u_SIZE in *. hide_disj.
     
    pose proof (cfg_tab_cells m URO) as CT.
    assert (DT : forall hi, disjoint_from (ZdStmt2DU.strm_ivls L pv ds ++ [(lo, hi)]) AddrUS.d_configuration_table
                              (Z.of_nat (cells_size [CB 160 cfg_tab_bytes]))).
    {  
      intros hi. unfold ZdStmt2DU.strm_ivls. cbn [app disjoint_from]. simpl_sizes.
      split; [unfold ZdStmtDU.ZSTRM_SIZE; clear - PVI; dlia|].
      apply disjoint_out_img; [exact ((blk_ivls_out_hz hdr) L ds S p BLK)| lia| lia|].
      cbn [disjoint_from]. clear - ATL AL. split; [dlia| exact I]. }
     
    eapply (dr_entry _ m F fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo pv
              MI ST ltac:(lia)).
    intros m0 MI0 ST0 FR0 MU0 WM0.
    assert (CUR0 : ZdStmt2DU.zs_cursors m0 pv ni ai no ao).
    { unfold ZdStmt2DU.zs_cursors. refine (conj (rw_cells_transport psegsUS _ m m0 _ _ CU1 MU0 WM0 _) (conj (rw_cells_transport psegsUS _ m m0 _ _ CU2 MU0 WM0 _) (conj (rw_cells_transport psegsUS _ m m0 _ _ CU3 MU0 WM0 _) (rw_cells_transport psegsUS _ m m0 _ _ CU4 MU0 WM0 _)))); cbn [disjoint_from]; simpl_sizes; clear - PVS LOSP SPR; repeat split; dlia. }
    assert (SRm0 : (srep_def0_hz za zf hdr) m0 L HA pv z ds).
    { exists S, p, gh. eapply (srep_at_munch_off_hz za zf hdr); [exact SAt0 | exact MU0 | exact WM0 | ..].
      all: cbn [disjoint_from]; unfold DS6u.ds6u_SIZE; clear - PVS SS WS0 PS0 HS0 BS0 LOSP; repeat split; dlia. }
    assert (SA0 : ZdStmt2DU.stk_apart L pv ds lo (Z_to_bv 64 (bv_unsigned sp + -32))).
    { eapply stk_apart_mono; [exact SA | rewrite unsigned_lit by lia; lia]. }
    eapply evt_cut.
    { exact (ZdResetKHzU.deflateResetKeep_gen_hz_k za zf hdr ZA0 ZF0 HDR0 CK L HA m0 F fc (Z_to_bv 64 (addr! (AddrUS.f_deflateReset + 0x1c)))
               (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 pv) s1 a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo pv z ds ni ai no ao SRm0 MI0
               ltac:(rewrite unsigned_lit by lia; exact ST0) ltac:(rewrite unsigned_lit by lia; lia)
               ltac:(rewrite unsigned_lit by lia; clear - SP16; Z.div_mod_to_equations; lia)
               ltac:(rewrite unsigned_lit by lia; reflexivity) FRM SA0 CUR0). }
    intros ms1 POST1.
     
    assert (CHKd : deflateStateCheck ds = true \/ deflateStateCheck ds = false) by (destruct (deflateStateCheck ds); auto).
    destruct CHKd as [CHK|CHK].
    -  
      rewrite (ZdResetU.drk_bad ds z CHK) in POST1. rewrite (dr14_bad ds z CHK). cbv beta iota in POST1 |- *.
      destruct POST1 as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & fc' & m1
                         & E1 & FRM1 & RCR & MU1 & WM1 & MI1 & ST1 & SR1).
      subst ms1. rewrite ret_pc_even by (first [lia | reflexivity]).
      rewrite unsigned_lit in MU1, ST1 by lia.
      pose proof (rw_cells_transport psegsUS _ m0 m1 _ _ FR0 MU1 WM1
                    ltac:(apply disj_app; [eapply dr_apart_disj; [exact SA | lia | simpl_sizes; lia]
                                          | cbn [disjoint_from]; simpl_sizes; split; [lia | exact I]])) as FR1.
      eapply evt_mono.
      { eapply (dr_ret_bad m1 F fc' ra sp gp tp t0' t1' t2' s0 s1 b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3' t4' t5' t6' _ _ _ lo _ ST1 ltac:(lia) FR1 RCR); cbn; try unfold Z_STREAM_ERROR; lia. }
      intros ms' (E & ST').
      unfold ZdStmt2DU.zd_ret. exists t0', t1', t2', b1, b2, b3, b4, b5, b6, b7, t3', t4', t5', t6', fc', m1.
      split; [exact E|]. split; [exact FRM1|]. split; [exact RCR|].
      split.
      { apply (munch_trans _ m m0 m1).
        - eapply munch_weaken; [|exact MU0]. rewrite ER. intros x Hx. cbn [app outside] in Hx |- *.
          destruct Hx as (_ & _ & _ & _ & _ & _ & Hl & _). clear - Hl LOSP. split; [lia | exact I].
        - eapply munch_weaken; [|exact MU1]. rewrite ER. intros x Hx. cbn [app outside] in Hx |- *.
          destruct Hx as (H1 & H2 & H3 & H4 & H5 & H6 & Hl & _). clear - H1 H2 H3 H4 H5 H6 Hl LOSP.
          repeat split; first [assumption | lia]. }
      split; [exact (wmono_trans psegsUS m m0 m1 WM0 WM1)|]. split; [exact MI1|]. split; [exact ST'|].
      exact SR1.
    -  
      rewrite (ZdResetU.drk_ok ds z CHK) in POST1. rewrite (dr14_ok ds z CHK). cbv beta iota in POST1 |- *.
      destruct POST1 as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & fc' & m1
                         & E1 & FRM1 & RCR & MU1 & WM1 & MI1 & ST1 & SR1).
      subst ms1. rewrite ret_pc_even by (first [lia | reflexivity]).
      rewrite unsigned_lit in MU1, ST1 by lia.
      destruct (ZdResetU.rk_fin ds z) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                          & _ & _ & _ & _ & _ & F27 & F28 & F29 & F30 & F31 & _).
      cbv zeta in F27, F28, F29, F30, F31.
      pose proof (strm_ivls_blks L pv ds (ZdResetU.rk_end ds z) F27 F28 F29 F30 F31) as EIV.
      pose proof (rw_cells_transport psegsUS _ m0 m1 _ _ FR0 MU1 WM1
                    ltac:(apply disj_app; [eapply dr_apart_disj; [exact SA | lia | simpl_sizes; lia]
                                          | cbn [disjoint_from]; simpl_sizes; split; [lia | exact I]])) as FR1.
      pose proof (ro_cells_transport psegsUS _ m m0 _ _ CT MU0
                    ltac:(cbn [disjoint_from]; simpl_sizes; clear - ATL AL LOSP; split; [lia | exact I])) as CT0.
      pose proof (ro_cells_transport psegsUS _ m0 m1 _ _ CT0 MU1 (DT _)) as CT1.
      rewrite (lm14_strm (ZdResetU.rk_end ds z)).
      replace (zr_rc (zret_of_cs (ds_strm (ZdResetU.rk_end ds z)) Z_OK)) with 0 by reflexivity.
      remember (ZdResetU.rk_end ds z) as ds1 eqn:Eds1.
      eapply evt_mono.
      { exact (dr_lm_part_hz_k L HA m1 F fc' ra sp gp tp t0' t1' t2' s0 s1 b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 t3' t4' t5' t6' _ lo pv _ ds1 ni ai no ao (proj1 SR1) MI1 ST1 ltac:(lia) FR1 FRM1
                 ltac:(unfold ZdStmt2DU.stk_apart; rewrite EIV; exact SA) CT1 (proj2 SR1)). }
      intros ms' (u0 & u1 & u2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & u3 & u4 & u5 & u6 & fc'' & m4
                  & E4 & FRM4 & RC4 & MU4 & WM4 & MI4 & ST4 & SR4).
      unfold ZdStmt2DU.zd_ret. exists u0, u1, u2, d1, d2, d3, d4, d5, d6, d7, u3, u4, u5, u6, fc'', m4.
      split; [exact E4|]. split; [exact FRM4|]. split; [exact RC4|].
      split.
      { rewrite EIV in MU4. apply (munch_trans _ m m1 m4); [| exact MU4].
        apply (munch_trans _ m m0 m1).
        - eapply munch_weaken; [|exact MU0]. rewrite ER. intros x Hx. cbn [app outside] in Hx |- *.
          destruct Hx as (_ & _ & _ & _ & _ & _ & Hl & _). clear - Hl LOSP. split; [lia | exact I].
        - eapply munch_weaken; [|exact MU1]. rewrite ER. intros x Hx. cbn [app outside] in Hx |- *.
          destruct Hx as (H1 & H2 & H3 & H4 & H5 & H6 & Hl & _). clear - H1 H2 H3 H4 H5 H6 Hl LOSP.
          repeat split; first [assumption | lia]. }
      split; [exact (wmono_trans psegsUS m m1 m4 (wmono_trans psegsUS m m0 m1 WM0 WM1) WM4)|].
      split; [exact MI4|]. split; [exact ST4|]. exact SR4.
  Qed.
End Reset2Hz.
