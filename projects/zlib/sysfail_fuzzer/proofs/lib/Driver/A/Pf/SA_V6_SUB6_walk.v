(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst MState Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg A_u16 ShadowA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_u16f A_vop_u64F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA SASpFrame SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require SA_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_Vkit SA_V2_SUB0_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation wz z := (Z_to_bv 64 z).

 
Definition SA_WO_R_VOP : Z := (addr! (AddrAS.f_target_run + 0xe24)).     
Definition SA_WO_R_SER : Z := (addr! (AddrAS.f_target_run + 0xec0)).     
Definition SA_WO_R_KIND : Z := (addr! (AddrAS.f_target_run + 0x1220)).   
Definition SA_WO_R_NOSER : Z := (addr! (AddrAS.f_target_run + 0xedc)).   
Definition SA_WO_R_LINEF : Z := (addr! (AddrAS.f_target_run + 0x12f4)).  
Definition SA_WO_R_LINE : Z := (addr! (AddrAS.f_target_run + 0x1330)).   

 
Definition ob_SA (v : vmc) (payload : list byte) (k : Z) : Z := zbyte_at payload (mv_pc v + k).
Definition wn_SA (v : vmc) (payload : list byte) : Z :=
  ob_SA v payload 2 + 256 * ob_SA v payload 3 + 65536 * ob_SA v payload 4 + 16777216 * ob_SA v payload 5.
Definition v6_SA (v : vmc) : vmc := set_pc v (mv_pc v + 6).
Definition wh_SA (v : vmc) (payload : list byte) : Z := u64_val4 (v6_SA v) payload.
Definition pf_strSA (ok : bool) : Z := if ok then AddrAS.d_dsl____str__7 else AddrAS.d_dsl____str__8.

 
Ltac o1_shz v r :=
  try (match r with ?p + ?k => replace (mv_prog v + p + k) with (mv_prog v + r) in * by lia end);
  repeat match goal with
  | |- context [Z.land (mv_prog v + r) ?o] =>
      replace (Z.land (mv_prog v + r) o) with (mv_prog v + r)
        by (symmetry; change o with (Z.ones 64); rewrite Z.land_ones by lia; apply Z.mod_small; lia)
  | |- context [(mv_prog v + r) mod ?M] =>
      replace ((mv_prog v + r) mod M) with (mv_prog v + r) by (symmetry; apply Z.mod_small; lia)
  end;
  match goal with |- context [Z.shiftr (mv_prog v + r) 3 + ?c] =>
    let K0 := fresh "K0" in let K1 := fresh "K1" in
    pose proof (shr3_mono (mv_prog v) (mv_prog v + r) ltac:(lia) ltac:(lia)) as K0;
    pose proof (shr3_mono (mv_prog v + r) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)) as K1;
    replace (Z.shiftr (mv_prog v + r) 3 + c)
      with (Z.shiftr (mv_prog v) 3 + c + (Z.shiftr (mv_prog v + r) 3 - Z.shiftr (mv_prog v) 3)) by lia;
    match goal with H : u8ro _ _ (Z.shiftr (mv_prog v) 3 + _) _ |- _ =>
      shz_rd H (Z.shiftr (mv_prog v + r) 3 - Z.shiftr (mv_prog v) 3) end
  end.
 
Ltac o1_byte v payload PB i b NB ZB RB :=
  destruct (nth_error_in payload i ltac:(lia) ltac:(lia)) as (b & NB & ZB);
  pose proof (u8ro_read psegsAS _ (mv_prog v) payload i b (wa (mv_prog v + i)) PB NB ltac:(lia) eq_refl)
    as RB.
 
Ltac o1_shl8 :=
  repeat match goal with |- context [Z.shiftl (bv_unsigned ?b) 8] =>
    let E := fresh "E8" in
    assert (E : Z.shiftl (bv_unsigned b) 8 = 256 * bv_unsigned b)
      by (rewrite Z.shiftl_mul_pow2 by lia; change (2 ^ 8) with 256; lia);
    rewrite E in *; clear E end.
 
Ltac o3_close K V0 SEP :=
  eapply K; [eassumption| | eassumption| eassumption| eassumption| | ];
  [ match goal with H : rw_cells _ ?mm (ac_sp _ + -16) _ |- bytes_at _ ?mm _ _ =>
      let Hc := fresh "Hc" in pose proof H as Hc; destruct Hc as [[_ BA] _];
      cbn [cells_bytes cbytes] in BA; cbn [u64s]; exact BA end
  | unfold VAT; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport; [exact V0| eassumption| eassumption|];
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]; rewrite vcells_size; unfold VSIZE; clear - SEP; lia
  | match goal with H : rw_cells _ ?mm (ac_sp ?F + -16) _, S : stk _ ?mm ?lo (ac_sp ?F + -16) |- stk _ ?mm _ _ =>
      let SR := fresh "SR" in
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_release psegsAS mm lo (ac_sp F + -16) _ S H ltac:(lia)) as SR;
      cbn [cells_size csize] in SR;
      match type of SR with stk _ _ _ ?x => replace x with (ac_sp F) in SR by lia end; exact SR end ].
 
Ltac o3_heq h t wh EH :=
  match goal with |- context [bv_eqb (Z_to_bv 64 (Z.lxor h t * ?c)) (Z_to_bv 64 wh)] =>
    let E := fresh "EQB" in
    assert (E : bv_eqb (Z_to_bv 64 (Z.lxor h t * c)) (Z_to_bv 64 wh) = true)
      by (rewrite bv_eqb_Z, !Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; change (2 ^ Z.of_N 64) with (2 ^ 64);
          rewrite EH, (Z.mod_small wh) by lia; apply Z.eqb_refl);
    rewrite E; cbn [negb]; clear E
  end.
Ltac o3_hne h t wh NH :=
  match goal with |- context [bv_eqb (Z_to_bv 64 (Z.lxor h t * ?c)) (Z_to_bv 64 wh)] =>
    let E := fresh "EQB" in
    assert (E : bv_eqb (Z_to_bv 64 (Z.lxor h t * c)) (Z_to_bv 64 wh) = false)
      by (rewrite bv_eqb_Z, !Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; change (2 ^ Z.of_N 64) with (2 ^ 64);
          rewrite (Z.mod_small wh) by lia; apply Z.eqb_neq; exact NH);
    rewrite E; cbn [negb]; clear E
  end.

Section WalkSA6.
  Context {rc : runConstT}.

  

  Lemma trSA_O1 :
    forall (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE : Z) (v : vmc) (payload : list byte)
           (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32) (c24 c32 c56 : word)
           (x1 x5 x6 x7 x10 x12 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word),
      vop_ctxSA F RNG v payload m ->
      stk psegsAS m (ac_lo F) (ac_sp F) -> ac_lo F + 48 <= ac_sp F -> ATOP <= ac_lo F ->
      (ac_sp F <= V_A F \/ V_A F + VSIZE <= ac_sp F - 48) -> amem_rng (V_A F) VSIZE ->
      rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
      rw_cells psegsAS m (ac_sp F + 24) [C8 c24; C8 c32] -> rw_cells psegsAS m (ac_sp F + 56) [C8 c56] ->
      rng RNG (ac_sp F) 408 -> (ac_sp F + 408 <= V_A F \/ V_A F + VSIZE <= ac_sp F) ->
       
      (forall y10 : word, mv_frame_end v - mv_pc v <= 13 ->
         evtF psegsAS RNG Q
           (MS (lregsSA F SPE x1 x5 x6 x7 y10 (wz AddrAS.d___str__21) (wz 13) (wz (mv_frame_end v)) (wz (mv_pc v - 1))
                  (wz (mv_pc v)) x16 x17 x19 x20 (wz 1) x28 x29 x30 x31)
               FR (wz SA_K_NOTE_FAIL) fc None m (seg_rom psegsAS))) ->
       
      (forall (y11 y12 y13 y14 y15 y16 y17 : word) (m' : word -> option byte), 13 < mv_frame_end v - mv_pc v ->
         munch [(V_A F + 16, V_A F + 24); (ac_sp F + 24, ac_sp F + 40); (ac_sp F + 56, ac_sp F + 64); (ac_sp F - 48, ac_sp F)]
           m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
         VAT psegsAS m' (V_A F) (vu4 (v6_SA v) payload) -> u8ro psegsAS m' (mv_prog v) payload ->
         stk psegsAS m' (ac_lo F) (ac_sp F) -> shbase_ok psegsAS m' -> shz0 psegsAS m' (V_A F) VSIZE ->
         rw_cells psegsAS m' (ac_sp F + 24) [C8 (wz (256 * ob_SA v payload 3)); C8 (wz (ob_SA v payload 2))] ->
         rw_cells psegsAS m' (ac_sp F + 56) [C8 (wz (ob_SA v payload 0))] ->
         evtF psegsAS RNG Q
           (MS (sregsSA F SPE (ac_sp F) (wz SA_WO_R_VOP) x5 x6 x7 (wz (wh_SA v payload)) y11 y12 y13 y14 y15 y16 y17
                  (wz (ob_SA v payload 1)) (wz (256 * ob_SA v payload 5)) (wz 1) (wz (ob_SA v payload 4)) x28 x29 x30 x31)
               FR (wz SA_WO_R_VOP) fc None m' (seg_rom psegsAS))) ->
      evtF psegsAS RNG Q
        (MS (lregsSA F SPE x1 x5 x6 x7 x10 (wz (mv_prog v)) x12 (wz (mv_frame_end v)) (wz (mv_pc v - 1)) (wz (mv_pc v))
               x16 x17 x19 x20 x21 x28 x29 x30 x31)
            FR (wz SA_V_stmts.SA_V_OBJ) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros VC ST LO48 ATL SEP48 AMV RIMG C2432 C56 RS SEPF KS KV.
    pose proof VC as (VIM & VB & V8 & V0 & WF & MI & RV & PB & PL & PCFE & FEPL & SZP & AMP & RP & RPS & SEPP & SEPPS
                      & SZV & RVS & SEPVS & SHB0 & P0 & PLO & RLO).
    unfold VSIZE in *.
    pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3.
    pose proof (wf_prog_len v WF) as R4. unfold zu64 in R1, R2, R3, R4.
    pose proof (rng_bounds _ _ _ RS) as RSB. pose proof (rng_bounds _ _ _ RV) as RVB.
    unfold lregsSA in *. unfold SA_V_stmts.SA_V_OBJ.
     
    zstep. zstep. zstep.
    destruct (Z.lt_ge_cases 13 (mv_frame_end v - mv_pc v)) as [LONG|SHORT].
    2:{ brF_f Br. clear Br.
         
        zstep. zstep. zstep. zstep.
        unfold SA_K_NOTE_FAIL in KS. eapply KS. lia. }
    brF_t Br. clear Br.
    

    pose proof SZP as SZPr. unfold shz0 in SZPr.
    pose proof SZV as SZVk. unfold shz0 in SZVk.
    set (NP := nshz (mv_prog v) (mv_prog_len v)) in *.
    set (NS := nshz (V_A F) 648) in *.
    assert (HNP : Z.of_nat (length (repeat (Z_to_bv 8 0) NP)) = Z.of_nat NP) by (rewrite repeat_length; reflexivity).
    assert (HNS : Z.of_nat (length (repeat (Z_to_bv 8 0) NS)) = Z.of_nat NS) by (rewrite repeat_length; reflexivity).
    assert (NPv : Z.of_nat NP = Z.shiftr (mv_prog v + mv_prog_len v - 1) 3 - Z.shiftr (mv_prog v) 3 + 1).
    { unfold NP, nshz. rewrite Z2Nat.id; [reflexivity|].
      pose proof (shr3_mono (mv_prog v) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)). lia. }
    assert (NSv : Z.of_nat NS = Z.shiftr (V_A F + 648 - 1) 3 - Z.shiftr (V_A F) 3 + 1).
    { unfold NS, nshz. rewrite Z2Nat.id; [reflexivity|].
      pose proof (shr3_mono (V_A F) (V_A F + 648 - 1) ltac:(lia) ltac:(lia)). lia. }
    pose proof (@ATOP_lo rc) as ALO.
    assert (SDS : shadow_of (mv_prog v) + Z.of_nat NP <= ac_lo F).
    { rewrite NPv. unfold shadow_of. clear - AMP ATL ALO R1 R2 R3 R4 LONG FEPL PCFE.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold amem_rng, HIGHMEM_LO, SHB in *.
      let p := eval vm_compute in (2 ^ 47) in change (2 ^ 47) with p in *.
      Z.div_mod_to_equations. lia. }
    assert (SDV : shadow_of (V_A F) + Z.of_nat NS <= ac_lo F).
    { rewrite NSv. unfold shadow_of. clear - AMV ATL ALO RVB.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold amem_rng, HIGHMEM_LO, SHB in *.
      let p := eval vm_compute in (2 ^ 47) in change (2 ^ 47) with p in *.
      Z.div_mod_to_equations. lia. }
    unfold shadow_of, SHB in *.
    pose proof V0 as V0k. pose proof SHB0 as (SHG & SHV).
     
    match type of SHG with rw_cells _ _ ?g _ => let gv := eval vm_compute in g in change g with gv in SHG end.
    match type of SHV with rw_cells _ _ ?w _ => let wv := eval vm_compute in w in change w with wv in SHV end.
    let hv := eval vm_compute in AddrAS.img_hi in change AddrAS.img_hi with hv in VIM.
    pose proof (munch_refl [(V_A F + 16, V_A F + 24); (ac_sp F + 24, ac_sp F + 40); (ac_sp F + 56, ac_sp F + 64);
                            (ac_sp F - 48, ac_sp F)] m) as MU.
    pose proof (wmono_refl psegsAS m) as WM.
    vat_open V0.
     
    zstep. try (brF_f Br; clear Br).
    zstep. zstep. zstep. zstep. zstep.
    try replace (mv_pc v - 1 + 2) with (mv_pc v + 1) in * by lia.
    o1_shz v (mv_pc v).
     
    zstep. zstep. try first [if_true | if_false].
    o1_byte v payload PB (mv_pc v) b0 NB0 ZB0 RB0.
    zstep. zstep. zstep.
     
    zstep. zstep. try (brF_f Br; clear Br).
    zstep. zstep. zstep. zstep. zstep.
    try replace (mv_pc v + 1 + 1) with (mv_pc v + 2) in * by lia.
    o1_shz v (mv_pc v + 1).
     
    zstep. zstep. try first [if_true | if_false].
    o1_byte v payload PB (mv_pc v + 1) b1 NB1 ZB1 RB1.
    zstep. zstep.
     
    zstep. zstep. try (brF_f Br; clear Br).
    zstep. zstep. zstep. zstep. zstep.
    try replace (mv_pc v + 2 + 1) with (mv_pc v + 3) in * by lia.
    o1_shz v (mv_pc v + 2).
    zstep. zstep. try first [if_true | if_false].
    o1_byte v payload PB (mv_pc v + 2) b2 NB2 ZB2 RB2.
    zstep. zstep. zstep.
     
    zstep. zstep. try (brF_f Br; clear Br).
    zstep. zstep. zstep. zstep. zstep.
    try replace (mv_pc v + 3 + 1) with (mv_pc v + 4) in * by lia.
    o1_shz v (mv_pc v + 3).
    zstep. zstep. try first [if_true | if_false].
    o1_byte v payload PB (mv_pc v + 3) b3 NB3 ZB3 RB3.
    zstep. zstep. o1_shl8. zstep. zstep.
     
    zstep. zstep. try (brF_f Br; clear Br).
    zstep. zstep. zstep. zstep. zstep. zstep.
    try replace (mv_pc v + 4 + 1) with (mv_pc v + 5) in * by lia.
    o1_shz v (mv_pc v + 4).
    zstep. zstep. try first [if_true | if_false].
    o1_byte v payload PB (mv_pc v + 4) b4 NB4 ZB4 RB4.
    zstep. zstep.
     
    zstep. zstep. zstep. try (brF_f Br; clear Br).
    zstep. zstep. zstep. zstep. zstep.
    try replace (mv_pc v + 5 + 1) with (mv_pc v + 6) in * by lia.
    o1_shz v (mv_pc v + 5).
    zstep. zstep. try first [if_true | if_false].
    o1_byte v payload PB (mv_pc v + 5) b5 NB5 ZB5 RB5.
    zstep. zstep. o1_shl8. zstep.
     
    zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (V1 : VAT psegsAS mx (V_A F) (v6_SA v)) by (unfold v6_SA; vat_close; eassumption) end.
    assert (PRE6 : u8_pre (V_A F) (v6_SA v) payload).
    { unfold u8_pre, v6_SA. split; [destruct WF; split; cbn; try assumption; unfold zu64 in *; lia|].
      cbn. repeat split; try assumption; lia. }
    eapply ExecF.evtF_cut.
    { eapply (A_vop_u64F_spec RNG (ac_sp F) (V_A F) (v6_SA v) payload (ac_lo F)); try eassumption.
      all: try change (mv_prog (v6_SA v)) with (mv_prog v).
      all: try change (mv_prog_len (v6_SA v)) with (mv_prog_len v).
      all: try lia.
      all: try (apply shz0_shz; [lia | lia | unfold shz0, nshz, shadow_of, SHB; eassumption]).
      all: try (unfold shz0, shadow_of, SHB; eassumption).
      all: try (unfold shbase_ok; split; eassumption). }
    intros ms1 (y11 & y12 & y13 & y14 & y15 & y16 & y17 & m' & -> & MU' & WM' & MI' & V' & PB' & ST' & SB' & SZV' & SZP').
    rewrite (ret_pc_even (addr! (AddrAS.f_target_run + 0xe24))) by first [reflexivity | lia].
    unfold sregsSA, wh_SA, ob_SA, SA_WO_R_VOP in KV. rewrite ?Z.add_0_r in KV.
    rewrite <- ?ZB0, <- ?ZB1, <- ?ZB2, <- ?ZB3, <- ?ZB4, <- ?ZB5 in *.
    eapply KV; try eassumption.
    -  
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_trans; [exact MU|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_weaken; [| exact MU'].
      intros x [HA [_ [_ [HD _]]]]. exact (conj HA (conj HD I)).
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_trans; eassumption.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport; [eassumption| exact MU'| exact WM'|].
      cbn. lia.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport; [eassumption| exact MU'| exact WM'|].
      cbn. lia.
  Qed.

  

  Lemma trSA_O2 :
    forall (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE idx kw wh : Z) (v : vmc)
           (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32) (sh sn st c8 c16 : word) (pad : list byte)
           (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x27 x28 x29 x30 x31 : word),
      VAT psegsAS m (V_A F) v -> vmc_wf v -> mem_inv psegsAS m -> 0 <= idx < 256 -> 0 <= kw < 256 -> 0 <= wh < 2^64 ->
      shz0 psegsAS m (V_A F) VSIZE ->
      rw_cells psegsAS m (ac_sp F + 56) [C8 (wz idx)] -> rw_cells psegsAS m (ac_sp F + 8) [C8 c8; C8 c16] ->
      rw_cells psegsAS m (ac_sp F + SA_TR_SER) [C8 sh; C8 sn; C4 st; CB 4 pad] ->
      rng RNG (V_A F) VSIZE -> rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) VSIZE)) -> rng RNG (ac_sp F) 408 ->
      (ac_sp F + 408 <= V_A F \/ V_A F + VSIZE <= ac_sp F) ->
      (ac_sp F + 408 <= shadow_of (V_A F) \/ shadow_of (V_A F) + Z.of_nat (nshz (V_A F) VSIZE) <= ac_sp F) ->
       
      (16 <= idx ->
         evtF psegsAS RNG Q
           (MS (sregsSA F SPE (ac_sp F) (wz SA_FAIL_TAIL) x5 x6 x7 (wz (V_A F)) (wz AddrAS.d___str__22) (wz idx) x13 x14 x15
                  (wz wh) x17 (wz kw) x20 (wz 1) x27 x28 x29 x30 x31)
               FR (wz SA_DSL_VNOTE) fc None m (seg_rom psegsAS))) ->
       
      (forall p n, idx < 16 -> nth_error (mv_h v) (Z.to_nat idx) = Some (0, p, n) ->
         evtF psegsAS RNG Q
           (MS (sregsSA F SPE (ac_sp F) (wz SA_FAIL_TAIL) x5 x6 x7 (wz (V_A F)) (wz AddrAS.d___str__23) (wz idx) x13 (wz 0)
                  x15 (wz wh) x17 (wz kw) x20 (wz 1) x27 x28 x29 x30 x31)
               FR (wz SA_DSL_VNOTE) fc None m (seg_rom psegsAS))) ->
       
      (forall kd p n, idx < 16 -> nth_error (mv_h v) (Z.to_nat idx) = Some (kd, p, n) -> kd <> 0 -> kd <> kw ->
         evtF psegsAS RNG Q
           (MS (sregsSA F SPE (ac_sp F) (wz SA_WO_R_KIND) x5 x6 x7 (wz (V_A F)) (wz AddrAS.d___str__24) (wz idx) (wz kw)
                  (wz kd) (wz kw) (wz wh) x17 (wz kw) x20 (wz 1) x27 x28 x29 x30 x31)
               FR (wz SA_DSL_VNOTE) fc None m (seg_rom psegsAS))) ->
       
      (forall p n m', idx < 16 -> nth_error (mv_h v) (Z.to_nat idx) = Some (kw, p, n) -> kw <> 0 ->
         rw_cells psegsAS m' (ac_sp F + SA_TR_SER) [C8 (wz SA_FNV_BASIS); C8 (wz 0); C4 (wz 0); CB 4 pad] ->
         rw_cells psegsAS m' (ac_sp F + 8) [C8 (wz wh); C8 (wz kw)] ->
         munch [(ac_sp F + 8, ac_sp F + 24); (ac_sp F + SA_TR_SER, ac_sp F + SA_TR_SER + 20)] m m' ->
         wmono psegsAS m m' -> mem_inv psegsAS m' -> VAT psegsAS m' (V_A F) v -> shz0 psegsAS m' (V_A F) VSIZE ->
         evtF psegsAS RNG Q
           (MS (sregsSA F SPE (ac_sp F) (wz SA_WO_R_SER) x5 x6 x7 (wz kw) (wz p) (wz n) (wz (ac_sp F + SA_TR_SER)) (wz kw)
                  (wz kw) (wz wh) x17 (wz kw) x20 (wz 1) x27 x28 x29 x30 x31)
               FR (wz SA_DSL_SERIALIZE) fc None m' (seg_rom psegsAS))) ->
      evtF psegsAS RNG Q
        (MS (sregsSA F SPE (ac_sp F) x1 x5 x6 x7 (wz wh) x11 x12 x13 x14 x15 x16 x17 (wz kw) x20 (wz 1) x27 x28 x29 x30 x31)
            FR (wz SA_WO_R_VOP) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros V0 WF MI IR KR WR SZV SL56 SL8 SC RV RVS RS SEPV SEPS KRG KD KM KS.
    pose proof (rng_bounds _ _ _ RV) as RVB. pose proof (rng_bounds _ _ _ RS) as RSB. pose proof (rng_bounds _ _ _ RVS) as RVSB.
    unfold sregsSA in *. unfold SA_TR_SER, VSIZE in *.
    pose proof (munch_refl [(ac_sp F + 8, ac_sp F + 24); (ac_sp F + 384, ac_sp F + 384 + 20)] m) as MU.
    pose proof (wmono_refl psegsAS m) as WM.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    pose proof SZV as SZVr. unfold shz0 in SZVr.
    set (NS := nshz (V_A F) 648) in *.
    assert (NSv : Z.of_nat NS = Z.shiftr (V_A F + 648 - 1) 3 - Z.shiftr (V_A F) 3 + 1).
    { subst NS. unfold nshz. rewrite Z2Nat.id; [reflexivity|].
      pose proof (shr3_mono (V_A F) (V_A F + 648 - 1) ltac:(lia) ltac:(lia)). lia. }
     
    assert (HNS : Z.of_nat (length (repeat (Z_to_bv 8 0) NS)) = Z.of_nat NS) by (rewrite repeat_length; reflexivity).
    pose proof V0 as V0k. pose proof V0 as V0c.
    unfold SA_WO_R_VOP.
     
    zstep. zstep. zstep. zstep.
    destruct (Z.lt_ge_cases idx 16) as [LT16|GE16].
    2:{ brF_f Br. clear Br.
         
        zstep. zstep. zstep. zstep. zstep.
        unfold SA_FAIL_TAIL, SA_DSL_VNOTE in KRG.
        exact (KRG GE16). }
    brF_t Br. clear Br.
     
    zstep. zstep. zstep. zstep.
    rewrite ?Z.shiftl_mul_pow2 by lia. change (2^3) with 8 in *. change (2^5) with 32 in *.
    change 18446744073709551615 with (Z.ones 64). rewrite ?Z.land_ones by lia. rewrite ?(Z.mod_small _ (2^64)) by lia.
    change (Z.ones 64) with 18446744073709551615 in *.
    try replace (V_A F + 192 + (idx * 32 - idx * 8)) with (V_A F + 192 + 24 * idx) by lia.
     
    remember (Z.shiftr (V_A F + 192 + 24 * idx) 3 - Z.shiftr (V_A F) 3) as kA eqn:EkA.
    remember (Z.shiftr (V_A F + 192 + 24 * idx + 8) 3 - Z.shiftr (V_A F) 3) as kP eqn:EkP.
    remember (Z.shiftr (V_A F + 192 + 24 * idx + 16) 3 - Z.shiftr (V_A F) 3) as kN eqn:EkN.
    pose proof (shr3_mono (V_A F) (V_A F + 192 + 24 * idx) ltac:(lia) ltac:(lia)) as KA0.
    pose proof (shr3_mono (V_A F + 192 + 24 * idx) (V_A F + 648 - 1) ltac:(lia) ltac:(lia)) as KA1.
    pose proof (shr3_mono (V_A F) (V_A F + 192 + 24 * idx + 8) ltac:(lia) ltac:(lia)) as KP0.
    pose proof (shr3_mono (V_A F + 192 + 24 * idx + 8) (V_A F + 648 - 1) ltac:(lia) ltac:(lia)) as KP1.
    pose proof (shr3_mono (V_A F) (V_A F + 192 + 24 * idx + 16) ltac:(lia) ltac:(lia)) as KN0.
    pose proof (shr3_mono (V_A F + 192 + 24 * idx + 16) (V_A F + 648 - 1) ltac:(lia) ltac:(lia)) as KN1.
    unfold shadow_of, SHB in *.
     
    zstep. zstep.
    match goal with |- context [Z.shiftr (V_A F + 192 + 24 * idx) 3 + ?c] =>
      replace (Z.shiftr (V_A F + 192 + 24 * idx) 3 + c) with (Z.shiftr (V_A F) 3 + c + kA) by lia end.
    shz_rd SZVr kA.
    zstep. zstep. try first [if_true | if_false].
     
    apply (proj1 (VAT_hsplit psegsAS _ (V_A F) v HL)) in V0c.
    destruct V0c as (VLO & VH & VHI).
    destruct (nth_error (mv_h v) (Z.to_nat idx)) as [[[kd p] n]|] eqn:NTH.
    2:{ exfalso. apply nth_error_None in NTH. unfold NHANDLES in HL. lia. }
    pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
    destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
    apply (proj1 (hcells_split3 psegsAS _ (V_A F + 192) pre (kd, p, n) post)) in VH. destruct VH as (VH1 & VE & VH2).
    rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE. clear VH1 VH2 VLO VHI.
    remember (V_A F + 192 + 24 * idx) as hA eqn:EhA.
     
    zstep. rewrite (sx32_small kd) by lia.
    zstep.
    destruct (Z.eq_dec kd 0) as [K0|K0].
    - subst kd. brF_t Br. clear Br.
       
      zstep. zstep. zstep. zstep.
      unfold SA_FAIL_TAIL, SA_DSL_VNOTE in KD. subst hA.
      eapply KD; [exact LT16| first [exact NTH | reflexivity]].
    - brF_f Br. clear Br.
       
      zstep. zstep.
      destruct (Z.eq_dec kd kw) as [EK|NK].
      + brF_f Br. clear Br. subst kd.
         
        zstep. zstep. zstep. zstep. zstep. zstep.
        subst hA.
        match goal with |- context [Z.shiftr (V_A F + 192 + 24 * idx + 8) 3 + ?c] =>
          replace (Z.shiftr (V_A F + 192 + 24 * idx + 8) 3 + c) with (Z.shiftr (V_A F) 3 + c + kP) by lia end.
        shz_rd SZVr kP. zstep. zstep. try first [if_true | if_false].
         
        zstep. zstep. zstep. zstep.
        match goal with |- context [Z.shiftr (V_A F + 192 + 24 * idx + 16) 3 + ?c] =>
          replace (Z.shiftr (V_A F + 192 + 24 * idx + 16) 3 + c) with (Z.shiftr (V_A F) 3 + c + kN) by lia end.
        shz_rd SZVr kN. zstep. zstep. try first [if_true | if_false].
         
        zstep. zstep. zstep. zstep. zstep. zstep.
        unfold SA_WO_R_SER, SA_DSL_SERIALIZE in KS.
        eapply KS; [exact LT16| first [exact NTH | reflexivity]| exact K0| eassumption| eassumption| eassumption| eassumption| eassumption| |].
        * unfold VAT. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport; [exact V0k| eassumption| eassumption|].
          cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. rewrite vcells_size. unfold VSIZE. clear - SEPV. lia.
        * unfold shz0, shadow_of, SHB. exact SZVr.
      + brF_t Br. clear Br.
         
        zstep. zstep. zstep. zstep. zstep.
        unfold SA_WO_R_KIND, SA_DSL_VNOTE in KM. subst hA.
        eapply KM; [exact LT16| first [exact NTH | reflexivity]| exact K0| exact NK].
  Qed.

  

  Lemma trSA_O3 :
    forall (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE lo r idx kw wh b2 b3 b4 b5 h n' t : Z)
           (v : vmc) (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32) (pad : list byte)
           (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
      VAT psegsAS m (V_A F) v -> mem_inv psegsAS m -> 0 <= r < 2^64 ->
      0 <= idx < 256 -> 0 <= kw < 256 -> 0 <= wh < 2^64 ->
      0 <= b2 < 256 -> 0 <= b3 < 256 -> 0 <= b4 < 256 -> 0 <= b5 < 256 ->
      rw_cells psegsAS m (ac_sp F + 8) [C8 (wz wh); C8 (wz kw)] ->
      rw_cells psegsAS m (ac_sp F + 24) [C8 (wz (256 * b3)); C8 (wz b2)] -> rw_cells psegsAS m (ac_sp F + 56) [C8 (wz idx)] ->
      rw_cells psegsAS m (ac_sp F + 344) [C8 (wz SA_FNV_PRIME)] ->
      (r = 0 -> rw_cells psegsAS m (ac_sp F + SA_TR_SER) [C8 (wz h); C8 (wz n'); C4 (wz t); CB 4 pad]
                /\ 0 <= h < 2^64 /\ 0 <= n' < 2^64 /\ (t = 0 \/ t = 1)) ->
      stk psegsAS m lo (ac_sp F) -> lo + 16 <= ac_sp F ->
      rng RNG (ac_sp F) 408 -> rng RNG (ac_sp F - 16) 16 ->
      (ac_sp F + 408 <= V_A F \/ V_A F + VSIZE <= ac_sp F - 16) ->
      let wn := b2 + 256 * b3 + 65536 * b4 + 16777216 * b5 in
       
      (r <> 0 ->
         evtF psegsAS RNG Q
           (MS (sregsSA F SPE (ac_sp F) (wz SA_WO_R_NOSER) x5 x6 x7 (wz (V_A F)) (wz AddrAS.d___str__25) (wz idx) (wz kw)
                  x14 x15 x16 x17 (wz kw) (wz (256 * b5)) (wz 1) (wz b4) x28 x29 x30 x31)
               FR (wz SA_DSL_VNOTE) fc None m (seg_rom psegsAS))) ->
       
      (r = 0 -> n' <> wn -> forall m',
         rw_cells psegsAS m' (ac_sp F + SA_TR_SER) [C8 (wz (ser_hSA h t)); C8 (wz n'); C4 (wz t); CB 4 pad] ->
         bytes_at psegsAS m' (ac_sp F - 16) (u64s [wz (sfx_strSA (negb (t =? 0))); wz AddrAS.d_dsl____str__8]) ->
         munch [(ac_sp F + SA_TR_SER, ac_sp F + SA_TR_SER + 8); (ac_sp F - 16, ac_sp F)] m m' ->
         wmono psegsAS m m' -> mem_inv psegsAS m' -> VAT psegsAS m' (V_A F) v -> stk psegsAS m' lo (ac_sp F) ->
         evtF psegsAS RNG Q
           (MS (sregsSA F SPE (ac_sp F - 16) (wz SA_WO_R_LINEF) x5 x6 x7 (wz (V_A F)) (wz AddrAS.d___str__26) (wz idx) (wz kw)
                  (wz wn) (wz wh) (wz n') (wz (ser_hSA h t)) (wz kw) (wz (ser_hSA h t)) (wz 1) (wz b4) x28 x29 x30 x31)
               FR (wz SA_DSL_VNOTE) fc None m' (seg_rom psegsAS))) ->
       
      (r = 0 -> n' = wn -> forall m',
         rw_cells psegsAS m' (ac_sp F + SA_TR_SER) [C8 (wz (ser_hSA h t)); C8 (wz n'); C4 (wz t); CB 4 pad] ->
         bytes_at psegsAS m' (ac_sp F - 16)
           (u64s [wz (sfx_strSA (negb (t =? 0))); wz (pf_strSA (ser_hSA h t =? wh))]) ->
         munch [(ac_sp F + SA_TR_SER, ac_sp F + SA_TR_SER + 8); (ac_sp F - 16, ac_sp F)] m m' ->
         wmono psegsAS m m' -> mem_inv psegsAS m' -> VAT psegsAS m' (V_A F) v -> stk psegsAS m' lo (ac_sp F) ->
         evtF psegsAS RNG Q
           (MS (sregsSA F SPE (ac_sp F - 16) (wz SA_WO_R_LINE) x5 x6 x7 (wz (V_A F)) (wz AddrAS.d___str__26) (wz idx) (wz kw)
                  (wz wn) (wz wh) (wz wn) (wz (ser_hSA h t)) (wz wh) (wz (ser_hSA h t)) (wz 1) (wz b4) x28 x29 x30 x31)
               FR (wz SA_DSL_VNOTE) fc None m' (seg_rom psegsAS))) ->
      evtF psegsAS RNG Q
        (MS (sregsSA F SPE (ac_sp F) x1 x5 x6 x7 (wz r) x11 x12 x13 x14 x15 x16 x17 (wz kw) (wz (256 * b5)) (wz 1) (wz b4)
               x28 x29 x30 x31)
            FR (wz SA_WO_R_SER) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros V0 MI RR IR KR WR B2 B3 B4 B5 SL8 SL24 SL56 PR R0F ST LOS RS RS16 SEP wn KU KF KE.
    pose proof (rng_bounds _ _ _ RS) as RSB. pose proof (rng_bounds _ _ _ RS16) as RSB16.
    assert (WM64 : forall x, Z_to_bv 64 (x mod 2^64) = Z_to_bv 64 x).
    { intros x. rewrite <- (Z_to_bv_land64 x). f_equal. change 18446744073709551615 with (Z.ones 64).
      rewrite Z.land_ones by lia. reflexivity. }
    assert (LOR : Z.lor (Z.lor (256 * b3) b2) (Z.land (Z.shiftl (Z.lor (256 * b5) b4) 16) 18446744073709551615) = wn).
    { subst wn. change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia.
      replace (256 * b3) with (b3 * 2 ^ 8) by lia. replace (256 * b5) with (b5 * 2 ^ 8) by lia.
      rewrite (lor_pow2 8 b2 b3) by lia. rewrite (lor_pow2 8 b4 b5) by lia.
      rewrite Z.shiftl_mul_pow2 by lia. rewrite (Z.mod_small ((b4 + b5 * 2 ^ 8) * 2 ^ 16)) by lia.
      rewrite Z.lor_comm. rewrite (lor_pow2 16 (b2 + b3 * 2 ^ 8) (b4 + b5 * 2 ^ 8)) by lia.
      lia. }
    assert (WNR : 0 <= wn < 2^32) by (subst wn; lia).
    unfold sregsSA in *. unfold SA_TR_SER, VSIZE in *.
    unfold ser_hSA in KF, KE.
    let pv := eval vm_compute in SA_FNV_PRIME in change SA_FNV_PRIME with pv in PR, KF, KE.
    unfold SA_WO_R_SER.
     
    zstep.
    destruct (Z.eq_dec r 0) as [Z0|Z0].
    2:{ try (brF_f Br; clear Br).
         
        zstep. zstep. zstep. zstep. zstep. zstep.
        unfold SA_WO_R_NOSER, SA_DSL_VNOTE in KU.
        exact (KU Z0). }
    subst r. try (brF_t Br; clear Br).
    destruct (R0F eq_refl) as (SC & HR & NR & TT). specialize (KF eq_refl). specialize (KE eq_refl).
    pose proof (munch_refl [(ac_sp F + 384, ac_sp F + 384 + 8); (ac_sp F - 16, ac_sp F)] m) as MU.
    pose proof (wmono_refl psegsAS m) as WM.
     
    zstep. zstep. zstep. zstep. zstep. zstep. rewrite (sx32_small t) by (clear - TT; lia).
     
    zstep. zstep. zstep.
    try rewrite LOR.
     
    zstep. zstep.
    replace (Z.b2z (0 <? t)) with t by (clear - TT; destruct TT as [-> | ->]; reflexivity).
     
    zstep. zstep. zstep. zstep.
    match type of KE with context [Z_to_bv 64 ((Z.lxor h t * ?c) mod 2^64)] =>
      rewrite (WM64 (Z.lxor h t * c)) in KE, KF end.
    destruct (Z.eq_dec n' wn) as [EN|NN].
    -  
      try (brF_f Br; clear Br). specialize (KE EN).
      match type of KE with context [pf_strSA (?e =? wh)] => destruct (Z.eqb_spec e wh) as [EH|NH] end.
      + try rewrite (proj2 (Z.eqb_eq _ _) EH) in KE.
        destruct TT as [-> | ->]; cbn [negb Z.eqb sfx_strSA pf_strSA] in KE.
        *  
          zstep. try (brF_t Br; clear Br). zstep. zstep. zstep. zstep. zstep. first [o3_heq h 0 wh EH | brF_t Br; clear Br | idtac].
          zstep. zstep.
           
          zstep. carve_frame 16%nat ST.
           
          zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
          unfold SA_WO_R_LINE, SA_DSL_VNOTE in KE. o3_close KE V0 SEP.
        *  
          zstep. try (brF_f Br; clear Br). zstep. zstep. zstep. zstep. zstep. zstep. first [o3_heq h 1 wh EH | brF_t Br; clear Br | idtac].
          zstep. zstep.
          zstep. carve_frame 16%nat ST.
          zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
          unfold SA_WO_R_LINE, SA_DSL_VNOTE in KE. o3_close KE V0 SEP.
      + try rewrite (proj2 (Z.eqb_neq _ _) NH) in KE.
        destruct TT as [-> | ->]; cbn [negb Z.eqb sfx_strSA pf_strSA] in KE.
        *  
          zstep. try (brF_t Br; clear Br). zstep. zstep. zstep. zstep. zstep. first [o3_hne h 0 wh NH | brF_f Br; clear Br | idtac].
          zstep. zstep. zstep.
          zstep. carve_frame 16%nat ST.
          zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
          unfold SA_WO_R_LINE, SA_DSL_VNOTE in KE. o3_close KE V0 SEP.
        * zstep. try (brF_f Br; clear Br). zstep. zstep. zstep. zstep. zstep. zstep. first [o3_hne h 1 wh NH | brF_f Br; clear Br | idtac].
          zstep. zstep. zstep.
          zstep. carve_frame 16%nat ST.
          zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
          unfold SA_WO_R_LINE, SA_DSL_VNOTE in KE. o3_close KE V0 SEP.
    -  
      try (brF_t Br; clear Br). specialize (KF NN).
      destruct TT as [-> | ->]; cbn [negb Z.eqb sfx_strSA] in KF.
      +  
        zstep. try (brF_t Br; clear Br). zstep. zstep.
         
        zstep. carve_frame 16%nat ST.
        

        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        unfold SA_WO_R_LINEF, SA_DSL_VNOTE in KF. o3_close KF V0 SEP.
      +  
        zstep. try (brF_f Br; clear Br). zstep. zstep. zstep.
        zstep. carve_frame 16%nat ST.
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        unfold SA_WO_R_LINEF, SA_DSL_VNOTE in KF. o3_close KF V0 SEP.
  Qed.

   
  Lemma trSA_O4 :
    forall (RNG : footprint) (Q : machine_state -> Prop) (R FR : bvmap 5 word) (fc : bv 32) (m : word -> option byte)
           (pc : Z),
      (pc = SA_WO_R_KIND \/ pc = SA_WO_R_NOSER) ->
      evtF psegsAS RNG Q (MS R FR (wz SA_FAIL_TAIL) fc None m (seg_rom psegsAS)) ->
      evtF psegsAS RNG Q (MS R FR (wz pc) fc None m (seg_rom psegsAS)).
  Proof.
    intros RNG Q R FR fc m pc [-> | ->] K; unfold SA_FAIL_TAIL in K.
    - unfold SA_WO_R_KIND. zstep. exact K.
    - unfold SA_WO_R_NOSER. zstep. exact K.
  Qed.

   
  Lemma trSA_O5 :
    forall (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE : Z) (m : word -> option byte)
           (FR : bvmap 5 word) (fc : bv 32)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x27 x28 x29 x30 x31 : word),
      evtF psegsAS RNG Q
        (MS (sregsSA F SPE (ac_sp F) x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x27 x28 x29 x30 x31)
            FR (wz SA_FAIL_TAIL) fc None m (seg_rom psegsAS)) ->
      evtF psegsAS RNG Q
        (MS (sregsSA F SPE (ac_sp F - 16) x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x27 x28 x29 x30 x31)
            FR (wz SA_WO_R_LINEF) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold sregsSA in *. unfold SA_WO_R_LINEF.
     
    zstep. try replace (ac_sp F - 16 + 16) with (ac_sp F) by lia.
    zstep. unfold SA_FAIL_TAIL in K. exact K.
  Qed.

   
  Lemma trSA_O6 :
    forall (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE hh wh : Z) (m : word -> option byte)
           (FR : bvmap 5 word) (fc : bv 32)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x27 x28 x29 x30 x31 : word),
      0 <= hh < 2^64 -> 0 <= wh < 2^64 ->
      evtF psegsAS RNG Q
        (MS (sregsSA F SPE (ac_sp F) x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz wh) (wz hh) x21 x27 x28 x29 x30 x31)
            FR (wz (if hh =? wh then SA_JOIN else SA_FAIL_TAIL)) fc None m (seg_rom psegsAS)) ->
      evtF psegsAS RNG Q
        (MS (sregsSA F SPE (ac_sp F - 16) x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz wh) (wz hh) x21 x27 x28 x29 x30 x31)
            FR (wz SA_WO_R_LINE) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros HR WR K. unfold sregsSA in *. unfold SA_WO_R_LINE.
     
    zstep. try replace (ac_sp F - 16 + 16) with (ac_sp F) by lia.
    zstep.
    destruct (Z.eqb_spec hh wh) as [E|NE].
    - brF_t Br. clear Br. try rewrite (proj2 (Z.eqb_eq _ _) E) in K. unfold SA_JOIN in K. exact K.
    - brF_f Br. clear Br. zstep. try rewrite (proj2 (Z.eqb_neq _ _) NE) in K. unfold SA_FAIL_TAIL in K. exact K.
  Qed.
End WalkSA6.
