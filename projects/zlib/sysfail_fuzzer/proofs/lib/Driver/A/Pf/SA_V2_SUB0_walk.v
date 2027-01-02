(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst MState Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA SASpFrame SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation wz z := (Z_to_bv 64 z).

 
Definition SA_WS_SNAP : Z := (addr! (AddrAS.f_target_run + 0x7dc)).      
Definition SA_WS_R_HEAD : Z := (addr! (AddrAS.f_target_run + 0x838)).    
Definition SA_WS_ITER : Z := (addr! (AddrAS.f_target_run + 0x844)).      
Definition SA_WS_R_SER : Z := (addr! (AddrAS.f_target_run + 0x868)).     
Definition SA_WS_R_NOSER : Z := (addr! (AddrAS.f_target_run + 0x884)).   
Definition SA_WS_NEXT : Z := (addr! (AddrAS.f_target_run + 0x8cc)).      
 
Definition SA_STR_TRUNC_S : Z := AddrAS.d___str__27.    
Definition SA_STR_EMPTY_S : Z := AddrAS.d___str__28.    
Definition SA_FMT_SNAP : Z := AddrAS.d___str__32.       
Definition SA_FMT_SNAP_NOSER : Z := AddrAS.d___str__33.  
Definition SA_FMT_SNAP_SLOT : Z := AddrAS.d___str__34.  
Definition sfx_strSA (trunc : bool) : Z := if trunc then SA_STR_TRUNC_S else SA_STR_EMPTY_S.

 
Fixpoint live_cntSA (hs : list (Z * Z * Z)) : Z :=
  match hs with [] => 0 | (k, _, _) :: r => (if k =? 0 then 0 else 1) + live_cntSA r end.
 
Definition ser_hSA (h t : Z) : Z := (Z.lxor h t * SA_FNV_PRIME) mod 2^64.

 
Definition sregsSA (F : actxA) (SPE sp : Z)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x27 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 (wz SPE) (wz (ac_sp F)) x10 x11 x12 x13 x14 x15 x16 x17
      (wz SHB) x19 x20 x21 (wz SA_FNV_BASIS) (wz (shadow_of (ac_fr F))) (wz (V_A F + 576)) (wz (V_A F))
      (wz (V_A F + 192)) x27 x28 x29 x30 x31.

Section WalkSA2.
  Context {rc : runConstT}.

   
  Lemma trSA_S1 :
    forall (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE lo : Z) (v : vmc)
           (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word),
      VAT psegsAS m (V_A F) v -> vmc_wf v -> mem_inv psegsAS m ->
      stk psegsAS m lo (ac_sp F) -> lo + 16 <= ac_sp F ->
      rng RNG (V_A F) VSIZE -> rng RNG (ac_sp F - 16) 16 -> (ac_sp F <= V_A F \/ V_A F + VSIZE <= ac_sp F - 16) ->
      (forall m', munch [(ac_sp F - 16, ac_sp F - 8)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
         bytes_at psegsAS m' (ac_sp F - 16) (u64s [wz (live_cntSA (mv_h v))]) ->
         VAT psegsAS m' (V_A F) v -> stk psegsAS m' lo (ac_sp F) ->
         evtF psegsAS RNG Q
           (MS (sregsSA F SPE (ac_sp F - 16) (wz SA_WS_R_HEAD) x5 x6 x7 (wz (V_A F)) (wz SA_FMT_SNAP)
                  (wz (mv_digest v)) (wz (mv_steps v)) (wz (mv_n_ok v)) (wz (mv_n_liberr v)) (wz (mv_n_skip v))
                  (wz (mv_last_rc v)) (wz SA_STR_TRUNC_S) x20 x21 (wz SA_STR_EMPTY_S) x28 x29 x30 x31)
               FR (wz SA_DSL_VNOTE) fc None m' (seg_rom psegsAS))) ->
      evtF psegsAS RNG Q (MS (lregsSA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
                            FR (wz SA_WS_SNAP) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros V0 WF MI ST LOS RV RS SEP K.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    pose proof (wf_last_rc v WF) as RLR. pose proof (wf_digest v WF) as RDG. pose proof (wf_steps v WF) as RST.
    pose proof (wf_n_ok v WF) as RNO. pose proof (wf_n_liberr v WF) as RNL. pose proof (wf_n_skip v WF) as RNS.
    unfold zi31, zu64 in RLR, RDG, RST, RNO, RNL, RNS.
    pose proof (rng_bounds _ _ _ RV) as RVB. pose proof (rng_bounds _ _ _ RS) as RSB.
    unfold VSIZE in RV, RVB, SEP.
    pose proof V0 as V0k. pose proof V0 as V0c.
    apply (proj1 (VAT_hsplit psegsAS _ (V_A F) v HL)) in V0c. destruct V0c as (_ & VH & _).
    assert (LCR : forall hs, 0 <= live_cntSA hs <= Z.of_nat (length hs)).
    { induction hs as [|[[k p] n] hs IH]; cbn [live_cntSA length]; [lia|]. destruct (k =? 0); lia. }
    pose proof (LCR (mv_h v)) as LC. rewrite HL in LC. unfold NHANDLES in LC. change (Z.of_nat 16) with 16 in LC.
     
    assert (LOOP : forall (post : list (Z * Z * Z)) (acc hA : Z) (y12 : word),
      (1 <= length post)%nat -> 0 <= acc -> acc + Z.of_nat (length post) <= 16 -> Forall h_wf post ->
      hA + 24 * Z.of_nat (length post) = V_A F + 576 ->
      rw_cells psegsAS m hA (hcells post) ->
      (forall (y11 y12' : word),
         evtF psegsAS RNG Q (MS (sregsSA F SPE (ac_sp F) x1 x5 x6 x7 (wz (acc + live_cntSA post)) y11 y12' x13 x14 x15 x16
                                   x17 (wz SA_STR_TRUNC_S) x20 x21 (wz SA_STR_EMPTY_S) x28 x29 x30 x31)
                     FR (wz (addr! (AddrAS.f_target_run + 0x808))) fc None m (seg_rom psegsAS))) ->
      evtF psegsAS RNG Q (MS (sregsSA F SPE (ac_sp F) x1 x5 x6 x7 (wz acc) (wz hA) y12 x13 x14 x15 x16 x17
                                (wz SA_STR_TRUNC_S) x20 x21 (wz SA_STR_EMPTY_S) x28 x29 x30 x31)
                  FR (wz (addr! (AddrAS.f_target_run + 0x7f4))) fc None m (seg_rom psegsAS))).
    { induction post as [|[[hk hp] hn] post IH]; intros acc hA y12 LEN A0 A16 HW EhA VHA KL; [cbn in LEN; lia|].
      unfold sregsSA in KL |- *.
      cbn [length] in LEN, A16, EhA.
      pose proof (Forall_inv HW) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
      pose proof (Forall_inv_tail HW) as HW'.
      change (hcells ((hk, hp, hn) :: post)) with (hcells ([] ++ (hk, hp, hn) :: post)) in VHA.
      apply (proj1 (hcells_split3 psegsAS m hA [] (hk, hp, hn) post)) in VHA. destruct VHA as (_ & VE & VHA').
      cbn [length] in VE, VHA'.
      replace (hA + 24 * Z.of_nat 0) with hA in VE by lia.
      replace (hA + 24 * Z.of_nat 0 + 24) with (hA + 24) in VHA' by lia.
      unfold hcell in VE.
       
      zstep. rewrite (sx32_small hk) by lia.
      zstep. zstep.
      assert (SN : Z.b2z (0 <? hk) = (if hk =? 0 then 0 else 1)).
      { destruct (Z.ltb_spec 0 hk); destruct (Z.eqb_spec hk 0); cbn; lia. }
      try rewrite SN.
      set (inc := if hk =? 0 then 0 else 1) in *.
      assert (IR : 0 <= inc <= 1) by (subst inc; destruct (hk =? 0); lia).
       
      zstep. try rewrite (swrap32_id (acc + inc)) by lia.
      zstep.
      destruct post as [|e post'].
      - cbn [length Z.of_nat] in *. assert (hA + 24 = V_A F + 576) by lia.
        brF_f Br. clear Br.
        cbn [live_cntSA] in KL. fold inc in KL.
        replace (acc + (inc + 0)) with (acc + inc) in KL by lia.
        apply KL.
      - cbn [length] in LEN, A16, EhA. brF_t Br. clear Br.
        cbn [live_cntSA] in KL. fold inc in KL.
        eapply (IH (acc + inc) (hA + 24)); [cbn [length]; lia| lia| cbn [length] in *; lia| exact HW'
          | cbn [length] in *; lia| exact VHA'|].
        intros y11 y12'. replace (acc + inc + live_cntSA (e :: post')) with (acc + (inc + live_cntSA (e :: post'))) by lia.
        apply KL. }
    pose proof (munch_refl [(ac_sp F - 16, ac_sp F - 8)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    unfold SA_WS_SNAP. unfold lregsSA.
     
    zstep. zstep. zstep. zstep. zstep. zstep.
    eapply (LOOP (mv_h v) 0 (V_A F + 192)); [rewrite HL; unfold NHANDLES; lia| lia| rewrite HL; unfold NHANDLES; cbn; lia
      | exact HWF| rewrite HL; unfold NHANDLES; cbn; lia| exact VH|].
    intros y11 y12'. unfold sregsSA in K |- *. replace (0 + live_cntSA (mv_h v)) with (live_cntSA (mv_h v)) by lia.
    clear VH LOOP. vat_open V0.
     
    zstep. rewrite (sx32_small (mv_last_rc v)) by lia.
    zstep. zstep. zstep. zstep. zstep.
     
    zstep. carve_frame 16%nat ST.
     
    zstep. zstep. zstep. zstep. zstep.
    unfold SA_WS_R_HEAD, SA_DSL_VNOTE in K.
    eapply K; [eassumption| eassumption| eassumption| | | ].
    - match goal with H : rw_cells _ ?mm (ac_sp F + -16) _ |- bytes_at _ ?mm _ _ =>
        pose proof H as Hc; destruct Hc as [[_ BA] _] end.
      cbn [cells_bytes cbytes] in BA. cbn [u64s]. rewrite app_nil_r.
      exact (proj1 (proj1 (Mem.bytes_at_app _ _ _ _ _) BA)).
    - unfold VAT. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport; [exact V0k| eassumption| eassumption|].
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. rewrite vcells_size. unfold VSIZE. clear - SEP. lia.
    - match goal with H : rw_cells _ ?mm (ac_sp F + -16) _, S : stk _ ?mm lo (ac_sp F + -16) |- stk _ ?mm _ _ =>
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_release psegsAS mm lo (ac_sp F + -16) _ S H ltac:(lia)) as SR
      end.
      cbn [cells_size csize] in SR.
      match type of SR with stk _ _ _ ?x => replace x with (ac_sp F) in SR by lia end.
      exact SR.
  Qed.

   
  Lemma trSA_S2 :
    forall (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE : Z)
           (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x28 x29 x30 x31 : word),
      evtF psegsAS RNG Q
        (MS (sregsSA F SPE (ac_sp F) x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz SA_STR_TRUNC_S) (wz 0)
               (wz (V_A F + 192)) (wz SA_STR_EMPTY_S) x28 x29 x30 x31)
            FR (wz SA_WS_ITER) fc None m (seg_rom psegsAS)) ->
      evtF psegsAS RNG Q
        (MS (sregsSA F SPE (ac_sp F - 16) x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz SA_STR_TRUNC_S) x20 x21
               (wz SA_STR_EMPTY_S) x28 x29 x30 x31)
            FR (wz SA_WS_R_HEAD) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold sregsSA in *. unfold SA_WS_R_HEAD.
     
    zstep.
    try replace (ac_sp F - 16 + 16) with (ac_sp F) by lia.
     
    zstep. zstep.
    unfold SA_WS_ITER in K.
    exact K.
  Qed.

  

  Lemma trSA_S3 :
    forall (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE i kd p n : Z) (sh sn st : word)
           (pad : list byte) (v : vmc) (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
      VAT psegsAS m (V_A F) v -> vmc_wf v -> mem_inv psegsAS m -> 0 <= i < 16 ->
      nth_error (mv_h v) (Z.to_nat i) = Some (kd, p, n) ->
      rw_cells psegsAS m (ac_sp F + SA_TR_SER) [C8 sh; C8 sn; C4 st; CB 4 pad] ->
      rng RNG (V_A F) VSIZE -> rng RNG (ac_sp F + SA_TR_SER) 20 ->
      (ac_sp F + SA_TR_SER + 20 <= V_A F \/ V_A F + VSIZE <= ac_sp F + SA_TR_SER) ->
      (kd = 0 ->
         evtF psegsAS RNG Q
           (MS (sregsSA F SPE (ac_sp F) x1 x5 x6 x7 (wz 0) x11 x12 x13 x14 x15 x16 x17 (wz SA_STR_TRUNC_S) (wz i)
                  (wz (V_A F + 192 + 24 * i)) (wz SA_STR_EMPTY_S) x28 x29 x30 x31)
               FR (wz SA_WS_NEXT) fc None m (seg_rom psegsAS))) ->
      (kd <> 0 -> forall m',
         rw_cells psegsAS m' (ac_sp F + SA_TR_SER) [C8 (wz SA_FNV_BASIS); C8 (wz 0); C4 (wz 0); CB 4 pad] ->
         munch [(ac_sp F + SA_TR_SER, ac_sp F + SA_TR_SER + 20)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
         VAT psegsAS m' (V_A F) v ->
         evtF psegsAS RNG Q
           (MS (sregsSA F SPE (ac_sp F) (wz SA_WS_R_SER) x5 x6 x7 (wz kd) (wz p) (wz n) (wz (ac_sp F + SA_TR_SER))
                  x14 x15 x16 x17 (wz SA_STR_TRUNC_S) (wz i) (wz (V_A F + 192 + 24 * i)) (wz SA_STR_EMPTY_S)
                  x28 x29 x30 x31)
               FR (wz SA_DSL_SERIALIZE) fc None m' (seg_rom psegsAS))) ->
      evtF psegsAS RNG Q
        (MS (sregsSA F SPE (ac_sp F) x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz SA_STR_TRUNC_S) (wz i)
               (wz (V_A F + 192 + 24 * i)) (wz SA_STR_EMPTY_S) x28 x29 x30 x31)
            FR (wz SA_WS_ITER) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros V0 WF MI IR NTH SC RV RS SEP KD KS.
    pose proof (rng_bounds _ _ _ RV) as RVB. pose proof (rng_bounds _ _ _ RS) as RSB.
    unfold sregsSA in *. unfold SA_TR_SER in *.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    pose proof V0 as V0k. pose proof V0 as V0c.
    apply (proj1 (VAT_hsplit psegsAS _ (V_A F) v HL)) in V0c. destruct V0c as (VLO & VH & VHI).
    pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
    destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
    apply (proj1 (hcells_split3 psegsAS _ (V_A F + 192) pre (kd, p, n) post)) in VH. destruct VH as (VH1 & VE & VH2).
    rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE. clear VH1 VH2 VLO VHI V0.
    unfold VSIZE in RV, RVB, SEP.
    pose proof (munch_refl [(ac_sp F + 384, ac_sp F + 384 + 20)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    remember (V_A F + 192 + 24 * i) as hA eqn:EhA.
    unfold SA_WS_ITER.
     
    zstep. rewrite (sx32_small kd) by lia.
    zstep.
    destruct (Z.eq_dec kd 0) as [K0|K0].
    - subst kd. brF_t Br. clear Br. unfold SA_WS_NEXT in KD. subst hA.
      exact (KD eq_refl).
    - brF_f Br. clear Br.
       
      zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      unfold SA_WS_R_SER, SA_DSL_SERIALIZE in KS. subst hA.
      eapply (KS K0); [eassumption| eassumption| eassumption| eassumption| ].
      unfold VAT. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport; [exact V0k| eassumption| eassumption|].
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. rewrite vcells_size. unfold VSIZE in *. clear - SEP. lia.
  Qed.

  

  Lemma trSA_S4 :
    forall (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE i r kd p n h n' t : Z) (pad : list byte)
           (v : vmc) (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
           (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
      VAT psegsAS m (V_A F) v -> vmc_wf v -> mem_inv psegsAS m -> 0 <= i < 16 ->
      nth_error (mv_h v) (Z.to_nat i) = Some (kd, p, n) -> 0 <= r < 2^64 ->
      rw_cells psegsAS m (ac_sp F + 344) [C8 (wz SA_FNV_PRIME)] ->
      rng RNG (V_A F) VSIZE -> rng RNG (ac_sp F + 344) 8 -> rng RNG (ac_sp F + SA_TR_SER) 20 ->
      (ac_sp F + SA_TR_SER + 20 <= V_A F \/ V_A F + VSIZE <= ac_sp F + SA_TR_SER) ->
      (r = 0 -> rw_cells psegsAS m (ac_sp F + SA_TR_SER) [C8 (wz h); C8 (wz n'); C4 (wz t); CB 4 pad]
                /\ 0 <= h < 2^64 /\ 0 <= n' < 2^64 /\ (t = 0 \/ t = 1)) ->
      (r <> 0 ->
         evtF psegsAS RNG Q
           (MS (sregsSA F SPE (ac_sp F) (wz SA_WS_R_NOSER) x5 x6 x7 (wz (V_A F)) (wz SA_FMT_SNAP_NOSER) (wz i) (wz kd)
                  x14 x15 x16 x17 (wz SA_STR_TRUNC_S) (wz i) (wz (V_A F + 192 + 24 * i)) (wz SA_STR_EMPTY_S)
                  x28 x29 x30 x31)
               FR (wz SA_DSL_VNOTE) fc None m (seg_rom psegsAS))) ->
      (r = 0 -> forall m',
         rw_cells psegsAS m' (ac_sp F + SA_TR_SER) [C8 (wz (ser_hSA h t)); C8 (wz n'); C4 (wz t); CB 4 pad] ->
         munch [(ac_sp F + SA_TR_SER, ac_sp F + SA_TR_SER + 8)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
         VAT psegsAS m' (V_A F) v ->
         evtF psegsAS RNG Q
           (MS (sregsSA F SPE (ac_sp F) (wz SA_WS_NEXT) x5 x6 x7 (wz (V_A F)) (wz SA_FMT_SNAP_SLOT) (wz i) (wz kd)
                  (wz n') (wz (ser_hSA h t)) (wz (sfx_strSA (negb (t =? 0)))) x17 (wz SA_STR_TRUNC_S) (wz i)
                  (wz (V_A F + 192 + 24 * i)) (wz SA_STR_EMPTY_S) x28 x29 x30 x31)
               FR (wz SA_DSL_VNOTE) fc None m' (seg_rom psegsAS))) ->
      evtF psegsAS RNG Q
        (MS (sregsSA F SPE (ac_sp F) x1 x5 x6 x7 (wz r) x11 x12 x13 x14 x15 x16 x17 (wz SA_STR_TRUNC_S) (wz i)
               (wz (V_A F + 192 + 24 * i)) (wz SA_STR_EMPTY_S) x28 x29 x30 x31)
            FR (wz SA_WS_R_SER) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros V0 WF MI IR NTH RR PR RV RP RS SEP R0F KU KE.
    pose proof (rng_bounds _ _ _ RV) as RVB. pose proof (rng_bounds _ _ _ RS) as RSB. pose proof (rng_bounds _ _ _ RP) as RPB.
    assert (WM64 : forall x, Z_to_bv 64 (x mod 2^64) = Z_to_bv 64 x).
    { intros x. rewrite <- (Z_to_bv_land64 x). f_equal. change 18446744073709551615 with (Z.ones 64).
      rewrite Z.land_ones by lia. reflexivity. }
    unfold sregsSA in *. unfold SA_TR_SER in *. unfold ser_hSA in KE.
    let pv := eval vm_compute in SA_FNV_PRIME in change SA_FNV_PRIME with pv in PR, KE.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    pose proof V0 as V0k. pose proof V0 as V0c.
    apply (proj1 (VAT_hsplit psegsAS _ (V_A F) v HL)) in V0c. destruct V0c as (VLO & VH & VHI).
    pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
    destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
    apply (proj1 (hcells_split3 psegsAS _ (V_A F + 192) pre (kd, p, n) post)) in VH. destruct VH as (VH1 & VE & VH2).
    rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE. clear VH1 VH2 VLO VHI V0.
    unfold VSIZE in RV, RVB, SEP.
    remember (V_A F + 192 + 24 * i) as hA eqn:EhA.
    unfold SA_WS_R_SER.
     
    zstep.
    destruct (Z.eq_dec r 0) as [Z0|Z0].
    2:{ brF_f Br. clear Br.
         
        zstep. rewrite (sx32_small kd) by lia. zstep. zstep. zstep. zstep. zstep.
        unfold SA_WS_R_NOSER, SA_DSL_VNOTE in KU. subst hA.
        exact (KU Z0). }
    subst r. brF_t Br. clear Br.
    destruct (R0F eq_refl) as (SC & HR & NR & TT). specialize (KE eq_refl).
    pose proof (munch_refl [(ac_sp F + 384, ac_sp F + 384 + 8)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
     
    zstep. rewrite (sx32_small t) by (clear - TT; lia).
    zstep. zstep.
    replace (Z.b2z (0 <? t)) with t by (clear - TT; destruct TT as [-> | ->]; reflexivity).
     
    zstep. zstep. zstep.
    match type of KE with context [Z_to_bv 64 ((Z.lxor h t * ?c) mod 2^64)] => rewrite (WM64 (Z.lxor h t * c)) in KE end.
     
    zstep. zstep. zstep.
    unfold SA_WS_NEXT, SA_DSL_VNOTE in KE.
    destruct TT as [-> | ->].
    -  
      brF_t Br. clear Br.
       
      zstep. rewrite (sx32_small kd) by lia. zstep. zstep. zstep. zstep. zstep. zstep.
      cbn [negb Z.eqb sfx_strSA] in KE. subst hA.
      eapply KE; [eassumption| eassumption| eassumption| eassumption| ].
      unfold VAT. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport; [exact V0k| eassumption| eassumption|].
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. rewrite vcells_size. unfold VSIZE in *. clear - SEP. lia.
    -  
      brF_f Br. clear Br.
      zstep. zstep. rewrite (sx32_small kd) by lia. zstep. zstep. zstep. zstep. zstep. zstep.
      cbn [negb Z.eqb sfx_strSA] in KE. subst hA.
      eapply KE; [eassumption| eassumption| eassumption| eassumption| ].
      unfold VAT. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport; [exact V0k| eassumption| eassumption|].
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. rewrite vcells_size. unfold VSIZE in *. clear - SEP. lia.
  Qed.

   
  Lemma trSA_S5 :
    forall (RNG : footprint) (Q : machine_state -> Prop) (R FR : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
      evtF psegsAS RNG Q (MS R FR (wz SA_WS_NEXT) fc None m (seg_rom psegsAS)) ->
      evtF psegsAS RNG Q (MS R FR (wz SA_WS_R_NOSER) fc None m (seg_rom psegsAS)).
  Proof.
    intros RNG Q R FR fc m K. unfold SA_WS_R_NOSER.
    zstep.
    unfold SA_WS_NEXT in K.
    exact K.
  Qed.

   
  Lemma trSA_S6 :
    forall (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE i : Z)
           (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
      0 <= i < 16 ->
      evtF psegsAS RNG Q
        (MS (sregsSA F SPE (ac_sp F) x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz SA_STR_TRUNC_S) (wz (i + 1))
               (wz (V_A F + 192 + 24 * (i + 1))) (wz SA_STR_EMPTY_S) x28 x29 x30 x31)
            FR (wz (if i + 1 <? 16 then SA_WS_ITER else SA_JOIN)) fc None m (seg_rom psegsAS)) ->
      evtF psegsAS RNG Q
        (MS (sregsSA F SPE (ac_sp F) x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz SA_STR_TRUNC_S) (wz i)
               (wz (V_A F + 192 + 24 * i)) (wz SA_STR_EMPTY_S) x28 x29 x30 x31)
            FR (wz SA_WS_NEXT) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros IR K. unfold sregsSA in *. unfold SA_WS_NEXT.
     
    zstep. zstep.
    try rewrite (swrap32_id (i + 1)) by lia.
     
    zstep.
    assert (EQB : bv_eqb (wz (V_A F + 192 + 24 * i + 24)) (wz (V_A F + 576)) = (i + 1 =? 16)).
    { rewrite bv_eqb_Z, !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
      change (2 ^ Z.of_N 64) with 18446744073709551616.
      destruct (Z.eqb_spec (i + 1) 16) as [E|N].
      - replace (V_A F + 192 + 24 * i + 24) with (V_A F + 576) by lia. apply Z.eqb_refl.
      - apply Z.eqb_neq. intros H. apply N. Z.div_mod_to_equations. lia. }
    rewrite EQB.
    destruct (Z.eq_dec (i + 1) 16) as [E|N].
    - rewrite (proj2 (Z.eqb_eq _ _) E). cbn [negb].
       
      zstep.
      replace (i + 1 <? 16) with false in K by (symmetry; apply Z.ltb_ge; lia).
      replace (V_A F + 192 + 24 * (i + 1)) with (V_A F + 192 + 24 * i + 24) in K by lia.
      unfold SA_JOIN in K.
      exact K.
    - rewrite (proj2 (Z.eqb_neq _ _) N). cbn [negb].
      replace (i + 1 <? 16) with true in K by (symmetry; apply Z.ltb_lt; lia).
      replace (V_A F + 192 + 24 * (i + 1)) with (V_A F + 192 + 24 * i + 24) in K by lia.
      unfold SA_WS_ITER in K.
      exact K.
  Qed.
End WalkSA2.
