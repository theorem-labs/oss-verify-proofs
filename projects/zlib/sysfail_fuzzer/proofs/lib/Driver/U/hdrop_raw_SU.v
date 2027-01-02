(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpVm.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import HgetModelS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require U_dsl_hclear_seg_SU U_dsl_hclear_seg_SU_proof.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition SU_DSL_HDROP_W : Z := AddrUS.f_dsl_hdrop.
Definition SU_HDROP_U8RA : Z := (addr! (AddrUS.f_dsl_hdrop + 0x1c)).
Definition SU_HDROP_LOOP : Z := (addr! (AddrUS.f_dsl_hdrop + 0x30)).
Definition SU_HDROP_FOUND : Z := (addr! (AddrUS.f_dsl_hdrop + 0x64)).
Definition SU_HDROP_RET : Z := (addr! (AddrUS.f_dsl_hdrop + 0x6c)).

 
Definition hdrop_frameU (jk : list byte) (s1 s0 ra : word) : list cell := [CB 8 jk; C8 s1; C8 s0; C8 ra].

Local Lemma set_nth_splitU {A} : forall (l : list A) i v, (i < length l)%nat -> firstn i l ++ v :: skipn (S i) l = set_nth i l v.
Proof.
  intros l. induction l as [|a l IH]; intros i v H; cbn in H; [lia|].
  destruct i as [|i]; cbn; [reflexivity|]. rewrite IH by lia. reflexivity.
Qed.

Section Loop.
  Variables (x1 x3 x4 x5 x6 x7 x8 x9 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
            (F : bvmap 5 word) (fc : bv 32) (sp vA lo kind : Z) (jk : list byte) (hs : list (Z * Z * Z)) (m1 : word -> option byte).

  

  Lemma tr_hdrop_loopSU : forall (k : nat) (Q : machine_state -> Prop) (b i : Z) (x11 x15 x16 : word),
    rw_cells psegsUS m1 (vA + 192) (hcells hs) -> length hs = 16%nat -> Forall h_wf hs -> 0 < vA -> vA + VSIZE <= 2^64 ->
    mem_inv psegsUS m1 -> 0 <= b < 256 -> 0 <= i -> i + Z.of_nat k = 16 -> (0 < k)%nat -> 0 <= kind < 2^31 ->
    stk psegsUS m1 lo (sp + -32) -> rw_cells psegsUS m1 (sp + -32) (hdrop_frameU jk x9 x8 x1) -> 0 <= lo -> lo + 32 <= sp ->
    sp <= 2^64 ->
    (mscan k i b kind hs = None -> forall (y11 y12 y13 y14 y15 y16 : word),
       stk psegsUS m1 lo sp ->
       evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 x17
                            x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m1 (seg_rom psegsUS))) ->
    (forall (slot : Z) (y10 y12 y13 y14 y15 y16 : word), mscan k i b kind hs = Some slot ->
       hkd (nth (Z.to_nat slot) hs hzero) = kind ->
       evt psegsUS Q (MS (mkR (Z_to_bv 64 SU_HDROP_U8RA) (Z_to_bv 64 (sp + -32)) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 kind)
                            y10 (Z_to_bv 64 slot) y12 y13 y14 y15 y16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_HDROP_FOUND) fc None m1 (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR (Z_to_bv 64 SU_HDROP_U8RA) (Z_to_bv 64 (sp + -32)) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 kind)
                         (Z_to_bv 64 (b + i)) x11 (Z_to_bv 64 (vA + 192)) (Z_to_bv 64 (18446744073709551615 - (vA + 192)))
                         (Z_to_bv 64 (Z.of_nat k)) x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 SU_HDROP_LOOP) fc None m1 (seg_rom psegsUS)).
  Proof.
    induction k as [|k IH]; intros Q b i x11 x15 x16 VH HL HWF V0 VB MI BR I0 IK KP KI ST FR LO0 LO SPH KN KF; [lia|].
    unfold SU_HDROP_LOOP, SU_HDROP_FOUND, SU_HDROP_U8RA, VSIZE in *.
    remember ((b + i) mod 16) as slot eqn:ESL.
    assert (SR : 0 <= slot < 16) by (rewrite ESL; apply Z.mod_pos_bound; lia).
    destruct (nth_error hs (Z.to_nat slot)) as [e|] eqn:NE; [| apply nth_error_None in NE; lia].
    destruct (nth_error_split hs (Z.to_nat slot) _ NE) as (pre & post & SPLIT & LPRE).
    pose proof HWF as WH. rewrite SPLIT in WH. apply Forall_app in WH. destruct WH as [_ WH]. inversion WH as [|e' l We Wpost]; subst e' l.
    destruct e as [[kj pj] nj] eqn:EE. cbn in We. destruct We as (Wk & Wp & Wn). unfold zi31, zu64 in Wk, Wp, Wn.
    pose proof VH as VH0. rewrite SPLIT in VH0. apply (hcells_split3 psegsUS) in VH0. destruct VH0 as (_ & VE & _). rewrite LPRE, Z2Nat.id in VE by lia.
    unfold hcell in VE. remember (vA + 192 + 24 * slot) as hA eqn:EhA.
    assert (NTHE : nth (Z.to_nat slot) hs hzero = (kj, pj, nj)) by (rewrite (nth_error_nth hs (Z.to_nat slot) hzero NE); reflexivity).
     
    zstep. change 15 with (Z.ones 4). rewrite Z.land_ones by lia. change (2 ^ 4) with 16. rewrite <- ESL.
    zstep. zstep. zstep.
     
    rewrite !(Z.shiftl_mul_pow2 slot) by lia.
    replace (Z.land (slot * 2 ^ 3) 18446744073709551615) with (slot * 2 ^ 3)
      by (change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; rewrite Z.mod_small by lia; reflexivity).
    replace (slot * 2 ^ 5 + - (slot * 2 ^ 3)) with (24 * slot) by lia.
    zstep. br_f K0. clear K0.
    zstep. replace (vA + 192 + 24 * slot) with hA by exact EhA.
    zstep. rewrite (sx32_small kj) by lia.
     
    zstep.
    destruct (Z.eq_dec kj kind) as [EK|NK].
    - br_t K1. clear K1. subst kj.
      eapply KF; [| rewrite NTHE; reflexivity].
      cbn [mscan]. rewrite <- ESL. rewrite NTHE. unfold hkd. cbn [fst]. rewrite Z.eqb_refl. reflexivity.
    - br_f K1. clear K1.
       
      zstep. zstep. replace (Z.of_nat (S k) + -1) with (Z.of_nat k) by lia. rewrite swrap32_id by lia.
      zstep.
      destruct (Nat.eq_dec k 0) as [C0|CP].
      +  
        br_f K3. clear K3. subst k.
        zstep. zstep.
        unfold hdrop_frameU in FR.    
        zstep. zstep. zstep. zstep.
        lazymatch goal with ST' : stk _ _ lo (sp + -32), FR' : rw_cells _ _ (sp + -32) _ |- _ => release_frame FR' ST' sp end.
        zstep.
        eapply KN; [| assumption].
        cbn [mscan]. rewrite <- ESL. rewrite NTHE. unfold hkd. cbn [fst]. rewrite (proj2 (Z.eqb_neq kj kind) NK). reflexivity.
      + br_t K3. clear K3.
        replace (b + i + 1) with (b + (i + 1)) by lia.
        eapply (IH Q b (i + 1)); try first [exact VH| exact HL| exact HWF| exact MI| exact ST| exact FR| lia].
        * intros NF y11 y12 y13 y14 y15 y16 ST1. apply KN; [| exact ST1].
          cbn [mscan]. rewrite <- ESL. rewrite NTHE. unfold hkd at 1. cbn [fst]. rewrite (proj2 (Z.eqb_neq kj kind) NK). exact NF.
        * intros slot' y10 y12 y13 y14 y15 y16 FD HKD. apply KF; [| exact HKD].
          cbn [mscan]. rewrite <- ESL. rewrite NTHE. unfold hkd at 1. cbn [fst]. rewrite (proj2 (Z.eqb_neq kj kind) NK). exact FD.
  Qed.
End Loop.

Section Head.
  Variables (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
            (F : bvmap 5 word) (fc : bv 32) (sp vA lo kind : Z) (v : vmc) (payload : list byte) (m : word -> option byte).
  Hypothesis PRE : u8_pre vA v payload.
  Hypothesis HK : kind = 3 \/ kind = 4.
  Hypothesis LO : lo + 32 <= sp.
  Hypothesis SEPV : sp <= vA.
  Hypothesis SEPP : mv_prog v + mv_prog_len v <= lo.

  

  Lemma tr_hdrop_rawSU : forall (Q : machine_state -> Prop),
    VAT psegsUS m vA v -> u8ro psegsUS m (mv_prog v) payload -> mem_inv psegsUS m -> stk psegsUS m lo sp ->
    let b := u8_val v payload in let v' := set_pc v (u8_pc v) in
    (mscan 16 0 b kind (mv_h v) = None -> forall (m' : word -> option byte) (y11 y12 y13 y14 y15 y16 : word),
       VAT psegsUS m' vA v' -> stk psegsUS m' lo sp -> munch [(vA + 16, vA + 24); (sp - 32, sp)] m m' -> wmono psegsUS m m' ->
       mem_inv psegsUS m' ->
       evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 x17
                            x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegsUS))) ->
    (forall (slot D : Z) (jk : list byte) (m' : word -> option byte) (y11 y12 y13 y14 y15 y16 : word),
       mscan 16 0 b kind (mv_h v) = Some slot ->
       (kind = 3 /\ D = U_dsl_hclear_seg_SU.SU_HCLR_DEFLATE_END) \/ (kind = 4 /\ D = U_dsl_hclear_seg_SU.SU_HCLR_INFLATE_END) ->
       VAT psegsUS m' vA (set_h v' (set_nth (Z.to_nat slot) (mv_h v) hzero)) ->
       rw_cells psegsUS m' (sp - 32) (hdrop_frameU jk x9 x8 x1) -> stk psegsUS m' lo (sp - 32) ->
       munch [(vA + 16, vA + 24); (sp - 32, sp); (vA + 192 + 24 * slot, vA + 192 + 24 * slot + 24)] m m' -> wmono psegsUS m m' ->
       mem_inv psegsUS m' ->
       evt psegsUS Q (MS (mkR (Z_to_bv 64 SU_HDROP_RET) (Z_to_bv 64 (sp - 32)) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 kind)
                            (Z_to_bv 64 (hpp (nth (Z.to_nat slot) (mv_h v) hzero))) y11 y12 y13 y14 y15 y16 x17
                            x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 D) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 kind) x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 SU_DSL_HDROP_W) fc None m (seg_rom psegsUS)).
  Proof.
    intros Q V PB MI ST. cbv zeta. intros KN KF.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF. unfold NHANDLES in HL.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    assert (KR : 0 <= kind < 2^31) by lia.
    pose proof (munch_refl [(vA + 16, vA + 24); (sp - 32, sp)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    vat_open V.
    unfold SU_DSL_HDROP_W.
     
    zstep. carve_frame 32%nat ST. zstep. zstep. zstep.
    zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegsUS mx vA v) by (vat_close; exact V) end. clear V.
    call (dsl_u8_spec vA v payload); [exact V1| exact PB| exact MI| exact PRE|].
    clear V1. rename PC into V. first [clear POST0| clear POST]. rename MI0 into MI.
    pose proof (u8_val_range v payload) as BR.
     
    zstep. zstep. rewrite (land7_mod8 vA) by lia. br_f K0. clear K0.
    zstep. zstep. rewrite (lxor_ones64 (vA + 192)) by lia. zstep.
    pose proof (proj1 (VAT_hsplit psegsUS _ vA (set_pc v (u8_pc v)) HL) V) as (VLO & VH & VHI). cbn [mv_h set_pc] in VH.
    change (Z_to_bv 64 16) with (Z_to_bv 64 (Z.of_nat 16)).
    replace (Z_to_bv 64 (u8_val v payload)) with (Z_to_bv 64 (u8_val v payload + 0)) by (f_equal; lia).
    eapply (tr_hdrop_loopSU x1 x3 x4 x5 x6 x7 x8 x9 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc sp vA lo kind
              _ (mv_h v) _ 16 Q (u8_val v payload) 0); try eassumption; try lia.
    -  
      intros NF y11 y12 y13 y14 y15 y16 ST1. eapply KN; [exact NF| | exact ST1| eassumption| eassumption| eassumption].
      lazymatch goal with |- VAT _ ?mx _ _ => apply (proj2 (VAT_hsplit psegsUS mx vA (set_pc v (u8_pc v)) HL)) end.
      cbn [mv_h set_pc]. split; [exact VLO| split; [exact VH| exact VHI]].
    -  
      intros slot y10 y12 y13 y14 y15 y16 FD HKD.
      pose proof (mscan_range _ _ _ _ _ _ FD) as [SR _].
      destruct (nth (Z.to_nat slot) (mv_h v) hzero) as [[kd p] n] eqn:EE. unfold hkd in HKD. cbn [fst] in HKD. subst kd.
      specialize (KF slot). rewrite EE in KF. unfold hpp in KF. cbn [fst snd] in KF.
      assert (NTH : nth_error (mv_h (set_pc v (u8_pc v))) (Z.to_nat slot) = Some (kind, p, n))
        by (cbn [mv_h set_pc]; rewrite <- EE; apply nth_error_nth'; lia).
      assert (WF1 : vmc_wf (set_pc v (u8_pc v))) by (apply u8_wf; [exact WF| exact PCFE]).
      unfold SU_HDROP_FOUND. zstep. zstep.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
        assert (V2 : VAT psegsUS mx vA (set_pc v (u8_pc v))) end.
      { apply (proj2 (VAT_hsplit psegsUS _ vA (set_pc v (u8_pc v)) HL)). cbn [mv_h set_pc].
        split; [| split]; assumption. }
      eapply (U_dsl_hclear_seg_SU_proof.U_dsl_hclear_seg_SU_proof Q vA slot (set_pc v (u8_pc v)) kind p n);
        [exact V2| exact WF1| lia| lia| unfold VSIZE; lia| assumption| lia| exact NTH| | | | | ].
      + intros K0. exfalso. lia.
      + intros K0 K3 K4 K5. exfalso. lia.
      + intros K3 m3 y11 y12' y13' V3 MU3 WM3 MI3. unfold VH_OFF in MU3.
        rewrite (set_nth_splitU (mv_h (set_pc v (u8_pc v)))) in V3 by (vmcbn; lia). vmcbn_in V3.
        eapply (KF U_dsl_hclear_seg_SU.SU_HCLR_DEFLATE_END); [exact FD| left; split; [exact K3| reflexivity]| exact V3| | | | | exact MI3].
        * eapply rw_cells_transport; [eassumption| exact MU3| exact WM3| cbn; lia].
        * eapply stk_transport_disjoint; [eassumption| exact MU3| exact WM3| cbn; lia].
        * eapply munch_trans; [eapply munch_weaken; [| eassumption]; intros a; cbn; tauto|].
          eapply munch_weaken; [| exact MU3]. intros a; cbn; tauto.
        * eapply wmono_trans; eassumption.
      + intros K4 m3 y11 y12' y13' V3 MU3 WM3 MI3. unfold VH_OFF in MU3.
        rewrite (set_nth_splitU (mv_h (set_pc v (u8_pc v)))) in V3 by (vmcbn; lia). vmcbn_in V3.
        eapply (KF U_dsl_hclear_seg_SU.SU_HCLR_INFLATE_END); [exact FD| right; split; [exact K4| reflexivity]| exact V3| | | | | exact MI3].
        * eapply rw_cells_transport; [eassumption| exact MU3| exact WM3| cbn; lia].
        * eapply stk_transport_disjoint; [eassumption| exact MU3| exact WM3| cbn; lia].
        * eapply munch_trans; [eapply munch_weaken; [| eassumption]; intros a; cbn; tauto|].
          eapply munch_weaken; [| exact MU3]. intros a; cbn; tauto.
        * eapply wmono_trans; eassumption.
      + intros K5. exfalso. lia.
  Qed.
End Head.

 
Lemma tr_hdrop_tailSU : forall (Q : machine_state -> Prop) (sq lo : Z) (jk : list byte) (s1 s0 ra : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rw_cells psegsUS m sq (hdrop_frameU jk s1 s0 ra) -> stk psegsUS m lo sq -> 0 <= lo -> lo <= sq -> sq + 32 <= 2^64 ->
  mem_inv psegsUS m ->
  (stk psegsUS m lo (sq + 32) ->
     evt psegsUS Q (MS (mkR ra (Z_to_bv 64 (sq + 32)) x3 x4 x5 x6 x7 s0 s1 (Z_to_bv 64 1) x11 x12 x13 x14 x15 x16 x17
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc ra) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU_HDROP_RET) (Z_to_bv 64 sq) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 SU_HDROP_RET) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros FR ST LO0 LO SB MI K. unfold SU_HDROP_RET, hdrop_frameU in *.
  pose proof (stk_release psegsUS m lo sq _ ST FR ltac:(cbn [cells_size csize Nat.add]; lia)) as STR.
  cbn [cells_size csize Nat.add] in STR.
   
  zstep. zstep. zstep. zstep. zstep. zstep.
  apply K. replace (sq + 32) with (sq + Z.of_nat 32) by reflexivity. exact STR.
Qed.
