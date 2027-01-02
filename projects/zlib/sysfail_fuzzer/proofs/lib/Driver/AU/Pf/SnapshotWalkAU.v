(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA RTlsA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Definition snap_regs (SP GP SPE S1 S5 S7 V : Z)
  (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 idx row extra x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (Z_to_bv 64 SP) (Z_to_bv 64 GP) (Z_to_bv 64 RATP_A) x5 x6 x7 (Z_to_bv 64 SPE) (Z_to_bv 64 S1) x10 x11 x12 x13 x14 x15 x16 x17
      (Z_to_bv 64 (V+192)) (Z_to_bv 64 16) row (Z_to_bv 64 S5) idx (Z_to_bv 64 S7) extra (Z_to_bv 64 V) (Z_to_bv 64 1) (Z_to_bv 64 (V+576)) x28 x29 x30 x31.
Definition liveA_hit (kind : Z) (e : Z * Z * Z) : bool :=
  let '(k, _, _) := e in negb (k =? 0) && ((kind =? 0) || (k =? kind)).
Fixpoint liveA_count (kind : Z) (hs : list (Z * Z * Z)) : Z :=
  match hs with [] => 0 | e :: hs' => (if liveA_hit kind e then 1 else 0) + liveA_count kind hs' end.
Lemma liveA_count_range : forall kind hs, 0 <= liveA_count kind hs <= Z.of_nat (length hs).
Proof. induction hs as [|e hs IH]; cbn [liveA_count length]; [lia|]. destruct (liveA_hit kind e); lia. Qed.

Lemma snez_liveA : forall hk, 0 <= hk -> Z.b2z (0 <? hk) = (if liveA_hit 0 (hk, 0, 0) then 1 else 0).
Proof. intros hk H. unfold liveA_hit. destruct (Z.ltb_spec 0 hk); destruct (Z.eqb_spec hk 0); cbn; lia. Qed.

Definition obj_closeA (h t : Z) : Z := (Z.lxor h t * 1099511628211) mod 2^64.

Lemma wz_modV : forall x, Z_to_bv 64 (x mod 2^64) = Z_to_bv 64 x.
Proof.
  intros x. rewrite <- (Z_to_bv_land64 x). f_equal. change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_ones by lia. reflexivity.
Qed.

Definition AU_TR_VSNL0 : Z := (addr! (AddrAUS.f_target_run + 0x578)).
Definition AU_TR_VSNC : Z := (addr! (AddrAUS.f_target_run + 0x58c)).
Definition AU_TR_VSNR : Z := (addr! (AddrAUS.f_target_run + 0x5b8)).
Definition AU_TR_VSNI : Z := (addr! (AddrAUS.f_target_run + 0x5c4)).
Definition AU_TR_VSNS : Z := (addr! (AddrAUS.f_target_run + 0x5ec)).
Definition AU_TR_VSNU : Z := (addr! (AddrAUS.f_target_run + 0x608)).
Definition AU_TR_VSNX : Z := (addr! (AddrAUS.f_target_run + 0x658)).

Definition au_sfx_str (t : Z) : Z := if t =? 0 then AddrAUS.d___str__28 else AddrAUS.d___str__27.

Section TrAUV1H.
  Context {rc : runConstT}.

  Lemma AU_tr_VSNloop : forall (post : list (Z * Z * Z)) (RNG : footprint) (Q : machine_state -> Prop)
      (SP GP SPE S1 S5 S7 V acc hA : Z) (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x12 x13 x14 x15 x16 x17 idx row extra x28 x29 x30 x31 : word),
    AddrAUS.img_hi <= V -> V + VSIZE <= 2^64 -> (1 <= length post <= 16)%nat -> 0 <= acc ->
    acc + Z.of_nat (length post) <= 16 -> Forall h_wf post ->
    hA + 24 * Z.of_nat (length post) = V + 576 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegsAUS m hA (hcells post) -> rng RNG V VSIZE ->
    (forall (y11 y12 : word),
       ExecF.evtF psegsAUS RNG Q (MS (snap_regs SP GP SPE S1 S5 S7 V x1 x5 x6 x7 (Z_to_bv 64 (acc + liveA_count 0 post)) y11 y12
                                     x13 x14 x15 x16 x17 idx row extra x28 x29 x30 x31)
                              FR (Z_to_bv 64 AU_TR_VSNC) fc None m (seg_rom psegsAUS))) ->
    ExecF.evtF psegsAUS RNG Q (MS (snap_regs SP GP SPE S1 S5 S7 V x1 x5 x6 x7 (Z_to_bv 64 acc) (Z_to_bv 64 hA)
                                  x12 x13 x14 x15 x16 x17 idx row extra x28 x29 x30 x31)
                           FR (Z_to_bv 64 AU_TR_VSNL0) fc None m (seg_rom psegsAUS)).
  Proof.
    induction post as [|[[hk p] n] post IH]; intros until x31; intros VI VB LEN A0 A16 HWF EhA VH RV K;
      [cbn in LEN; lia|].
    unfold snap_regs in *. unfold VSIZE in *.
    cbn [length] in LEN, A16, EhA, VH |- *.
    pose proof (Forall_inv HWF) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
    pose proof (Forall_inv_tail HWF) as HWF'.
    assert (EhA' : hA + 24 + 24 * Z.of_nat (length post) = V + 576) by lia.
    change (hcells ((hk, p, n) :: post)) with (hcells ([] ++ (hk, p, n) :: post)) in VH.
    apply (proj1 (hcells_split3 psegsAUS m hA [] (hk, p, n) post)) in VH. destruct VH as (_ & VE & VH').
    cbn [length] in VE, VH'.
    replace (hA + 24 * Z.of_nat 0) with hA in VE by lia. replace (hA + 24 * Z.of_nat 0 + 24) with (hA + 24) in VH' by lia.
    unfold hcell in VE.
    unfold AU_TR_VSNL0.

    zstep. rewrite (sx32_small hk) by lia.
    zstep. zstep.
    rewrite (snez_liveA hk) by lia.
    pose proof (liveA_count_range 0 post) as LCR.
    set (inc := if liveA_hit 0 (hk, 0, 0) then 1 else 0) in *.
    assert (IR : 0 <= inc <= 1) by (subst inc; destruct (liveA_hit 0 (hk, 0, 0)); lia).
    zstep. rewrite (swrap32_id (acc + inc)) by lia || idtac.
    zstep.
    destruct post as [|e post'].
    - cbn [length Z.of_nat] in *. assert (hA + 24 = V + 576) by lia.
      first [brF_f Br; try clear Br | if_false].
      cbn [liveA_count] in K. change (liveA_hit 0 (hk, p, n)) with (liveA_hit 0 (hk, 0, 0)) in K. fold inc in K.
      replace (acc + (inc + 0)) with (acc + inc) in K by lia. apply K.
    - cbn [length] in LEN, A16, EhA, EhA'. first [brF_t Br; try clear Br | if_true].
      cbn [liveA_count] in K. change (liveA_hit 0 (hk, p, n)) with (liveA_hit 0 (hk, 0, 0)) in K. fold inc in K.
      eapply (IH RNG Q SP GP SPE S1 S5 S7 V (acc + inc) (hA + 24) m FR fc x1 x5 x6 x7);
        [lia| lia| cbn [length] in *; lia| lia| cbn [length] in *; lia| exact HWF'
        | cbn [length] in *; lia| exact VH'| exact RV|].
      intros y11 y12. replace (acc + inc + liveA_count 0 (e :: post')) with (acc + (inc + liveA_count 0 (e :: post'))) by lia.
      apply K.
  Qed.

  Lemma AU_tr_VSNH : forall (RNG : footprint) (Q : machine_state -> Prop) (SP GP SPE S1 S5 S7 V LO : Z) (v : vmc)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 idx row extra x28 x29 x30 x31 : word),
    AddrAUS.img_hi <= V -> V + VSIZE <= 2^64 -> VAT psegsAUS m V v -> vmc_wf v ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegsAUS m ->
    stk psegsAUS m LO SP -> LO + 16 <= SP -> (V + VSIZE <= LO \/ SP <= V) ->
    SP <= S1 -> S1 + 344 <= 2^64 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegsAUS m (S1 + 80) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 AddrAUS.d___str__32)] ->
    rng RNG V VSIZE -> rng RNG (SP - 16) 16 -> rng RNG (S1 + 80) 8 ->
    (forall (m' : word -> option byte) (cs : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cell),
       munch [(SP - 16, SP)] m m' -> wmono psegsAUS m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegsAUS m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegsAUS m' (SP - 16)
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (liveA_count 0 (mv_h v))) :: cs) ->
       stk psegsAUS m' LO (SP - 16) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size cs = 8%nat ->
       ExecF.evtF psegsAUS RNG Q (MS (snap_regs (SP - 16) GP SPE S1 S5 S7 V (Z_to_bv 64 AU_TR_VSNR) x5 x6 x7 (Z_to_bv 64 V)
                                     (Z_to_bv 64 AddrAUS.d___str__32) (Z_to_bv 64 (mv_digest v)) (Z_to_bv 64 (mv_steps v))
                                     (Z_to_bv 64 (mv_n_ok v)) (Z_to_bv 64 (mv_n_liberr v)) (Z_to_bv 64 (mv_n_skip v))
                                     (Z_to_bv 64 (mv_last_rc v)) idx row extra x28 x29 x30 x31)
                              FR (Z_to_bv 64 AddrAUS.f_dsl_vnote) fc None m' (seg_rom psegsAUS))) ->
    ExecF.evtF psegsAUS RNG Q (MS (snap_regs SP GP SPE S1 S5 S7 V x1 x5 x6 x7 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 idx row
                                  extra x28 x29 x30 x31) FR (Z_to_bv 64 SAU_V_stmts.SAU_V_SNAP) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros VI VB V0 WF MI ST LOS SEPV SPS S1B SL456 RV RS RS456 K.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    pose proof (wf_last_rc v WF) as RLR. pose proof (wf_digest v WF) as RDG. pose proof (wf_steps v WF) as RST.
    pose proof (wf_n_ok v WF) as RNO. pose proof (wf_n_liberr v WF) as RNL. pose proof (wf_n_skip v WF) as RNS.
    unfold zi31, zu64 in RLR, RDG, RST, RNO, RNL, RNS.
    pose proof V0 as V0c.
    apply (proj1 (VAT_hsplit psegsAUS _ V v HL)) in V0c. destruct V0c as (_ & VH & _).
    pose proof (liveA_count_range 0 (mv_h v)) as LCR. rewrite HL in LCR. unfold NHANDLES in LCR.
    pose proof (munch_refl [(SP - 16, SP)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    vat_open V0. unfold VSIZE in *.
    unfold SAU_V_stmts.SAU_V_SNAP. unfold snap_regs in K |- *.

    zstep.
    eapply (AU_tr_VSNloop (mv_h v) RNG _ SP GP SPE S1 S5 S7 V 0 (V + 192) m FR fc x1 x5 x6 x7 x12 x13 x14 x15 x16 x17 idx row extra x28 x29 x30 x31);
      [ exact VI | unfold VSIZE; exact VB | rewrite HL; unfold NHANDLES; lia | lia | rewrite HL; unfold NHANDLES; cbn; lia
      | exact HWF | rewrite HL; unfold NHANDLES; cbn; lia | exact VH | unfold VSIZE; exact RV | ].
    intros y11 y12. unfold snap_regs. replace (0 + liveA_count 0 (mv_h v)) with (liveA_count 0 (mv_h v)) by lia.
    unfold AU_TR_VSNC.

    zstep. rewrite (sx32_small (mv_last_rc v)) by lia.
    zstep. zstep. zstep. zstep. zstep.

    zstep. carve_frame 16%nat ST.
    zstep. zstep. zstep. zstep.
    unfold AU_TR_VSNR in K.
    eapply K; first [eassumption| reflexivity].
  Qed.

  Lemma AU_tr_VSNR : forall (RNG : footprint) (Q : machine_state -> Prop) (SP GP SPE S1 S5 S7 V : Z)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 idx row extra x28 x29 x30 x31 : word),
    ExecF.evtF psegsAUS RNG Q (MS (snap_regs SP GP SPE S1 S5 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
                                  (Z_to_bv 64 0) (Z_to_bv 64 (V + 192 + 24 * 0)) extra x28 x29 x30 x31)
                           FR (Z_to_bv 64 AU_TR_VSNI) fc None m (seg_rom psegsAUS)) ->
    ExecF.evtF psegsAUS RNG Q (MS (snap_regs (SP - 16) GP SPE S1 S5 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 idx row extra x28 x29 x30 x31)
                           FR (Z_to_bv 64 AU_TR_VSNR) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros K. unfold snap_regs in *. unfold AU_TR_VSNR.
    zstep. replace (SP - 16 + 16) with SP by lia. zstep. zstep. unfold AU_TR_VSNI in K.
    replace (V + 192 + 24 * 0) with (V + 192) in K by lia. exact K.
  Qed.

  Lemma AU_tr_VSNI : forall (RNG : footprint) (Q : machine_state -> Prop) (SP GP SPE S1 S5 S7 V i fb : Z) (v : vmc)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32) (u0 u1 u2 : word)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 extra x28 x29 x30 x31 : word),
    AddrAUS.img_hi <= V -> V + VSIZE <= 2^64 -> 0 <= i < 16 -> 0 <= fb < 2^64 ->
    VAT psegsAUS m V v -> vmc_wf v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegsAUS m ->
    V + VSIZE <= S1 -> S1 + 344 <= 2^64 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegsAUS m (S1 + 280) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 fb)] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegsAUS m (S1 + 320)
      [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 u0; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 u1; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 u2] ->
    rng RNG V VSIZE -> rng RNG (S1 + 280) 8 -> rng RNG (S1 + 320) 20 ->

    (forall (p n : Z), nth_error (mv_h v) (Z.to_nat i) = Some (0, p, n) ->
       ExecF.evtF psegsAUS RNG Q (MS (snap_regs SP GP SPE S1 S5 S7 V x1 x5 x6 x7 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                                     (Z_to_bv 64 i) (Z_to_bv 64 (V + 192 + 24 * i)) extra x28 x29 x30 x31)
                              FR (Z_to_bv 64 AU_TR_VSNX) fc None m (seg_rom psegsAUS))) ->

    (forall (m' : word -> option byte) (kd p n : Z), nth_error (mv_h v) (Z.to_nat i) = Some (kd, p, n) -> kd <> 0 ->
       munch [(S1 + 320, S1 + 340)] m m' -> wmono psegsAUS m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegsAUS m' ->
       VAT psegsAUS m' V v ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegsAUS m' (S1 + 320)
         [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 fb); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 0);
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 0)] ->
       ExecF.evtF psegsAUS RNG Q (MS (snap_regs SP GP SPE S1 S5 S7 V (Z_to_bv 64 AU_TR_VSNS) x5 x6 x7 (Z_to_bv 64 kd) (Z_to_bv 64 p)
                                     (Z_to_bv 64 n) (Z_to_bv 64 (S1 + 320)) x14 x15 x16 x17
                                     (Z_to_bv 64 i) (Z_to_bv 64 (V + 192 + 24 * i)) extra x28 x29 x30 x31)
                              FR (Z_to_bv 64 AddrAUS.f_dsl_serialize) fc None m' (seg_rom psegsAUS))) ->
    ExecF.evtF psegsAUS RNG Q (MS (snap_regs SP GP SPE S1 S5 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
                                  (Z_to_bv 64 i) (Z_to_bv 64 (V + 192 + 24 * i)) extra x28 x29 x30 x31)
                           FR (Z_to_bv 64 AU_TR_VSNI) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros VI VB IR FBR V0 WF MI VS1 S1B SL472 SC RV RS472 RS KD KS.
    unfold snap_regs in *. unfold VSIZE in *.
    pose proof (munch_refl [(S1 + 320, S1 + 340)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    pose proof V0 as V0k. pose proof V0 as V0c.
    apply (proj1 (VAT_hsplit psegsAUS _ V v HL)) in V0c. destruct V0c as (VLO & VH & VHI).
    destruct (nth_error (mv_h v) (Z.to_nat i)) as [[[kd p] n]|] eqn:NTH.
    2:{ exfalso. apply nth_error_None in NTH. unfold NHANDLES in HL. lia. }
    pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
    destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
    apply (proj1 (hcells_split3 psegsAUS _ (V + 192) pre (kd, p, n) post)) in VH. destruct VH as (VH1 & VE & VH2).
    rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE. clear VH1 VH2 VLO VHI V0.
    remember (V + 192 + 24 * i) as hA eqn:EhA.
    unfold AU_TR_VSNI.

    zstep. rewrite (sx32_small kd) by lia.
    zstep.
    destruct (Z.eq_dec kd 0) as [K0|K0].
    - subst kd. first [brF_t Br; try clear Br | if_true]. unfold AU_TR_VSNX in KD. subst hA.
      eapply KD; first [exact NTH| reflexivity].
    - first [brF_f Br; try clear Br | if_false].

      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      unfold AU_TR_VSNS in KS.
      subst hA. eapply KS; [first [exact NTH| reflexivity]| exact K0| eassumption| eassumption| eassumption| | eassumption].
      unfold VAT. eapply rw_cells_transport; [exact V0k| eassumption| eassumption|].
      rewrite vcells_size. unfold VSIZE. cbn. lia.
  Qed.

  Lemma AU_tr_VSNA : forall (RNG : footprint) (Q : machine_state -> Prop) (SP GP SPE S1 S5 S7 V i kd h n t rcv : Z) (v : vmc)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 extra x28 x29 x30 x31 : word),
    AddrAUS.img_hi <= V -> V + VSIZE <= 2^64 -> 0 <= i < 16 -> VAT psegsAUS m V v -> vmc_wf v ->
    (exists p n', nth_error (mv_h v) (Z.to_nat i) = Some (kd, p, n')) ->
    0 <= h < 2^64 -> 0 <= n < 2^64 -> (t = 0 \/ t = 1) -> 0 <= rcv < 2^64 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegsAUS m (S1 + 272) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 1099511628211)] ->
    (rcv = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegsAUS m (S1 + 320)
      [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 h); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 n);
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 t)]) ->
    V + VSIZE <= S1 -> S1 + 344 <= 2^64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegsAUS m ->
    rng RNG V VSIZE -> rng RNG (S1 + 272) 8 -> rng RNG (S1 + 320) 20 ->
    rw_cells psegsAUS m (S1 + 256) [C8 (Z_to_bv 64 AddrAUS.d___str__27)] -> rng RNG (S1+256) 8 ->
    let hh := obj_closeA h t in

    (rcv <> 0 ->
       ExecF.evtF psegsAUS RNG Q (MS (snap_regs SP GP SPE S1 S5 S7 V (Z_to_bv 64 AU_TR_VSNU) x5 x6 x7 (Z_to_bv 64 V)
                                     (Z_to_bv 64 AddrAUS.d___str__33) (Z_to_bv 64 i) (Z_to_bv 64 kd) x14 x15 x16 x17
                                     (Z_to_bv 64 i) (Z_to_bv 64 (V + 192 + 24 * i)) extra x28 x29 x30 x31)
                              FR (Z_to_bv 64 AddrAUS.f_dsl_vnote) fc None m (seg_rom psegsAUS))) ->

    (forall (m' : word -> option byte), rcv = 0 ->
       munch [(S1 + 320, S1 + 328)] m m' -> wmono psegsAUS m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegsAUS m' ->
       VAT psegsAUS m' V v ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegsAUS m' (S1 + 320)
         [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 hh); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 n);
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 t)] ->
       ExecF.evtF psegsAUS RNG Q (MS (snap_regs SP GP SPE S1 S5 S7 V (Z_to_bv 64 AU_TR_VSNX) x5 x6 x7 (Z_to_bv 64 V)
                                     (Z_to_bv 64 AddrAUS.d___str__34) (Z_to_bv 64 i) (Z_to_bv 64 kd) (Z_to_bv 64 n)
                                     (Z_to_bv 64 hh) (Z_to_bv 64 (au_sfx_str t)) x17
                                     (Z_to_bv 64 i) (Z_to_bv 64 (V + 192 + 24 * i)) extra x28 x29 x30 x31)
                              FR (Z_to_bv 64 AddrAUS.f_dsl_vnote) fc None m' (seg_rom psegsAUS))) ->
    ExecF.evtF psegsAUS RNG Q (MS (snap_regs SP GP SPE S1 S5 S7 V x1 x5 x6 x7 (Z_to_bv 64 rcv) x11 x12 x13
                                  x14 x15 x16 x17 (Z_to_bv 64 i) (Z_to_bv 64 (V + 192 + 24 * i)) extra x28 x29 x30 x31)
                           FR (Z_to_bv 64 AU_TR_VSNS) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros VI VB IR V0 WF (p0 & n0 & NTH) HR NR TT RCR SLP SC VS1 S1B MI RV RS464 RS SFX RSFX hh KU KE.
    unfold snap_regs in *. unfold VSIZE in *.
    pose proof (munch_refl [(S1 + 320, S1 + 328)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    pose proof V0 as V0k. pose proof V0 as V0c.
    apply (proj1 (VAT_hsplit psegsAUS _ V v HL)) in V0c. destruct V0c as (VLO & VH & VHI).
    pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
    destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
    apply (proj1 (hcells_split3 psegsAUS _ (V + 192) pre (kd, p0, n0) post)) in VH. destruct VH as (VH1 & VE & VH2).
    rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE. clear VH1 VH2 VLO VHI V0.
    remember (V + 192 + 24 * i) as hA eqn:EhA.
    unfold AU_TR_VSNS.

    zstep.
    destruct (Z.eq_dec rcv 0) as [R0|R0].
    2:{ first [brF_f Br; try clear Br | if_false].

        zstep. rewrite (sx32_small kd) by lia. zstep. zstep. zstep. zstep. zstep.
        unfold AU_TR_VSNU in KU. subst hA. apply KU. exact R0. }
    subst rcv. specialize (SC eq_refl). first [brF_t Br; try clear Br | if_true].

    zstep. rewrite (sx32_small t) by (clear - TT; lia).
    zstep. zstep.
    replace (Z.b2z (0 <? t)) with t by (clear - TT; destruct TT as [-> | ->]; reflexivity).
    zstep. zstep. zstep.
    rewrite <- (wz_modV (Z.lxor h t * 1099511628211)). fold (obj_closeA h t). fold hh.
    zstep. zstep.
    unfold AU_TR_VSNX in KE. unfold au_sfx_str in KE.
    destruct TT as [-> | ->].
    -
      first [brF_t Br; try clear Br | if_true].
      zstep. zstep.
      zstep. rewrite (sx32_small kd) by lia. zstep. zstep. zstep. zstep. zstep. zstep.
      subst hA. eapply KE; [reflexivity| eassumption| eassumption| eassumption| | eassumption].
      unfold VAT. eapply rw_cells_transport; [exact V0k| eassumption| eassumption|].
      rewrite vcells_size. unfold VSIZE. cbn. lia.
    -
      first [brF_f Br; try clear Br | if_false].
      zstep. zstep.
      zstep. rewrite (sx32_small kd) by lia. zstep. zstep. zstep. zstep. zstep. zstep.
      subst hA. eapply KE; [reflexivity| eassumption| eassumption| eassumption| | eassumption].
      unfold VAT. eapply rw_cells_transport; [exact V0k| eassumption| eassumption|].
      rewrite vcells_size. unfold VSIZE. cbn. lia.
  Qed.

  Lemma AU_tr_VSNJ : forall (RNG : footprint) (Q : machine_state -> Prop) (R : bvmap 5 word) (FR : bvmap 5 word) (fc : bv 32)
      (m : word -> option byte),
    ExecF.evtF psegsAUS RNG Q (MS R FR (Z_to_bv 64 AU_TR_VSNX) fc None m (seg_rom psegsAUS)) ->
    ExecF.evtF psegsAUS RNG Q (MS R FR (Z_to_bv 64 AU_TR_VSNU) fc None m (seg_rom psegsAUS)).
  Proof. intros RNG Q R FR fc m K. unfold AU_TR_VSNU. zstep. unfold AU_TR_VSNX in K. exact K. Qed.

  Lemma AU_tr_VSNX : forall (RNG : footprint) (Q : machine_state -> Prop) (SP GP SPE S1 S5 S7 V i : Z)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 extra x28 x29 x30 x31 : word),
    AddrAUS.img_hi <= V -> V + VSIZE <= 2^64 -> 0 <= i < 16 ->
    (i + 1 < 16 ->
       ExecF.evtF psegsAUS RNG Q (MS (snap_regs SP GP SPE S1 S5 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
                                     (Z_to_bv 64 (i + 1)) (Z_to_bv 64 (V + 192 + 24 * (i + 1))) extra x28 x29 x30 x31)
                              FR (Z_to_bv 64 AU_TR_VSNI) fc None m (seg_rom psegsAUS))) ->
    (i + 1 = 16 ->
       ExecF.evtF psegsAUS RNG Q (MS (snap_regs SP GP SPE S1 S5 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
                                     (Z_to_bv 64 16) (Z_to_bv 64 (V + 576)) extra x28 x29 x30 x31)
                              FR (Z_to_bv 64 SAU_JOIN) fc None m (seg_rom psegsAUS))) ->
    ExecF.evtF psegsAUS RNG Q (MS (snap_regs SP GP SPE S1 S5 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
                                  (Z_to_bv 64 i) (Z_to_bv 64 (V + 192 + 24 * i)) extra x28 x29 x30 x31)
                           FR (Z_to_bv 64 AU_TR_VSNX) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros VI VB IR KN KJ. unfold snap_regs in *. unfold VSIZE in *. unfold AU_TR_VSNX.
    zstep. zstep. rewrite (swrap32_id (i + 1)) by lia || idtac.
    zstep.
    destruct (Z.eq_dec (i + 1) 16) as [E|N].
    - first [brF_f Br; try clear Br | if_false]. zstep. unfold SAU_JOIN in KJ.
      replace (V + 192 + 24 * i + 24) with (V + 576) by lia. rewrite E. apply KJ. exact E.
    - first [brF_t Br; try clear Br | if_true]. unfold AU_TR_VSNI in KN.
      replace (V + 192 + 24 * i + 24) with (V + 192 + 24 * (i + 1)) by lia. apply KN. lia.
  Qed.
End TrAUV1H.
