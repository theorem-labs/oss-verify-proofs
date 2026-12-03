(*                          (          ): D17b/DP/Tr2/Sp/H_hputP.v = the 11-15 w2 D17b/DP/Sp/H_hputP.v with the imports D17b.DP.Sp {PSpFrame, P_aflag, P_hclear, P_mut_lib, A_sitesHP} -> D17b.DP.Tr2 PSpFrame + D17b.DP.Tr2.Sp twins (P_aflag       ; the rest       ). The r2 plain dsl_hput is the 11-15 code word for word. Same lemma names (dsl_hput_tail, dsl_hput_seg). *)
(*         (Part D,           ): DU/Sp/H_hput.v's interface on the plain image, built from the plain walks already laid:
   P_mut_lib.tr_hput1 (dsl_hput's prologue up to [jal dsl_hclear]), P_hclear.P_dsl_hclear_seg (the slot cleared; the
   destructor entered by tail jump with ra = P_HPUT_RET), P_mut_lib.tr_hput2 (back at P_HPUT_RET: the slot store, return).
   [dsl_hput_seg]: the head with the kill exits open (U's shape); [dsl_hput_tail]: the tail over ANY record. Plain dsl_hput
   saves s0 = n, s1 = p, s2 = V, s3 = kind, s4 = slot (U: s2 = kind, s3 = V). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_aflag P_hclear P_mut_lib A_sitesHP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma hput_list_wf : forall hs i e, Forall h_wf hs -> h_wf e -> Forall h_wf (hput_list hs i e).
Proof.
  intros hs i e WF We. unfold hput_list. apply Forall_app. split; [apply Forall_firstn'; exact WF|].
  constructor; [exact We|]. apply Forall_skipn'. exact WF.
Qed.
Lemma hput_wf : forall v i e, vmc_wf v -> (i < NHANDLES)%nat -> h_wf e -> vmc_wf (set_h v (hput_list (mv_h v) i e)).
Proof.
  intros v i e WF Hi He. apply set_h_wf; [exact WF | | apply hput_list_wf; [exact (wf_h v WF) | exact He]].
  rewrite hput_list_length; [exact (wf_h_len v WF) | rewrite (wf_h_len v WF); exact Hi].
Qed.
(** clearing then storing = storing *)
Lemma hput_after_hclear : forall hs i e, (i < length hs)%nat -> hput_list (hclear_list hs i) i e = hput_list hs i e.
Proof.
  intros hs i e Hi. unfold hput_list, hclear_list.
  rewrite firstn_app, length_firstn, Nat.min_l, Nat.sub_diag, firstn_firstn, Nat.min_id by lia. cbn [firstn]. rewrite app_nil_r.
  f_equal. f_equal. rewrite skipn_app, length_firstn, Nat.min_l by lia. replace (S i - i)%nat with 1%nat by lia.
  rewrite skipn_firstn_comm. replace (i - S i)%nat with 0%nat by lia. cbn. reflexivity.
Qed.
Lemma hput_list_set_nth' : forall (hs : list (Z * Z * Z)) i e, (i < length hs)%nat -> hput_list hs i e = set_nth i hs e.
Proof.
  induction hs as [|x hs IH]; intros [|i] e Hi; cbn in Hi |- *; try lia; unfold hput_list; cbn; [reflexivity|].
  f_equal. rewrite <- (IH i e) by lia. unfold hput_list. reflexivity.
Qed.

(* ================================================================= *)
(** ** the tail: back at P_HPUT_RET .. ret, over ANY record (the destructor may have run before it) *)
(* ================================================================= *)
Definition hput_tail_post (ra : word) (x3 x4 : word) (s0 s1 : word) (x11 x12 x13 x14 x15 x16 x17 : word) (s2 s3 s4 : word)
    (x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (sp vA : Z) (vv : vmc) (slot kind p n : Z) (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists (x5 x6 x7 x10 : word) (m' : word -> option byte),
    ms' = MS (mkR ra (Z_to_bv 64 sp) x3 x4 x5 x6 x7 s0 s1 x10 x11 x12 x13 x14 x15 x16 x17 s2 s3 s4
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(vA + 192 + 24 * slot, vA + 192 + 24 * slot + 24); (sp - 48, sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ VAT psegs m' vA (set_h vv (hput_list (mv_h vv) (Z.to_nat slot) (kind, p, n))) /\ stk psegs m' lo sp.

Lemma dsl_hput_tail : forall (sp vA : Z) (vv : vmc) (slot kind p n lo : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (ra s0 s1 s2 s3 s4 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegs m vA vv -> vmc_wf vv -> mem_inv psegs m ->
  0 <= slot < 16 -> 0 <= kind < 2^31 -> 0 <= p < 2^64 -> 0 <= n < 2^64 ->
  stk psegs m lo (sp + -48) -> AddrP.img_hi <= lo -> lo + 48 <= sp -> sp + 48 <= vA -> vA + VSIZE <= 2^64 ->
  rw_cells psegs m (sp + -48) (hput_frame s4 s3 s2 s1 s0 ra) ->
  evt psegs (hput_tail_post ra x3 x4 s0 s1 x11 x12 x13 x14 x15 x16 x17 s2 s3 s4 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc sp vA vv slot kind p n lo m)
    (MS (mkR (Z_to_bv 64 P_HPUT_RET) (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 p) x10 x11 x12 x13 x14 x15 x16 x17
             (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 slot) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_HPUT_RET) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros V WF MI SL HK Hp Hn ST LO0 LO SEPV VB FR. unfold VSIZE in VB.
  pose proof (wf_h_len vv WF) as HL. unfold NHANDLES in HL.
  eapply (tr_hput2 _ (sp + -48) vA lo kind p n slot vv m F fc ra s0 s1 s2 s3 s4); try first [exact V| exact WF| exact MI| exact FR| exact ST| lia].
  intros m' y10 V' ST' MU' WM' MI'.
  apply evt_done. unfold hput_tail_post. exists x5, x6, x7, y10, m'.
  replace (sp + -48 + 48) with sp in ST' |- * by lia.
  split; [reflexivity|].
  split. { eapply munch_weaken; [| exact MU']. unfold sub_fp. intros a Ha. cbn [outside] in Ha |- *. lia. }
  split; [exact WM'|]. split; [exact MI'|]. split; [| exact ST'].
  rewrite hput_list_set_nth' by lia. exact V'.
Qed.

(* ================================================================= *)
(** ** the head: entry .. dsl_hclear, as a CPS segment with the kill exits open *)
(* ================================================================= *)
Section Head.
  Variables (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
            (F : bvmap 5 word) (fc : bv 32) (sp vA : Z) (v : vmc) (payload : list byte) (kind p n lo : Z) (m : word -> option byte).
  Hypothesis PRE : u8_pre vA v payload.
  Hypothesis HK : 0 <= kind < 2^31.
  Hypothesis Hp : 0 <= p < 2^64.
  Hypothesis Hn : 0 <= n < 2^64.
  Hypothesis LO : lo + 48 <= sp.
  Hypothesis LOI : AddrP.img_hi <= lo.
  Hypothesis SEPV : sp + 48 <= vA.
  Hypothesis SP16 : sp mod 16 = 0.
  Hypothesis SEPP : mv_prog v + mv_prog_len v <= lo.

  Definition hput_slot : Z := (u8_val v payload) mod 16.
  Definition hput_v1 : vmc := set_pc v (u8_pc v).
  (** the record dsl_hput leaves (whatever the victim was) *)
  Definition hput_vmc : vmc := set_h hput_v1 (hput_list (mv_h v) (Z.to_nat hput_slot) (kind, p, n)).

  Lemma hput_slot_range : 0 <= hput_slot < 16.
  Proof. unfold hput_slot. apply Z.mod_pos_bound. lia. Qed.

  Lemma dsl_hput_seg : forall (Q : machine_state -> Prop) (k0 p0 n0 : Z) (x10 x11 x12 x13 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> stk psegs m lo sp ->
    nth_error (mv_h v) (Z.to_nat hput_slot) = Some (k0, p0, n0) ->
    (* the return continuation: no destructor ran (slot empty, or a kind without one) *)
    (k0 <> 3 -> k0 <> 4 -> forall (m' : word -> option byte) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 : word),
       VAT psegs m' vA hput_vmc -> mem_inv psegs m' -> stk psegs m' lo sp ->
       munch [(vA + 16, vA + 24); (vA + 192 + 24 * hput_slot, vA + 192 + 24 * hput_slot + 24); (sp - 48, sp)] m m' -> wmono psegs m m' ->
       evt psegs Q (MS (mkR y1 (Z_to_bv 64 sp) x3 x4 y5 y6 y7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    (* the K_DEF exit: at deflateEnd's entry, slot cleared, a0 = the victim, ra = P_HPUT_RET, dsl_hput's frame live *)
    (k0 = 3 -> forall (m' : word -> option byte) (y11 y12 y13 : word),
       VAT psegs m' vA (set_h hput_v1 (hclear_list (mv_h v) (Z.to_nat hput_slot))) -> mem_inv psegs m' ->
       stk psegs m' lo (sp + -48) -> rw_cells psegs m' (sp + -48) (hput_frame x20 x19 x18 x9 x8 x1) ->
       munch [(vA + 16, vA + 24); (vA + 192 + 24 * hput_slot, vA + 192 + 24 * hput_slot + 24); (sp - 48, sp)] m m' -> wmono psegs m m' ->
       evt psegs Q (MS (mkR (Z_to_bv 64 P_HPUT_RET) (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 p) (Z_to_bv 64 p0) y11 y12 y13 x14 x15 x16 x17
                           (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 hput_slot) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 P_DEFLATE_END) fc None m' (seg_rom psegs))) ->
    (* the K_INF exit: at inflateEnd's entry *)
    (k0 = 4 -> forall (m' : word -> option byte) (y11 y12 y13 : word),
       VAT psegs m' vA (set_h hput_v1 (hclear_list (mv_h v) (Z.to_nat hput_slot))) -> mem_inv psegs m' ->
       stk psegs m' lo (sp + -48) -> rw_cells psegs m' (sp + -48) (hput_frame x20 x19 x18 x9 x8 x1) ->
       munch [(vA + 16, vA + 24); (vA + 192 + 24 * hput_slot, vA + 192 + 24 * hput_slot + 24); (sp - 48, sp)] m m' -> wmono psegs m m' ->
       evt psegs Q (MS (mkR (Z_to_bv 64 P_HPUT_RET) (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 p) (Z_to_bv 64 p0) y11 y12 y13 x14 x15 x16 x17
                           (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 hput_slot) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 P_INFLATE_END) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 p) (Z_to_bv 64 n) x14 x15 x16 x17 x18 x19 x20
               x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_DSL_HPUT) fc None m (seg_rom psegs)).
  Proof.
    intros Q k0 p0 n0 x10 x11 x12 x13 V PB MI ST NTH KR K3 K4.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_h_len v WF) as HL. unfold NHANDLES in HL. pose proof hput_slot_range as SR.
    eapply (tr_hput1 _ sp vA lo kind p n v payload m F fc); try first [exact V| exact WF| exact MI| exact PB| exact PL| exact PCFE| exact FEPL| exact ST| lia].
    cbv zeta. intros m1 y12 V1 FR1 ST1 MU1 WM1 MI1.
    change (chb v payload mod 16) with hput_slot in *. change (set_pc v (chpc v)) with hput_v1 in V1.
    replace (sp - 48) with (sp + -48) in FR1, ST1, MU1 |- * by lia.
    assert (WF1 : vmc_wf hput_v1) by (unfold hput_v1; apply u8_wf; [exact WF| exact PCFE]).
    assert (NTH1 : nth_error (mv_h hput_v1) (Z.to_nat hput_slot) = Some (k0, p0, n0)) by (unfold hput_v1; exact NTH).
    assert (EH1 : mv_h hput_v1 = mv_h v) by reflexivity.
    (* back at P_HPUT_RET with no destructor: the tail, then the caller's continuation *)
    assert (BACK : k0 <> 3 -> k0 <> 4 -> forall (m2 : word -> option byte) (vv : vmc) (a0 y11 y12' y13' : word),
      VAT psegs m2 vA vv -> vmc_wf vv -> mem_inv psegs m2 ->
      munch [(vA + 16, vA + 24); (vA + 192 + 24 * hput_slot, vA + 192 + 24 * hput_slot + 24); (sp - 48, sp)] m m2 -> wmono psegs m m2 ->
      rw_cells psegs m2 (sp + -48) (hput_frame x20 x19 x18 x9 x8 x1) -> stk psegs m2 lo (sp + -48) ->
      set_h vv (hput_list (mv_h vv) (Z.to_nat hput_slot) (kind, p, n)) = hput_vmc ->
      evt psegs Q (MS (mkR (Z_to_bv 64 P_HPUT_RET) (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 p) a0 y11 y12' y13' x14 x15 x16 x17
                           (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 hput_slot) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 P_HPUT_RET) fc None m2 (seg_rom psegs))).
    { intros NK3 NK4 m2 vv a0 y11 y12' y13' V2 WF2 MI2 MU2 WM2 FR2 ST2 EVV.
      eapply evt_cut.
      { eapply (dsl_hput_tail sp vA vv hput_slot kind p n lo m2 F fc x1 x8 x9 x18 x19 x20); try first [exact V2| exact WF2| exact MI2| exact ST2| exact FR2| unfold VSIZE; lia| lia]. }
      cbv beta. intros ms3 (z5 & z6 & z7 & z10 & m3 & -> & MU3 & WM3 & MI3 & V3 & ST3).
      rewrite EVV in V3.
      apply (KR NK3 NK4 m3 x1 z5 z6 z7 z10 y11 y12' y13' x14 x15 x16 x17); [exact V3| exact MI3| exact ST3| |].
      - eapply munch_trans; [exact MU2| eapply munch_weaken; [| exact MU3]]. unfold sub_fp. intros a Ha. cbn [outside] in Ha |- *. lia.
      - eapply wmono_trans; [exact WM2| exact WM3]. }
    eapply (P_dsl_hclear_seg _ vA hput_slot hput_v1 k0 p0 n0 m1 F fc); try first [exact V1| exact WF1| exact MI1| exact NTH1| unfold VSIZE; lia| lia].
    - (* empty slot: nothing cleared *)
      intros K0 y11 y12'. rewrite (ret_pc_even P_HPUT_RET) by (unfold P_HPUT_RET; cbn; lia).
      apply (BACK ltac:(lia) ltac:(lia) m1 hput_v1); [exact V1| exact WF1| exact MI1| | exact WM1| exact FR1| exact ST1| reflexivity].
      eapply munch_weaken; [| exact MU1]. unfold sub_fp. intros a Ha. cbn [outside] in Ha |- *. lia.
    - (* a kind without destructor: slot cleared *)
      intros NK0 NK3 NK4 m2 y11 y12' y13' V2 MU2 WM2 MI2. rewrite (ret_pc_even P_HPUT_RET) by (unfold P_HPUT_RET; cbn; lia).
      assert (WF2 : vmc_wf (set_h hput_v1 (hclear_list (mv_h hput_v1) (Z.to_nat hput_slot)))).
      { apply set_h_wf; [exact WF1| rewrite hclear_list_length; [exact (wf_h_len _ WF1)| rewrite (wf_h_len _ WF1); unfold NHANDLES; lia]| apply hclear_list_wf; exact (wf_h _ WF1)]. }
      apply (BACK NK3 NK4 m2 _ (Z_to_bv 64 p0) y11 y12' y13' V2 WF2 MI2).
      + eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]]; unfold sub_fp, VH_OFF; intros a Ha; cbn [outside] in Ha |- *; lia.
      + eapply wmono_trans; [exact WM1| exact WM2].
      + eapply rw_cells_transport; [exact FR1| exact MU2| exact WM2| unfold VH_OFF; cbn; lia].
      + eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| unfold VH_OFF; cbn; lia].
      + unfold hput_vmc. cbn [mv_h set_h]. rewrite hput_after_hclear by (rewrite EH1, HL; lia). reflexivity.
    - (* K_DEF: at deflateEnd's entry *)
      intros K3' m2 y11 y12' y13' V2 MU2 WM2 MI2.
      apply (K3 K3' m2 y11 y12' y13' V2 MI2).
      + eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| unfold VH_OFF; cbn; lia].
      + eapply rw_cells_transport; [exact FR1| exact MU2| exact WM2| unfold VH_OFF; cbn; lia].
      + eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]]; unfold sub_fp, VH_OFF; intros a Ha; cbn [outside] in Ha |- *; lia.
      + eapply wmono_trans; [exact WM1| exact WM2].
    - (* K_INF: at inflateEnd's entry *)
      intros K4' m2 y11 y12' y13' V2 MU2 WM2 MI2.
      apply (K4 K4' m2 y11 y12' y13' V2 MI2).
      + eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| unfold VH_OFF; cbn; lia].
      + eapply rw_cells_transport; [exact FR1| exact MU2| exact WM2| unfold VH_OFF; cbn; lia].
      + eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]]; unfold sub_fp, VH_OFF; intros a Ha; cbn [outside] in Ha |- *; lia.
      + eapply wmono_trans; [exact WM1| exact WM2].
  Qed.
End Head.
