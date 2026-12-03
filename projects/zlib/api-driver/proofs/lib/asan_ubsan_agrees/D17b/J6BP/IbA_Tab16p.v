(* ZIB_P, IbA_Tab16p (mmap-port): the P twin of               (       ): TABLE's header arm (tab_hdr), against lift
   back_table_am: from the TABLE case's entry (+0x18c, which loads s9 = in()'s descriptor from FR + 120) to CODELENS'
   entry, to the dispatch (BAD, a0 = mode), or to inf_leave when in() answers nothing (g-residue's IbIn6p r2
   ib_in_null_at, IBFIXL). NEEDBITS(14) and the order loop each may call in(); when it serves, the model reruns
   back_table_am on the refilled input (IbA_Tab14p / 15p, IbA_TabM4p); a second call gets nothing (the DSL's in()
   serves its buffer once). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateFast InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p Callee6ip.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbCb6p IbPull6p IbMono6p IbMem6p IbMem7p
  IbMem8p IbIn6p IbA_Tab0p IbA_Stored3p IbA_Stored4p IbA_Tab1p IbA_Tab2p IbA_Tab3p IbA_Tab4p IbA_Tab5p IbA_TabMp
  IbA_TabM2p IbA_TabM3p IbA_TabM4p IbA_Tab6p IbA_Tab7p IbA_Tab8p IbA_Tab9p IbA_Tab10p IbA_Tab11p IbA_Tab12p IbA_Tab13p
  IbA_Tab14p IbA_Tab15p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Strategy opaque [inflate_table].

Section Hdr.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Hypothesis ITABLE : itable_run6p.

  (** the header's end: CODELENS' entry (clr), or as every arm ends (ib_arm_post) *)
  Definition tab_post (r : @bres ZArmsGen.ib_inst ZArmsGen.ib_outst bool) (M : word -> option byte)
             (R' : bvmap 5 word) (M' : word -> option byte) (pc' : Z) : Prop :=
    match r with
    | BOk _ true b1 => pc' = pcb_cl /\ ib_mframe v M M' /\ exists I1, clr v b1 I1 R' M'
    | _ => ib_arm_post v r M R' M' pc'
    end.

  (** in() answers nothing at either of TABLE's calls: inf_leave with Z_BUF_ERROR *)
  Lemma tab_in_null : forall (A : Type) (bx : ibst) (I : Z) (R : bvmap 5 word) (M : word -> option byte) (ra : Z),
    inc v bx I R M ra -> snd (ZArmsGen.ib_in (b_i bx)) = [] -> zlength (snd (b_i bx)) < 2 ^ 31 ->
    exists R' M', msteps DPImg.psegs (mkst R (zw AddrP.f_ib_in) M s6p_rom) (mkst R' (zw pcb_leave) M' s6p_rom)
      /\ ib_arm_post v (BOut A (mkB (set_ret (null_in (b_w bx)) Z_BUF_ERROR) (b_i bx) (b_o bx))) M R' M' pcb_leave.
  Proof.
    intros A bx I R M ra (HM & HF & H0 & G27 & G19 & G10 & G11 & G1 & Hra) Hn Hz.
    assert (RET : ret_ok (zw ra)).
    { destruct Hra as [-> | ->]; [unfold tab_R | unfold tab_OR]; unfold ret_ok, v_jalr, jalr_tgtZ;
        apply bv_eq; vm_compute; reflexivity. }
    assert (RF : forall (M0 : word -> option byte) (R0 : bvmap 5 word), getr R0 10 = zw 0 ->
               exists R0', msteps DPImg.psegs (mkst R0 (zw ra) M0 s6p_rom)
                             (mkst R0' (zw (addr! (AddrP.f_inflateBack + 0xe94))) M0 s6p_rom)
                           /\ (forall q, reg_in q [21]%bv = false -> getr R0' q = getr R0 q)).
    { intros M0 R0 H0'. destruct Hra as [-> | ->].
      - destruct (tab_ret_fail M0 R0 H0') as (R0' & MS0 & _ & Fr0). exists R0'. split; [exact MS0 | exact Fr0].
      - destruct (tab_ord_ret_fail M0 R0 H0') as (R0' & MS0 & Fr0). exists R0'.
        split; [exact MS0 | intros q _; apply Fr0]. }
    assert (HMw : IBMEM v (bset_w bx (b_w bx)) I M) by (destruct bx; exact HM).
    destruct (ib_in_null_at v C ra bx (b_w bx) I R M RET RF HMw (IBFIX_L v R HF) H0 G27 G19 G10 G11 G1 Hn Hz)
      as (R' & M' & MS & MF & HM' & HF' & HV' & G25 & G8).
    exists R', M'. split; [exact MS|]. unfold ib_arm_post. split; [exact MF|].
    split; [reflexivity|]. split; [exists 0; exact HM'|]. split; [exact HF'|]. split; [exact HV'|].
    split; [exact G25 | exact G8].
  Qed.

  (** in() served: the rerun's ends, as the header's *)
  Lemma tab_served : forall (b : ibst) (bs : list Z) (wf : iw) (R2 : bvmap 5 word) (M0 M2 : word -> option byte),
    back_table_am (b_w b) = ALeave wf -> b_i b = (false, bs) -> bs <> [] -> zlength bs < 2 ^ 31 ->
    ib_mframe v M0 M2 ->
    match back_table_am (refill (b_w b) bs) with
    | ARun true w1 => exists R1 M1 I1, msteps DPImg.psegs (mkst R2 (zw AddrP.f_ib_in) M2 s6p_rom) (mkst R1 (zw pcb_cl) M1 s6p_rom)
        /\ ib_mframe v M2 M1 /\ clr v (mkB w1 (true, bs) (b_o b)) I1 R1 M1
    | ARun false w1 => exists R1 M1 I1, msteps DPImg.psegs (mkst R2 (zw AddrP.f_ib_in) M2 s6p_rom) (mkst R1 (zw pcb_disp) M1 s6p_rom)
        /\ ib_mframe v M2 M1 /\ IBMEM v (mkB w1 (true, bs) (b_o b)) I1 M1 /\ IBFIX v R1 /\ IBVARS v w1 R1
        /\ getr R1 10 = zw (is_mode (w_s w1))
    | ALeave w1 => exists R1 M1 I1 ra, msteps DPImg.psegs (mkst R2 (zw AddrP.f_ib_in) M2 s6p_rom) (mkst R1 (zw AddrP.f_ib_in) M1 s6p_rom)
        /\ ib_mframe v M2 M1 /\ inc v (mkB w1 (true, bs) (b_o b)) I1 R1 M1 ra
    | ARet _ _ => False
    end ->
    exists R' M' pc', msteps DPImg.psegs (mkst R2 (zw AddrP.f_ib_in) M2 s6p_rom) (mkst R' (zw pc') M' s6p_rom)
      /\ tab_post (lift ZArmsGen.ib_in back_table_am b) M0 R' M' pc'.
  Proof.
    intros b bs wf R2 M0 M2 HL Hbi Hne Hz MF0 P.
    destruct (back_table_am (refill (b_w b) bs)) as [[|] w1 | w1 | rc w1] eqn:E2; [| | | destruct P].
    - destruct P as (R1 & M1 & I1 & MS & MF & CL).
      rewrite (lift_refill back_table_am b bs wf true w1 HL Hbi Hne E2).
      exists R1, M1, pcb_cl. split; [exact MS|]. unfold tab_post; cbv beta iota.
      split; [reflexivity|]. split; [exact (ib_mframe_trans v _ _ _ MF0 MF)|]. exists I1. exact CL.
    - destruct P as (R1 & M1 & I1 & MS & MF & HM1 & HF1 & HV1 & G11).
      rewrite (lift_refill back_table_am b bs wf false w1 HL Hbi Hne E2).
      exists R1, M1, pcb_disp. split; [exact MS|]. unfold tab_post, ib_arm_post; cbv beta iota.
      split; [exact (ib_mframe_trans v _ _ _ MF0 MF)|]. split; [reflexivity|]. split; [exists I1; exact HM1|].
      split; [exact HF1|]. split; [exact HV1 | exact G11].
    - destruct P as (R1 & M1 & I1 & ra & MS & MF & HI).
      rewrite (lift_refill_null back_table_am b bs wf w1 HL Hbi Hne E2).
      destruct (tab_in_null bool (mkB w1 (true, bs) (b_o b)) I1 R1 M1 ra HI eq_refl Hz) as (R' & M' & MS' & POST).
      exists R', M', pcb_leave. split; [exact (msteps_trans DPImg.psegs _ _ _ MS MS')|].
      unfold tab_post; cbv beta iota. unfold ib_arm_post in POST |- *. destruct POST as (MF' & POST).
      split; [exact (ib_mframe_trans v _ _ _ MF0 (ib_mframe_trans v _ _ _ MF MF')) | exact POST].
  Qed.

  (** in() was called: it serves (false, x :: bs') or it answers nothing *)
  Lemma tab_in_cases : forall (b : ibst), snd (ZArmsGen.ib_in (b_i b)) <> [] ->
    exists x bs', b_i b = (false, x :: bs').
  Proof.
    intros b Hn. revert Hn. destruct (b_i b) as [[|] [|x bs']] eqn:Ebi; intros Hn;
      try (exfalso; apply Hn; reflexivity).
    exists x, bs'. reflexivity.
  Qed.

  (** ** TABLE's header *)
  Lemma tab_hdr : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R -> is_mode (w_s (b_w b)) = TABLE ->
    0 <= ir_bits (w_r (b_w b)) < 64 -> 0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) ->
    SA v b -> mapped M (bc_sp v - IB_FRAME - 4096) 4096 ->
    exists R' M' pc', msteps DPImg.psegs (mkst R (zw (pcb_arm TABLE)) M s6p_rom) (mkst R' (zw pc') M' s6p_rom)
      /\ tab_post (lift ZArmsGen.ib_in back_table_am b) M R' M' pc'.
  Proof.
    intros b I0 R M HM HF HV Hm Hb Hh HA Hcs.
    pose proof C as C'.
    destruct C' as [_ Csp _ _ CC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CC as (CC1 & CC2 & CC3).
    pose proof HM as HM'. destruct HM' as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ Mfr _ _ _ _ _ Marr].
    destruct Marr as (Ll & _). destruct Mfr as (_ & F120 & _).
    pose proof HF as (F2 & _).
    pose proof HV as (V18 & V21 & V20 & V27 & V19).
    unfold IB_FRAME in F120.
    pose proof HA as (A1 & _ & _ & _ & _ & _ & _ & _ & A9 & A10 & A11 & _).
    assert (Hbytes : forall bs, b_i b = (false, bs) -> forall j, 0 <= j < zlength bs -> 0 <= nth (Z.to_nat j) bs 0 < 256).
    { intros bs Ebi j Hj. rewrite <- arr_get_of_list_ib by exact Hj. pose proof (A10 j) as P. rewrite Ebi in P. exact P. }
    (* NEEDBITS(14) done: the counts on (T14), and in() in the order loop *)
    assert (AFTER : forall (w3 : iw) (R3 : bvmap 5 word) (M3 : word -> option byte),
              NEEDBITS 14 (b_w b) = ARun tt w3 ->
              msteps DPImg.psegs (mkst R (zw (pcb_arm TABLE)) M s6p_rom) (mkst R3 (zw tab_E) M3 s6p_rom) ->
              ib_mframe v M M3 -> IBMEM v (bset_w b w3) I0 M3 -> IBFIX v R3 -> IBVARS v w3 R3 ->
              getr R3 25 = zw 19 ->
              14 <= ir_bits (w_r w3) < 64 -> 0 <= ir_hold (w_r w3) < 2 ^ ir_bits (w_r w3) ->
              (forall j, 0 <= j < ir_have (w_r w3) -> 0 <= arr_get (ic_input (w_c w3)) (ir_next (w_r w3) + j) < 256) ->
              w_s w3 = w_s (b_w b) ->
              exists R' M' pc', msteps DPImg.psegs (mkst R (zw (pcb_arm TABLE)) M s6p_rom) (mkst R' (zw pc') M' s6p_rom)
                /\ tab_post (lift ZArmsGen.ib_in back_table_am b) M R' M' pc').
    { intros w3 R3 M3 HN MS3 MF3 HM3 HF3 HV3 G25 Hb3 Hh3 Hin3 Es3.
      assert (Hcs3 : mapped M3 (bc_sp v - IB_FRAME - 4096) 4096)
        by (intros y Hy; destruct MF3 as (G3 & _); apply G3, Hcs, Hy).
      pose proof (tab_t14 v C ITABLE (bset_w b w3) I0 R3 M3 HM3 HF3 HV3 G25 Hb3 Hh3 Hin3
                    ltac:(cbn [b_w bset_w]; rewrite Es3; exact Hm) Hcs3) as P.
      cbn [b_w bset_w] in P.
      pose proof (tab_am_after (b_w b) w3 HN) as EA.
      destruct (tab_chk (tab_hw w3)) as [[|] w1 | wl | rc w1] eqn:E1; [| | | contradiction].
      - (* CODELENS' entry *)
        rewrite ?E1 in EA. destruct P as (R1 & M1 & MS1 & MF1 & CL).
        rewrite (lift_run back_table_am b true w1 EA).
        exists R1, M1, pcb_cl. split; [exact (msteps_trans DPImg.psegs _ _ _ MS3 MS1)|].
        unfold tab_post; cbv beta iota. split; [reflexivity|]. split; [exact (ib_mframe_trans v _ _ _ MF3 MF1)|].
        exists I0. exact CL.
      - (* too many length or distance symbols / invalid code lengths set: BAD *)
        rewrite ?E1 in EA. destruct P as (R1 & M1 & MS1 & MF1 & HM1 & HF1 & HV1 & Gb10).
        rewrite (lift_run back_table_am b false w1 EA).
        exists R1, M1, pcb_disp. split; [exact (msteps_trans DPImg.psegs _ _ _ MS3 MS1)|].
        unfold tab_post, ib_arm_post; cbv beta iota. split; [exact (ib_mframe_trans v _ _ _ MF3 MF1)|].
        split; [reflexivity|]. split; [exists I0; exact HM1|]. split; [exact HF1|]. split; [exact HV1 | exact Gb10].
      - (* in() from the order loop *)
        rewrite ?E1 in EA. destruct P as (R1 & M1 & MS1 & MF1 & HL).
        pose proof (oll_inc v _ _ _ _ HL) as HI.
        destruct (list_eq_dec Z.eq_dec (snd (ZArmsGen.ib_in (b_i b))) []) as [Hn|Hn].
        + rewrite (lift_null back_table_am b wl EA Hn), (ib_in_fst_nil (b_i b) Hn).
          destruct (tab_in_null bool (bset_w b wl) I0 R1 M1 tab_OR HI Hn A11) as (R' & M' & MS' & POST).
          exists R', M', pcb_leave.
          split; [exact (msteps_trans DPImg.psegs _ _ _ MS3 (msteps_trans DPImg.psegs _ _ _ MS1 MS'))|].
          unfold tab_post; cbv beta iota. unfold ib_arm_post in POST |- *. destruct POST as (MF' & POST).
          split; [exact (ib_mframe_trans v _ _ _ MF3 (ib_mframe_trans v _ _ _ MF1 MF')) | exact POST].
        + destruct (tab_in_cases b Hn) as (x & bs' & Ebi).
          pose proof A11 as A11'. rewrite Ebi in A11'. cbn [snd] in A11'.
          destruct (tab_rerun_O (b_w b) w3 wl (x :: bs') HN E1 ltac:(lia) ltac:(lia)) as (k & wl' & Erer & X & Bd).
          destruct (tab_chk_leave _ _ E1) as (_ & HL1).
          destruct (ll1_leave_keeps 19 (tab_h0 (tab_hw w3)) wl HL1
                      ltac:(unfold lens7; intros j Hj; change (is_have (w_s (tab_h0 (tab_hw w3)))) with 0 in Hj; lia)
                      ltac:(change (is_lens (w_s (tab_h0 (tab_hw w3)))) with (is_lens (w_s w3)); rewrite Es3; exact Ll)
                      ltac:(change (is_have (w_s (tab_h0 (tab_hw w3)))) with 0; lia)
                      (tab_h0hw_ncode w3) (tab_h0hw_bits w3))
            as (L7 & Ll' & _ & Em).
          assert (Hmwl : is_mode (w_s wl) = TABLE).
          { rewrite Em. change (is_mode (w_s (tab_h0 (tab_hw w3)))) with (is_mode (w_s w3)). rewrite Es3. exact Hm. }
          assert (Hcs1 : mapped M1 (bc_sp v - IB_FRAME - 4096) 4096)
            by (intros y Hy; destruct MF1 as (G1 & _); apply G1, Hcs3, Hy).
          pose proof (tab_res_O v C ITABLE b wl wl' I0 R1 M1 (x :: bs') k HL Ebi ltac:(discriminate) X Bd Hmwl Hcs1
                        L7 Ll' (Hbytes _ Ebi)) as P2.
          rewrite <- Erer in P2.
          assert (P3 : match back_table_am (refill (b_w b) (x :: bs')) with
                       | ARun true w4 => exists R4 M4 I4,
                           msteps DPImg.psegs (mkst R1 (zw AddrP.f_ib_in) M1 s6p_rom) (mkst R4 (zw pcb_cl) M4 s6p_rom)
                           /\ ib_mframe v M1 M4 /\ clr v (mkB w4 (true, x :: bs') (b_o b)) I4 R4 M4
                       | ARun false w4 => exists R4 M4 I4,
                           msteps DPImg.psegs (mkst R1 (zw AddrP.f_ib_in) M1 s6p_rom) (mkst R4 (zw pcb_disp) M4 s6p_rom)
                           /\ ib_mframe v M1 M4 /\ IBMEM v (mkB w4 (true, x :: bs') (b_o b)) I4 M4 /\ IBFIX v R4
                           /\ IBVARS v w4 R4 /\ getr R4 10 = zw (is_mode (w_s w4))
                       | ALeave w4 => exists R4 M4 I4 ra,
                           msteps DPImg.psegs (mkst R1 (zw AddrP.f_ib_in) M1 s6p_rom) (mkst R4 (zw AddrP.f_ib_in) M4 s6p_rom)
                           /\ ib_mframe v M1 M4 /\ inc v (mkB w4 (true, x :: bs') (b_o b)) I4 R4 M4 ra
                       | ARet _ _ => False
                       end).
          { revert P2. destruct (back_table_am (refill (b_w b) (x :: bs'))) as [[|] w4 | w4 | rc w4]; intros P2;
              try exact P2.
            destruct P2 as (R4 & M4 & I4 & MS4 & MF4 & HL4). exists R4, M4, I4, tab_OR.
            split; [exact MS4|]. split; [exact MF4 | exact (oll_inc v _ _ _ _ HL4)]. }
          destruct (tab_served b (x :: bs') wl R1 M M1 EA Ebi ltac:(discriminate) A11'
                      (ib_mframe_trans v _ _ _ MF3 MF1) P3) as (R' & M' & pc' & MS' & POST).
          exists R', M', pc'.
          split; [exact (msteps_trans DPImg.psegs _ _ _ MS3 (msteps_trans DPImg.psegs _ _ _ MS1 MS')) | exact POST]. }
    destruct (Z_le_gt_dec 14 (ir_bits (w_r (b_w b)))) as [B14|B13].
    - (* bits >= 14: straight to the counts *)
      destruct (tab_skip M R (bc_sp v - 240) (bc_CP v) (ir_bits (w_r (b_w b))) F2 V21 ltac:(unfold IB_FRAME in *; lia)
                  ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) ltac:(lia) F120) as (R1 & MS1 & R1_25 & FR1).
      assert (HF1 : IBFIX v R1) by (unfold IBFIX; rewrite !FR1 by reflexivity; exact HF).
      assert (HV1 : IBVARS v (b_w b) R1) by (unfold IBVARS; cbv zeta; rewrite !FR1 by reflexivity; exact HV).
      apply (AFTER (b_w b) R1 M (needbits_k_done 8 14 (b_w b) B14) MS1 (ib_mframe_refl v M)
               ltac:(destruct b; exact HM) HF1 HV1 R1_25 ltac:(lia) Hh A9 eq_refl).
    - (* bits <= 13: NEEDBITS(14) *)
      destruct (tab_head M R (bc_sp v - 240) (bc_CP v) (ir_bits (w_r (b_w b))) F2 V21 ltac:(unfold IB_FRAME in *; lia)
                  ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) ltac:(lia) F120)
        as (R1 & MS1 & R1_10 & R1_25 & FR1).
      assert (HF1 : IBFIX v R1) by (unfold IBFIX; rewrite !FR1 by reflexivity; exact HF).
      assert (HV1 : IBVARS v (b_w b) R1) by (unfold IBVARS; cbv zeta; rewrite !FR1 by reflexivity; exact HV).
      pose proof (tab_need v C 8 b I0 R1 M HM HF1 HV1 R1_10 R1_25 ltac:(lia) Hh A9
                    ltac:(change (Z.of_nat 8) with 8; lia)) as P.
      destruct (NEEDBITS_k 8 14 (b_w b)) as [[] w3 | w2 | rc w3] eqn:EN; [| | contradiction].
      + destruct P as (R3 & M3 & MS3 & MF3 & HM3 & HF3 & HV3 & G25 & Hh3 & Hb3 & Hin3 & Es3 & _ & _).
        exact (AFTER w3 R3 M3 EN (msteps_trans DPImg.psegs _ _ _ MS1 MS3) MF3 HM3 HF3 HV3 G25 ltac:(lia) Hh3 Hin3
                 Es3).
      + destruct P as (R2 & M2 & MS2 & MF2 & HM2 & HF2 & Hz2 & E2 & R2_18 & R2_21 & R2_27 & R2_19 & R2_10 & R2_11 & R2_1
                       & R2_8 & R2_25 & Hb2 & Hh2 & Hbits2).
        pose proof (tab_am_leaveN (b_w b) w2 EN) as EA.
        assert (HI : inc v (bset_w b w2) I0 R2 M2 tab_R).
        { unfold inc. cbn [b_w bset_w]. split; [exact HM2|]. split; [exact HF2|]. split; [exact Hz2|].
          split; [exact R2_27|]. split; [exact R2_19|]. split; [exact R2_10|]. split; [exact R2_11|].
          split; [exact R2_1 | left; reflexivity]. }
        destruct (list_eq_dec Z.eq_dec (snd (ZArmsGen.ib_in (b_i b))) []) as [Hn|Hn].
        * rewrite (lift_null back_table_am b w2 EA Hn), (ib_in_fst_nil (b_i b) Hn).
          destruct (tab_in_null bool (bset_w b w2) I0 R2 M2 tab_R HI Hn A11) as (R' & M' & MS' & POST).
          exists R', M', pcb_leave.
          split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 (msteps_trans DPImg.psegs _ _ _ MS2 MS'))|].
          unfold tab_post; cbv beta iota. unfold ib_arm_post in POST |- *. destruct POST as (MF' & POST).
          split; [exact (ib_mframe_trans v _ _ _ MF2 MF') | exact POST].
        * destruct (tab_in_cases b Hn) as (x & bs' & Ebi).
          pose proof A11 as A11'. rewrite Ebi in A11'. cbn [snd] in A11'.
          assert (Hcs2 : mapped M2 (bc_sp v - IB_FRAME - 4096) 4096)
            by (intros y Hy; destruct MF2 as (G2 & _); apply G2, Hcs, Hy).
          pose proof (tab_res_N v C ITABLE b I0 R2 M2 w2 (x :: bs') Hm ltac:(lia) ltac:(lia) EN E2 HM2 HF2 Hz2 R2_18
                        R2_21 R2_27 R2_19 R2_10 R2_11 R2_1 R2_8 R2_25 Hb2 Hh2 Hbits2 Ebi ltac:(discriminate)
                        (Hbytes _ Ebi) Hcs2) as P2.
          destruct (tab_served b (x :: bs') w2 R2 M M2 EA Ebi ltac:(discriminate) A11' MF2 P2)
            as (R' & M' & pc' & MS' & POST).
          exists R', M', pc'.
          split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 (msteps_trans DPImg.psegs _ _ _ MS2 MS')) | exact POST].
  Qed.
End Hdr.
