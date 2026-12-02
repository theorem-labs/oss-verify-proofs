(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr RunConst Frame MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Open Scope Z_scope.
Unset Lia Cache.
#[local] Abbreviation WZ z := (Z_to_bv 64 z).

Local Ltac count_body_here :=
  lazymatch goal with
  | |- ExecF.evtF _ _ _ (MS _ _ ?pc _ _ _ _) =>
      unify pc (WZ (addr! (AddrAUS.f_target_run + 0x884)))
  end.

Local Lemma count_to_bodySAU {rc : runConstT} (RNG : ExecF.footprint) (V : Z)
    (c : vmc) (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x19 x20 x21 x22
     x23 x24 x26 x28 x29 x30 x31 : word) :
  0 <= V -> V + VSIZE <= 2^64 -> V mod 8 = 0 ->
  VAT psegsAUS m V c -> vmc_wf c -> Mem.mem_inv psegsAUS m ->
  ExecF.rng RNG V VSIZE ->
  ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  1 <= mv_pc c -> mv_pc c + 5 <= mv_frame_end c ->
  let regs := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
      (WZ (V + 192)) x19 x20 x21 x22 x23 x24 (WZ V) x26 (WZ (V + 576))
      x28 x29 x30 x31 in
  let atpc := fun R pc => MS R FR (WZ pc) fc None m (PropExec.seg_rom psegsAUS) in
  ExecF.evtF psegsAUS RNG
    (fun ms => exists a0 a1 a2 a3 a4 a5 a6 a7,
      ms = atpc (regs a0 a1 a2 a3 a4 a5 a6 a7) (addr! (AddrAUS.f_target_run + 0x884)))
    (atpc (regs (WZ (addr! (AddrAUS.f_target_run + 0x770)))
                (WZ AddrAUS.a_target_run_6) (WZ 2) x13 x14 x15 x16 x17)
          (addr! (AddrAUS.f_target_run + 0x770))).
Proof.
  intros VP VB AL VAT0 WF MI VR IR PC ROOM.
  pose proof (wf_pc c WF) as RPC. pose proof (wf_frame_end c WF) as RFE.
  unfold zu64 in RPC, RFE. unfold VSIZE in VB, VR. vat_open VAT0.
  cbv beta zeta. lazymatch goal with |- ExecF.evtF _ _ ?p _ => set (post := p) end.
  do 16 first [count_body_here | progress rewrite USpTac.sx32_small by lia
              | let B := fresh "Br" in brF_f B | let B := fresh "Br" in brF_t B | zstep];
  count_body_here.
  apply ExecF.evtF_done. unfold post. do 8 eexists. reflexivity.
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8 U_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_u8_specA_r2 dsl_u8_specA_r2_proof dsl_u32_specA_r2 dsl_u32_specA_r2_proof.
Import ListNotations.

Local Ltac count_at pc :=
  lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ ?k _ _ _ _) => unify k (WZ pc) end.
Local Ltac count_call pc := do 8 first [count_at pc | zstep]; count_at pc.

Local Ltac count_return :=
  lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ (ret_pc ?r) _ _ _ _) =>
    let k := eval vm_compute in (bv_unsigned r) in
    change r with (WZ k); rewrite (ret_pc_even k) by (vm_compute; intuition congruence)
  end.

Local Lemma count_readersSAU {rc : runConstT} :
  forall (RNG : ExecF.footprint) (sp V lo : Z) (c : vmc) (bs : list byte)
    (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
     x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsAUS m V c -> u8ro psegsAUS m (mv_prog c) bs -> Mem.mem_inv psegsAUS m ->
  U_u8.u8_pre V c bs -> stk psegsAUS m lo sp -> lo + 48 <= sp -> ATOP <= lo ->
  (sp <= V \/ V + VSIZE <= sp - 48) -> mv_prog c + mv_prog_len c <= lo ->
  0 < mv_prog_len c -> shbase_ok psegsAUS m -> shz0 psegsAUS m V VSIZE ->
  shz psegsAUS m (mv_prog c) (mv_prog_len c) -> amem_rng V VSIZE ->
  amem_rng (mv_prog c) (mv_prog_len c) -> AddrAUS.img_hi <= V ->
  ExecF.rng RNG lo (sp - lo) -> ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  ExecF.rng RNG V VSIZE -> ExecF.rng RNG (shadow_of V) (Z.of_nat (nshz V VSIZE)) ->
  ExecF.rng RNG (mv_prog c) (mv_prog_len c) ->
  ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c))) ->
  mv_pc c + 5 <= mv_frame_end c ->
  let regs := fun ra a0 a1 a2 a3 a4 a5 a6 a7 s6 =>
    mkR ra (WZ sp) x3 x4 x5 x6 x7 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19
      x20 x21 s6 x23 x24 (WZ V) x26 x27 x28 x29 x30 x31 in
  let atpc := fun R pc mem => MS R FR (WZ pc) fc None mem (PropExec.seg_rom psegsAUS) in
  let p := mv_pc c in let sel := zbyte_at bs p in
  let want := U_u32.u32_val (set_pc c (p + 1)) bs in
  ExecF.evtF psegsAUS RNG
    (fun ms => exists ra a1 a2 a3 a4 a5 a6 a7 m',
      ms = atpc (regs ra (WZ want) a1 a2 a3 a4 a5 a6 a7 (WZ sel))
                (addr! (AddrAUS.f_target_run + 0x898)) m' /\
      VAT psegsAUS m' V (set_pc c (p + 5)) /\
      munch [(V + 16,V + 24); (sp - 48,sp)] m m' /\ wmono psegsAUS m m' /\
      Mem.mem_inv psegsAUS m' /\ stk psegsAUS m' lo sp /\
      u8ro psegsAUS m' (mv_prog c) bs /\ shbase_ok psegsAUS m' /\
      shz0 psegsAUS m' V VSIZE /\ shz psegsAUS m' (mv_prog c) (mv_prog_len c))
    (atpc (regs x1 x10 x11 x12 x13 x14 x15 x16 x17 x22)
          (addr! (AddrAUS.f_target_run + 0x884)) m).
Proof.
  intros RNG sp V lo c bs m FR fc x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
         x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31
         VAT0 RO MI PRE ST DEP TOP SEP PLO PL SB ZV ZP RV RP VI RS RI FV FVS FP FPS ROOM.
  assert (first_byte : (mv_pc c <? mv_frame_end c) = true) by (apply Z.ltb_lt; lia).
  cbv beta zeta. lazymatch goal with |- ExecF.evtF _ _ ?p _ => set (post := p) end.
  count_call dsl_u8_specA_r2.A_DSL_U8F.
  eapply ExecF.evtF_cut.
  { eapply (dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof RNG sp V c bs lo m FR fc);
      first [assumption | lia]. }
  intros ms1 (r1 & r11 & r12 & r13 & r14 & r15 & m1 & -> & W1 & M1 & MI1 & V1 & RO1 & S1 & B1 & ZV1 & ZP1).
  pose proof (U_u8.u8_pre_next V c bs PRE) as PRE1.
  unfold U_u8.u8_pc in V1, PRE1. rewrite first_byte in V1, PRE1.
  unfold U_u8.u8_val. rewrite first_byte.
  count_return.
  count_call dsl_u32_specA_r2.A_DSL_U32.
  eapply ExecF.evtF_cut.
  { eapply (dsl_u32_specA_r2_proof.dsl_u32_specA_r2_proof dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof RNG sp V (set_pc c (mv_pc c + 1)) bs lo m1 FR fc);
      assumption. }
  intros ms2 (r1' & a1 & a2 & a3 & a4 & a5 & a6 & a7 & m2 & -> & W2 & M2 & MI2 & V2 & RO2 & S2 & B2 & ZV2 & ZP2).
  assert (next : U_u32.u32_pc (set_pc c (mv_pc c + 1)) bs = mv_pc c + 5).
  { unfold U_u32.u32_pc, U_u32.u32_fun, U_u32.obyte. cbn [set_pc mv_frame_end mv_pc].
    repeat lazymatch goal with |- context [(?p <? ?f)] =>
      replace (p <? f) with true by (symmetry; apply Z.ltb_lt; lia);
      cbv beta iota zeta end. cbn [snd]. lia. }
  rewrite next in V2. count_return.
  apply ExecF.evtF_done. unfold post.
  exists r1', a1, a2, a3, a4, a5, a6, a7, m2.
  split; [reflexivity|]. split; [exact V2|]. split.
  { eapply munch_trans; [|exact W2]. eapply munch_weaken; [|exact W1].
    intros x. cbn [outside]. tauto || lia. }
  split; [eapply wmono_trans; eassumption|].
  split; [exact MI2|]. split; [exact S2|]. split; [exact RO2|].
  split; [exact B2|]. split; assumption.
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Cells.
Section CountNote.
Context {rc : runConstT}.
Variables (RNG : ExecF.footprint) (V sp : Z) (gp tp s0 s7 : word)
          (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32).
Let regs := fun (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s6 s8 t3 t4 t5 t6 : word) =>
  mkR ra (WZ sp) gp tp t0 t1 t2 s0 (WZ sp) a0 a1 a2 a3 a4 a5 a6 a7
      (WZ (V + 192)) (WZ 16) s4 (WZ SHB) s6 s7 s8 (WZ V) (WZ 1) (WZ (V + 576)) t3 t4 t5 t6.
Let atpc := fun R pc => MS R FR (WZ pc) fc None m (PropExec.seg_rom psegsAUS).
Variables (r t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s6 s8 t3 t4 t5 t6 : word).

Local Ltac count_stop :=
  lazymatch goal with
  | |- ExecF.evtF _ _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => fail 1 "counter: unresolved conditional"
  | |- ExecF.evtF _ _ _ (MS _ _ ?pc _ _ _ _) =>
    let k := eval vm_compute in (bv_unsigned pc - AddrAUS.f_target_run) in
    let inside := eval vm_compute in ((0x700 <=? k) && (k <=? 0xc00))%bool in
    lazymatch inside with true => fail 1 "counter: blocked at target_run offset" k
                        | _ => fail 1 "counter: outside note path" end
  | |- _ => fail 1 "counter: missing access or range proof"
  end.
Local Ltac count_branch := first [lia | repeat rewrite unsigned_lit_wrap in *; Z.div_mod_to_equations; lia].
Local Ltac count_seek_note :=
  do 24 first [count_at constr:(AddrAUS.f_dsl_vnote) | progress rewrite USpTac.sx32_small by lia
                | let H := fresh in brF_f_by H ltac:(count_branch)
                | let H := fresh in brF_t_by H ltac:(count_branch)
                | zstep | count_stop]; count_at constr:(AddrAUS.f_dsl_vnote).

Local Lemma count_short_noteSAU (c : vmc) :
  0 <= V -> V + VSIZE <= 2^64 -> V mod 8 = 0 -> VAT psegsAUS m V c -> vmc_wf c ->
  Mem.mem_inv psegsAUS m -> ExecF.rng RNG V VSIZE ->
  ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  1 <= mv_pc c <= mv_frame_end c -> mv_frame_end c < mv_pc c + 5 ->
  ExecF.evtF psegsAUS RNG
    (fun ms => exists b2 b3 b4 b5 b6 b7,
       ms = atpc (regs (WZ (addr! (AddrAUS.f_target_run + 0x7d8))) t0 t1 t2
                 (WZ V) (WZ AddrAUS.d_dsl____str__9) b2 b3 b4 b5 b6 b7 s4 s6 s8 t3 t4 t5 t6)
                 AddrAUS.f_dsl_vnote)
    (atpc (regs r t0 t1 t2 (WZ (addr! (AddrAUS.f_target_run + 0x770))) (WZ AddrAUS.a_target_run_6)
                 (WZ 2) a3 a4 a5 a6 a7 s4 s6 s8 t3 t4 t5 t6) (addr! (AddrAUS.f_target_run + 0x770))).
Proof.
  intros VP VB AL VAT0 WF MI VR IR PC SHORT. pose proof (wf_pc c WF) as RPC.
  pose proof (wf_frame_end c WF) as RFE. unfold zu64 in RPC, RFE. unfold VSIZE in VB, VR.
  vat_open VAT0. unfold atpc, regs. lazymatch goal with |- ExecF.evtF _ _ ?p _ => set (post := p) end.
  count_seek_note. apply ExecF.evtF_done. unfold post. do 6 eexists. reflexivity.
Qed.

Local Lemma count_unknown_noteSAU (sel want : Z) :
  3 < sel < 256 -> 0 <= want < 2^32 ->
  ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  ExecF.evtF psegsAUS RNG
    (fun ms => exists b3 b4 b5 b6 b7 q4 q8,
       ms = atpc (regs (WZ (addr! (AddrAUS.f_target_run + 0xb98))) t0 t1 t2
                 (WZ V) (WZ AddrAUS.d_dsl____str__10) (WZ sel) b3 b4 b5 b6 b7 q4 (WZ sel) q8 t3 t4 t5 t6)
                 AddrAUS.f_dsl_vnote)
    (atpc (regs r t0 t1 t2 (WZ want) a1 a2 a3 a4 a5 a6 a7 s4 (WZ sel) s8 t3 t4 t5 t6)
          (addr! (AddrAUS.f_target_run + 0x898))).
Proof.
  intros SEL WANT IR. unfold atpc, regs. lazymatch goal with |- ExecF.evtF _ _ ?p _ => set (post := p) end.
  count_seek_note. apply ExecF.evtF_done. unfold post. do 7 eexists. reflexivity.
Qed.

Local Ltac count_prepare V base EQ :=
  lazymatch goal with |- ExecF.evtF _ _ ?q _ =>
    lazymatch q with context [if ?w =? ?g then _ else _] =>
      let k := lazymatch g with
               | mv_steps _ => constr:(10%Z) | mv_n_ok _ => constr:(11%Z)
               | mv_n_liberr _ => constr:(12%Z) | mv_n_skip _ => constr:(13%Z) end in
      let off := eval vm_compute in (8*k) in
      assert (Shift : Z.shiftr (V+off) 3 = Z.shiftr V 3+k) by
        (change off with (8*k+0); apply dsl_u8_specA_r2_proof.shr3_off; lia);
      assert (ShadowAddress : Z.shiftr V 3+k+SHB = base+k) by (clear - EQ; unfold id in EQ; lia);
      set (post := q)
    end end.
Local Ltac count_tick shift addr :=
  tryif count_at constr:(AddrAUS.f_dsl_vnote) then fail 0 else
    first [rewrite shift | rewrite addr | progress rewrite USpTac.sx32_small by lia
          | let B := fresh in brF_f_by B ltac:(count_branch)
          | let B := fresh in brF_t_by B ltac:(count_branch) | progress zstep].
Local Ltac count_compare post :=
  let q := eval unfold post in post in
  lazymatch q with context [if ?w =? ?g then _ else _] =>
    destruct (w =? g) eqn:CMPb;
    [pose proof (proj1 (Z.eqb_eq w g) CMPb) as CMP | pose proof (proj1 (Z.eqb_neq w g) CMPb) as CMP]
  end.
Local Ltac count_tail post shift addr cmpb cmp :=
  repeat count_tick shift addr; count_at constr:(AddrAUS.f_dsl_vnote);
  apply ExecF.evtF_done; unfold post; do 2 eexists; rewrite ?cmpb; first [reflexivity | rewrite cmp; reflexivity].

Local Lemma count_known_noteSAU (c : vmc) (sel want : Z) :
  0 <= sel <= 3 -> 0 <= want < 2^32 -> 0 <= V -> V + VSIZE <= 2^47 -> V mod 8 = 0 ->
  0 <= sp -> sp + 200 <= 2^64 -> sp mod 8 = 0 ->
  VAT psegsAUS m V c -> vmc_wf c -> Mem.mem_inv psegsAUS m ->
  shz0 psegsAUS m V VSIZE ->
  rw_cells psegsAUS m (sp + 24) [Cells.C8 (WZ (V + 96))] ->
  rw_cells psegsAUS m (sp + 40) [Cells.C8 (WZ (V + 80))] ->
  rw_cells psegsAUS m (sp + 184) [Cells.C8 (WZ (V + 104)); Cells.C8 (WZ (V + 88))] ->
  ExecF.rng RNG V VSIZE -> ExecF.rng RNG sp 200 ->
  ExecF.rng RNG (shadow_of V) (Z.of_nat (nshz V VSIZE)) ->
  ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  let got := if sel =? 0 then mv_steps c else if sel =? 1 then mv_n_ok c
             else if sel =? 2 then mv_n_liberr c else mv_n_skip c in
  let pf := if want =? got then AddrAUS.d_dsl____str__7 else AddrAUS.d_dsl____str__8 in
  ExecF.evtF psegsAUS RNG
    (fun ms => exists b6 b7,
       ms = atpc (regs (WZ (addr! (AddrAUS.f_target_run + 0xb50))) t0 t1 t2
                  (WZ V) (WZ AddrAUS.d_dsl____str__11) (WZ sel) (WZ want) (WZ got) (WZ pf)
                  b6 b7 (WZ want) (WZ sel) (WZ got) t3 t4 t5 t6) AddrAUS.f_dsl_vnote)
    (atpc (regs r t0 t1 t2 (WZ want) a1 a2 a3 a4 a5 a6 a7 s4 (WZ sel) s8 t3 t4 t5 t6)
          (addr! (AddrAUS.f_target_run + 0x898))).
Proof.
  intros SEL WANT VP VB AL SP SB SA VAT0 WF MI ZV S24 S40 S184 VR SR VS IR.
  pose proof (wf_steps c WF) as STEPS. pose proof (wf_n_ok c WF) as OK.
  pose proof (wf_n_liberr c WF) as LIBERR. pose proof (wf_n_skip c WF) as SKIP.
  unfold zu64 in STEPS, OK, LIBERR, SKIP. unfold VSIZE in VB, VR, ZV, VS.
  assert (N81 : nshz V 648 = 81%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
    replace ((V + 648 - 1) / 8 - V / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
  unfold shz0 in ZV. rewrite N81 in ZV, VS. change (Z.of_nat 81) with 81 in VS.
  unfold shadow_of in ZV, VS. set (base := Z.shiftr V 3 + SHB) in *.
  assert (EQ : id (base = Z.shiftr V 3 + SHB)) by reflexivity.
  assert (LO : 0 <= base) by (unfold base, SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (HI : base + 81 <= 2^64) by (unfold base, SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  clearbody base. vat_open VAT0.
  dsl_u8_specA_r2_proof.shz_rd ZV constr:(10%Z). dsl_u8_specA_r2_proof.shz_rd ZV constr:(11%Z).
  dsl_u8_specA_r2_proof.shz_rd ZV constr:(12%Z). dsl_u8_specA_r2_proof.shz_rd ZV constr:(13%Z).
  assert (CASES : sel = 0 \/ sel = 1 \/ sel = 2 \/ sel = 3) by lia.
  unfold atpc, regs. destruct CASES as [E | [E | [E | E]]]; subst sel; cbn [Z.eqb Pos.eqb]; cbv zeta.
  - count_prepare V base EQ.
    repeat count_tick Shift ShadowAddress.
    count_compare post.
    + count_tail post Shift ShadowAddress CMPb CMP.
    + count_tail post Shift ShadowAddress CMPb CMP.
  - count_prepare V base EQ.
    repeat count_tick Shift ShadowAddress.
    count_compare post.
    + count_tail post Shift ShadowAddress CMPb CMP.
    + count_tail post Shift ShadowAddress CMPb CMP.
  - count_prepare V base EQ.
    repeat count_tick Shift ShadowAddress.
    count_compare post.
    + count_tail post Shift ShadowAddress CMPb CMP.
    + count_tail post Shift ShadowAddress CMPb CMP.
  - count_prepare V base EQ.
    repeat count_tick Shift ShadowAddress.
    count_compare post.
    + count_tail post Shift ShadowAddress CMPb CMP.
    + count_tail post Shift ShadowAddress CMPb CMP.
Qed.
End CountNote.

From Stdlib Require Import ZArith NArith List Lia Bool Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Driver.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_Vread32.

Import ListNotations.
Open Scope Z_scope.
Open Scope dmd_scope.

Local Lemma count_operandsSAU {St ptr T H : Type}
    (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St)
    (tgt : DslTargetD St ptr T H) (d : dstate ptr T H) (st : St) :
  d_pc d + 5 <= d_fe d ->
  let pc := d_pc d in
  let b := znth (d_prog d) in
  let sel := b pc in
  let want := (b (pc + 1) + 256 * b (pc + 2)) +
              65536 * (b (pc + 3) + 256 * b (pc + 4)) in
  let after := sd_pc d (pc + 5) in
  vop_checkD get_so set_so tgt 2 d st =
    (if 3 <? sel then
       (DslPrimD.dsl_vnote get_so set_so (dtD_limits tgt)
          (s"expect count sel=" ++ udecZ sel ++ s" unknown FAIL" ++ [10]) ;;;
        ret false) after st
     else
       let got := if sel =? 0 then d_steps d else if sel =? 1 then d_n_ok d
                  else if sel =? 2 then d_n_liberr d else d_n_skip d in
       let ok := want =? got in
       (DslPrimD.dsl_vnote get_so set_so (dtD_limits tgt)
          (s"expect count sel=" ++ udecZ sel ++ s" want=" ++ udecZ want ++
           s" got=" ++ udecZ got ++ s" " ++ pass_fail ok ++ [10]) ;;;
        ret ok) after st).
Proof.
  intro room. cbv zeta.
  assert (avail : (5 <=? Z.to_N (d_fe d - d_pc d))%N = true)
    by (apply N.leb_le; lia).
  assert (first_byte : (d_fe d <=? d_pc d) = false)
    by (apply Z.leb_gt; lia).
  assert (peel : forall (X Y : Type) (r : X * dstate ptr T H)
      (m : DslMonad.MD St ptr T H X) (k : X -> DslMonad.MD St ptr T H Y) q,
      m q st = Monad.mret r st -> bindD m k q st = k (fst r) (snd r) st).
  { intros X Y r m k q E. unfold bindD, Monad.mbind. rewrite E. reflexivity. }
  unfold vop_checkD.
  etransitivity; [eapply peel with (r := (Z.to_N (d_fe d - d_pc d), d)); reflexivity|].
  cbn [fst snd DSL_VOP_DIGEST DSL_VOP_COUNT Z.eqb Pos.eqb].
  rewrite avail. cbv beta iota zeta.
  etransitivity; [eapply peel with (r := (znth (d_prog d) (d_pc d), sd_pc d (d_pc d + 1)))|].
  { unfold dsl_u8, pureD. rewrite first_byte. reflexivity. }
  cbn [fst snd].
  etransitivity; [eapply peel with (r :=
      (digest_word32SAU (d_prog d) (d_pc d + 1),
       sd_pc (sd_pc d (d_pc d + 1)) (d_pc d + 1 + 4)))|].
  { apply digest_read32SAU. change (4 <= d_fe d - (d_pc d + 1)). lia. }
  cbn [fst snd]. replace (d_pc d + 1 + 4) with (d_pc d + 5) by lia.
  etransitivity; [eapply peel with (r := (sd_pc d (d_pc d + 5), sd_pc d (d_pc d + 5))); reflexivity|].
  cbn [fst snd]. unfold digest_word32SAU.
  replace (d_pc d + 1 + 1) with (d_pc d + 2) by lia.
  replace (d_pc d + 1 + 2) with (d_pc d + 3) by lia.
  replace (d_pc d + 1 + 3) with (d_pc d + 4) by lia.
  lazymatch goal with |- context [Driver.le32 [?b0; ?b1; ?b2; ?b3]] =>
    replace (Driver.le32 [b0;b1;b2;b3]) with (b0 + 256*b1 + 65536*(b2 + 256*b3))
      by (change (b0 + 256*b1 + 65536*(b2 + 256*b3) = b0 + b1*256 + b2*65536 + b3*16777216); ring)
  end.
  destruct (3 <? znth (d_prog d) (d_pc d)); reflexivity.
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_fmts Printf_lines Printf_convs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.

Local Definition count_formatSAU (short : bool) (sel : Z) :=
  if short then Printf_fmts.FMT_expect_count_short else
  if 3 <? sel then Printf_fmts.FMT_expect_count_unknown else Printf_fmts.FMT_expect_count.
Local Definition count_argsSAU (short : bool) (sel want got : Z) : list Printf_model.parg :=
  if short then [] else if 3 <? sel then [Printf_model.PA_u sel] else
  [Printf_model.PA_u sel; Printf_model.PA_lu want; Printf_model.PA_lu got;
   Printf_model.PA_s (pass_fail (want =? got))].
Local Definition count_lineSAU (short : bool) (sel want got : Z) :=
  if short then s"expect count short FAIL" ++ [10] else
  if 3 <? sel then s"expect count sel=" ++ udecZ sel ++ s" unknown FAIL" ++ [10] else
  s"expect count sel=" ++ udecZ sel ++ s" want=" ++ udecZ want ++ s" got=" ++ udecZ got ++
  s" " ++ pass_fail (want =? got) ++ [10].

Local Lemma count_renderSAU (short : bool) (sel want got : Z) :
  0 <= sel < 256 -> 0 <= want < 2^32 -> 0 <= got < 2^64 ->
  let fmt := count_formatSAU short sel in let args := count_argsSAU short sel want got in
  let line := count_lineSAU short sel want got in
  Printf_lines.renders fmt args line /\ Printf_model.fp_calls (List.length fmt) fmt args = [] /\
  KitFacts.bytes_ok line /\ 1 <= zlength line <= 239.
Proof.
  intros S W G. cbv zeta. split.
  - unfold count_formatSAU, count_argsSAU, count_lineSAU. destruct short.
    + apply Printf_lines.line_expect_count_short.
    + destruct (3 <? sel). apply Printf_lines.line_expect_count_unknown; lia.
      unfold pass_fail. apply Printf_lines.line_expect_count; lia.
  - split.
    + unfold count_formatSAU, count_argsSAU. destruct short, (3 <? sel); vm_compute; reflexivity.
    + split.
      * unfold count_lineSAU, pass_fail. destruct short, (3 <? sel), (want =? got);
        repeat first [apply KitFacts.bytes_ok_app | apply KitFacts.bytes_ok_s | apply KitFacts.bytes_ok_udecZ
                     | apply KitFacts.bytes_ok_cons; [lia|] | apply KitFacts.bytes_ok_nil].
      * assert (digits : forall z, 0 <= z < 2^64 -> (List.length (udecZ z) <= 20)%nat).
        { intros z R. rewrite Printf_convs.udecZ_dec_digits by exact R.
          pose proof (Printf_convs.udec_len_bound z ltac:(lia)) as B.
          unfold Printf_convs.udec_len, zlength in B. destruct (z =? 0); cbn [List.length]; lia. }
        pose proof (digits sel ltac:(lia)). pose proof (digits want ltac:(lia)). pose proof (digits got G).
        unfold count_lineSAU, pass_fail, zlength. destruct short, (3 <? sel), (want =? got);
          rewrite !length_app; cbn [List.length DslBytes.s]; lia.
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_vop_libA.

Local Lemma count_operand_reprSAU {T H : Type} (hp : option H -> Z -> Prop)
    (pay cfg : Z) (c : vmc) (d : dstate AsanCtrl.aptr T H) :
  vm_rel hp pay cfg d c -> vm_wf d -> d_pc d + 5 <= d_fe d ->
  let p := d_pc d in let bs := d_prog d in let payload := to_bytes bs in
  let sel := znth bs p in
  let want := znth bs (p+1) + 256*znth bs (p+2) +
              65536*(znth bs (p+3) + 256*znth bs (p+4)) in
  USpTac.zbyte_at payload (mv_pc c) = sel /\
  U_u32.u32_val (set_pc c (mv_pc c + 1)) payload = want /\
  (if sel =? 0 then mv_steps c else if sel =? 1 then mv_n_ok c
   else if sel =? 2 then mv_n_liberr c else mv_n_skip c) =
  (if sel =? 0 then d_steps d else if sel =? 1 then d_n_ok d
   else if sel =? 2 then d_n_liberr d else d_n_skip d).
Proof.
  intros REL WF ROOM. cbv zeta.
  destruct REL as (_ & _ & PC & _ & FE & _ & _ & _ & _ & _ & _ & STEPS & OK & LIBERR & SKIP & _).
  pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog _ WF) as BYTES.
  split; [rewrite PC; apply A_vop_libA.zbyte_at_to_bytesSA; [exact BYTES|lia]|]. split.
  - unfold U_u32.u32_val, U_u32.u32_fun, U_u32.obyte.
    cbn [set_pc mv_pc mv_frame_end]. rewrite PC, FE.
    repeat lazymatch goal with |- context [(?p <? ?f)] =>
      replace (p <? f) with true by (symmetry; apply Z.ltb_lt; lia); cbv beta iota zeta end.
    cbn [fst]. rewrite !A_vop_libA.zbyte_at_to_bytesSA by (first [exact BYTES|lia]).
    replace (d_pc d + 1 + 1 + 1 + 1) with (d_pc d + 4) by lia.
    replace (d_pc d + 1 + 1 + 1) with (d_pc d + 3) by lia.
    replace (d_pc d + 1 + 1) with (d_pc d + 2) by lia. ring.
  - rewrite STEPS, OK, LIBERR, SKIP. reflexivity.
Qed.

From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Step Cells RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU SAUSpFrame SAUSpInv.

Local Lemma count_frame_wordsSAU m sp s :
  rw_cells psegsAUS m (sp + SAU_SLOT_OFF) (slotsSAU_cells s) ->
  rw_cells psegsAUS m (sp + 24) [C8 (Z_to_bv 64 (ta_vp96 s))] /\
  rw_cells psegsAUS m (sp + 40) [C8 (Z_to_bv 64 (ta_vp80 s))] /\
  rw_cells psegsAUS m (sp + 184) [C8 (Z_to_bv 64 (ta_vp104 s)); C8 (Z_to_bv 64 (ta_vp88 s))].
Proof.
  intro FRAME.
  let slice i n :=
    let xs := constr:(slotsSAU_cells s) in
    let pre := constr:(firstn i xs) in let target := constr:(firstn n (skipn i xs)) in
    let tail := constr:(skipn n (skipn i xs)) in
    let suffix := constr:((target ++ tail)%list) in
    let H := fresh in pose proof FRAME as H;
    change (rw_cells psegsAUS m (sp + SAU_SLOT_OFF) (pre ++ suffix)) in H;
    apply Startup_kit.rw_cells_app in H; destruct H as [_ H];
    apply Startup_kit.rw_cells_app in H; destruct H as [H _];
    lazymatch goal with |- rw_cells _ _ ?a ?cs =>
      replace a with (sp + SAU_SLOT_OFF + Z.of_nat (cells_size pre)) by
        (let bytes := eval vm_compute in (Z.of_nat (cells_size pre)) in
         first [change (a = sp + 24 + bytes) | change (sp + 24 + bytes = a)]; lia);
      exact H end in
  split; [slice O (S O)|split; [slice constr:(2%nat) (S O)|slice constr:(20%nat) constr:(2%nat)]].
Qed.
Local Lemma count_counter_slotsSAU {rc : runConstT} F K SPE s sv m :
  slots_invSAU F K s -> sprivSAU F SPE s sv m ->
  rw_cells psegsAUS m (ac_sp F + 24) [C8 (Z_to_bv 64 (V_A F + 96))] /\
  rw_cells psegsAUS m (ac_sp F + 40) [C8 (Z_to_bv 64 (V_A F + 80))] /\
  rw_cells psegsAUS m (ac_sp F + 184) [C8 (Z_to_bv 64 (V_A F + 104)); C8 (Z_to_bv 64 (V_A F + 88))].
Proof.
  intros [(C96 & _ & C80 & _ & _ & _ & _ & _ & _ & _ & _ & _ & C104 & C88 & _) _]
         (_ & FRAME & _).
  rewrite <- C96, <- C80, <- C104, <- C88.
  apply count_frame_wordsSAU. exact FRAME.
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA Callee6a ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Stdio_kit StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpPresSAU ArmReadLemA A_minvA ASpKitSAU ASpKitFSAU ASpCloseSAU AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Frame Cells Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_VNoteSite.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_tr_regs SAU_VOP_run_ctx SAU_VOP_checks SAU_VOP_note_budget.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpKitSSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require Import SAU_V_stmts.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_Vkit SAU_Vchk_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpKitTDSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
Import ListNotations. Open Scope dmd_scope. Open Scope Z_scope.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Section CountPublicSAU.
Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepS    : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable zser_def  : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : zt -> Z -> list Z.

Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
Variable hp : option zobj -> Z -> Prop.
Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis HVNOTE : VOP_note_callerSAU librep hp AI.

  #[local] Abbreviation TGT :=
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf zkill_gz
       zser_def zser_inf zser_gz zser_fd).

Local Ltac count_end_return := apply ExecF.evtF_done; do 19 eexists; reflexivity.
Local Ltac count_note_return :=
  unfold SAU_Vchk_lib.chk_backSAU; intros;
  match goal with |- ExecF.evtF _ _ _ (MS _ _ (MState.ret_pc (WZ ?p)) _ _ _ _) =>
    assert (Eret : MState.ret_pc (WZ p) = WZ p) by
      (apply MState.ret_pc_even; vm_compute; first [split; congruence | reflexivity]); rewrite Eret; clear Eret end;
  first [count_end_return | apply SAU_Vkit.trSAU_Rshort; count_end_return
        | eapply SAU_Vkit.trSAU_Rtcl; [lia|lia|count_end_return]].

Local Ltac count_note_args :=
  cbn [SAU_VNoteSite.vnote_argsSAU SAU_VNoteSite.vnote_argSAU];
  repeat first [exact I | split | solve [lia] | solve [rewrite unsigned_lit by lia; first [reflexivity|apply Z.mod_small; lia]]
        | match goal with |- context [if ?cmp then _ else _] => destruct cmp; vm_compute; reflexivity end].

Local Ltac count_note_bind K F SPE R s sv m short sel want got ok dn st Q :=
  let fmt0 := constr:(count_formatSAU short sel) in let args0 := constr:(count_argsSAU short sel want got) in
  let line0 := constr:(count_lineSAU short sel want got) in
  let REND := fresh in let NF := fresh in let BYTE := fresh in let LEN := fresh in
  destruct (count_renderSAU short sel want got ltac:(lia) ltac:(lia) ltac:(lia)) as (REND & NF & BYTE & LEN);
  apply ExecF.evtF_done;
  lazymatch goal with |- ?rest ?msn => change (ImplA.implMDA R (bindD (DslPrimD.dsl_vnote psa_so set_so_psa DslZlib.Lz line0) (fun _ => DslMonad.retD ok) dn) st Q msn) end;
  eapply ASpKitTDSAU.implMDA_bindDA with (Q1 := fun r st' R' ms' => dconstSAU K (snd r) /\
    SAU_Vchk_lib.chk_midSAU librep hp AI F SPE R s sv m (ok, snd r) st' R' ms');
  [ eapply SAU_Vchk_lib.chk_note_to_midSAU with (fmt:=fmt0) (args:=args0) (line:=line0);
    first [eassumption | apply presFA_refl | count_note_return | solve [cbv zeta; try unfold dn; dvcbnA; lia]
          | solve [cbv [count_formatSAU count_argsSAU]; repeat match goal with H : (?a <? ?b) = _ |- context [?a <? ?b] => rewrite H end;
                   first [reflexivity | count_note_args; solve [auto]]]]
  | intros [] d3 st3 R3 ms3 [D3 KEEP]; apply ImplAKit.implMDA_ret; apply ExecF.evtF_done; split; assumption ].

Local Lemma img_hi_pos_V2 : 0 < AddrAUS.img_hi.
Proof. apply Z.ltb_lt; vm_compute; reflexivity. Qed.

Local Lemma arm_stack_nonneg_V2 : 0 <= ARM_STACK_A.
Proof. unfold ARM_STACK_A; lia. Qed.

Theorem V_count_proofSAU :
  SAU_V_stmts.V_check_stmtSAU RESV zstepS zkill_def zkill_inf zkill_gz
    zser_def zser_inf zser_gz zser_fd librep hp AI 2.
Proof.
  intros F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
    x20 x22 x24 x28 x29 x30 x31 FR fc SP FP [c MC] SPR SLOTS DC DI [FAIL [OUT CHK]] FRM PC SUB E10 E11 E12.
  subst x10 x11 x12.
  pose proof MC as M0. apply MemInvAc_iff in M0. destruct M0 as (LA & LBL & err & MO).
  pose proof MO as (_ & _ & WF & _). pose proof (vw_cur _ WF) as CUR.
  pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & STK & _).
  destruct (SAU_Vkit.vop_ctx_ofSAU librep hp AI F K SPE RNG d st m c SP FP MC ltac:(lia)) as (CTX & REL & _).
  destruct CTX as (VI & VB & VA & VAT0 & WFC & MI & VR & RO & BLEN & CFE & FEP & PSZ & PAM & PR & PSR & AP & SAP & ZV & VSR & VSEP & SB0 & PP & PB & SR).
  pose proof REL as (_ & _ & EPC & _ & EFE & _). pose proof FP as (_ & _ & IR & _).
  close_ctxSAU F K SPE SP.
  assert (VP : 0 <= V_A F) by (unfold V_A, SAU_V_OFF; lia).
  set (Qmid := fun (r : bool * DS) st' R' ms' => dconstSAU K (snd r) /\
                       SAU_Vchk_lib.chk_midSAU librep hp AI F SPE RNG s sv m r st' R' ms').
  eapply (ASpKitTDSAU.implMDA_bindDA RNG _ _ d st Qmid).
  2:{ intros b d3 st3 R3 ms3 [DC3 M3]. eapply SAU_Vchk_lib.chk_finishSAU; eassumption. }
  unfold ImplA.implMDA at 1. apply SysStepF.implF_from_evtF.
  destruct (Z.lt_ge_cases (d_fe d) (d_pc d + 5)) as [SHORT|ROOM].
  - eapply ExecF.evtF_cut.
    { eapply count_short_noteSAU with (c:=c); first [assumption|lia]. }
    intros ms (b2 & b3 & b4 & b5 & b6 & b7 & ->).
    assert (Hshort : (5 <=? Z.to_N (d_fe d - d_pc d))%N = false) by (apply N.leb_gt; lia).
    assert (MODEL : vop_checkD psa_so set_so_psa TGT 2 d st =
      bindD (DslPrimD.dsl_vnote psa_so set_so_psa DslZlib.Lz (count_lineSAU true 0 0 0)) (fun _ => DslMonad.retD false) d st).
    { assert (AV : forall k : N -> DslMonad.MD PStateA aptrA zt zobj bool,
          bindD DslPrimD.fr_avail k d st = k (Z.to_N (d_fe d - d_pc d)) d st) by reflexivity.
      unfold vop_checkD. rewrite AV. cbn [DSL_VOP_DIGEST DSL_VOP_COUNT Z.eqb Pos.eqb]. rewrite Hshort. reflexivity. }
    rewrite MODEL. count_note_bind K F SPE RNG s sv m true constr:(0) constr:(0) constr:(0) false d st Qmid.
  - assert (PRE : U_u8.u8_pre (V_A F) c (to_bytes (d_prog d))) by (unfold U_u8.u8_pre; repeat first [assumption | split]; exact (Z.lt_le_trans _ _ _ img_hi_pos_V2 VI)).
    assert (ZP : shz psegsAUS m (mv_prog c) (mv_prog_len c)) by (eapply shz0_shz; [lia|lia|exact PSZ]).
    eapply ExecF.evtF_cut.
    { eapply count_to_bodySAU with (c:=c); first [assumption|lia]. }
    intros ms (a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & ->).
    eapply ExecF.evtF_cut.
    { eapply count_readersSAU with (lo:=ac_lo F) (c:=c) (bs:=to_bytes (d_prog d));
        first [assumption | change VSIZE with SAU_V_SIZE; assumption | lia | unfold ARM_STACK_A in ALS; lia
              | right; change VSIZE with SAU_V_SIZE; unfold ARM_STACK_A in ALS; lia]. }
    intros ms (ra & b1 & b2 & b3 & b4 & b5 & b6 & b7 & mn & MREG & VATn & MU & WM & MIn & STn & ROn & SBn & ZVn & ZPn).
    destruct (count_operand_reprSAU hp _ _ c d REL WF ROOM) as (SEL & WANT & CNT).
    set (sel := znth (d_prog d) (d_pc d)) in *.
    set (want := znth (d_prog d) (d_pc d+1) + 256*znth (d_prog d) (d_pc d+2) +
      65536*(znth (d_prog d) (d_pc d+3) + 256*znth (d_prog d) (d_pc d+4))) in *.
    set (got := if sel =? 0 then d_steps d else if sel =? 1 then d_n_ok d else if sel =? 2 then d_n_liberr d else d_n_skip d) in *.
    cbv beta zeta in MREG. rewrite SEL, WANT in MREG. subst ms.
    assert (BYTE : forall i, 0 <= i -> 0 <= znth (d_prog d) i < 256).
    { intros i B. rewrite <- A_vop_libA.zbyte_at_to_bytesSA by (first [exact (vw_prog _ WF)|exact B]). apply USpTac.zbyte_at_range. }
    assert (SELr : 0 <= sel < 256) by (subst sel; apply BYTE; lia).
    assert (WANTr : 0 <= want < 2^32).
    { subst want. pose proof (BYTE (d_pc d+1) ltac:(lia)). pose proof (BYTE (d_pc d+2) ltac:(lia)). pose proof (BYTE (d_pc d+3) ltac:(lia)). pose proof (BYTE (d_pc d+4) ltac:(lia)). lia. }
    assert (GOTr : 0 <= got < 2^64).
    { pose proof (vw_step_max _ WF). pose proof (vw_budget _ WF). pose proof (vw_steps _ WF).
      pose proof (vw_n_ok _ WF). pose proof (vw_n_liberr _ WF). pose proof (vw_n_skip _ WF).
      unfold got; repeat match goal with |- context [if ?b then _ else _] => destruct b end; lia. }
    assert (WIN : win_vs F (ac_sp F - 48) [(V_A F + 16, V_A F + 24);(ac_sp F - 48,ac_sp F)]).
    { unfold win_vs. constructor; [left; cbn; unfold SAU_V_SIZE; lia|constructor; [right; cbn; lia|constructor]]. }
    rewrite EPC in VATn.
    destruct (SAU_Vkit.minv_advanceSAU librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d st m mn s sv c
      (d_pc d + 5) _ (ac_sp F - 48) SP SPR DC MC ltac:(lia) VATn MU WM WIN ltac:(unfold ARM_STACK_A in ALS; lia) ltac:(lia) MIn STn)
      as ([cn MCn] & SPRn & PRES & DCn & WFn).
    set (after := sd_pc d (d_pc d+5)) in *.
    assert (MODEL : vop_checkD psa_so set_so_psa TGT 2 d st =
       bindD (DslPrimD.dsl_vnote psa_so set_so_psa DslZlib.Lz (count_lineSAU false sel want got))
         (fun _ => DslMonad.retD (if 3 <? sel then false else want =? got)) after st).
    { rewrite (count_operandsSAU psa_so set_so_psa TGT d st ROOM). cbv zeta. fold sel want got after.
      unfold count_lineSAU. destruct (3 <? sel); reflexivity. }
    rewrite MODEL. destruct (3 <? sel) eqn:UNK.
    + eapply ExecF.evtF_cut.
      { eapply count_unknown_noteSAU; first [exact IR | assumption | apply Z.ltb_lt in UNK; lia]. }
      intros ms (n3 & n4 & n5 & n6 & n7 & n20 & n24 & ->).
      count_note_bind K F SPE RNG s sv m false sel want got false after st Qmid.
    + pose proof (count_counter_slotsSAU F K SPE s sv mn SLOTS SPRn) as (S24 & S40 & S184).
      pose proof (frame_ctxSAU F K SPE RNG SP FP) as (_ & _ & UPPER).
      assert (FRNG : ExecF.rng RNG (ac_sp F) 200) by (eapply ExecF.rng_sub; [exact UPPER|lia|lia]).
      assert (A8 : ac_sp F mod 8 = 0) by (clear - Q1; Z.div_mod_to_equations; lia).
      assert (WFN : vmc_wf (set_pc c (d_pc d+5))).
      { pose proof (wf_frame_end c WFC) as FF. destruct WFC; constructor; dvcbnA; try assumption; unfold zu64 in *; lia. }
      eapply ExecF.evtF_cut.
      { assert (SPLO : 0 <= ac_sp F) by (pose proof arm_stack_nonneg_V2; lia).
        eapply count_known_noteSAU with (c:=set_pc c (d_pc d+5));
          first [assumption | solve [change VSIZE with SAU_V_SIZE; lia] | solve [lia]
                | apply Z.ltb_ge in UNK; lia]. }
      intros ms (n6 & n7 & FIN). cbn [set_pc mv_steps mv_n_ok mv_n_liberr mv_n_skip] in FIN.
      rewrite CNT in FIN. subst ms.
      count_note_bind K F SPE RNG s sv m false sel want got constr:(want =? got) after st Qmid.
Qed.
End CountPublicSAU.
