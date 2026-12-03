(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslRunD.
Import ListNotations.
Open Scope Z_scope.
Open Scope dmd_scope.

Section Slot.
Context {St ptr T H : Type}.
Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
Variable tgt : DslTargetD St ptr T H.

Local Lemma slot_operandsSAU (d : dstate ptr T H) (st : St) :
  d_pc d + 2 <= d_fe d ->
  let slot := znth (d_prog d) (d_pc d) in
  let want := znth (d_prog d) (d_pc d + 1) in
  let got := h_kind (nthN (Z.to_N slot) (d_h d) h_empty) in
  let ok := m32 got =? want in
  let finish := fun (line : list Z) (pass : bool) =>
    (dsl_vnote get_so set_so (dtD_limits tgt) line ;;; ret pass)
      (sd_pc d (d_pc d + 2)) st in
  vop_checkD get_so set_so tgt 5 d st =
  if Z.of_N (DSL_HANDLES (dtD_limits tgt)) <=? slot then
    finish (s"expect slot slot=" ++ udecZ slot ++ s" range FAIL" ++ [10]) false
  else
    finish (s"expect slot slot=" ++ udecZ slot ++ s" want=" ++ udecZ want ++
            s" got=" ++ sdecZ got ++ s" " ++ pass_fail ok ++ [10]) ok.
Proof.
  intro Room.
  assert (Read : forall (x : dstate ptr T H) (k : Z -> MD St ptr T H bool),
    d_pc x < d_fe x -> bindD dsl_u8 k x st =
      k (znth (d_prog x) (d_pc x)) (sd_pc x (d_pc x + 1)) st).
  { intros x k X. unfold bindD, dsl_u8, pureD.
    rewrite (proj2 (Z.leb_gt _ _) X). reflexivity. }
  unfold vop_checkD.
  lazymatch goal with
  | |- bindD fr_avail ?k d st = ?rhs =>
      change (k (Z.to_N (d_fe d - d_pc d)) d st = rhs)
  end.
  cbv beta iota zeta delta [DSL_VOP_DIGEST DSL_VOP_COUNT DSL_VOP_LAST
                             DSL_VOP_LIVE DSL_VOP_SLOT Z.eqb Pos.eqb].
  assert (Avail : (2 <=? Z.to_N (d_fe d - d_pc d))%N = true)
    by (apply N.leb_le; lia).
  rewrite Avail. cbn [negb].
  rewrite Read by lia. cbv beta.
  rewrite Read by (change (d_pc d + 1 < d_fe d); lia). cbv beta.
  replace (d_pc (sd_pc d (d_pc d + 1)) + 1) with (d_pc d + 2)
    by (change (d_pc d + 2 = d_pc d + 1 + 1); lia).
  destruct (Z.of_N (DSL_HANDLES (dtD_limits tgt)) <=?
            znth (d_prog d) (d_pc d)); reflexivity.
Qed.
End Slot.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmRepA KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_lines Printf_model Printf_fmts.

Local Lemma slot_kind_matchSAU {T H : Type} (hp : option H -> Z -> Prop)
    (d : dstate AsanCtrl.aptr T H) c slot kd p n want :
  VmRepA.hs_rel hp (d_h d) (VmCells.mv_h c) -> VmRepA.vm_wf d -> 0 <= slot < 16 ->
  nth_error (VmCells.mv_h c) (Z.to_nat slot) = Some (kd,p,n) ->
  let e := nthN (Z.to_N slot) (d_h d) h_empty in
  h_kind e = kd /\ 0 <= kd <= 64 /\ kind_matches_u (h_kind e) want = (kd =? want).
Proof.
  intros HR WF SLOT NTH. cbv zeta.
  pose proof (VmRepA.vw_h_len _ WF) as HL.
  assert (INR : (Z.to_nat slot < List.length (d_h d))%nat) by lia.
  pose proof (VmRepA.hs_rel_nth hp _ _ (Z.to_nat slot) h_empty (0,0,0) HR INR) as RE.
  rewrite (nth_error_nth _ _ (0,0,0) NTH) in RE. destruct RE as [EK _].
  assert (Member : In (nth (Z.to_nat slot) (d_h d) h_empty) (d_h d)) by (apply nth_In; exact INR).
  pose proof (proj1 (Forall_forall _ _) (VmRepA.vw_h _ WF) _ Member) as [HK _].
  rewrite KitFacts.nthN_nth. replace (N.to_nat (Z.to_N slot)) with (Z.to_nat slot) by lia.
  rewrite <- EK. unfold kind_matches_u. rewrite m32_mod.
  change two32 with (2^32). rewrite Z.mod_small by lia. auto; lia.
Qed.

Local Definition slot_fmtSAU (short : bool) (slot : Z) :=
  if short then Printf_fmts.FMT_expect_slot_short else
  if 16 <=? slot then Printf_fmts.FMT_expect_slot_range else Printf_fmts.FMT_expect_slot.
Local Definition slot_argsSAU (short : bool) (slot want got : Z) :=
  if short then [] else if 16 <=? slot then [Printf_model.PA_u slot] else
  [Printf_model.PA_u slot; Printf_model.PA_u want; Printf_model.PA_i got;
   Printf_model.PA_s (pass_fail (got =? want))].
Local Definition slot_lineSAU (short : bool) (slot want got : Z) :=
  if short then s"expect slot short FAIL" ++ [10] else
  if 16 <=? slot then s"expect slot slot=" ++ udecZ slot ++ s" range FAIL" ++ [10] else
  s"expect slot slot=" ++ udecZ slot ++ s" want=" ++ udecZ want ++
    s" got=" ++ sdecZ got ++ s" " ++ pass_fail (got =? want) ++ [10].

Local Ltac slot_bytes := repeat first [apply KitFacts.bytes_ok_app | apply KitFacts.bytes_ok_s
  | apply KitFacts.bytes_ok_udecZ | apply KitFacts.bytes_ok_sdecZ
  | apply KitFacts.bytes_ok_cons; [lia|] | apply KitFacts.bytes_ok_nil].

Local Lemma slot_renderSAU (short : bool) (slot want got : Z) :
  0 <= slot < 256 -> 0 <= want < 256 -> 0 <= got <= 64 ->
  let fmt := slot_fmtSAU short slot in let args := slot_argsSAU short slot want got in
  let line := slot_lineSAU short slot want got in
  Printf_lines.renders fmt args line /\ Printf_model.fp_calls (List.length fmt) fmt args = [] /\
  KitFacts.bytes_ok line /\ 1 <= zlength line <= 239.
Proof.
  intros SLOT WANT GOT. cbv zeta.
  assert (digits : forall fuel v, (List.length (udigits_aux v fuel) <= fuel)%nat).
  { induction fuel; intro v; cbn [udigits_aux List.length]; [lia|].
    destruct (v =? 0); cbn [List.length]; [lia|]. rewrite length_app.
    specialize (IHfuel (v / 10)). cbn [List.length]. lia. }
  assert (decimal : forall v, (List.length (udecZ v) <= 24)%nat).
  { intro v. unfold udecZ. destruct (v =? 0); [cbn; lia | apply digits]. }
  pose proof (decimal slot). pose proof (decimal want). pose proof (decimal got).
  unfold slot_fmtSAU, slot_argsSAU, slot_lineSAU.
  destruct short; [|destruct (16 <=? slot)]; split.
  - apply Printf_lines.line_expect_slot_short.
  - split; [reflexivity|]. split; [slot_bytes|vm_compute; intuition congruence].
  - apply Printf_lines.line_expect_slot_range; lia.
  - split; [reflexivity|]. split; [slot_bytes|unfold zlength; rewrite !length_app; cbn [List.length s]; lia].
  - unfold pass_fail. apply Printf_lines.line_expect_slot; lia.
  - unfold pass_fail. destruct (got =? want);
      (split; [reflexivity|]; split;
        [slot_bytes|unfold sdecZ; rewrite (proj2 (Z.ltb_ge _ _) (proj1 GOT));
         unfold zlength; rewrite !length_app; cbn [List.length s]; lia]).
Qed.

Local Lemma slot_lookup_boundsSAU {T H} (d : dstate AsanCtrl.aptr T H) :
  VmRepA.vm_wf d -> forall i,
    0 <= znth (d_prog d) i < 256 /\ 0 <= h_kind (nthN (Z.to_N i) (d_h d) h_empty) <= 64.
Proof.
  intros WF i. split.
  - unfold znth. destruct (i <? 0); [lia|].
    destruct (Compare_dec.lt_dec (Z.to_nat i) (List.length (d_prog d))) as [I|I].
    + eapply (proj1 (Forall_forall _ _) (VmRepA.vw_prog _ WF)); apply nth_In; exact I.
    + rewrite nth_overflow by lia. lia.
  - rewrite KitFacts.nthN_nth.
    destruct (Compare_dec.lt_dec (N.to_nat (Z.to_N i)) (List.length (d_h d))) as [I|I].
    + assert (IN : In (nth (N.to_nat (Z.to_N i)) (d_h d) h_empty) (d_h d)) by (apply nth_In; exact I).
      exact (proj1 (proj1 (Forall_forall _ _) (VmRepA.vw_h _ WF) _ IN)).
    + rewrite nth_overflow by lia. cbn [h_kind h_empty]. lia.
Qed.

Local Lemma slot_check_noteSAU {St T H} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St)
    (tgt : DslTargetD St AsanCtrl.aptr T H) (d : dstate AsanCtrl.aptr T H) (st : St) :
  DSL_HANDLES (dtD_limits tgt) = 16%N -> VmRepA.vm_wf d ->
  let short := d_fe d <? d_pc d + 2 in
  let slot := znth (d_prog d) (d_pc d) in let want := znth (d_prog d) (d_pc d + 1) in
  let got := h_kind (nthN (Z.to_N slot) (d_h d) h_empty) in
  let ok := if short then false else if 16 <=? slot then false else got =? want in
  vop_checkD get_so set_so tgt 5 d st =
    (dsl_vnote get_so set_so (dtD_limits tgt) (slot_lineSAU short slot want got) ;;; ret ok)
      (if short then d else sd_pc d (d_pc d + 2)) st.
Proof.
  intros LIMIT WF. cbv zeta. destruct (d_fe d <? d_pc d + 2) eqn:S; cbv iota.
  - apply Z.ltb_lt in S. unfold vop_checkD.
    lazymatch goal with |- bindD fr_avail ?k d st = ?rhs =>
      change (k (Z.to_N (d_fe d - d_pc d)) d st = rhs) end.
    cbv beta iota zeta delta [DSL_VOP_DIGEST DSL_VOP_COUNT DSL_VOP_LAST DSL_VOP_LIVE DSL_VOP_SLOT Z.eqb Pos.eqb].
    assert (A : (2 <=? Z.to_N (d_fe d - d_pc d))%N = false) by (apply N.leb_gt; lia).
    rewrite A. reflexivity.
  - apply Z.ltb_ge in S. rewrite (slot_operandsSAU get_so set_so tgt d st S).
    rewrite LIMIT. change (Z.of_N 16) with 16. unfold slot_lineSAU.
    pose proof (proj2 (slot_lookup_boundsSAU d WF (znth (d_prog d) (d_pc d)))) as B.
    rewrite m32_mod. change two32 with (2^32). rewrite Z.mod_small by lia.
    destruct (16 <=? znth (d_prog d) (d_pc d)); reflexivity.
Qed.

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame MState FP AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require PropExec Mem Step Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg RTlsA ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_u8_specA_r2 dsl_u8_specA_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.
#[local] Abbreviation WZ z := (Z_to_bv 64 z).

Local Ltac slot_return_even :=
  lazymatch goal with
  | |- ExecF.evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k)) _ _ _ _) =>
      rewrite (ret_pc_even k) by (vm_compute; intuition congruence)
  | |- ExecF.evtF _ _ _ (MS _ _ (ret_pc ?r) _ _ _ _) =>
      let k := eval vm_compute in (bv_unsigned r) in change r with (WZ k);
      rewrite (ret_pc_even k) by (vm_compute; intuition congruence)
  end.

Local Ltac slot_seek_read :=
  lazymatch goal with
    | |- ExecF.evtF _ _ _ (MS _ _ ?pc _ _ _ _) =>
        unify pc (WZ dsl_u8_specA_r2.A_DSL_U8F)
    end.

Local Ltac slot_to_read :=
  do 40 first [slot_seek_read | progress rewrite USpTac.sx32_small by lia
              | let B := fresh "Br" in brF_f B | let B := fresh "Br" in brF_t B | zstep];
  slot_seek_read.

Local Ltac slot_call RNG sp V c payload lo m FR fc :=
  eapply (dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof RNG sp V c payload lo m FR fc);
  first [assumption | lia].

Section SlotWalk.
Context {rc : runConstT}.
Local Lemma slot_walk_readsSAU :
  exists off saved : Z,
  0x7dc <= off <= 0x7fc /\ (saved = 20 \/ saved = 22 \/ saved = 24) /\
  forall (V sp lo gp SPE fraddr : Z) (RNG : ExecF.footprint) (c : vmc)
    (payload : list byte) (m : word -> option byte)
    (x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word)
    (FR : bvmap 5 word) (fc : bv 32),
    VAT psegsAUS m V c -> Arr.u8ro psegsAUS m (mv_prog c) payload ->
    Mem.mem_inv psegsAUS m -> U_u8.u8_pre V c payload -> Frame.stk psegsAUS m lo sp ->
    lo + 16 <= sp -> ATOP <= lo -> (sp <= V \/ V + VSIZE <= sp - 16) ->
    mv_prog c + mv_prog_len c <= lo -> shbase_ok psegsAUS m ->
    shz0 psegsAUS m V VSIZE -> shz psegsAUS m (mv_prog c) (mv_prog_len c) ->
    amem_rng V VSIZE -> amem_rng (mv_prog c) (mv_prog_len c) -> AddrAUS.img_hi <= V ->
    ExecF.rng RNG lo (sp - lo) -> ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    ExecF.rng RNG V VSIZE -> ExecF.rng RNG (shadow_of V) (Z.of_nat (nshz V VSIZE)) ->
    ExecF.rng RNG (mv_prog c) (mv_prog_len c) ->
    ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c))) ->
    1 <= mv_pc c -> mv_pc c + 2 <= mv_frame_end c ->
    let lr := fun a1 a5 a6 a7 a10 a11 a12 a13 a14 a15 a16 a17 a20 a22 a24 a28 a29 a30 a31 =>
      mkR a1 (WZ sp) (WZ gp) (WZ RATP_A) a5 a6 a7 (WZ SPE) (WZ sp) a10 a11 a12 a13 a14 a15 a16 a17
        (WZ (V + 192)) (WZ 16) a20 (WZ SHB) a22 (WZ (shadow_of fraddr)) a24 (WZ V) (WZ 1) (WZ (V + 576)) a28 a29 a30 a31 in
    let atpc := fun r pc mem' => MS r FR pc fc None mem' (PropExec.seg_rom psegsAUS) in
    let slot := zbyte_at payload (mv_pc c) in
    let want := zbyte_at payload (mv_pc c + 1) in
    ExecF.evtF psegsAUS RNG
      (fun ms => exists (mn : word -> option byte)
        (a1 a5 a6 a7 a11 a12 a13 a14 a15 a16 a17 a20 a22 a24 a28 a29 a30 a31 : word),
        ms = atpc (lr a1 a5 a6 a7 (WZ want) a11 a12 a13 a14 a15 a16 a17 a20 a22 a24 a28 a29 a30 a31)
                  (WZ (AddrAUS.f_target_run + off)) mn /\
        (if saved =? 20 then a20 else if saved =? 22 then a22 else a24) = WZ slot /\
        VAT psegsAUS mn V (set_pc c (mv_pc c + 2)) /\
        Frame.munch [(V + 16,V + 24);(sp - 16,sp)] m mn /\
        Frame.wmono psegsAUS m mn /\ Mem.mem_inv psegsAUS mn /\
        Arr.u8ro psegsAUS mn (mv_prog c) payload /\ Frame.stk psegsAUS mn lo sp /\
        shbase_ok psegsAUS mn /\ shz0 psegsAUS mn V VSIZE)
      (atpc (lr x1 x5 x6 x7 (WZ (addr! (AddrAUS.f_target_run + 0x710))) (WZ AddrAUS.a_target_run_6) (WZ 5)
                x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
            (WZ (addr! (AddrAUS.f_target_run + 0x710))) m).
Proof.
  eexists; eexists. split; [shelve|]. split; [shelve|].
  intros V sp lo gp SPE fraddr RNG c payload m x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24
    x28 x29 x30 x31 FR fc VAT0 RO MI PRE STK GAP TOP SEP PB SB VSZ PSH VA PA VI SR IR VR VSR PR PSR PC ROOM.
  pose proof PRE as (WF & ALN & POS & VB & LEN & CUR & FE & PP & APART).
  pose proof (wf_pc c WF) as RPC. pose proof (wf_frame_end c WF) as RFE.
  unfold zu64 in RPC, RFE.
  assert (PL : 0 < mv_prog_len c) by lia.
  assert (READ1 : (mv_pc c <? mv_frame_end c) = true) by (apply Z.ltb_lt; lia).
  assert (READ2 : (mv_pc c + 1 <? mv_frame_end c) = true) by (apply Z.ltb_lt; lia).
  pose proof (U_u8.u8_pre_next _ _ _ PRE) as PRE1.
  unfold U_u8.u8_pc in PRE1. rewrite READ1 in PRE1.
  pose proof VAT0 as RAW. vat_open RAW.
  cbv beta zeta. unfold VSIZE in VB, VR.
  lazymatch goal with |- ExecF.evtF _ _ ?q _ => set (Post := q) end.
  slot_to_read. eapply ExecF.evtF_cut.
  - slot_call RNG sp V c payload lo m FR fc.
  - intros ms1 (y1 & y11 & y12 & y13 & y14 & y15 & m1 & -> & MU1 & WM1 & MI1 & VAT1 & RO1 & ST1 & SB1 & VS1 & PS1).
    unfold U_u8.u8_val. rewrite READ1.
    unfold U_u8.u8_pc in VAT1. rewrite READ1 in VAT1.
    pose proof VAT1 as RAW1. vat_open RAW1.
    pose proof (zbyte_at_range payload (mv_pc c)) as SLOT_RANGE.
    slot_return_even.
    slot_to_read. eapply ExecF.evtF_cut.
    + slot_call RNG sp V (set_pc c (mv_pc c + 1)) payload lo m1 FR fc.
    + intros ms2 (z1 & z11 & z12 & z13 & z14 & z15 & m2 & -> & MU2 & WM2 & MI2 & VAT2 & RO2 & ST2 & SB2 & SZ2 & _).
      unfold U_u8.u8_val. cbn [set_pc mv_pc mv_frame_end]. rewrite READ2.
      unfold U_u8.u8_pc in VAT2. cbn [set_pc mv_pc mv_frame_end] in VAT2.
      rewrite READ2 in VAT2. replace (mv_pc c + 1 + 1) with (mv_pc c + 2) in VAT2 by lia.
      slot_return_even.
      lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ (Z_to_bv 64 ?k) _ _ _ _) =>
        let off := eval vm_compute in (k - AddrAUS.f_target_run) in
        apply ExecF.evtF_done; unfold Post; cbv beta; exists m2; do 18 eexists;
        split; [lazymatch goal with |- _ = MS _ _ (WZ (AddrAUS.f_target_run + ?o)) _ _ _ _ => unify o off end;
                reflexivity|]
      end.
      split; [lazymatch goal with |- (if ?j =? 20 then _ else _) = _ =>
                 first [unify j 20; reflexivity | unify j 22; reflexivity | unify j 24; reflexivity] end|].
      split; [exact VAT2|]. split; [eapply Frame.munch_trans; eassumption|].
      split; [eapply Frame.wmono_trans; eassumption|]. repeat first [assumption | split].
  Unshelve. all: lia.
Defined.
Local Definition slot_regs (V sp gp SPE fraddr : Z)
    (a1 a5 a6 a7 a10 a11 a12 a13 a14 a15 a16 a17 a20 a22 a24 a28 a29 a30 a31 : word) :=
  mkR a1 (WZ sp) (WZ gp) (WZ RATP_A) a5 a6 a7 (WZ SPE) (WZ sp) a10 a11 a12 a13 a14 a15 a16 a17
      (WZ (V + 192)) (WZ 16) a20 (WZ SHB) a22 (WZ (shadow_of fraddr)) a24 (WZ V) (WZ 1) (WZ (V + 576)) a28 a29 a30 a31.

Local Definition slot_cut_off : Z := ltac:(let t := eval hnf in slot_walk_readsSAU in
  lazymatch t with ex_intro _ ?o _ => exact o end).
Local Definition slot_cut_saved : Z := ltac:(let t := eval hnf in slot_walk_readsSAU in
  lazymatch t with ex_intro _ _ (ex_intro _ ?j _) => exact j end).

Local Lemma slot_short_noteSAU (V sp gp SPE fraddr : Z) (RNG : ExecF.footprint)
    (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
    (r1 r5 r6 r7 r13 r14 r15 r16 r17 r20 r22 r24 r28 r29 r30 r31 : word) (c : vmc) :
  VAT psegsAUS m V c -> vmc_wf c -> V mod 8 = 0 -> V + VSIZE <= 2^64 ->
  AddrAUS.img_hi <= V -> ExecF.rng RNG V VSIZE -> ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  mv_pc c <= mv_frame_end c < mv_pc c + 2 ->
  let lr := slot_regs V sp gp SPE fraddr in
  let atpc := fun r pc => MS r FR (WZ pc) fc None m (PropExec.seg_rom psegsAUS) in
  ExecF.evtF psegsAUS RNG
    (fun ms => exists a2 a3 a4 a5 a6 a7,
      ms = atpc (lr (WZ (addr! (AddrAUS.f_target_run + 0x7d8))) r5 r6 r7 (WZ V) (WZ AddrAUS.d_dsl____str__18)
        a2 a3 a4 a5 a6 a7 r20 r22 r24 r28 r29 r30 r31) AddrAUS.f_dsl_vnote)
    (atpc (lr r1 r5 r6 r7 (WZ (addr! (AddrAUS.f_target_run + 0x710))) (WZ AddrAUS.a_target_run_6) (WZ 5)
      r13 r14 r15 r16 r17 r20 r22 r24 r28 r29 r30 r31) (addr! (AddrAUS.f_target_run + 0x710))).
Proof.
  intros VAT WF AL VB VI VR RI ROOM.
  pose proof (wf_pc c WF) as PC. pose proof (wf_frame_end c WF) as FE.
  unfold zu64 in PC, FE. unfold VSIZE in VB, VR. vat_open VAT.
  assert (0 <= AddrAUS.img_hi) by (vm_compute; discriminate).
  cbv beta zeta. unfold slot_regs.
  let finish := ltac:(apply ExecF.evtF_done; do 6 eexists; reflexivity) in
  do 24 first [solve [finish] | brF_t B | brF_f B | zstep].
Qed.

Local Lemma slot_range_noteSAU (V sp gp SPE fraddr : Z) (RNG : ExecF.footprint)
    (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
    (r1 r5 r6 r7 r11 r12 r13 r14 r15 r16 r17 r20 r22 r24 r28 r29 r30 r31 : word) (slot want : Z) :
  16 <= slot < 256 -> 0 <= want < 256 ->
  (if slot_cut_saved =? 20 then r20 else if slot_cut_saved =? 22 then r22 else r24) = WZ slot ->
  ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  let lr := slot_regs V sp gp SPE fraddr in
  let atpc := fun r pc => MS r FR (WZ pc) fc None m (PropExec.seg_rom psegsAUS) in
  ExecF.evtF psegsAUS RNG
    (fun ms => exists a3 a4 a5 a6 a7 s4 s6 s8,
      ms = atpc (lr (WZ (addr! (AddrAUS.f_target_run + 0xb98))) r5 r6 r7 (WZ V) (WZ AddrAUS.d___str__19)
        (WZ slot) a3 a4 a5 a6 a7 s4 s6 s8 r28 r29 r30 r31) AddrAUS.f_dsl_vnote)
    (atpc (lr r1 r5 r6 r7 (WZ want) r11 r12 r13 r14 r15 r16 r17 r20 r22 r24 r28 r29 r30 r31)
      (AddrAUS.f_target_run + slot_cut_off)).
Proof.
  intros SLOT WANT SAVE RI. cbv [slot_cut_saved Z.eqb Pos.eqb] in SAVE.
  first [subst r20 | subst r22 | subst r24]. cbv beta zeta. unfold slot_regs, slot_cut_off.
  let finish := ltac:(apply ExecF.evtF_done; do 8 eexists; reflexivity) in
  do 32 first [solve [finish] | progress rewrite USpTac.sx32_small by lia | brF_t B | brF_f B | zstep].
Qed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require SAUSpFrame.
Local Definition slot_backSAU (V sp gp SPE fraddr : Z) (ok : bool) (ra x20 x22 x24 : word) : Prop :=
  forall (R' : ExecF.footprint) (fr : bvmap 5 word) (fc : bv 32) (m : word -> option byte)
         (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    ExecF.evtF psegsAUS R'
      (fun ms => exists j1 j5 j6 j7 j10 j11 j12 j13 j14 j15 j16 j17 j20 j22 j24 j28 j29 j30 j31,
        ms = MS (slot_regs V sp gp SPE fraddr j1 j5 j6 j7 j10 j11 j12 j13 j14 j15 j16 j17 j20 j22 j24 j28 j29 j30 j31)
                fr (WZ (if ok then SAUSpFrame.SAU_JOIN else SAUSpFrame.SAU_FAIL_TAIL)) fc None m (PropExec.seg_rom psegsAUS))
      (MS (slot_regs V sp gp SPE fraddr ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x22 x24 t3 t4 t5 t6)
          fr (ret_pc ra) fc None m (PropExec.seg_rom psegsAUS)).
Local Lemma slot_valid_noteSAU (V sp gp SPE fraddr : Z) (RNG : ExecF.footprint)
    (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
    (r1 r5 r6 r7 r11 r12 r13 r14 r15 r16 r17 r20 r22 r24 r28 r29 r30 r31 : word) (slot want kd p n : Z) (v : vmc) :
  0 <= slot < 16 -> 0 <= want < 256 -> 0 <= kd <= 64 ->
  (if slot_cut_saved =? 20 then r20 else if slot_cut_saved =? 22 then r22 else r24) = WZ slot ->
  VAT psegsAUS m V v -> vmc_wf v -> nth_error (mv_h v) (Z.to_nat slot) = Some (kd,p,n) ->
  V mod 8 = 0 -> AddrAUS.img_hi <= V -> V + VSIZE <= 2^64 -> shz0 psegsAUS m V VSIZE ->
  0 <= sp -> sp + 40 <= 2^64 -> sp mod 8 = 0 ->
  rw_cells psegsAUS m (sp + 32) [Cells.C8 (WZ (2^64 - 1 - (V + 192)))] ->
  ExecF.rng RNG sp 40 -> shbase_ok psegsAUS m ->
  ExecF.rng RNG V VSIZE -> ExecF.rng RNG (shadow_of V) (Z.of_nat (nshz V VSIZE)) ->
  ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  let lr := slot_regs V sp gp SPE fraddr in
  let atpc := fun r pc => MS r FR (WZ pc) fc None m (PropExec.seg_rom psegsAUS) in
  let pf := if kd =? want then AddrAUS.d_dsl____str__7 else AddrAUS.d_dsl____str__8 in
  ExecF.evtF psegsAUS RNG
    (fun ms => exists back a6 a7 s4 s6 s8,
      ms = atpc (lr back r5 r6 r7 (WZ V) (WZ AddrAUS.d___str__20) (WZ slot) (WZ want) (WZ kd) (WZ pf) a6 a7
                    s4 s6 s8 r28 r29 r30 r31) AddrAUS.f_dsl_vnote /\
      slot_backSAU V sp gp SPE fraddr (kd =? want) back s4 s6 s8)
    (atpc (lr r1 r5 r6 r7 (WZ want) r11 r12 r13 r14 r15 r16 r17 r20 r22 r24 r28 r29 r30 r31)
      (AddrAUS.f_target_run + slot_cut_off)).
Proof.
  intros SLOT WANT KD SAVE VAT WF NTH AL VI VB SZ SPLO SPHI SPA NV STACK [SG SV] VR SR IR.
  assert (SpRead : ExecF.rng RNG (sp+32) 8) by (eapply ExecF.rng_sub'; [exact STACK | lia]).
  cbv [slot_cut_saved Z.eqb Pos.eqb] in SAVE. first [subst r20 | subst r22 | subst r24].
  pose proof (proj1 (VAT_hsplit psegsAUS _ _ _ (wf_h_len _ WF)) VAT) as (_ & HANDLES & _).
  destruct (nth_error_split _ _ _ NTH) as (pre & post & PART & LEN).
  rewrite PART in HANDLES.
  pose proof (proj1 (hcells_split3 psegsAUS _ _ pre (kd,p,n) post) HANDLES) as (_ & KIND & _).
  rewrite LEN, Z2Nat.id in KIND by lia. unfold hcell in KIND. clear HANDLES VAT.
  pose proof (Step.rw_cells_read psegsAUS m (V+192+24*slot) _ 0%nat (Cells.C4 (WZ kd)) KIND eq_refl) as READK.
  cbn [Z.of_nat Cells.csize] in READK. rewrite Z.add_0_r in READK.
  assert (POS : 0 <= V) by (assert (0 <= AddrAUS.img_hi) by (vm_compute; discriminate); lia).
  assert (NS : nshz V VSIZE = 81%nat).
  { unfold nshz, VSIZE. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
    replace ((V + 648 - 1) / 8 - V / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
  unfold shz0 in SZ. rewrite NS in SZ, SR. unfold VSIZE in VB,VR.
  dsl_u8_specA_r2_proof.shz_rd SZ (24 + 3*slot).
  assert (SH : Z.shiftr (V + 192 + 24*slot) 3 = Z.shiftr V 3 + (24 + 3*slot)).
  { replace (V+192+24*slot) with (V + 8*(24+3*slot)) by lia. apply shr3_add; lia. }
  assert (ALIGN : (V + 192 + 24*slot) mod 8 = 0) by (Z.div_mod_to_equations; lia).
  assert (SVI : AddrAUS.img_hi <= shadow_of V).
  { unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia.
    assert (AddrAUS.img_hi <= SHB) by (vm_compute; discriminate).
    pose proof (Z.div_pos V (2^3) POS ltac:(lia)); lia. }
  assert (QWORD : 0 <= Z.shiftr V 3 < 2^61).
  { rewrite Z.shiftr_div_pow2 by lia. split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound;lia]. }
  assert (HBYTE : 0 <= SHB + Z.shiftr V 3 + (24+3*slot) < 2^64) by (unfold SHB; lia).
  assert (HREAD : Z.shiftr (V+192+24*slot) 3 + SHB = Z.shiftr V 3 + SHB + (24+3*slot)) by (rewrite SH; ring).
  assert (KR : ExecF.rng RNG (V+192+24*slot) 4) by (eapply ExecF.rng_sub'; [exact VR|lia]).
  assert (BR : ExecF.rng RNG (shadow_of V+(24+3*slot)) 1) by
    (eapply ExecF.rng_sub'; [exact SR|change (Z.of_nat 81) with 81; lia]).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in SG, SV.
  cbv beta zeta. unfold slot_regs,slot_cut_off.
  unfold shadow_of, SHB in *.
  assert (RShadow : ExecF.rng RNG (Z.shiftr V 3 + ShadowA.SHB + (24 + 3 * slot)) 1) by exact BR.
  destruct (kd =? want) eqn:MATCH; [apply Z.eqb_eq in MATCH|apply Z.eqb_neq in MATCH]; cbv iota;
  let finish := ltac:(apply ExecF.evtF_done; do 6 eexists; split; [reflexivity |
    unfold slot_backSAU; intros; unfold slot_regs;
    first [rewrite (ret_pc_even _) by (vm_compute; intuition congruence) | idtac];
    let done_ret := ltac:(apply ExecF.evtF_done; do 19 eexists; reflexivity) in
    first [solve [done_ret] | do 18 first [solve [done_ret] | brF_t B | brF_f B | zstep]]]) in
  let norm := ltac:(repeat first [rewrite Z.shiftl_mul_pow2 by lia
     | rewrite (Z.land_ones _ 64) by lia | rewrite (Z.land_ones _ 32) by lia
     | rewrite (Z.land_ones _ 8) by lia | rewrite Z.mod_small by lia]; lia) in
  do 80 first [solve [finish] | progress rewrite HREAD
    | progress rewrite USpTac.shl_mod64_small by lia | progress rewrite Z.shiftl_mul_pow2 by lia
    | progress rewrite unsigned_lit by lia | progress rewrite Z.mod_small by lia | progress rewrite USpTac.sx32_small by lia
    | progress rewrite SH | progress rewrite USpTac.land7_mod8 by lia
    | match goal with |- ExecF.evtF _ _ _ (MS ?rs _ _ _ _ _ _) =>
        match rs with context [?a + ?b] =>
          let e := constr:(a+b) in lazymatch e with context [V] => lazymatch e with context [slot] =>
            progress replace e with (V+192+24*slot) by norm end end
        | context [?a + ?b] => let e := constr:(a+b) in lazymatch e with context [Z.shiftr V 3] =>
            progress replace e with (Z.shiftr V 3 + 2147450880 + (24+3*slot)) by norm end
        end end
    | let B := fresh "Br" in brF_t B | let B := fresh "Br" in brF_f B | if_false | if_true | zstep | sfF_old_zstep | progress zsimp
    | lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ _ _) =>
      let off := eval vm_compute in (pc - AddrAUS.f_target_run) in lazymatch off with
      | 0x7dc => fail 100 "slot-valid read 0"
      | 0x7e0 => fail 100 "slot-valid read 1"
      | 0x7e4 => fail 100 "slot-valid read 2"
      | 0x7e8 => fail 100 "slot-valid read 3"
      | 0x7ec => fail 100 "slot-valid read 4"
      | 0x7f0 => fail 100 "slot-valid read 5"
      | 0x7f4 => fail 100 "slot-valid read 6"
      | 0x7f8 => fail 100 "slot-valid read 7"
      | 0x7fc => fail 100 "slot-valid read 8"
      | 0x924 => fail 100 "slot-valid handle 0"
      | 0x928 => fail 100 "slot-valid handle 1"
      | 0x92c => fail 100 "slot-valid handle 2"
      | 0x930 => fail 100 "slot-valid handle 3"
      | 0x934 => fail 100 "slot-valid handle 4"
      | 0x938 => fail 100 "slot-valid handle 5"
      | 0x93c => fail 100 "slot-valid handle 6"
      | 0x940 => fail 100 "slot-valid handle 7"
      | 0x944 => fail 100 "slot-valid handle 8"
      | 0x948 => fail 100 "slot-valid handle 9"
      | 0x94c => fail 100 "slot-valid handle 10"
      | 0x950 => fail 100 "slot-valid handle 11"
      | 0x954 => fail 100 "slot-valid handle 12"
      | 0x958 => fail 100 "slot-valid handle 13"
      | 0x95c => fail 100 "slot-valid handle 14"
      | 0x960 => fail 100 "slot-valid handle 15"
      | 0x964 => fail 100 "slot-valid handle 16"
      | 0x968 => fail 100 "slot-valid handle 17"
      | 0x96c => fail 100 "slot-valid handle 18"
      | 0xb58 => fail 100 "slot-valid note 0"
      | 0xb5c => fail 100 "slot-valid note 1"
      | 0xb60 => fail 100 "slot-valid note 2"
      | 0xb64 => fail 100 "slot-valid note 3"
      | 0xb68 => fail 100 "slot-valid note 4"
      | 0xb6c => fail 100 "slot-valid note 5"
      | 0xb70 => fail 100 "slot-valid note 6"
      | 0xb74 => fail 100 "slot-valid note 7"
      | 0xb78 => fail 100 "slot-valid note 8"
      | 0xb7c => fail 100 "slot-valid note 9"
      | 0xb80 => fail 100 "slot-valid note 10"
      | 0xcb4 => fail 100 "slot-valid alt 0"
      | 0xcb8 => fail 100 "slot-valid alt 1"
      | 0xcbc => fail 100 "slot-valid alt 2"
      | 0xcc0 => fail 100 "slot-valid alt 3"
      | _ => fail 100 "slot-valid other named block" end
      | _ => fail 100 "slot-valid undecided comparison" end].
Qed.

End SlotWalk.
Local Lemma slot_kind_readSAU m V c slot kd p n :
  VAT psegsAUS m V c -> vmc_wf c -> 0 <= slot < 16 ->
  nth_error (mv_h c) (Z.to_nat slot) = Some (kd,p,n) ->
  ov_read_bytes psegsAUS m (Mem.wa (V+192+24*slot)) 4 =
    Some (Cells.cbytes (Cells.C4 (WZ kd))).
Proof.
  intros VAT WF SLOT NTH.
  pose proof (proj1 (VAT_hsplit psegsAUS _ _ _ (wf_h_len _ WF)) VAT) as (_ & HANDLES & _).
  destruct (nth_error_split _ _ _ NTH) as (pre & post & PART & LEN).
  rewrite PART in HANDLES.
  pose proof (proj1 (hcells_split3 psegsAUS _ _ pre (kd,p,n) post) HANDLES) as (_ & KIND & _).
  rewrite LEN, Z2Nat.id in KIND by lia. unfold hcell in KIND. clear HANDLES VAT.
  pose proof (Step.rw_cells_read psegsAUS m (V+192+24*slot) _ 0%nat (Cells.C4 (WZ kd)) KIND eq_refl) as READK.
  cbn [Z.of_nat Cells.csize] in READK. rewrite Z.add_0_r in READK.

  exact READK.
Qed.
Local Lemma slot_kind_read_witnessSAU m V c slot got want :
  VAT psegsAUS m V c -> vmc_wf c -> 0 <= slot ->
  (slot < 16 -> exists kd ptr n, nth_error (mv_h c) (Z.to_nat slot) = Some (kd,ptr,n) /\
     kd = got /\ 0 <= kd <= 64 /\ kind_matches_u got want = (kd =? want)) ->
  slot < 16 -> exists kd ptr n, nth_error (mv_h c) (Z.to_nat slot) = Some (kd,ptr,n) /\
     kd = got /\ 0 <= kd <= 64 /\ kind_matches_u got want = (kd =? want) /\
     ov_read_bytes psegsAUS m (Mem.wa (V+192+24*slot)) 4 = Some (Cells.cbytes (Cells.C4 (WZ kd))).
Proof.
  intros VAT WF LO GET HI. destruct (GET HI) as (kd & ptr & n & NTH & EQ & B & OK).
  exists kd,ptr,n. split; [exact NTH|]. split; [exact EQ|]. split; [exact B|]. split; [exact OK|].
  exact (slot_kind_readSAU m V c slot kd ptr n VAT WF ltac:(lia) NTH).
Qed.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SegBaseSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ArmStmtSAU SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePureSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpKitSAU ASpKitFSAU ASpPresSAU ASpCloseSAU A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_V_stmts SAU_VNoteSite.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_Vkit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_Vchk_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require USpTac.

Local Lemma slot_payload_modelSAU {St T H} (get_so : St -> stdout_st)
    (set_so : stdout_st -> St -> St) (tgt : DslTargetD St AsanCtrl.aptr T H)
    (hp : option H -> Z -> Prop) (pay cfg : Z) (d : dstate AsanCtrl.aptr T H) st (c : VmCells.vmc) :
    DSL_HANDLES (dtD_limits tgt) = 16%N -> VmRepA.vm_rel hp pay cfg d c -> VmRepA.vm_wf d ->
    VmCells.mv_pc c + 2 <= VmCells.mv_frame_end c ->
    let pc := VmCells.mv_pc c in let payload := to_bytes (d_prog d) in
    let slot := USpTac.zbyte_at payload pc in let want := USpTac.zbyte_at payload (pc+1) in
    let got := h_kind (nthN (Z.to_N slot) (d_h d) h_empty) in
    slot = znth (d_prog d) (d_pc d) /\ want = znth (d_prog d) (d_pc d+1) /\
    0 <= slot < 256 /\ 0 <= want < 256 /\ 0 <= got <= 64 /\
    (slot < 16 -> exists kd ptr n : Z,
        nth_error (VmCells.mv_h (VmCells.set_pc c (pc+2))) (Z.to_nat slot) = Some (kd,ptr,n) /\
        kd = got /\ 0 <= kd <= 64 /\ kind_matches_u got want = (kd =? want)) /\
    vop_checkD get_so set_so tgt 5 d st =
      (dsl_vnote get_so set_so (dtD_limits tgt) (slot_lineSAU false slot want got) ;;;
        ret (if 16 <=? slot then false else got =? want)) (sd_pc d (pc+2)) st.

Proof.
  intros LIMIT REL WF ROOM. cbv zeta.
  pose proof REL as (_ & _ & PC & _ & FE & _).
  assert (HR : VmRepA.hs_rel hp (d_h d) (VmCells.mv_h c)) by (unfold VmRepA.vm_rel in REL; tauto).
  pose proof (VmRepA.vw_cur _ WF) as ((O0 & OP) & PF & END).
  set (pl := to_bytes (d_prog d)). set (pc := VmCells.mv_pc c) in *.
  set (slot := USpTac.zbyte_at pl pc). set (want := USpTac.zbyte_at pl (pc+1)).
  set (got := h_kind (nthN (Z.to_N slot) (d_h d) h_empty)).

  assert (BYTE : forall i, pc <= i < pc+2 -> USpTac.zbyte_at pl i = znth (d_prog d) i).
  { intros i RI. unfold pl. apply ASpKitSAU.zbyte_at_to_bytesA; [exact (VmRepA.vw_prog _ WF)|lia]. }

  assert (S : slot = znth (d_prog d) (d_pc d)) by (unfold slot; rewrite BYTE by lia; rewrite PC; reflexivity).
  assert (W : want = znth (d_prog d) (d_pc d + 1)) by (unfold want; rewrite BYTE by lia; rewrite PC; reflexivity).
  pose proof (USpTac.zbyte_at_range pl pc) as SB; change (0 <= slot < 256) in SB.
  pose proof (USpTac.zbyte_at_range pl (pc+1)) as WB; change (0 <= want < 256) in WB.
  pose proof (proj2 (slot_lookup_boundsSAU d WF slot)) as GB; change (0 <= got <= 64) in GB.
  split; [exact S|]. split; [exact W|]. split; [exact SB|]. split; [exact WB|]. split; [exact GB|]. split.
  - intro INR. pose proof (VmRepA.hs_rel_length hp _ _ HR) as LR. pose proof (VmRepA.vw_h_len _ WF) as LL.
    destruct (nth_error (VmCells.mv_h c) (Z.to_nat slot)) as [[[kd ptr] n]|] eqn:ROW.
    + destruct (slot_kind_matchSAU hp d c slot kd ptr n want HR WF ltac:(lia) ROW) as (K & KB & KM).
      exists kd,ptr,n. split; [exact ROW|]. split; [symmetry; exact K|]. exact (conj KB KM).
    + apply nth_error_None in ROW; lia.
  - refine (eq_trans (slot_check_noteSAU get_so set_so tgt d st LIMIT WF) _). cbv zeta.
    rewrite (proj2 (Z.ltb_ge (d_fe d) (d_pc d + 2)) ltac:(lia)).
    rewrite <- S, <- W, PC. reflexivity.
Qed.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA ASpKitTDSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_VOP_note_budget.
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Step Cells RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU SAUSpFrame SAUSpInv.
Import ListNotations.
Open Scope Z_scope.

Local Lemma slot_complementSAU {rc : runConstT} F K SPE s sv m :
  slots_invSAU F K s -> sprivSAU F SPE s sv m ->
  rw_cells psegsAUS m (ac_sp F + 32) [C8 (Z_to_bv 64 (2^64 - 1 - (V_A F + 192)))].
Proof.
  intros [(_ & NVH & _) _] (_ & FRAME & _). rewrite <- NVH.
  let xs := constr:(slotsSAU_cells s) in
  let a := constr:(firstn 1 xs) in let b := constr:(firstn 1 (skipn 1 xs)) in
  let c := constr:(skipn 2 xs) in
  change (rw_cells psegsAUS m (ac_sp F + SAU_SLOT_OFF) (a ++ (b ++ c))) in FRAME;
  apply Startup_kit.rw_cells_app in FRAME; destruct FRAME as [_ FRAME];
  apply Startup_kit.rw_cells_app in FRAME; destruct FRAME as [FRAME _];
  replace (ac_sp F + 32) with (ac_sp F + SAU_SLOT_OFF + Z.of_nat (cells_size a)) by
    (change (ac_sp F + 24 + 8 = ac_sp F + 32); lia);
  exact FRAME.
Qed.

Section SlotCaller.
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
#[local] Abbreviation STGT := (DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).

Local Definition slot_read_stateSAU F K SPE RNG (d : DS) st m s sv c fr fc (ms : machine_state) : Prop :=
  let pc := mv_pc c in let dn := sd_pc d (pc+2) in let cn := set_pc c (pc+2) in
  let slot := zbyte_at (to_bytes (d_prog d)) pc in let want := zbyte_at (to_bytes (d_prog d)) (pc+1) in
  let got := h_kind (nthN (Z.to_N slot) (d_h d) h_empty) in
  exists mn r1 r5 r6 r7 r11 r12 r13 r14 r15 r16 r17 r20 r22 r24 r28 r29 r30 r31,
  ms = MS (lregsSAU F SPE r1 r5 r6 r7 (wz want) r11 r12 r13 r14 r15 r16 r17 r20 r22 r24 r28 r29 r30 r31)
      fr (wz (AddrAUS.f_target_run + slot_cut_off)) fc None mn (seg_rom psegsAUS) /\
  (if slot_cut_saved =? 20 then r20 else if slot_cut_saved =? 22 then r22 else r24) = wz slot /\
  VAT psegsAUS mn (V_A F) cn /\ vmc_wf cn /\ shbase_ok psegsAUS mn /\ shz0 psegsAUS mn (V_A F) VSIZE /\
  MemInvA librep hp AI F RNG dn st mn /\ sprivSAU F SPE s sv mn /\ presFA AI F (winFSAU F SPE) m mn /\
  dconstSAU K dn /\ (d_out_bytes dn + 239 < 2^63) /\ (d_n_fail dn + 2 < 2^63) /\
  0 <= slot < 256 /\ 0 <= want < 256 /\ 0 <= got <= 64 /\
  (slot < 16 -> exists kd ptr n, nth_error (mv_h cn) (Z.to_nat slot) = Some (kd,ptr,n) /\
     kd = got /\ 0 <= kd <= 64 /\ kind_matches_u got want = (kd =? want) /\
     ov_read_bytes psegsAUS mn (Mem.wa (V_A F+192+24*slot)) 4 = Some (Cells.cbytes (Cells.C4 (WZ kd)))) /\
  vop_checkD psa_so set_so_psa STGT 5 d st =
   (dsl_vnote psa_so set_so_psa DslZlib.Lz (slot_lineSAU false slot want got) ;;;
      ret (if 16 <=? slot then false else got =? want)) dn st.

Local Lemma slot_reads_preparedSAU : forall F K SPE RNG (d : DS) st m s sv c
    (x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word) fr fc,
  spctx_okSAU F K SPE -> fpA F RNG -> MemInvAc librep hp AI F RNG d st m c ->
  sprivSAU F SPE s sv m -> dconstSAU K d -> SAU_V_stmts.aroomSAU d -> 1 <= d_pc d ->
  mv_pc c + 2 <= mv_frame_end c ->
  ExecF.evtF psegsAUS RNG (slot_read_stateSAU F K SPE RNG d st m s sv c fr fc) (MS (lregsSAU F SPE x1 x5 x6 x7 (wz SAU_V_stmts.SAU_V_SLOT) (wz SAU_VOP_TABLE) (wz 5)
                   x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
    fr (wz SAU_V_stmts.SAU_V_SLOT) fc None m (seg_rom psegsAUS)).

Proof.
  intros F K SPE RNG d st m s sv c x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31
         fr fc SP FP MC PRIV DC (NF & OUT & NCHK) PC LONG.
  pose proof MC as X. apply MemInvAc_iff in X. destruct X as (la & lbl & err & INV).
  pose proof INV as (_ & _ & WF & _). pose proof (vw_cur _ WF) as (DOP & DPF & DFEND).
  assert (STACK : stk psegsAUS m (ac_lo F) (ac_sp F)).
  { clear - INV. repeat match goal with H : _ /\ _ |- _ => destruct H end. assumption. }
  destruct (SAU_Vkit.vop_ctx_ofSAU librep hp AI F K SPE RNG d st m c SP FP MC ltac:(lia)) as (C & REL & _).
  assert (EP : mv_pc c = d_pc d) by (clear - REL; unfold vm_rel in REL; tauto).
  assert (EE : mv_frame_end c = d_fe d) by (clear - REL; unfold vm_rel in REL; tauto).
  close_ctxSAU F K SPE SP.
  destruct C as (CI & CB & CA & CV & CW & CM & CR & READ & LEN & CUR & END_ & PSZ & PAM
                 & PFR & PFS & SEP & SSEP & VSZ0 & VFS & SVSEP & BASE & POS & BELOW & SFR).
  set (pl := to_bytes (d_prog d)) in *.
  assert (Vpositive : 0 < V_A F) by (unfold V_A, SAU_V_OFF; lia).
  assert (PRE : U_u8.u8_pre (V_A F) c pl) by (unfold U_u8.u8_pre; repeat first [assumption | split]).
  assert (PS : shz psegsAUS m (mv_prog c) (mv_prog_len c)) by (apply shz0_shz; [lia|lia|exact PSZ]).
  pose proof FP as (_ & _ & IMGR & _).

  pose proof (slot_payload_modelSAU psa_so set_so_psa STGT hp (ac_pay F) (ac_cfg F) d st c eq_refl REL WF LONG)
    as (SLOT_EQ & WANT_EQ & SLOT & WANT & GOT & WIT & MODEL).
  assert (NEXT : vmc_wf (set_pc c (mv_pc c+2))).
  { destruct CW; constructor; cbn; try assumption; unfold zu64 in *; lia. }
  let t := eval hnf in (@slot_walk_readsSAU rc) in
  lazymatch t with ex_intro _ _ (ex_intro _ _ (conj _ (conj _ ?walk))) =>
    pose proof (walk (V_A F) (ac_sp F) (ac_lo F) (ac_gp F) SPE (ac_fr F) RNG c pl m
      x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 fr fc) as WALK end.
  let rec supply := lazymatch type of WALK with
    | ?P -> _ => let t := fresh in assert (t:P) by
         (first [assumption | lia | unfold ARM_STACK_A in ALS; lia
         | right; unfold VSIZE, SAU_V_SIZE, ARM_STACK_A in *; lia]);
       specialize (WALK t); clear t; supply
    | _ => idtac end in supply.
  eapply ExecF.evtF_cut; [exact WALK|].
  cbv beta zeta. intros ms (mn & r1 & r5 & r6 & r7 & r11 & r12 & r13 & r14 & r15 & r16 & r17
    & r20 & r22 & r24 & r28 & r29 & r30 & r31 & -> & SAVED & VATn & MU & WM & MI & READn & ST & SBn & SHn).
  assert (WIN : win_vs F (ac_sp F-16) [(V_A F+16,V_A F+24);(ac_sp F-16,ac_sp F)]).
  { constructor; [left; cbn; unfold SAU_V_SIZE; lia | constructor; [right; cbn; lia | constructor]]. }
  destruct (SAU_Vkit.minv_advanceSAU librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d st m mn
    s sv c (mv_pc c+2) _ (ac_sp F-16) SP PRIV DC MC ltac:(lia) VATn MU WM WIN
    ltac:(unfold ARM_STACK_A in ALS; lia) ltac:(lia) MI ST) as (MIN & PRI & PRES & DCn & _).
  apply ExecF.evtF_done. unfold slot_read_stateSAU; cbv beta zeta.
  exists mn,r1,r5,r6,r7,r11,r12,r13,r14,r15,r16,r17,r20,r22,r24,r28,r29,r30,r31.
  split; [reflexivity|]. split; [exact SAVED|]. split; [exact VATn|]. split; [exact NEXT|].
  split; [exact SBn|]. split; [exact SHn|]. split; [exact MIN|]. split; [exact PRI|]. split; [exact PRES|].
  split; [exact DCn|]. split; [change (d_out_bytes d + 239 < 2^63); lia|].
  split; [change (d_n_fail d + 2 < 2^63); lia|].
  split; [exact SLOT|]. split; [exact WANT|]. split; [exact GOT|]. split; [|exact MODEL].
  eapply slot_kind_read_witnessSAU; [exact VATn|exact NEXT|lia|exact WIT].
Qed.


Local Definition slot_note_preSAU F K SPE RNG (d : DS) st m s sv fr fc (ms : machine_state) : Prop :=
  exists (dn : DS) (c : vmc) (mn : mem) (fmt line : list Z) (args : list Printf_model.parg)
         (A : Z) (ok : bool) (ra r5 r6 r7 r12 r13 r14 r15 r16 r17 r20 r22 r24 r28 r29 r30 r31 : word),
   ms = MS (lregsSAU F SPE ra r5 r6 r7 (wz (V_A F)) (wz A) r12 r13 r14 r15 r16 r17 r20 r22 r24 r28 r29 r30 r31)
           fr (wz SAU_DSL_VNOTE) fc None mn (seg_rom psegsAUS) /\
   vop_checkD psa_so set_so_psa STGT 5 d st =
     bindD (dsl_vnote psa_so set_so_psa DslZlib.Lz line) (fun _ => retD ok) dn st /\
   MemInvAc librep hp AI F RNG dn st mn c /\ sprivSAU F SPE s sv mn /\ presFA AI F (winFSAU F SPE) m mn /\
   dconstSAU K dn /\ d_out_bytes dn + 239 < 2^63 /\ d_n_fail dn + 2 < 2^63 /\
   SAU_VNoteSite.vnote_fmtSAU A fmt = true /\ SAU_VNoteSite.vnote_argsSAU [r12;r13;r14;r15;r16;r17] args /\
   Printf_lines.renders fmt args line /\ Printf_model.fp_calls (List.length fmt) fmt args = [] /\
   1 <= zlength line <= 239 /\ KitFacts.bytes_ok line /\ chk_backSAU F SPE ok ra r20 r22 r24.

Local Lemma slot_short_preparedSAU : forall F K SPE RNG (d : DS) st m s sv c
    (x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word) fr fc,
  spctx_okSAU F K SPE -> fpA F RNG -> MemInvAc librep hp AI F RNG d st m c ->
  sprivSAU F SPE s sv m -> dconstSAU K d -> SAU_V_stmts.aroomSAU d -> 1 <= d_pc d ->
  mv_frame_end c < mv_pc c + 2 ->
  ExecF.evtF psegsAUS RNG (slot_note_preSAU F K SPE RNG d st m s sv fr fc) (MS (lregsSAU F SPE x1 x5 x6 x7 (wz SAU_V_stmts.SAU_V_SLOT) (wz SAU_VOP_TABLE) (wz 5)
                   x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
    fr (wz SAU_V_stmts.SAU_V_SLOT) fc None m (seg_rom psegsAUS)).
Proof.
  intros F K SPE RNG d st m s sv c x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 fr fc
         SP FP MC PRIV DC (NF & OUT & NCHK) PC SHORT.
  pose proof MC as X. apply MemInvAc_iff in X. destruct X as (la & lbl & err & INV).
  pose proof INV as (_ & _ & WF & _). pose proof (vw_cur _ WF) as (DOP & DPF & DFEND).
  destruct (SAU_Vkit.vop_ctx_ofSAU librep hp AI F K SPE RNG d st m c SP FP MC ltac:(lia)) as (C & REL & _).
  destruct REL as (_ & _ & EP & _ & EE & _). destruct C as (CI & CB & AL & VAT0 & WF0 & _ & VR & _).
  pose proof FP as (_ & _ & IMGR & _).
  pose proof (slot_check_noteSAU psa_so set_so_psa STGT d st eq_refl WF) as MODEL.
  cbv zeta in MODEL. rewrite (proj2 (Z.ltb_lt (d_fe d) (d_pc d+2)) ltac:(lia)) in MODEL.
  destruct (slot_renderSAU true 0 0 0 ltac:(lia) ltac:(lia) ltac:(lia)) as (REND & NOFP & BYTES & LEN).
  eapply ExecF.evtF_cut.
  { eapply slot_short_noteSAU with (c:=c); first [assumption|lia]. }
  intros ms (a2 & a3 & a4 & a5 & a6 & a7 & ->). apply ExecF.evtF_done. unfold slot_note_preSAU.
  exists d,c,m,(slot_fmtSAU true 0),(slot_lineSAU true 0 0 0),(slot_argsSAU true 0 0 0),AddrAUS.d_dsl____str__18,false.
  do 17 eexists. split; [reflexivity|]. split; [exact MODEL|]. split; [exact MC|]. split; [exact PRIV|].
  split; [apply presFA_refl|]. split; [exact DC|]. split; [lia|]. split; [lia|]. split; [vm_compute; reflexivity|].
  split; [exact I|]. split; [exact REND|]. split; [exact NOFP|]. split; [exact LEN|]. split; [exact BYTES|].
  unfold chk_backSAU; intros. rewrite (ret_pc_even SAU_Vkit.SAU_K_R_SHORT) by (vm_compute; intuition congruence).
  apply SAU_Vkit.trSAU_Rshort. apply ExecF.evtF_done. do 19 eexists; reflexivity.
Qed.
Local Lemma slot_range_preparedSAU : forall F K SPE RNG (d : DS) st m s sv c
    (x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word) fr fc,
  spctx_okSAU F K SPE -> fpA F RNG -> MemInvAc librep hp AI F RNG d st m c ->
  sprivSAU F SPE s sv m -> dconstSAU K d -> SAU_V_stmts.aroomSAU d -> 1 <= d_pc d ->
  mv_pc c + 2 <= mv_frame_end c -> 16 <= zbyte_at (to_bytes (d_prog d)) (mv_pc c) ->
  ExecF.evtF psegsAUS RNG (slot_note_preSAU F K SPE RNG d st m s sv fr fc) (MS (lregsSAU F SPE x1 x5 x6 x7 (wz SAU_V_stmts.SAU_V_SLOT) (wz SAU_VOP_TABLE) (wz 5)
                   x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
    fr (wz SAU_V_stmts.SAU_V_SLOT) fc None m (seg_rom psegsAUS)).
Proof.
  intros F K SPE RNG d st m s sv c x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 fr fc
         SP FP MC PRIV DC ROOM PC LONG BAD. pose proof FP as (_ & _ & IMGR & _).
  eapply ExecF.evtF_cut.
  { exact (slot_reads_preparedSAU F K SPE RNG d st m s sv c x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24
             x28 x29 x30 x31 fr fc SP FP MC PRIV DC ROOM PC LONG). }
  intros ms READ. unfold slot_read_stateSAU in READ; cbv zeta in READ.
  set (slot := zbyte_at (to_bytes (d_prog d)) (mv_pc c)) in *.
  set (want := zbyte_at (to_bytes (d_prog d)) (mv_pc c+1)) in *.
  set (got := h_kind (nthN (Z.to_N slot) (d_h d) h_empty)) in *.
  set (dn := sd_pc d (mv_pc c+2)) in *.
  destruct READ as (mn & r1 & r5 & r6 & r7 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r20 & r22 & r24
    & r28 & r29 & r30 & r31 & -> & SAVE & VATn & WFn & SBn & SHn & (cn & MCn) & PRI & PRES & DCn & OB & NF
    & SLOT & WANT & GOT & VALID & MODEL).
  assert (R : (16 <=? slot) = true) by (apply Z.leb_le; exact BAD). rewrite R in MODEL.
  destruct (slot_renderSAU false slot want got SLOT WANT GOT) as (REND & NOFP & BYTES & LEN).
  eapply ExecF.evtF_cut.
  { eapply slot_range_noteSAU with (slot:=slot) (want:=want); first [assumption|lia]. }
  intros ms (a3 & a4 & a5 & a6 & a7 & s4 & s6 & s8 & ->). apply ExecF.evtF_done. unfold slot_note_preSAU.
  exists dn,cn,mn,(slot_fmtSAU false slot),(slot_lineSAU false slot want got),(slot_argsSAU false slot want got),
         AddrAUS.d___str__19,false. do 17 eexists. split; [reflexivity|].
  split; [exact MODEL|]. split; [exact MCn|]. split; [exact PRI|]. split; [exact PRES|]. split; [exact DCn|].
  split; [exact OB|]. split; [exact NF|]. split; [unfold slot_fmtSAU; rewrite R; vm_compute; reflexivity|].
  split.
  { unfold slot_argsSAU; rewrite R. cbn [SAU_VNoteSite.vnote_argsSAU SAU_VNoteSite.vnote_argSAU].
    split; [split; [lia|rewrite unsigned_lit by lia; apply Z.mod_small; lia]|exact I]. }
  split; [exact REND|]. split; [exact NOFP|]. split; [exact LEN|]. split; [exact BYTES|].
  unfold chk_backSAU; intros. rewrite (ret_pc_even SAU_FAIL_TAIL) by (vm_compute; intuition congruence).
  apply ExecF.evtF_done. do 19 eexists; reflexivity.
Qed.




Local Lemma slot_valid_preparedSAU : forall F K SPE RNG (d : DS) st m s sv c
    (x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word) fr fc,
  spctx_okSAU F K SPE -> fpA F RNG -> MemInvAc librep hp AI F RNG d st m c ->
  sprivSAU F SPE s sv m -> dconstSAU K d -> SAU_V_stmts.aroomSAU d -> 1 <= d_pc d ->
  slots_invSAU F K s -> mv_pc c + 2 <= mv_frame_end c -> zbyte_at (to_bytes (d_prog d)) (mv_pc c) < 16 ->
  ExecF.evtF psegsAUS RNG (slot_note_preSAU F K SPE RNG d st m s sv fr fc) (MS (lregsSAU F SPE x1 x5 x6 x7 (wz SAU_V_stmts.SAU_V_SLOT) (wz SAU_VOP_TABLE) (wz 5)
                   x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
    fr (wz SAU_V_stmts.SAU_V_SLOT) fc None m (seg_rom psegsAUS)).
Proof.
  intros F K SPE RNG d st m s sv c x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 fr fc
         SP FP MC PRIV DC ROOM PC SLOTS LONG GOOD. pose proof FP as (_ & _ & IMGR & _).
  eapply ExecF.evtF_cut.
  { exact (slot_reads_preparedSAU F K SPE RNG d st m s sv c x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24
             x28 x29 x30 x31 fr fc SP FP MC PRIV DC ROOM PC LONG). }
  intros ms READ. unfold slot_read_stateSAU in READ; cbv zeta in READ.
  set (slot := zbyte_at (to_bytes (d_prog d)) (mv_pc c)) in *.
  set (want := zbyte_at (to_bytes (d_prog d)) (mv_pc c+1)) in *.
  set (got := h_kind (nthN (Z.to_N slot) (d_h d) h_empty)) in *.
  set (dn := sd_pc d (mv_pc c+2)) in *.
  destruct READ as (mn & r1 & r5 & r6 & r7 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r20 & r22 & r24
    & r28 & r29 & r30 & r31 & -> & SAVE & VATn & WFn & SBn & SHn & (cn & MCn) & PRI & PRES & DCn & OB & NF
    & SLOT & WANT & GOT & VALID & MODEL).
  assert (R : (16 <=? slot) = false) by (apply Z.leb_gt; exact GOOD). rewrite R in MODEL.
  destruct (VALID GOOD) as (kd & ptr & n & NTH & EQ & KBOUND & KMATCH & READK). subst kd.
  pose proof (slot_complementSAU F K SPE s sv mn SLOTS PRI) as NV.
  destruct (SAU_Vkit.vop_ctx_ofSAU librep hp AI F K SPE RNG d st m c SP FP MC ltac:(pose proof MC as mvalid; apply MemInvAc_iff in mvalid; destruct mvalid as (? & ? & ? & _ & _ & wf0 & _); destruct (VmRepA.vw_cur d wf0) as (? & ? & ?); lia)) as (CTX & _).
  destruct CTX as (VI & VB & VA & VAT0 & WF0 & MI & VR & RO & BLEN & CFE & FEP & PSZ & PAM & PR & PSR & AP & SAP & ZV & VSR & REST).
  pose proof (frame_ctxSAU F K SPE RNG SP FP) as (_ & _ & UPPER).
  close_ctxSAU F K SPE SP.
  assert (FRNG : ExecF.rng RNG (ac_sp F) 40) by (eapply ExecF.rng_sub; [exact UPPER|lia|lia]).
  assert (A8 : ac_sp F mod 8 = 0) by (clear - Q1; Z.div_mod_to_equations; lia).
  destruct (slot_renderSAU false slot want got SLOT WANT GOT) as (REND & NOFP & BYTES & LEN).
  assert (S0 : 0 <= ac_sp F) by (clear - AL ALO ALS; unfold ARM_STACK_A in ALS; lia).
  eapply ExecF.evtF_cut.
  { eapply slot_valid_noteSAU with (slot:=slot) (want:=want) (kd:=got) (p:=ptr) (n:=n) (v:=set_pc c (mv_pc c+2));
    first [assumption | solve [change VSIZE with SAU_V_SIZE; lia] | lia]. }
  intros ms (back & a6 & a7 & s4 & s6 & s8 & -> & TAIL). apply ExecF.evtF_done. unfold slot_note_preSAU.
  exists dn,cn,mn,(slot_fmtSAU false slot),(slot_lineSAU false slot want got),(slot_argsSAU false slot want got),
         AddrAUS.d___str__20,(got =? want). do 17 eexists. split; [reflexivity|].
  split; [exact MODEL|]. split; [exact MCn|]. split; [exact PRI|]. split; [exact PRES|]. split; [exact DCn|].
  split; [exact OB|]. split; [exact NF|]. split; [unfold slot_fmtSAU; rewrite R; vm_compute; reflexivity|].
  split.
  { unfold slot_argsSAU; rewrite R. cbn [SAU_VNoteSite.vnote_argsSAU SAU_VNoteSite.vnote_argSAU].
    split; [split; [lia|rewrite unsigned_lit by lia; apply Z.mod_small; lia]|].
    split; [split; [lia|rewrite unsigned_lit by lia; apply Z.mod_small; lia]|].
    split; [split; [lia|rewrite unsigned_lit by lia; reflexivity]|].
    split; [destruct (got =? want); vm_compute; reflexivity|exact I]. }
  exact (conj REND (conj NOFP (conj LEN (conj BYTES TAIL)))).
Qed.

Hypothesis HVNOTE : SAU_VOP_note_budget.VOP_note_callerSAU librep hp AI.

Local Lemma slot_note_midSAU : forall F K SPE RNG (d : DS) st m s sv c
    (x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word) fr fc,
  spctx_okSAU F K SPE -> fpA F RNG -> MemInvAc librep hp AI F RNG d st m c ->
  sprivSAU F SPE s sv m -> dconstSAU K d -> SAU_V_stmts.aroomSAU d -> 1 <= d_pc d ->
  frm0 fc -> slots_invSAU F K s ->
  ImplA.implMDA RNG (vop_checkD psa_so set_so_psa STGT 5 d) st
    (fun r st' R' ms' => dconstSAU K (snd r) /\ chk_midSAU librep hp AI F SPE RNG s sv m r st' R' ms')
    (MS (lregsSAU F SPE x1 x5 x6 x7 (wz SAU_V_stmts.SAU_V_SLOT) (wz SAU_VOP_TABLE) (wz 5)
                   x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
    fr (wz SAU_V_stmts.SAU_V_SLOT) fc None m (seg_rom psegsAUS)).
Proof.
  intros F K SPE RNG d st m s sv c x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 fr fc
         SP FP MC PRIV DC ROOM PC FRM SLOTS.
  eapply A_zallocA.implMDA_prefix. eapply ExecF.evtF_cut with (P:=slot_note_preSAU F K SPE RNG d st m s sv fr fc).
  { destruct (Z.lt_ge_cases (mv_frame_end c) (mv_pc c+2)) as [SH|LG].
    - eapply slot_short_preparedSAU with (c:=c); eassumption.
    - destruct (Z.lt_ge_cases (zbyte_at (to_bytes (d_prog d)) (mv_pc c)) 16) as [GOOD|BAD].
      + eapply slot_valid_preparedSAU with (c:=c); first [assumption|lia].
      + eapply slot_range_preparedSAU with (c:=c); first [assumption|lia]. }
  intros ms (dn & cn & mn & fmt & line & args & A & ok & ra & r5 & r6 & r7 & r12 & r13 & r14 & r15 & r16 & r17
          & r20 & r22 & r24 & r28 & r29 & r30 & r31 & -> & MODEL & MCn & PRI & PRES & DCn & OB & NF
          & FMT & ARGS & RENDER & FLOAT & LEN & BYTES & TAIL).
  apply ExecF.evtF_done.
  lazymatch goal with |- ImplA.implMDA _ _ _ ?post ?machine =>
    unfold ImplA.implMDA at 1; rewrite MODEL;
    change (ImplA.implMDA RNG (bindD (DslPrimD.dsl_vnote psa_so set_so_psa DslZlib.Lz line)
                                  (fun _ => retD ok) dn) st post machine) end.
  eapply (ASpKitTDSAU.implMDA_bindDA RNG _ _ dn st
    (fun r st' R' ms' => dconstSAU K (snd r) /\ chk_midSAU librep hp AI F SPE RNG s sv m (ok,snd r) st' R' ms')).
  - eapply chk_note_to_midSAU with (K:=K) (c:=cn) (fmt:=fmt) (args:=args); eassumption.
  - intros [] dd ss rr msm OUT. apply ImplAKit.implMDA_ret. apply ExecF.evtF_done. exact OUT.
Qed.


Theorem V_slot_proofSAU :
  SAU_V_stmts.V_check_stmtSAU RESV zstepS zkill_def zkill_inf zkill_gz
    zser_def zser_inf zser_gz zser_fd librep hp AI 5.
Proof.
  unfold SAU_V_stmts.V_check_stmtSAU.
  intros F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31
         fr fc SP FP (c & MC) PRIV SLOTS DC DI ROOM FRM PC INPUT -> -> ->.
  set (Qmid := fun (r : bool * DS) st' R' ms' => dconstSAU K (snd r) /\
         chk_midSAU librep hp AI F SPE RNG s sv m r st' R' ms').
  eapply (ASpKitTDSAU.implMDA_bindDA RNG _ _ d st Qmid).
  - eapply slot_note_midSAU with (c:=c); eassumption.
  - intros v d' st' R' ms' (DC' & MID). eapply chk_finishSAU with (K:=K); eassumption.
Qed.
End SlotCaller.
