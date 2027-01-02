(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslRun.
Import -(notations) DslBytes DslRun.
From Stdlib Require Import ZArith NArith List Lia Bool Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_Vread32.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Section Alloc.
Context {St ptr T H : Type}.
Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
Variable tgt : DslTargetD St ptr T H.

Local Lemma alloc_note_inputsSAU (d : dstate ptr T H) (st : St) :
  4 <= d_fe d - d_pc d ->
  let want := digest_word32SAU (d_prog d) (d_pc d) in
  let got := alloc_this_repeat d in
  let ok := want =? got in
  vop_checkD get_so set_so tgt 7 d st =
  bindD (dsl_vnote get_so set_so (dtD_limits tgt)
           (s"expect alloc want=" ++ udecZ want ++ s" got=" ++ udecZ got ++
            s" " ++ pass_fail ok ++ [10]))
        (fun _ => retD ok) (sd_pc d (d_pc d + 4)) st.
Proof.
  intros room. cbv zeta.
  assert (avail : (4 <=? Z.to_N (d_fe d - d_pc d))%N = true)
    by (apply N.leb_le; lia).
  unfold vop_checkD.
  cbv beta iota zeta delta [DSL_VOP_DIGEST DSL_VOP_COUNT DSL_VOP_LAST DSL_VOP_LIVE DSL_VOP_SLOT DSL_VOP_OBJ DSL_VOP_ALLOC Z.eqb Pos.eqb].
  cbv beta iota zeta delta [fr_avail bindD pureD getD DslPrimD.ret mbind mret ITree.ebind ITree.bind fst snd].
  rewrite avail. cbn [negb]. rewrite (digest_read32SAU d st room).
  reflexivity.
Qed.


End Alloc.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.

Local Definition alloc_okSAU (short : bool) (want got : Z) : bool :=
  if short then false else (want =? got).
Local Definition alloc_lineSAU (short : bool) (want got : Z) : list Z :=
  if short then s"expect alloc short FAIL" ++ [10]
  else let ok := want =? got in s"expect alloc want=" ++ udecZ want ++ s" got=" ++ udecZ got ++ s" " ++ pass_fail ok ++ [10].
Local Definition alloc_fmtSAU (short : bool) :=
  if short then Printf_fmts.FMT_expect_alloc_short else Printf_fmts.FMT_expect_alloc.
Local Definition alloc_argsSAU (short : bool) (want got : Z) :=
  if short then [] else [Printf_model.PA_lu want; Printf_model.PA_lu got;
                         Printf_model.PA_s (pass_fail (want =? got))].

Local Lemma alloc_renderSAU short want got :
  0 <= want < 2^64 -> 0 <= got < 2^64 ->
  let fmt := alloc_fmtSAU short in let args := alloc_argsSAU short want got in
  let line := alloc_lineSAU short want got in
  Printf_lines.renders fmt args line /\ Printf_model.fp_calls (List.length fmt) fmt args = [] /\
  1 <= zlength line <= 239 /\ KitFacts.bytes_ok line.
Proof.
  intros WR GR. cbv zeta. unfold alloc_argsSAU, alloc_fmtSAU, alloc_lineSAU.
  destruct short.
  - split; [apply Printf_lines.line_expect_alloc_short|]. split; [reflexivity|].
    split; [vm_compute; intuition congruence|].
    apply KitFacts.bytes_ok_app; [apply KitFacts.bytes_ok_s|].
    apply KitFacts.bytes_ok_cons; [lia|apply KitFacts.bytes_ok_nil].
  - split; [apply Printf_lines.line_expect_alloc; assumption|].
    split; [reflexivity|].
    assert (digitBound : forall f x, (List.length (udigits_aux x f) <= f)%nat).
    { induction f as [|f IH]; intro x.
      - exact (Nat.le_refl O).
      - cbn [udigits_aux]. destruct (x =? 0); [apply Nat.le_0_l|].
        rewrite length_app. specialize (IH (x/10)); cbn [List.length]; lia. }
    assert (len24 : forall x, (List.length (udecZ x) <= 24)%nat).
    { intro x; unfold udecZ; destruct (x =? 0); [cbn; lia|exact (digitBound dec_fuel x)]. }
    pose proof (len24 want) as LW. pose proof (len24 got) as LG.
    unfold pass_fail. destruct (want =? got); split.
    all: first [unfold zlength; rewrite !length_app; cbn [List.length DslBytes.s]; lia
               |repeat first [apply KitFacts.bytes_ok_app | apply KitFacts.bytes_ok_udecZ
                             |apply KitFacts.bytes_ok_s | apply KitFacts.bytes_ok_cons; [lia|]
                             |apply KitFacts.bytes_ok_nil]].
Qed.

Section AllocModel.
Context {St ptr T H : Type}.
Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
Variable tgt : DslTargetD St ptr T H.
Local Lemma alloc_ready_modelSAU (d : dstate ptr T H) (st : St) :
  let p := d_pc d in let short := d_fe d - p <? 4 in
  let want := digest_word32SAU (d_prog d) p in let got := alloc_this_repeat d in
  vop_checkD get_so set_so tgt 7 d st =
    bindD (dsl_vnote get_so set_so (dtD_limits tgt) (alloc_lineSAU short want got))
          (fun _ => retD (alloc_okSAU short want got)) (if short then d else sd_pc d (p+4)) st.
Proof.
  cbv zeta. destruct (d_fe d - d_pc d <? 4) eqn:Short.
  - apply Z.ltb_lt in Short.
    assert (B : (4 <=? Z.to_N (d_fe d - d_pc d))%N = false) by (apply N.leb_gt; lia).
    unfold vop_checkD,fr_avail; unfold bindD at 1; unfold pureD.
    rewrite mbind_mret; cbn [fst snd].
    cbv beta iota zeta delta [DSL_VOP_DIGEST DSL_VOP_COUNT DSL_VOP_LAST DSL_VOP_LIVE DSL_VOP_SLOT DSL_VOP_OBJ DSL_VOP_ALLOC Z.eqb Pos.eqb].
    rewrite B; reflexivity.
  - apply Z.ltb_ge in Short. exact (alloc_note_inputsSAU get_so set_so tgt d st Short).
Qed.
End AllocModel.

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_aefF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Local Lemma alloc_entry_countSAU : forall (RNG : footprint)
  (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
  (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (bits : word) (n : Z),
  rw_cells psegsAUS m (PAEF_BLOCK + 4) [C4 bits; C4 (wz n)] -> 0 <= n < 2^31 ->
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  let back := wz (addr! (AddrAUS.f_target_run + 0x7b4)) in
  evtF psegsAUS RNG
    (fun ms => ms = MS (mkR back sp gp tp t0 t1 t2 s0 s1 (wz n) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F back fc None m (seg_rom psegsAUS))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz (addr! (AddrAUS.f_target_run + 0x7b0))) fc None m (seg_rom psegsAUS)).
Proof.
  intros until n. intros NC Hn RIMG. cbv zeta.
  zstep. eapply ExecF.evtF_cut.
  - apply (A_aefF.A_aef_count_spec RNG (wz (addr! (AddrAUS.f_target_run + 0x7b4)))
      sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m bits n NC Hn RIMG).
  - intros ms ->. apply ExecF.evtF_done.
    rewrite (ret_pc_even (addr! (AddrAUS.f_target_run + 0x7b4)))
      by (vm_compute; intuition congruence).
    reflexivity.
Qed.

From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.

Local Lemma alloc_short_noteSAU : forall (RNG : footprint) (V : Z) (c : vmc)
  (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s10 s11 t3 t4 t5 t6 : word)
  (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (bits : word) (n : Z),
  rw_cells psegsAUS m (PAEF_BLOCK + 4) [C4 bits; C4 (wz n)] -> 0 <= n < 2^31 ->
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  AddrAUS.img_hi <= V -> V + VSIZE <= 2^64 -> V mod 8 = 0 ->
  VAT psegsAUS m V c -> vmc_wf c -> rng RNG V VSIZE ->
  mv_pc c <= mv_frame_end c < mv_pc c + 4 ->
  evtF psegsAUS RNG
    (fun ms => exists b2 b3 b4 b5 b6 b7,
      ms = MS (mkR (wz (addr! (AddrAUS.f_target_run + 0x7d8))) sp gp tp t0 t1 t2 s0 s1
        (wz V) (wz AddrAUS.d___str__29) b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 (wz V) s10 s11 t3 t4 t5 t6)
        F (wz AddrAUS.f_dsl_vnote) fc None m (seg_rom psegsAUS))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 (wz V) s10 s11 t3 t4 t5 t6)
        F (wz (addr! (AddrAUS.f_target_run + 0x7b0))) fc None m (seg_rom psegsAUS)).
Proof.
  intros until n. intros NC NB IR VI VB VA VAT0 WF VR SHORT.
  eapply ExecF.evtF_cut.
  - eapply alloc_entry_countSAU with (n := n) (bits := bits); assumption.
  - intros ms ->.
    pose proof (wf_pc c WF) as PC. pose proof (wf_frame_end c WF) as FE.
    unfold zu64 in PC, FE. unfold VSIZE in VB, VR. vat_open VAT0.
    assert (0 <= AddrAUS.img_hi) by (vm_compute; discriminate).
    let finish := ltac:(apply ExecF.evtF_done; do 6 eexists; reflexivity) in
    do 14 first [solve [finish] | brF_t B | brF_f B | zstep].
Qed.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_u32_specA_r2 dsl_u32_specA_r2_proof dsl_u8_specA_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8 U_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.

Local Ltac alloc_at z :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ ?p _ _ _ _) => unify p (wz z) end.
Local Ltac alloc_step_to z :=
  do 24 first [alloc_at z | let b := fresh "Br" in brF_t b | let b := fresh "Br" in brF_f b | zstep]; alloc_at z.

Local Lemma alloc_delta_word x y :
  (bv_swrap 32 (x - bv_unsigned (sx32 (wz y))) mod 2^64) mod 2^32 =
  (x-y) mod 2^32.
Proof.
  assert (low : forall z, (z mod 2^64) mod 2^32 = z mod 2^32).
  { intro z. symmetry. apply Znumtheory.Zmod_div_mod; [lia | lia |].
    exists (2^32). reflexivity. }
  assert (signed : forall z, bv_swrap 32 z mod 2^32 = z mod 2^32).
  { intro z. unfold bv_swrap, bv_wrap.
    change (bv_modulus 32) with (2^32). change (bv_half_modulus 32) with (2^31).
    pose proof (Z.div_mod (z+2^31) (2^32) ltac:(lia)) as D.
    replace ((z+2^31) mod 2^32-2^31) with (z + (-((z+2^31)/(2^32)))*(2^32)) by lia.
    apply Z_mod_plus_full. }
  rewrite low, signed. unfold sx32. rewrite !unsigned_lit_wrap.
  rewrite (Zminus_mod x), low, signed, low, <- Zminus_mod. reflexivity.
Qed.

Section AllocLong.
Context {rc : RunConst.runConstT}.
Local Lemma alloc_long_noteSAU : forall (RNG : footprint) (V sp lo : Z) (c : vmc) (payload : list byte)
  (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s10 s11 t3 t4 t5 t6 : word)
  (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (bits : word) (n : Z),
  rw_cells psegsAUS m (PAEF_BLOCK + 4) [C4 bits; C4 (wz n)] -> 0 <= n < 2^31 ->
  VAT psegsAUS m V c -> u8ro psegsAUS m (mv_prog c) payload ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegsAUS m ->
  U_u8.u8_pre V c payload -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS m lo sp ->
  lo + 48 <= sp -> RunConst.ATOP <= lo -> (sp <= V \/ V + VSIZE <= sp - 48) ->
  mv_prog c + mv_prog_len c <= lo -> 0 < mv_prog_len c -> shbase_ok psegsAUS m ->
  shz0 psegsAUS m V VSIZE -> shz psegsAUS m (mv_prog c) (mv_prog_len c) ->
  amem_rng V VSIZE -> amem_rng (mv_prog c) (mv_prog_len c) -> AddrAUS.img_hi <= V ->
  rng RNG lo (sp-lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG V VSIZE ->
  rng RNG (shadow_of V) (Z.of_nat (nshz V VSIZE)) -> rng RNG (mv_prog c) (mv_prog_len c) ->
  rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c))) ->
  4 <= mv_frame_end c - mv_pc c ->
  let want := U_u32.u32_val c payload in
  let got := (n - mv_alloc_base c) mod 2^32 in
  let txt := if want =? got then AddrAUS.d_dsl____str__7 else AddrAUS.d_dsl____str__8 in
  evtF psegsAUS RNG
    (fun ms => exists b5 b6 b7 b8 m',
      ms = MS (mkR (wz (addr! (AddrAUS.f_target_run + 0xae8))) (wz sp) gp tp t0 t1 t2 s0 s1
        (wz V) (wz AddrAUS.d___str__30) (wz want) (wz got) (wz txt) b5 b6 b7
        s2 s3 (wz got) s5 (wz want) s7 b8 (wz V) s10 s11 t3 t4 t5 t6)
        F (wz AddrAUS.f_dsl_vnote) fc None m' (seg_rom psegsAUS) /\
      VAT psegsAUS m' V (set_pc c (U_u32.u32_pc c payload)) /\
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(V+16,V+24);(sp-48,sp)] m m' /\
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' /\
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegsAUS m' /\
      u8ro psegsAUS m' (mv_prog c) payload /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS m' lo sp)
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 (wz V) s10 s11 t3 t4 t5 t6)
      F (wz (addr! (AddrAUS.f_target_run + 0x7b0))) fc None m (seg_rom psegsAUS)).
Proof.
  intros until n. intros NC NB VAT0 PROG MI PRE STK STACK TOP SEP PL POS SB SZV SZP AV AP VI RS IR VR SV PR PS ROOM.
  pose proof PRE as (WF & AL & VB0 & VB & _ & CUR & _).
  pose proof (wf_pc c WF) as PC. pose proof (wf_frame_end c WF) as FE.
  pose proof (wf_alloc_base c WF) as BASE. unfold zu64, zu32 in PC, FE, BASE.
  pose proof VAT0 as RAW. vat_open RAW.
  eapply ExecF.evtF_cut.
  - eapply alloc_entry_countSAU with (n := n) (bits := bits); assumption.
  - intros ms ->. cbv zeta. lazymatch goal with |- evtF _ _ ?post _ => set (Post := post) end.
    unfold VSIZE in VB, VR. alloc_step_to dsl_u32_specA_r2.A_DSL_U32.
    eapply ExecF.evtF_cut.
    + eapply (dsl_u32_specA_r2_proof.dsl_u32_specA_r2_proof
        dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof RNG sp V c payload lo m F fc); assumption.
    + intros ms (y1 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & mn & -> & MU & WM & MI1 & VAT1 & RO1 & ST1 & _).
      lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc ?r) _ _ _ _) =>
        let k := eval vm_compute in (bv_unsigned r) in change r with (wz k);
        rewrite (ret_pc_even k) by (vm_compute; intuition congruence) end.
      set (want := U_u32.u32_val c payload).
      set (got := (n - mv_alloc_base c) mod 2^32).
      pose proof (proj1 (U_u32.u32_bounds (mv_frame_end c) payload (mv_pc c) CUR)) as WR.
      change (0 <= want < 2^32) in WR.
      assert (GR : 0 <= got < 2^32) by (apply Z.mod_pos_bound; lia).
      pose proof VAT1 as RAW1. vat_open RAW1.
      cbv zeta. fold got want.
      destruct (Z.eqb_spec want got) as [EQ|NE].
      all: repeat first [progress rewrite USpTac.sx32_small by lia | progress brF_t B | progress brF_f B |
        tryif alloc_at constr:(AddrAUS.f_dsl_vnote) then fail else zstep].
      all: lazymatch goal with |- evtF _ _ _ (MS _ _ (if bv_eqb _ (wz ?e) then _ else _) _ _ _ _) =>
        replace e with got by (symmetry; apply alloc_delta_word) end.
      all: alloc_step_to constr:(AddrAUS.f_dsl_vnote).
      all: apply ExecF.evtF_done; unfold Post; cbv beta iota zeta; fold want got;
        first [rewrite (proj2 (Z.eqb_eq _ _) EQ) | rewrite (proj2 (Z.eqb_neq _ _) NE)];
        do 4 eexists; exists mn; split; [reflexivity|repeat first [assumption | split]].
Qed.


End AllocLong.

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

#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_vop_libA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Driver.
Local Lemma alloc_payloadSAU bs p fe :
  Forall (fun x => 0 <= x < 256) bs -> 0 <= p -> p+4 <= fe ->
  U_u32.u32_fun fe (to_bytes bs) p = (digest_word32SAU bs p,p+4).
Proof.
  intros FB PP ROOM. unfold U_u32.u32_fun,U_u32.obyte.
  repeat lazymatch goal with |- context [if ?x <? ?y then _ else _] =>
    let B := fresh in assert (B : (x <? y) = true) by (apply Z.ltb_lt; lia);
    rewrite B; clear B; cbv beta iota zeta end.
  repeat rewrite A_vop_libA.zbyte_at_to_bytesSA by (first [exact FB|lia]).
  replace (p+1+1+1+1) with (p+4) by lia. replace (p+1+1+1) with (p+3) by lia.
  replace (p+1+1) with (p+2) by lia. f_equal.
  change (znth bs p + 256*znth bs (p+1) + 65536*znth bs (p+2) + 16777216*znth bs (p+3) =
          znth bs p + znth bs (p+1)*256 + znth bs (p+2)*65536 + znth bs (p+3)*16777216).
  ring.
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpKitSAU ASpCloseSAU ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA ASpKitTDSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_V_stmts SAU_VNoteSite.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_Vkit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.

Local Definition alloc_resumeSAU (ok : bool) (ra s4 s6 : word) : Prop :=
  (ok = false /\ ra = wz SAU_Vkit.SAU_K_R_SHORT) \/
  exists got want : Z, 0 <= got < 2^64 /\ 0 <= want < 2^64 /\
    ra = wz SAU_Vkit.SAU_K_R_TDA /\ s4 = wz got /\ s6 = wz want /\ ok = (want =? got).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ASpKitFSAU ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_Vchk_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_VOP_note_budget.
Section AllocCaller.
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
#[local] Abbreviation DT := (DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf zkill_gz
                                              zser_def zser_inf zser_gz zser_fd).

Local Definition alloc_note_preSAU F K SPE RNG (d : DS) st m s sv fr fc (ms : machine_state) : Prop :=
  exists (dn : DS) (c : vmc) (mn : mem) (fmt line : list Z) (args : list Printf_model.parg)
         (A : Z) (ok : bool) (ra r5 r6 r7 r12 r13 r14 r15 r16 r17 r20 r22 r24 r28 r29 r30 r31 : word),
   ms = MS (lregsSAU F SPE ra r5 r6 r7 (wz (V_A F)) (wz A) r12 r13 r14 r15 r16 r17 r20 r22 r24 r28 r29 r30 r31)
           fr (wz SAU_DSL_VNOTE) fc None mn (seg_rom psegsAUS) /\
   vop_checkD psa_so set_so_psa DT 7 d st =
     bindD (dsl_vnote psa_so set_so_psa DslZlib.Lz line) (fun _ => retD ok) dn st /\
   MemInvAc librep hp AI F RNG dn st mn c /\ sprivSAU F SPE s sv mn /\ presFA AI F (winFSAU F SPE) m mn /\
   dconstSAU K dn /\ d_out_bytes dn + 239 < 2^63 /\ d_n_fail dn + 2 < 2^63 /\
   SAU_VNoteSite.vnote_fmtSAU A fmt = true /\ SAU_VNoteSite.vnote_argsSAU [r12;r13;r14;r15;r16;r17] args /\
   Printf_lines.renders fmt args line /\ Printf_model.fp_calls (List.length fmt) fmt args = [] /\
   1 <= zlength line <= 239 /\ KitFacts.bytes_ok line /\ alloc_resumeSAU ok ra r20 r22.

Local Lemma alloc_prepareSAU : forall F K SPE RNG (d : DS) st m s sv c
    (x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word) fr fc,
  spctx_okSAU F K SPE -> fpA F RNG -> MemInvAc librep hp AI F RNG d st m c ->
  sprivSAU F SPE s sv m -> dconstSAU K d -> SAU_V_stmts.aroomSAU d -> 1 <= d_pc d ->
  ExecF.evtF psegsAUS RNG (alloc_note_preSAU F K SPE RNG d st m s sv fr fc)
    (MS (lregsSAU F SPE x1 x5 x6 x7 (wz SAU_V_stmts.SAU_V_ALLOC) (wz SAU_VOP_TABLE) (wz 7)
                  x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31) fr
        (wz SAU_V_stmts.SAU_V_ALLOC) fc None m (seg_rom psegsAUS)).

Proof.
  intros F K SPE RNG d st m s sv c x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31
         fr fc SP FP MC PRIV DC (NF & OUT & NCHK) PC.
  pose proof MC as X. apply MemInvAc_iff in X. destruct X as (la & lbl & err & INV).
  pose proof INV as (_ & _ & WF & _). pose proof (vw_cur _ WF) as (C0 & C1 & C2).
  pose proof INV as (_ & _ & _ & _ & _ & _ & _ & AEF & _).
  destruct AEF as (_ & CNT2 & _). pose proof (vw_alloc_n _ WF) as NB.
  assert (STACK : stk psegsAUS m (ac_lo F) (ac_sp F)).
  { clear - INV. repeat match goal with H : _ /\ _ |- _ => destruct H end. assumption. }
  destruct (SAU_Vkit.vop_ctx_ofSAU librep hp AI F K SPE RNG d st m c SP FP MC ltac:(lia)) as (C & REL & _).
  assert (EP : mv_pc c = d_pc d) by (clear - REL; unfold vm_rel in REL; tauto).
  assert (EE : mv_frame_end c = d_fe d) by (clear - REL; unfold vm_rel in REL; tauto).
  assert (EB : mv_alloc_base c = d_alloc_base d) by (clear - REL; unfold vm_rel in REL; tauto).
  close_ctxSAU F K SPE SP.
  destruct C as (CI & CB & CA & CV & CW & CM & CR & READ & LEN & CUR & END_ & PSZ & PAM
                 & PFR & PFS & SEP & SSEP & VSZ0 & VFS & SVSEP & BASE & POS & BELOW & SFR).
  set (pl := to_bytes (d_prog d)) in *.
  assert (Vpositive : 0 < V_A F) by (unfold V_A, SAU_V_OFF; lia).
  assert (PRE : U_u8.u8_pre (V_A F) c pl) by (unfold U_u8.u8_pre; repeat first [assumption | split]).
  assert (PS : shz psegsAUS m (mv_prog c) (mv_prog_len c)) by (apply shz0_shz; [lia|lia|exact PSZ]).
  pose proof FP as (_ & _ & IMGR & _).

  set (p := U_u32.u32_pc c pl).
  set (want := U_u32.u32_val c pl).
  set (got := (d_alloc_n d - mv_alloc_base c) mod 2^32).
  set (short := mv_frame_end c - mv_pc c <? 4).
  pose proof (U_u32.u32_bounds (mv_frame_end c) pl (mv_pc c) CUR) as U.
  change (0 <= want < 2^32 /\ mv_pc c <= p <= mv_frame_end c) in U.
  destruct U as (BW & BP). assert (BG : 0 <= got < 2^32) by (apply Z.mod_pos_bound; lia).
  assert (WR : 0 <= want < 2^64) by lia. assert (GR : 0 <= got < 2^64) by lia.
  assert (EG : alloc_this_repeat d = got) by (unfold alloc_this_repeat,got; rewrite DslBytes.m32_mod,EB; reflexivity).
  assert (TEST : (d_fe d - d_pc d <? 4) = short) by (unfold short; rewrite EP,EE; reflexivity).
  assert (MODEL : vop_checkD psa_so set_so_psa DT 7 d st =
    bindD (dsl_vnote psa_so set_so_psa DslZlib.Lz (alloc_lineSAU short want got))
          (fun _ => retD (alloc_okSAU short want got)) (if short then d else sd_pc d p) st).
  { refine (eq_trans (alloc_ready_modelSAU psa_so set_so_psa DT d st) _). cbv zeta.
    change (dtD_limits DT) with DslZlib.Lz. rewrite TEST, EG.
    destruct short; [reflexivity|].
    pose proof (alloc_payloadSAU (d_prog d) (d_pc d) (d_fe d) (vw_prog _ WF) ltac:(lia)
      ltac:(apply Z.ltb_ge in TEST; lia)) as B.
    unfold want,p,U_u32.u32_val,U_u32.u32_pc,pl. rewrite EP, EE, B. reflexivity. }
  destruct (alloc_renderSAU short want got WR GR) as (REND & NOFP & LN & BYTES).
  destruct short eqn:SS.
  - assert (ROOM : mv_pc c <= mv_frame_end c < mv_pc c + 4) by (unfold short in SS; apply Z.ltb_lt in SS; lia).
    eapply ExecF.evtF_cut.
    { eapply alloc_short_noteSAU with (bits:=wz (d_sched32 d)) (n:=d_alloc_n d) (c:=c); eassumption. }
    intros ms (r12 & r13 & r14 & r15 & r16 & r17 & ->). apply ExecF.evtF_done.
    unfold alloc_note_preSAU.
    exists d,c,m,(alloc_fmtSAU true),(alloc_lineSAU true want got),(alloc_argsSAU true want got),
      AddrAUS.d___str__29,false. do 17 eexists. split; [reflexivity|].
    split; [exact MODEL|]. split; [exact MC|]. split; [exact PRIV|]. split; [apply presFA_refl|].
    split; [exact DC|]. split; [lia|]. split; [lia|]. split; [vm_compute; reflexivity|].
    split; [exact I|]. split; [exact REND|]. split; [exact NOFP|]. split; [exact LN|]. split; [exact BYTES|].
    left; split; reflexivity.
  - assert (ROOM : 4 <= mv_frame_end c - mv_pc c) by (unfold short in SS; apply Z.ltb_ge in SS; lia).
    assert (S48 : ac_lo F + 48 <= ac_sp F) by (unfold ARM_STACK_A in ALS; lia).
    assert (SAFEV : ac_sp F <= V_A F \/ V_A F + VSIZE <= ac_sp F - 48)
      by (right; unfold VSIZE,SAU_V_SIZE in *; lia).
    assert (PNE : 0 < mv_prog_len c) by lia.
    eapply ExecF.evtF_cut.
    { eapply alloc_long_noteSAU with (bits:=wz (d_sched32 d)) (n:=d_alloc_n d) (c:=c) (payload:=pl) (lo:=ac_lo F);
        first [eassumption|lia]. }
    cbv zeta. intros ms (r15 & r16 & r17 & r24 & mn & -> & VATn & MU & WM & MI & RDn & ST).
    assert (WIN : win_vs F (ac_sp F-48) [(V_A F+16,V_A F+24);(ac_sp F-48,ac_sp F)]).
    { constructor; [left; cbn; unfold SAU_V_SIZE; lia | constructor; [right; cbn; lia | constructor]]. }
    destruct (SAU_Vkit.minv_advanceSAU librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF
      F K SPE RNG d st m mn s sv c p _ (ac_sp F-48) SP PRIV DC MC ltac:(lia) VATn MU WM WIN
      ltac:(unfold ARM_STACK_A in ALS; lia) ltac:(lia) MI ST) as ((cn & MCn) & PRI & PRES & DCn & _).
    apply ExecF.evtF_done. unfold alloc_note_preSAU.
    exists (sd_pc d p),cn,mn,(alloc_fmtSAU false),(alloc_lineSAU false want got),(alloc_argsSAU false want got),
      AddrAUS.d___str__30,(want =? got). do 17 eexists. split; [reflexivity|].
    split; [exact MODEL|]. split; [exact MCn|]. split; [exact PRI|]. split; [exact PRES|].
    split; [exact DCn|]. split; [change (d_out_bytes d + 239 < 2^63); lia|].
    split; [change (d_n_fail d + 2 < 2^63); lia|]. split; [vm_compute; reflexivity|].
    split.
    { change (SAU_VNoteSite.vnote_argsSAU
      [wz want;wz got;wz (if want =? got then AddrAUS.d_dsl____str__7 else AddrAUS.d_dsl____str__8);r15;r16;r17]
      (alloc_argsSAU false want got)). cbn [alloc_argsSAU SAU_VNoteSite.vnote_argsSAU SAU_VNoteSite.vnote_argSAU].
      split; [split; [exact WR|apply unsigned_lit; lia]|]. split; [split; [exact GR|apply unsigned_lit; lia]|].
      split; [destruct (want =? got); vm_compute; reflexivity|exact I]. }
    split; [exact REND|]. split; [exact NOFP|]. split; [exact LN|]. split; [exact BYTES|].
    right. exists got,want. repeat split; first [assumption|reflexivity|lia].
Qed.

Hypothesis HVNOTE : SAU_VOP_note_budget.VOP_note_callerSAU librep hp AI.

Local Lemma alloc_returnSAU F SPE ok ra r20 r22 r24 :
  alloc_resumeSAU ok ra r20 r22 -> chk_backSAU F SPE ok ra r20 r22 r24.
Proof.
  intros [(-> & ->) | (got & want & GR & WR & -> & -> & -> & ->)];
    unfold chk_backSAU; intros R' fr' fc' m' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6.
  - rewrite (ret_pc_even SAU_Vkit.SAU_K_R_SHORT) by (vm_compute; intuition congruence).
    apply SAU_Vkit.trSAU_Rshort. apply ExecF.evtF_done; do 19 eexists; reflexivity.
  - rewrite (ret_pc_even SAU_Vkit.SAU_K_R_TDA) by (vm_compute; intuition congruence).
    eapply (SAU_Vkit.trSAU_Rtda R' _ F SPE got want); [exact GR|exact WR|].
    apply ExecF.evtF_done; do 19 eexists; reflexivity.
Qed.

Theorem V_alloc_proofSAU :
  SAU_V_stmts.V_check_stmtSAU RESV zstepS zkill_def zkill_inf zkill_gz
    zser_def zser_inf zser_gz zser_fd librep hp AI 7.
Proof.
  unfold SAU_V_stmts.V_check_stmtSAU.
  intros F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31
         fr fc SP FP (c & MC) PRIV SLOTS DC DI ROOM FRM PC INPUT -> -> ->.
  eapply A_zallocA.implMDA_prefix. eapply ExecF.evtF_cut.
  { exact (alloc_prepareSAU F K SPE RNG d st m s sv c x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31
             fr fc SP FP MC PRIV DC ROOM PC). }
  intros ms (dn & cn & mn & fmt & line & args & A & ok & ra & r5 & r6 & r7 & r12 & r13 & r14 & r15 & r16 & r17
        & r20 & r22 & r24 & r28 & r29 & r30 & r31 & -> & MODEL & MCn & PRI & PRES & DCn & OB & NF
        & FMT & ARGS & RENDER & FLOAT & LEN & BYTES & TAIL).
  apply ExecF.evtF_done.
  set (Qmid := fun (r : bool * DS) st' R' ms' => dconstSAU K (snd r) /\
         chk_midSAU librep hp AI F SPE RNG s sv m r st' R' ms').
  eapply (ASpKitTDSAU.implMDA_bindDA RNG _ _ d st Qmid).
  2:{ intros v d' st' R' ms' (DC' & MID). eapply chk_finishSAU with (K:=K); eassumption. }
  lazymatch goal with |- ImplA.implMDA _ _ _ _ ?msn =>
    unfold ImplA.implMDA at 1; rewrite MODEL;
    change (ImplA.implMDA RNG (bindD (dsl_vnote psa_so set_so_psa DslZlib.Lz line)
                                  (fun _ => retD ok) dn) st Qmid msn) end.
  eapply (ASpKitTDSAU.implMDA_bindDA RNG _ _ dn st
             (fun r st1 R1 ms1 => Qmid (ok,snd r) st1 R1 ms1)).
  - eapply (chk_note_to_midSAU librep hp AI) with (K:=K) (s:=s) (sv:=sv) (m0:=m)
        (c:=cn) (fmt:=fmt) (args:=args) (ok:=ok); first [assumption | apply alloc_returnSAU; exact TAIL].
  - intros [] d' st' R' ms' OUT. apply ImplAKit.implMDA_ret. apply ExecF.evtF_done. exact OUT.
Qed.

End AllocCaller.
