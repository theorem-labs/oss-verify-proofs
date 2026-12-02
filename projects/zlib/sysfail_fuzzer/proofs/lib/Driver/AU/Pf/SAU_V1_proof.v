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

Section Digest.
Context {St ptr T H : Type}.
Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
Variable tgt : DslTargetD St ptr T H.

Local Lemma digest_note_inputsSAU (d : dstate ptr T H) (st : St) :
  8 <= d_fe d - d_pc d ->
  let p := d_pc d in
  let lo := digest_word32SAU (d_prog d) p in
  let hi := digest_word32SAU (d_prog d) (p+4) in
  let want := lo + 4294967296 * hi in
  let got := d_digest d in
  let ok := want =? got in
  vop_checkD get_so set_so tgt 1 d st =
  bindD (dsl_vnote get_so set_so (dtD_limits tgt)
           (s"expect digest want=" ++ hex16 want ++ s" got=" ++ hex16 got ++
            s" " ++ pass_fail ok ++ [10]))
        (fun _ => retD ok) (sd_pc d (p+8)) st.
Proof.
  intros room. cbv zeta.
  assert (avail : (8 <=? Z.to_N (d_fe d - d_pc d))%N = true)
    by (apply N.leb_le; lia).
  unfold vop_checkD. change (1 =? DSL_VOP_DIGEST) with true.
  cbv beta iota zeta delta [fr_avail bindD pureD mbind mret ITree.ebind ITree.bind fst snd].
  rewrite avail.
  cbv beta iota zeta delta [negb dsl_u64 bindD mbind fst snd].
  rewrite (digest_read32SAU d st) by lia.
  cbv beta iota zeta delta [mret ITree.ebind ITree.bind fst snd].
  rewrite (digest_read32SAU (sd_pc d (d_pc d + 4)) st)
    by (change (4 <= d_fe d - (d_pc d + 4)); lia).
  cbv beta iota zeta delta [getD DslPrimD.ret retD mret ITree.ebind ITree.bind fst snd].
  replace (d_pc d + 8) with (d_pc d + 4 + 4) by lia.
  reflexivity.
Qed.
End Digest.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.

Local Definition digest_okSAU (short : bool) (want got : Z) : bool :=
  if short then false else (want =? got).
Local Definition digest_lineSAU (short : bool) (want got : Z) : list Z :=
  if short then s"expect digest short FAIL" ++ [10]
  else let ok := want =? got in s"expect digest want=" ++ hex16 want ++ s" got=" ++ hex16 got ++ s" " ++ pass_fail ok ++ [10].
Local Definition digest_fmtSAU (short : bool) :=
  if short then Printf_fmts.FMT_expect_digest_short else Printf_fmts.FMT_expect_digest.
Local Definition digest_argsSAU (short : bool) (want got : Z) :=
  if short then [] else [Printf_model.PA_lu want; Printf_model.PA_lu got;
                         Printf_model.PA_s (pass_fail (want =? got))].

Local Lemma digest_renderSAU short want got :
  0 <= want < 2^64 -> 0 <= got < 2^64 ->
  let fmt := digest_fmtSAU short in let args := digest_argsSAU short want got in
  let line := digest_lineSAU short want got in
  Printf_lines.renders fmt args line /\ Printf_model.fp_calls (List.length fmt) fmt args = [] /\
  1 <= zlength line <= 239 /\ KitFacts.bytes_ok line.
Proof.
  intros WR GR. cbv zeta. unfold digest_argsSAU, digest_fmtSAU, digest_lineSAU.
  destruct short.
  - split; [apply Printf_lines.line_expect_digest_short|]. split; [reflexivity|].
    split; [vm_compute; intuition congruence|].
    apply KitFacts.bytes_ok_app; [apply KitFacts.bytes_ok_s|].
    apply KitFacts.bytes_ok_cons; [lia|apply KitFacts.bytes_ok_nil].
  - split; [apply Printf_lines.line_expect_digest; assumption|].
    split; [reflexivity|].
    assert (len16 : forall x, List.length (hex16 x) = 16%nat) by reflexivity.
    unfold pass_fail. destruct (want =? got); split.
    all: first [unfold zlength; rewrite !length_app, !len16; cbn [List.length DslBytes.s]; lia
               |repeat first [apply KitFacts.bytes_ok_app | apply KitFacts.bytes_ok_hex16
                             |apply KitFacts.bytes_ok_s | apply KitFacts.bytes_ok_cons; [lia|]
                             |apply KitFacts.bytes_ok_nil]].
Qed.

Section DigestModel.
Context {St ptr T H : Type}.
Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
Variable tgt : DslTargetD St ptr T H.
Local Lemma digest_ready_modelSAU (d : dstate ptr T H) (st : St) :
  let p := d_pc d in let short := d_fe d - p <? 8 in
  let want := digest_word32SAU (d_prog d) p + 4294967296 * digest_word32SAU (d_prog d) (p+4) in
  let got := d_digest d in
  vop_checkD get_so set_so tgt 1 d st =
    bindD (dsl_vnote get_so set_so (dtD_limits tgt) (digest_lineSAU short want got))
          (fun _ => retD (digest_okSAU short want got)) (if short then d else sd_pc d (p+8)) st.
Proof.
  cbv zeta. destruct (d_fe d - d_pc d <? 8) eqn:Short.
  - apply Z.ltb_lt in Short.
    assert (B : (8 <=? Z.to_N (d_fe d - d_pc d))%N = false) by (apply N.leb_gt; lia).
    unfold vop_checkD. change (1 =? DSL_VOP_DIGEST) with true.
    cbv beta iota zeta delta [fr_avail bindD pureD mbind mret ITree.ebind ITree.bind fst snd].
    rewrite B. reflexivity.
  - apply Z.ltb_ge in Short. exact (digest_note_inputsSAU get_so set_so tgt d st Short).
Qed.
End DigestModel.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_vop_libA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u32.

Local Lemma digest_operand_reprSAU (c : vmc)
    (d : dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) (st : ModelA.PStateA) :
  mv_pc c = d_pc d -> mv_frame_end c = d_fe d -> vm_wf d -> 8 <= d_fe d - d_pc d ->
  let p := d_pc d in let bs := d_prog d in let payload := to_bytes bs in
  let c1 := set_pc c (U_u32.u32_pc c payload) in
  (digest_word32SAU bs p + 4294967296 * digest_word32SAU bs (p+4), p+8) =
  (U_u32.u32_val c payload + 4294967296 * U_u32.u32_val c1 payload, U_u32.u32_pc c1 payload).
Proof.
  intros PC FE WF ROOM. cbv zeta.
  set (want := digest_word32SAU (d_prog d) (d_pc d) +
               4294967296 * digest_word32SAU (d_prog d) (d_pc d + 4)).
  pose proof (vw_cur _ WF) as CUR.
  pose proof (A_vop_libA.dsl_u64_evalSA d st) as RUN.
  rewrite (A_vop_libA.u64DSA_u32x2SA d c _ (vw_prog _ WF) ltac:(lia) eq_refl FE PC) in RUN.
  assert (DECODE : @dsl_u64 ModelA.PStateA AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj d st =
                  mret (want, sd_pc d (d_pc d + 8)) st).
  { cbv beta iota zeta delta [dsl_u64 bindD mbind fst snd].
    rewrite (digest_read32SAU d st) by lia.
    cbv beta iota zeta delta [mret ITree.ebind ITree.bind fst snd].
    rewrite (digest_read32SAU (sd_pc d (d_pc d + 4)) st) by (change (4 <= d_fe d - (d_pc d+4)); lia).
    replace (d_pc d+8) with (d_pc d+4+4) by lia. reflexivity. }
  rewrite DECODE in RUN.
  exact (f_equal (fun t => match t with
     | ITree.Ret (ITree.Exc.Ok ((val, dn), _)) => (val, d_pc dn)
     | _ => (0,0) end) RUN).
Qed.

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame MState PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_u32_specA_r2 dsl_u32_specA_r2_proof dsl_u8_specA_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8 U_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation WZ z := (Z_to_bv 64 z).

Local Ltac digest_at dest :=
  lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ ?pc _ _ _ _) => unify pc (WZ dest) end.
Local Ltac digest_return_pc :=
  lazymatch goal with
  | |- ExecF.evtF _ _ _ (MS _ _ (ret_pc ?r) _ _ _ _) =>
      let k := eval vm_compute in (bv_unsigned r) in
      change r with (WZ k); rewrite (ret_pc_even k) by (vm_compute; intuition congruence)
  | |- ExecF.evtF _ _ _ (MS _ _ ?pc _ _ _ _) =>
      let k := eval vm_compute in (bv_unsigned pc) in change pc with (WZ k)
  end.
Local Ltac digest_seek_u32 :=
  do 12 first [digest_at dsl_u32_specA_r2.A_DSL_U32 | zstep
    | lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ ?pc _ _ _ _) =>
        let off := eval vm_compute in (bv_unsigned pc - AddrAUS.f_target_run) in
        let known := eval vm_compute in ((0x854 <=? off) && (off <=? 0x880))%bool in
        lazymatch known with true => fail 2 "digest walk blocked at target_run offset" off
                           | false => fail 2 "digest walk outside body before u32" end
      end];
  digest_at dsl_u32_specA_r2.A_DSL_U32.
Local Ltac digest_join lo hi :=
  first [progress rewrite (shl_mod64_small hi 32) by lia
        |progress rewrite (shl_mod64_small lo 32) by lia
        |progress rewrite (lor_pow2 32 lo hi) by lia
        |rewrite (Z.lor_comm lo (hi * 2^32)), (lor_pow2 32 lo hi) by lia
        |progress rewrite Z.shiftr_div_pow2 by lia
        |progress rewrite Z.div_mul by lia
        |progress rewrite Z.mod_small by lia].

Section DigestMachine.
Context {rc : runConstT}.

Local Lemma digest_at_noteSAU :
  forall (RNG : ExecF.footprint) (sp vA base : Z) (c : vmc) (payload : list byte)
    (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x13 x14 x15 x16 x17
     x20 x22 x23 x24 x28 x29 x30 x31 : word),
  VAT psegsAUS m vA c -> u8ro psegsAUS m (mv_prog c) payload ->
  Mem.mem_inv psegsAUS m -> U_u8.u8_pre vA c payload ->
  stk psegsAUS m base sp -> base + 48 <= sp -> ATOP <= base ->
  (sp <= vA \/ vA + VSIZE <= sp - 48) -> mv_prog c + mv_prog_len c <= base ->
  0 < mv_prog_len c -> shbase_ok psegsAUS m -> shz0 psegsAUS m vA VSIZE ->
  shz psegsAUS m (mv_prog c) (mv_prog_len c) ->
  amem_rng vA VSIZE -> amem_rng (mv_prog c) (mv_prog_len c) ->
  AddrAUS.img_hi <= vA -> ExecF.rng RNG base (sp-base) ->
  ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  ExecF.rng RNG vA VSIZE -> ExecF.rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
  ExecF.rng RNG (mv_prog c) (mv_prog_len c) ->
  ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c))) ->
  let short := mv_frame_end c - mv_pc c <? 8 in
  let c1 := set_pc c (U_u32.u32_pc c payload) in
  let c2 := set_pc c1 (U_u32.u32_pc c1 payload) in
  let want := U_u32.u32_val c payload + 4294967296 * U_u32.u32_val c1 payload in
  let regs := fun a1 a5 a6 a7 a10 a11 a12 a13 a14 a15 a16 a17 a20 a22 a24 a28 a29 a30 a31 =>
    mkR a1 (WZ sp) x3 x4 a5 a6 a7 x8 (WZ sp) a10 a11 a12 a13 a14 a15 a16 a17
      (WZ (vA+192)) (WZ 16) a20 (WZ SHB) a22 x23 a24 (WZ vA) (WZ 1) (WZ (vA+576)) a28 a29 a30 a31 in
  let ra := AddrAUS.f_target_run + (if short then 0x7d8 else 0xae8) in
  let fmt := if short then AddrAUS.d_dsl____str__5 else AddrAUS.d_dsl____str__6 in
  ExecF.evtF psegsAUS RNG
    (fun ms => exists (a5 a6 a7 a12 a13 a14 a15 a16 a17 a20 a22 a24 a28 a29 a30 a31 : word)
                      (mn : word -> option byte),
      ms = MS (regs (WZ ra) a5 a6 a7 (WZ vA) (WZ fmt) a12 a13 a14 a15 a16 a17 a20 a22
                    a24 a28 a29 a30 a31) FR (WZ AddrAUS.f_dsl_vnote) fc None mn (seg_rom psegsAUS) /\
      (if short then mn = m else
        a12 = WZ want /\ a13 = WZ (mv_digest c) /\
        a14 = WZ (if want =? mv_digest c then AddrAUS.d_dsl____str__7 else AddrAUS.d_dsl____str__8) /\
        a20 = WZ (mv_digest c) /\ a22 = WZ want) /\
      VAT psegsAUS mn vA (if short then c else c2) /\ munch [(vA+16,vA+24);(sp-48,sp)] m mn /\
      wmono psegsAUS m mn /\ Mem.mem_inv psegsAUS mn /\ stk psegsAUS mn base sp)
    (MS (regs x1 x5 x6 x7 (WZ (AddrAUS.f_target_run+0x6f0)) (WZ AddrAUS.a_target_run_6) (WZ 1) x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
        FR (WZ (AddrAUS.f_target_run+0x6f0)) fc None m (seg_rom psegsAUS)).
Proof.
  intros RNG sp vA base c payload m FR fc x1 x3 x4 x5 x6 x7 x8 x13 x14 x15 x16 x17
    x20 x22 x23 x24 x28 x29 x30 x31 V RO MI PRE ST SPACE BASE APART PB PL SB SZV SZP AMV AMP
    IMG RS RI RV RSV RP RSP.
  cbv beta zeta.
  set (c1 := set_pc c (U_u32.u32_pc c payload)) in *.
  set (lv := U_u32.u32_val c payload) in *.
  set (hv := U_u32.u32_val c1 payload) in *.
  pose proof PRE as (WF & AL & VP & VB & LEN & CUR & FE & POS & SEP).
  pose proof (U_u32.u32_bounds (mv_frame_end c) payload (mv_pc c) CUR) as B1.
  change (0 <= lv < 2^32 /\ mv_pc c <= U_u32.u32_pc c payload <= mv_frame_end c) in B1.
  assert (WF1 : vmc_wf c1) by (apply U_u32.u32_wf; assumption).
  assert (PRE1 : U_u8.u8_pre vA c1 payload).
  { split; [exact WF1|]. cbn [c1 set_pc mv_pc mv_prog mv_prog_len mv_frame_end].
    repeat first [assumption | split | lia]. }
  assert (CUR1 : mv_pc c1 <= mv_frame_end c1) by (change (U_u32.u32_pc c payload <= mv_frame_end c); lia).
  pose proof (U_u32.u32_bounds (mv_frame_end c1) payload (mv_pc c1) CUR1) as B2.
  change (0 <= hv < 2^32 /\ mv_pc c1 <= U_u32.u32_pc c1 payload <= mv_frame_end c1) in B2.
  pose proof (wf_digest c WF) as DG. unfold zu64 in DG.
  pose proof V as RAW. vat_open RAW.
  unfold VSIZE in VB, RV.
  pose proof (wf_pc c WF) as PR. pose proof (wf_frame_end c WF) as FEW.
  unfold zu64 in PR, FEW.
  destruct (mv_frame_end c - mv_pc c <? 8) eqn:SH.
  { apply Z.ltb_lt in SH. cbv iota.
    lazymatch goal with |- ExecF.evtF _ _ ?q _ => set (Post := q) end.
    digest_return_pc.
    do 24 first [digest_at constr:(AddrAUS.f_dsl_vnote) | let B := fresh in brF_f B | let B := fresh in brF_t B | zstep];
      digest_at constr:(AddrAUS.f_dsl_vnote).
    apply ExecF.evtF_done; unfold Post; cbv beta iota; do 17 eexists.
    split; [reflexivity|]. split; [reflexivity|]. split; [exact V|].
    split; [apply munch_refl|]. split; [apply wmono_refl|]. split; assumption. }
  apply Z.ltb_ge in SH. cbv iota.
  lazymatch goal with |- ExecF.evtF _ _ ?q _ => set (Post := q) end.
  digest_return_pc.
  do 24 first [digest_at dsl_u32_specA_r2.A_DSL_U32 | let B := fresh in brF_f B | let B := fresh in brF_t B | zstep];
    digest_at dsl_u32_specA_r2.A_DSL_U32.
  eapply ExecF.evtF_cut.
  - eapply (dsl_u32_specA_r2_proof.dsl_u32_specA_r2_proof
      dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof RNG sp vA c payload base m FR fc); assumption.
  - intros ms1 (a1 & a11 & a12 & a13 & a14 & a15 & a16 & a17 & m1 & -> & MU1 & WM1 & MI1 & V1 & RO1 & ST1 & SB1 & SZV1 & SZP1).
    fold c1 in V1. fold lv. digest_return_pc. digest_seek_u32.
    eapply ExecF.evtF_cut.
    + eapply (dsl_u32_specA_r2_proof.dsl_u32_specA_r2_proof
        dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof RNG sp vA c1 payload base m1 FR fc);
        assumption.
    + intros ms2 (b1 & b11 & b12 & b13 & b14 & b15 & b16 & b17 & m2 & -> & MU2 & WM2 & MI2 & V2 & RO2 & ST2 & SB2 & SZV2 & SZP2).
      fold hv. digest_return_pc.
      destruct (Z.eqb_spec (lv + hv * 2^32) (mv_digest c)) as [EQ|NE].
      all: do 30 first [digest_at constr:(AddrAUS.f_dsl_vnote)
                    |digest_join lv hv | let B := fresh in brF_t B | let B := fresh in brF_f B | zstep];
        digest_at constr:(AddrAUS.f_dsl_vnote); apply ExecF.evtF_done; unfold Post; cbv beta iota;
        replace (lv + 4294967296 * hv) with (lv + hv * 2^32) by lia;
        first [rewrite (proj2 (Z.eqb_eq _ _) EQ) | rewrite (proj2 (Z.eqb_neq _ _) NE)];
        do 17 eexists; split; [reflexivity|]; split; [repeat split; reflexivity|]; split; [exact V2|];
        split; [eapply munch_trans; [exact MU1|exact MU2]|];
        split; [eapply wmono_trans; [exact WM1|exact WM2]|]; split; assumption.
Qed.
End DigestMachine.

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

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpKitSAU ASpCloseSAU ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA ASpKitTDSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_V_stmts SAU_VNoteSite.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_Vkit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.

Local Definition digest_resumeSAU (ok : bool) (ra s4 s6 : word) : Prop :=
  (ok = false /\ ra = wz SAU_Vkit.SAU_K_R_SHORT) \/
  exists got want : Z, 0 <= got < 2^64 /\ 0 <= want < 2^64 /\
    ra = wz SAU_Vkit.SAU_K_R_TDA /\ s4 = wz got /\ s6 = wz want /\ ok = (want =? got).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_Vchk_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_VOP_note_budget.
Section DigestCaller.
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

Local Definition digest_note_preSAU F K SPE RNG (d : DS) st m s sv fr fc (ms : machine_state) : Prop :=
  exists (dn : DS) (c : vmc) (mn : mem) (fmt line : list Z) (args : list Printf_model.parg)
         (A : Z) (ok : bool) (ra r5 r6 r7 r12 r13 r14 r15 r16 r17 r20 r22 r24 r28 r29 r30 r31 : word),
   ms = MS (lregsSAU F SPE ra r5 r6 r7 (wz (V_A F)) (wz A) r12 r13 r14 r15 r16 r17 r20 r22 r24 r28 r29 r30 r31)
           fr (wz SAU_DSL_VNOTE) fc None mn (seg_rom psegsAUS) /\
   vop_checkD psa_so set_so_psa DT 1 d st =
     bindD (dsl_vnote psa_so set_so_psa DslZlib.Lz line) (fun _ => retD ok) dn st /\
   MemInvAc librep hp AI F RNG dn st mn c /\ sprivSAU F SPE s sv mn /\ presFA AI F (winFSAU F SPE) m mn /\
   dconstSAU K dn /\ d_out_bytes dn + 239 < 2^63 /\ d_n_fail dn + 2 < 2^63 /\
   SAU_VNoteSite.vnote_fmtSAU A fmt = true /\ SAU_VNoteSite.vnote_argsSAU [r12;r13;r14;r15;r16;r17] args /\
   Printf_lines.renders fmt args line /\ Printf_model.fp_calls (List.length fmt) fmt args = [] /\
   1 <= zlength line <= 239 /\ KitFacts.bytes_ok line /\ digest_resumeSAU ok ra r20 r22.

Local Lemma digest_prepareSAU : forall F K SPE RNG (d : DS) st m s sv c
    (x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word) fr fc,
  spctx_okSAU F K SPE -> fpA F RNG -> MemInvAc librep hp AI F RNG d st m c ->
  sprivSAU F SPE s sv m -> dconstSAU K d -> SAU_V_stmts.aroomSAU d -> 1 <= d_pc d ->
  ExecF.evtF psegsAUS RNG (digest_note_preSAU F K SPE RNG d st m s sv fr fc)
    (MS (lregsSAU F SPE x1 x5 x6 x7 (wz SAU_V_stmts.SAU_V_DIGEST) (wz SAU_VOP_TABLE) (wz 1)
                  x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31) fr
        (wz SAU_V_stmts.SAU_V_DIGEST) fc None m (seg_rom psegsAUS)).
Proof.
  intros F K SPE RNG d st m s sv c x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31
         fr fc SP FP MC PRIV DC (NF & OUT & NCHK) PC.
  pose proof MC as X. apply MemInvAc_iff in X. destruct X as (la & lbl & err & INV).
  pose proof INV as (_ & _ & WF & _). pose proof (vw_cur _ WF) as DCUR.
  assert (STACK : stk psegsAUS m (ac_lo F) (ac_sp F)).
  { clear - INV. repeat match goal with H : _ /\ _ |- _ => destruct H end. assumption. }
  destruct (SAU_Vkit.vop_ctx_ofSAU librep hp AI F K SPE RNG d st m c SP FP MC ltac:(lia)) as (C & REL & _).
  assert (EP : mv_pc c = d_pc d) by (clear - REL; unfold vm_rel in REL; tauto).
  assert (EE : mv_frame_end c = d_fe d) by (clear - REL; unfold vm_rel in REL; tauto).
  assert (EG : mv_digest c = d_digest d) by (clear - REL; unfold vm_rel in REL; tauto).
  close_ctxSAU F K SPE SP.
  destruct C as (CI & CB & CA & CV & CW & CM & CR & READ & LEN & CUR & END_ & PSZ & PAM
                 & PFR & PFS & SEP & SSEP & VSZ0 & VFS & SVSEP & BASE & POS & BELOW & SFR).
  set (pl := to_bytes (d_prog d)) in *.
  assert (Vpositive : 0 < V_A F) by (unfold V_A, SAU_V_OFF; lia).
  assert (PRE : U_u8.u8_pre (V_A F) c pl) by (unfold U_u8.u8_pre; repeat first [assumption | split]).
  assert (PS : shz psegsAUS m (mv_prog c) (mv_prog_len c)) by (apply shz0_shz; [lia|lia|exact PSZ]).
  pose proof FP as (_ & _ & IMGR & _).
  pose proof (digest_at_noteSAU RNG (ac_sp F) (V_A F) (ac_lo F) c pl m fr fc
    x1 (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 (wz SPE) x13 x14 x15 x16 x17 x20 x22
    (wz (shadow_of (ac_fr F))) x24 x28 x29 x30 x31) as WALK.
  let rec inputs := lazymatch type of WALK with
    | ?P -> _ => let w := fresh in assert (w:P) by
       (first [assumption | lia | unfold ARM_STACK_A in ALS; lia
              | right; unfold VSIZE, SAU_V_SIZE, ARM_STACK_A in *; lia]);
       specialize (WALK w); clear w; inputs
    | _ => idtac end in inputs.
  cbv beta zeta in WALK.
  set (c1 := set_pc c (U_u32.u32_pc c pl)) in *.
  set (pc2 := U_u32.u32_pc c1 pl) in *.
  set (want := U_u32.u32_val c pl + 4294967296 * U_u32.u32_val c1 pl) in *.
  set (got := mv_digest c) in *.
  set (short := mv_frame_end c - mv_pc c <? 8) in *.
  set (dn := if short then d else sd_pc d pc2).
  pose proof (U_u32.u32_bounds (mv_frame_end c) pl (mv_pc c) CUR) as B1.
  change (0 <= U_u32.u32_val c pl < 2^32 /\ mv_pc c <= U_u32.u32_pc c pl <= mv_frame_end c) in B1.
  assert (P1 : mv_pc c1 = U_u32.u32_pc c pl) by reflexivity.
  assert (F1 : mv_frame_end c1 = mv_frame_end c) by reflexivity.
  pose proof (U_u32.u32_bounds (mv_frame_end c1) pl (mv_pc c1) ltac:(lia)) as B2.
  change (0 <= U_u32.u32_val c1 pl < 2^32 /\ mv_pc c1 <= pc2 <= mv_frame_end c1) in B2.
  assert (WR : 0 <= want < 2^64) by (unfold want; lia).
  assert (GR : 0 <= got < 2^64) by (rewrite EG; apply (vw_digest _ WF)).
  assert (TEST : (d_fe d - d_pc d <? 8) = short) by (unfold short; rewrite EP,EE; reflexivity).
  assert (MODEL : vop_checkD psa_so set_so_psa DT 1 d st =
      bindD (dsl_vnote psa_so set_so_psa DslZlib.Lz (digest_lineSAU short want got))
        (fun _ => retD (digest_okSAU short want got)) dn st).
  { refine (eq_trans (digest_ready_modelSAU psa_so set_so_psa DT d st) _). cbv zeta.
    change (dtD_limits DT) with DslZlib.Lz. rewrite TEST, <- EG. unfold dn.
    destruct short eqn:SS; [reflexivity|].
    assert (av : 8 <= d_fe d - d_pc d) by (apply Z.ltb_ge; exact TEST).
    pose proof (digest_operand_reprSAU c d st EP EE WF av) as E.
    change ((digest_word32SAU (d_prog d) (d_pc d) + 4294967296 * digest_word32SAU (d_prog d) (d_pc d+4), d_pc d+8) = (want,pc2)) in E.
    pose proof (f_equal fst E) as EW. pose proof (f_equal snd E) as EC.
    cbn [fst snd] in EW,EC. rewrite EW, EC. reflexivity. }
  destruct (digest_renderSAU short want got WR GR) as (REND & NOFP & LN & BYTES).
  eapply ExecF.evtF_cut; [exact WALK|].
  intros ms (r5 & r6 & r7 & r12 & r13 & r14 & r15 & r16 & r17 & r20 & r22 & r24 & r28 & r29 & r30 & r31
                 & mn & -> & DATA & VATn & MU & WM & MI & ST).
  assert (ENTER : MemInvA librep hp AI F RNG dn st mn /\ sprivSAU F SPE s sv mn /\
                   presFA AI F (winFSAU F SPE) m mn /\ dconstSAU K dn).
  { unfold dn. destruct short.
    - cbn in DATA. subst mn. split; [exists c; exact MC|]. split; [exact PRIV|]. split; [apply presFA_refl|exact DC].
    - assert (WIN : win_vs F (ac_sp F-48) [(V_A F+16,V_A F+24);(ac_sp F-48,ac_sp F)]).
      { constructor; [left; cbn; unfold SAU_V_SIZE; lia | constructor; [right; cbn; lia | constructor]]. }
      destruct (SAU_Vkit.minv_advanceSAU librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF
        F K SPE RNG d st m mn s sv c pc2 _ (ac_sp F-48) SP PRIV DC MC ltac:(lia) VATn MU WM WIN
        ltac:(unfold ARM_STACK_A in ALS; lia) ltac:(lia) MI ST) as (INVn & PRIVn & PRESn & DCn & WFnew).
      exact (conj INVn (conj PRIVn (conj PRESn DCn))). }
  destruct ENTER as ((cn & MCn) & PRIVn & PRESn & DCn).
  assert (FMT : SAU_VNoteSite.vnote_fmtSAU (if short then AddrAUS.d_dsl____str__5 else AddrAUS.d_dsl____str__6)
                            (digest_fmtSAU short) = true) by (destruct short; vm_compute; reflexivity).
  assert (ARGS : SAU_VNoteSite.vnote_argsSAU [r12;r13;r14;r15;r16;r17] (digest_argsSAU short want got)).
  { unfold digest_argsSAU. destruct short; [exact I|].
    destruct DATA as (-> & -> & -> & _). cbn [SAU_VNoteSite.vnote_argsSAU SAU_VNoteSite.vnote_argSAU].
    split; [split; [exact WR|apply unsigned_lit; lia]|].
    split; [split; [exact GR|apply unsigned_lit; lia]|].
    split; [destruct (want =? got); vm_compute; reflexivity|exact I]. }
  assert (TAIL : digest_resumeSAU (digest_okSAU short want got)
      (wz (AddrAUS.f_target_run + (if short then 0x7d8 else 0xae8))) r20 r22).
  { destruct short; [left; split; reflexivity|].
    destruct DATA as (_ & _ & _ & S4 & S6). right. exists got,want. repeat split; first [assumption|reflexivity|lia]. }
  assert (BOUT : d_out_bytes dn + 239 < 2^63) by (unfold dn; destruct short; cbn [sd_pc d_out_bytes]; lia).
  assert (BFAIL : d_n_fail dn + 2 < 2^63) by (unfold dn; destruct short; cbn [sd_pc d_n_fail]; lia).
  apply ExecF.evtF_done. unfold digest_note_preSAU.
  exists dn,cn,mn,(digest_fmtSAU short),(digest_lineSAU short want got),(digest_argsSAU short want got),
         (if short then AddrAUS.d_dsl____str__5 else AddrAUS.d_dsl____str__6),(digest_okSAU short want got).
  do 17 eexists. split; [reflexivity|].
  exact (conj MODEL (conj MCn (conj PRIVn (conj PRESn (conj DCn (conj BOUT (conj BFAIL
        (conj FMT (conj ARGS (conj REND (conj NOFP (conj LN (conj BYTES TAIL))))))))))))).
Qed.

Hypothesis HVNOTE : SAU_VOP_note_budget.VOP_note_callerSAU librep hp AI.

Local Lemma digest_returnSAU F SPE ok ra r20 r22 r24 :
  digest_resumeSAU ok ra r20 r22 -> chk_backSAU F SPE ok ra r20 r22 r24.
Proof.
  intros [(-> & ->) | (got & want & GR & WR & -> & -> & -> & ->)];
    unfold chk_backSAU; intros R' fr' fc' m' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6.
  - rewrite (ret_pc_even SAU_Vkit.SAU_K_R_SHORT) by (vm_compute; intuition congruence).
    apply SAU_Vkit.trSAU_Rshort. apply ExecF.evtF_done; do 19 eexists; reflexivity.
  - rewrite (ret_pc_even SAU_Vkit.SAU_K_R_TDA) by (vm_compute; intuition congruence).
    eapply (SAU_Vkit.trSAU_Rtda R' _ F SPE got want); [exact GR|exact WR|].
    apply ExecF.evtF_done; do 19 eexists; reflexivity.
Qed.

Theorem V_digest_proofSAU :
  SAU_V_stmts.V_check_stmtSAU RESV zstepS zkill_def zkill_inf zkill_gz
    zser_def zser_inf zser_gz zser_fd librep hp AI 1.
Proof.
  unfold SAU_V_stmts.V_check_stmtSAU.
  intros F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31
         fr fc SP FP (c & MC) PRIV SLOTS DC DI ROOM FRM PC INPUT -> -> ->.
  eapply A_zallocA.implMDA_prefix. eapply ExecF.evtF_cut.
  { exact (digest_prepareSAU F K SPE RNG d st m s sv c x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31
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
  eapply ASpKitTDSAU.implMDA_bindDA.
  - eapply (chk_note_to_midSAU librep hp AI) with (K:=K) (s:=s) (sv:=sv) (m0:=m)
        (c:=cn) (fmt:=fmt) (args:=args) (ok:=ok); first [assumption | apply digest_returnSAU; exact TAIL].
  - intros [] d' st' R' ms' OUT. apply ImplAKit.implMDA_ret. apply ExecF.evtF_done. exact OUT.
Qed.
End DigestCaller.
