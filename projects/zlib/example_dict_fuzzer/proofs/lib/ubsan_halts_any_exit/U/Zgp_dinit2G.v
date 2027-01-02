(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit and ubsan_halts_any_exit; the faster step tactics of
   asan_agrees_alloc_forced_only/Lib/WalkMem.v are loaded; a comment that says nothing about the proof is taken
   out. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.ZBridge
  asan_agrees_alloc_forced_only.Lib.SysStep asan_agrees_alloc_forced_only.Lib.ITree
  asan_agrees_alloc_forced_only.Lib.Nodes asan_agrees_alloc_forced_only.Lib.Decode asan_agrees_alloc_forced_only.Lib.Arr
  asan_agrees_alloc_forced_only.Lib.FP asan_agrees_alloc_forced_only.Lib.MonadX.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks
  Malloc_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU Require Import RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim STree Malloc.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.Monad
  asan_agrees_alloc_forced_only.Spec.Stdio.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApi ZHarness.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZInst.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZTarget.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.Target
  asan_agrees_alloc_forced_only.Spec.Driver asan_agrees_alloc_forced_only.Spec.Prog.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Startup_glue
  asan_agrees_alloc_forced_only.P.Z_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Layout Exit Printf_lib Printf_stdio_iface Zlib_iface Driver_iface Drv_kit Zh_kit Z_dview Zp_drep Zp_dkit Printf_pieces Zp_zrd Zp_trees_iface Zgp_dend2 Zp_dinit_kit Zp_dreset Zgp_dinit_pieces Zgp_cfgtab Zgp_dresetG Zgp_dinit_model2 Zgp_dinit_iface2 Zgp_dinit2G_tail Zp_ukit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require F_memset.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Deflate RefDeflateInitLib RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import HarnessSmall ZApiInst
  ZTaint.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import BoundPat.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZPat.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Rnd.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.WalkMem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Notation usegs := Image.usegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Ltac rpc := apply ret_pc_even; [lia| reflexivity].
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_lia__].

Local Notation MP := (OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad.M PState).

Ltac kill_br K := exfalso; zify_cond K; rewrite ?unsigned_lit, ?signed_wz, ?bv_swrap32_id in K by lia;
  try (change 18446744073709551615 with (Z.ones 64) in K; rewrite ?Z.land_ones in K by lia; change (Z.ones 64) with 18446744073709551615 in K); lia.
Ltac br_taken := first [ if_true | let K := fresh "K" in if_cases K; [ clear K | kill_br K ] ].
Ltac br_fall := first [ if_false | let K := fresh "K" in if_cases K; [ kill_br K | clear K ] ].
Ltac in_owS E := injection E as ->; repeat first [solve [left; reflexivity] | apply in_or_app; right | right].

Lemma ml_cases : forall ml, 1 <= ml <= 9 -> ml = 1 \/ ml = 2 \/ ml = 3 \/ ml = 4 \/ ml = 5 \/ ml = 6 \/ ml = 7 \/ ml = 8 \/ ml = 9.
Proof. intros ml H. lia. Qed.
Lemma wb_cases : forall w, 9 <= w <= 15 -> w = 9 \/ w = 10 \/ w = 11 \/ w = 12 \/ w = 13 \/ w = 14 \/ w = 15.
Proof. intros w H. lia. Qed.
Ltac enum_ml HML := let H := fresh "EM" in
  destruct (ml_cases _ HML) as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]]; rewrite ?H; try apply Z_to_bv_eqm; vm_compute; first [reflexivity | (split; [discriminate | reflexivity])].
Ltac enum_wb HWB := let H := fresh "EW" in
  destruct (wb_cases _ HWB) as [H|[H|[H|[H|[H|[H|H]]]]]]; rewrite ?H; try apply Z_to_bv_eqm; vm_compute; first [reflexivity | (split; [discriminate | reflexivity])].

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

Section DINITG.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis HND : RHEAP_blocks_nodup_stmt.
  Hypothesis HBR : RHEAP_block_range_stmt.
  Hypothesis HBD : RHEAP_blocks_disjoint_stmt.
  Hypothesis HFRAME : RHEAP_frame_stmt.
  Hypothesis HTRI : tr_init_stmt.
  Local Notation dinit_env_munchH := (dinit_env_munch HBR HFRAME).
  Local Notation dinit_pres_munchH := (dinit_pres_munch HND HBR HBD).
  Local Notation buf_inH := (buf_in HBR).
  Local Notation buf_disjH := (buf_disj HND HBR HBD).

  (* 1.4 UBSan: deflateInit2_'s memset(s, 0, 5968) (zmemzero of the whole state) writes inside the state block only. *)
  Definition WZ (As : Z) : list ivl := [(As, As + 5968)].

  Lemma dinit_env_munchZ : forall m m' st OW LB (sp' : word) B lo errv canary As ps,
    lx_env m st OW LB sp' (wz RATP) B lo errv canary -> munch (WZ As) m m' -> wmono usegs m m' -> mem_inv usegs m' ->
    In (ps, As, 5968) (OW ++ LB) -> As + 5968 <= lo -> lo <= B ->
    lx_env m' st OW LB sp' (wz RATP) B lo errv canary.
  Proof.
    intros m m' st OW LB sp' B lo errv canary As ps ENV MU WM MI' IN LA LB'.
    pose proof ENV as (HP & _ & _ & _ & _ & _ & SPB & _ & STK & CEIL & GLO & _).
    pose proof (HBR _ _ _ _ HP IN) as (R1 & _ & _ & R2 & IMG). cbn [blk_addr blk_size fst snd] in R1, R2, IMG.
    unfold GLOBALS_TOP in GLO.
    assert (STK' : stk usegs m' lo (bv_unsigned sp')).
    { eapply (stk_transport_disjoint usegs (WZ As) m m' lo (bv_unsigned sp')); [exact STK| exact MU| exact WM|].
      unfold WZ. cbn [disjoint_from]. lia. }
    eapply (lx_env_munch (WZ As) m m'); [exact HFRAME| exact ENV| exact MU| exact WM| exact MI'| exact STK'| exact SPB| |].
    - unfold WZ. constructor; [right; right; exists (ps, As, 5968); split; [exact IN| cbn [blk_addr blk_size fst snd]; lia]| constructor].
    - intros a Ha. unfold WZ. cbn [outside fst snd]. split; [lia| exact I].
  Qed.

  Lemma dinit_pres_munchZ : forall LB SP m0 m m' st OW S As ps,
    lx_pres LB SP [(S, S + 112)] m0 m -> munch (WZ As) m m' -> wmono usegs m m' ->
    RHEAP st (OW ++ LB) m -> In (ps, As, 5968) OW -> As + 5968 <= SP ->
    lx_pres LB SP [(S, S + 112)] m0 m'.
  Proof.
    intros LB SP m0 m m' st OW S As ps PR MU WM HP IN LS.
    eapply lx_pres_trans; [exact PR|]. eapply lx_pres_of_munch; [exact MU| exact WM|].
    pose proof (HBR _ _ _ _ HP (in_or_app _ _ _ (or_introl IN))) as (R1 & _ & _ & R2 & IMG). cbn [blk_addr blk_size fst snd] in R1, R2, IMG.
    intros a (NX & [Ha|[(bx & Hb & Hr)|[Ha _]]]); cbn [rin_ivs fst snd] in NX; unfold WZ; cbn [outside fst snd]; (split; [|exact I]); try lia.
    all: pose proof (heap_sep st OW LB m (ps, As, 5968) bx HND HBD HP IN Hb) as SEP; cbn [blk_addr blk_size fst snd] in SEP; lia.
  Qed.

  Lemma dinit_mzalloc : forall {A : Type} (K : bptr -> MP A) (POST : A -> PState -> machine_state -> Prop)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LBc : list block) (items size n lo B : Z) (errv : word),
    RHEAP s LBc m ->
    rauxv_ok m B -> bv_unsigned sp <= B ->
    stk usegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> lo <= bv_unsigned sp - RMALLOC_STACK ->
    rw_cells usegs m (errno_addr tp) [C4 errv] -> mem_inv usegs m -> tp = Z_to_bv 64 RATP ->
    a1 = wz items -> a2 = wz size -> n = items * size -> 0 <= items < 2^31 -> 0 <= size < 2^31 -> items * size < 2^32 ->
    (forall (p : bptr) (s' : PState) (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem) (errv' : word),
       mem_inv usegs m' -> stk usegs m' lo (bv_unsigned sp) -> rw_cells usegs m' (errno_addr tp) [C4 errv'] -> rauxv_ok m' B ->
       rheap_pres LBc (bv_unsigned sp) m m' -> ps_fa s' = ps_fa s -> ps_so s' = ps_so s ->
       (exists Ab junk, a0' = wz Ab /\ rblock_range Ab n /\ RHEAP s' ((p, Ab, n) :: LBc) m' /\ rw_cells usegs m' Ab [CB (Z.to_nat n) junk]) ->
       implM usegs (K p) s' POST
         (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom usegs))) ->
    implM usegs (bind lops (must_mallocP n) K) s POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_ZCALLOC) fc None m (seg_rom usegs)).
  Proof.
    intros until errv. intros HP AUX SPB STK CEIL LOSP ERRC MI TP E1 E2 EN RI RS RN KONT.
    unfold must_mallocP. apply implM_bind_assoc.
    eapply (dinit_zalloc MALLOC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m s LBc items size n lo B errv);
      [ exact HP | exact AUX | exact SPB | exact STK | exact CEIL | exact LOSP | exact ERRC | exact MI | exact TP | exact E1 | exact E2 | exact EN | exact RI | exact RS | exact RN | ].
    intros r s' u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m' errv' MI' ST' ERR' AUX' HPR' EFA' ESO' RES.
    destruct r as [p|].
    - cbv beta iota. apply implM_retb. eapply KONT; eassumption.
    - cbv beta iota. cbn [bind lops Target.ops unreachable]. apply implM_unr.
  Qed.

  Theorem deflateInit2_proofG2 : forall lva wba ml st : Z,
    (lva = -1 \/ 0 <= lva <= 9) -> 8 <= wba <= 15 -> 1 <= ml <= 9 -> 0 <= st <= 4 -> deflateInit2_stmtG2 lva wba ml st.
  Proof.
    intros lva wba ml st Hlva Hwba Hml Hst. unfold deflateInit2_stmtG2. intros until canary. intros ENV ZS SIF LOSP SP16 FRM -> -> -> -> -> -> -> ->.
    pose proof ENV as (HP & _ & ZLS & _ & _ & AUX & SPB & B63 & STK & CEIL & GLO & ERRC & TP & MI). cbn [app] in HP.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    subst tp. unfold errno_addr in ERRC.
    unfold Z_DEFLATEINIT_STACK, RMALLOC_STACK in LOSP. unfold strm_in_frame, ZS_SIZEOF in SIF.
    assert (LBR : forall bx, In bx LB -> blk_addr bx + blk_size bx <= lo).
    { intros bx Hb. pose proof (HBR _ _ _ bx HP Hb) as (_ & _ & _ & X1 & _). lia. }
    pose proof GLO as GLO'. unfold GLOBALS_TOP in GLO'.
    pose proof (got_zalloc_relro _ (relro_clean_of_zl _ ZLS)) as GOT.
    assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
    assert (E80 : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply unsigned_lit; lia).
    unfold zs_pub in ZS. cbn [app] in ZS.
    destruct (zs_tail_recast m S [C8 (Zlib_iface.wz ni); C4 (Zlib_iface.wz ai); CB 4 p1; C8 (Zlib_iface.wz ti); C8 (Zlib_iface.wz no); C4 (Zlib_iface.wz ao); CB 4 p2;
                                  C8 (Zlib_iface.wz to); C8 jmsg; C8 jstate; C8 (Zlib_iface.wz 0); C8 (Zlib_iface.wz 0); C8 (Zlib_iface.wz 0)] jrest ZS) as (dt0 & p30 & adl0 & resv0 & ZS').
    clear ZS. rename ZS' into ZS. cbn [app] in ZS.
    pose proof (munch_refl [(lo, bv_unsigned sp); (S, S + 112)] m) as MU. pose proof (wmono_refl usegs m) as WM.

    destruct (dinit2G_sizes (eff_wbits wba) ml ltac:(unfold eff_wbits; destruct (Z.eqb_spec wba 8); lia) Hml) as (Rws & Rhs & Rlb & Aws & Ahs & Alb).
    unfold dinit_prog2.
    unfold implM. iprefix. unfold Z_DEFLATEINIT2_, A_ZVERSION, ZS_SIZEOF, wint, MallocRep.wz in *.
    assert (RLV : - 2^31 <= lva < 2^31) by lia. assert (RWB : - 2^31 <= wba < 2^31) by lia. assert (RML : - 2^31 <= ml < 2^31) by lia. assert (RST : - 2^31 <= st < 2^31) by lia.
    rewrite ?(Z.mod_small wba (2^64)) by lia. rewrite ?(Z.mod_small ml (2^64)) by lia. rewrite ?(Z.mod_small st (2^64)) by lia.

    carve_frame 80%nat STK.
    do 10 zstep. (* 1.4 UBSan: + sd s7,8(sp) *)
    zstep. zstep. zstep. if_false.
    zstep. zstep. if_false.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      let bs := eval vm_compute in (option.default [] (image_bytes usegs 0x103f5 1)) in
      assert (VER : ro_cells usegs mm 0x103f5 [CB (length bs) bs])
        by (apply ro_cells_image; [assumption| vm_compute; reflexivity| lia| cbn; lia]) end.
    cbn [length] in VER.
    zstep. zstep. zstep. if_false.
    zstep. zstep. if_false.

    ustep 0x167ac. ustep 0x167ac.

    zs. zs. zs. if_true.
    zs. zs. zs. zs. zs. zs. if_false.
    zs. zs. zs. zs. zs.

    lazymatch goal with |- evt _ ?Q (MS _ ?FF _ ?fcx _ ?mm ?ro) =>
      assert (JN : forall lv, lv = eff_level lva ->
                evt usegs Q (MS (mkR ra (wz (bv_unsigned sp + -80)) gp (wz RATP) (wz S) (wz 112) t2 s0 s1 (wz (-2)) (wz lv) (wz 8) (wz wba) (wz ml) (wz st)
                                 (wz 110572) (wz (-1)) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FF (wz 0x164d8) fcx None mm ro)) end.
    2:{ destruct Hlva as [Elva|Hlv].
        - subst lva. if_false. zs. zstep. br_taken. apply (JN 6). reflexivity.
        - rewrite (Z.mod_small lva (2^64)) by lia. br_taken. zstep. br_fall. apply (JN lva). unfold eff_level; destruct (Z.eqb_spec lva (-1)); lia. }
    intros lv Elv.
    assert (Hlv : 0 <= lv <= 9) by (subst lv; unfold eff_level; destruct (Z.eqb_spec lva (-1)); lia).
    assert (RLVe : - 2^31 <= lv < 2^31) by lia.

    zs. zstep. br_taken.
    zs. zs. zs. zstep. br_fall.
    zs. zstep. br_fall.
    zs. zstep. br_fall.
    zs. zs. zstep. br_fall.
    zs. zs. zstep. br_fall.
    zs. zs. zs. rewrite Z.land_0_r. zstep. br_fall.
    zs. zs. zs. zs.

    lazymatch goal with |- evt _ ?Q (MS _ ?FF _ ?fcx _ ?mm ?ro) =>
      assert (JN2 : forall wb, wb = eff_wbits wba ->
                evt usegs Q (MS (mkR ra (wz (bv_unsigned sp + -80)) gp (wz RATP) (wz S) (wz (-8)) t2 s0 s1 (wz 8) (wz lv) (wz 0) (wz wb) (wz ml) (wz st)
                                 (wz 110572) (wz 0) s2 (wz st) (wz lv) (wz 1) (wz ml) s7 s8 s9 s10 s11 t3 t4 t5 t6) FF (wz 0x165ac) fcx None mm ro)) end.
    2:{ zstep. destruct (Z.eq_dec wba 8) as [Ew|Nw].
        - subst wba. br_fall. zs. apply (JN2 9). reflexivity.
        - br_taken. apply (JN2 wba). unfold eff_wbits; destruct (Z.eqb_spec wba 8); lia. }
    intros wb Ewb0. remember (eff_wbits wba) as wb_ eqn:Ewb. subst wb. rename wb_ into wb.
    assert (Hwb : 9 <= wb <= 15) by (subst wb; unfold eff_wbits; destruct (Z.eqb_spec wba 8); lia).
    assert (RWBe : - 2^31 <= wb < 2^31) by lia.
    remember (Z.shiftl 1 wb) as ws eqn:Ews. remember (Z.shiftl 1 (ml + 7)) as hs eqn:Ehs. remember (Z.shiftl 1 (ml + 6)) as lb eqn:Elb.
    zs. zs. zs. zs. zs. zs. zs. zs. (* 1.4 UBSan: + mv a2,s2 *)
    clear GOT VER.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into mA end.

    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (ENV0 : lx_env mm s [] LB (wz (bv_unsigned sp + -80)) (wz RATP) B lo errv canary) end.
    { eapply (lx_env_munch [(lo, bv_unsigned sp); (S, S + 112)] m _); [exact HFRAME| exact ENV| exact MU| exact WM| eassumption| rewrite E80; exact STK| rewrite E80; lia| |].
      - constructor; [left; cbn [fst]; lia| constructor; [left; cbn [fst]; lia| constructor]].
      - intros a Ha. cbn [outside fst snd]. split; [lia| split; [lia| exact I]]. }
    assert (PR0 : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m mA).
    { eapply lx_pres_of_munch; [exact MU| exact WM|].
      intros a (NX & [Ha|[(bx & Hb & Hr)|[Ha _]]]); cbn [rin_ivs fst snd] in NX; cbn [outside fst snd]; (split; [|split; [|exact I]]); try lia.
      specialize (LBR bx Hb). lia. }
    pose proof ENV0 as (HP0 & _ & _ & _ & _ & AUX0 & SPB0 & _ & STK0 & _ & _ & ERR0 & _ & MI0). cbn [app] in HP0. rewrite E80 in STK0, SPB0. unfold errno_addr in ERR0.
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx =>
      change (implM usegs tm s (deflateInit2_postG2 lva wba ml st ra sp gp (wz RATP) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m) msx) end.

    eapply (dinit_mzalloc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc mA s LB 1 5968 5968 lo B errv);
      [ exact HP0 | exact AUX0 | rewrite E80; exact SPB0 | rewrite E80; exact STK0 | exact CEIL | rewrite E80; unfold RMALLOC_STACK; lia | exact ERR0 | exact MI0
      | reflexivity | reflexivity | reflexivity | reflexivity | lia | lia | lia | ].
    intros ps st1 u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6 m1 errv1 MI1 ST1 ERR1 AUX1 HPR1 EFA1 ESO1 RES1.
    rewrite E80 in ST1, HPR1.
    replace (ret_pc (wz 91596)) with (wz 91596) by (symmetry; rpc).
    assert (PR1 : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m m1).
    { eapply lx_pres_trans; [exact PR0|]. apply lx_pres_of_heap_pres. eapply rheap_pres_weaken; [exact HPR1| lia| intros bx Hb; exact Hb]. }
    pose proof (Drv_kit.rw_cells_agree _ _ _ _ _ (agree_of_lx_pres _ _ _ _ _ (lx_pres_of_heap_pres _ _ [] _ _ HPR1)) ZS
                  ltac:(intros a Ha; cbn in Ha; apply stack_client; [lia| cbn [rin_ivs]; tauto])) as ZS1.
    pose proof (Drv_kit.rw_cells_agree _ _ _ _ _ (agree_of_lx_pres _ _ _ _ _ (lx_pres_of_heap_pres _ _ [] _ _ HPR1)) FR
                  ltac:(intros a Ha; cbn in Ha; apply stack_client; [lia| cbn [rin_ivs]; tauto])) as FR1.
    clear ZS FR.

    destruct RES1 as (As & jks & -> & BRs & HP1 & CBs).
    pose proof (box _ BRs) as BRX.
    destruct BRs as (BRs1 & BRs2 & _ & BRs3 & BRs4).
    assert (EUs : bv_unsigned (wz As) = As) by (apply unsigned_lit; lia).
    assert (ENV1 : lx_env m1 st1 [(ps, As, 5968)] LB (wz (bv_unsigned sp + -80)) (wz RATP) B lo errv1 canary).
    { eapply (lx_env_heap mA m1 s st1); [exact ENV0| rewrite E80; exact HPR1| exact HP1| exact MI1| rewrite E80; exact ST1| exact ERR1| exact AUX1]. }
    (* 1.4 UBSan: deflateInit2_ calls memset(s, 0, 5968) right after the zalloc, before any store into it; the recast starts from the all-zero block jkz. *)
    unfold implM. iprefix.
    zs. zs. zs. br_fall.
    zs. zs. zs. zs.
    lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
      eapply evt_cut; [eapply OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U.F_memset.memset_callZ with (D := As) (C := 0) (N := 5968); [exact CBs| eassumption| lia| lia| lia| lia] |] end.
    intros msz POSTZ. unfold OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U.F_memset.memset_postZ in POSTZ. destruct_exs POSTZ.
    destruct POSTZ as (Ez & MUz & WMz & MIz & CBzr). subst msz.
    lazymatch type of MUz with munch _ _ ?mm => rename mm into mz end.
    transport_after_call usegs m1 mz MUz WMz.
    try (replace (ret_pc (wz 91624)) with (wz 91624) by (symmetry; rpc)).
    change (0 mod 256) with 0 in CBzr.
    remember (repeat (Z_to_bv 8 0) (Z.to_nat 5968)) as jkz eqn:Ejkz.
    assert (HZz : forall k, 8 <= Z.of_nat k < 5968 -> nth k jkz (Z_to_bv 8 0) = Z_to_bv 8 0) by (intros k Hk; subst jkz; apply nth_repeat).
    rename CBzr into CBz.
    pose proof (box _ CBz) as CBXz.
    assert (MUz' : munch (WZ As) m1 mz) by (unfold WZ; exact MUz).
    assert (ENV1z : lx_env mz st1 [(ps, As, 5968)] LB (wz (bv_unsigned sp + -80)) (wz RATP) B lo errv1 canary)
      by (eapply (dinit_env_munchZ m1 mz); [exact ENV1| exact MUz'| exact WMz| exact MIz| left; reflexivity| lia| lia]).
    assert (PR1z : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m mz).
    { destruct ENV1 as (HPx & _).
      eapply (dinit_pres_munchZ LB _ m m1 mz st1 [(ps, As, 5968)]); [exact PR1| exact MUz'| exact WMz| exact HPx| left; reflexivity| lia]. }
    clear MUz MUz' WMz. try clear CBs.
    pose proof (recast_A mz As jkz 0%N dinit_cs CBz) as GA.
    pose proof (recast_D mz As jkz 0%N dinit_cs CBz HZz) as GD.
    pose proof (box _ (recast_Bi mz As jkz 0%N dinit_cs CBz)) as RBi. pose proof (box _ (recast_C mz As jkz 0%N dinit_cs CBz)) as RC.
    pose proof (recast_lt mz As jkz 0%N dinit_cs CBz) as Rlt. pose proof (recast_dt mz As jkz 0%N dinit_cs CBz) as Rdt.
    pose proof (recast_bt mz As jkz 0%N dinit_cs CBz) as Rbt. pose proof (recast_blc mz As jkz 0%N dinit_cs CBz) as Rblc.
    pose proof (recast_heap mz As jkz 0%N dinit_cs CBz) as Rheap. pose proof (recast_dep mz As jkz 0%N dinit_cs CBz) as Rdep.
    clear CBz.
    unfold dsA_raw in GA. unfold dsD_raw in GD.
    cbn [ds_of_oracle ds_status ds_pending_buf_size ds_pending ds_wrap ds_gzindex ds_method ds_last_flush ds_w_size ds_w_bits ds_w_mask
         ds_window_size ds_ins_h ds_hash_size ds_hash_bits ds_hash_mask ds_hash_shift ds_block_start ds_match_length ds_prev_match ds_match_available
         ds_strstart ds_match_start ds_lookahead ds_prev_length ds_max_chain_length ds_max_lazy_match ds_level ds_strategy ds_good_match ds_nice_match
         ds_lit_bufsize ds_sym_next ds_sym_end ds_opt_len ds_static_len ds_matches ds_insert ds_bi_buf ds_bi_valid ds_high_water] in GA, GD.
    pose proof (agree_on_refl (As + 212) (As + 5881) mz) as AGs.
    pose proof (munch_refl [(S, S + 112); (As, As + 212); (As + 5881, As + 5968)] mz) as MU1. pose proof (wmono_refl usegs mz) as WM1.
    ustep 0x167ac. zs. ustep 0x167ac.
    (* 1.4 UBSan: the reordered stores, li a2,23 to the jalr (30) *)
    zs. zs. zs. zs. zs. zs.
    zs. rewrite (Z.mod_small wb 32) by lia. rewrite <- Ews. rewrite (bv_swrap32_id ws) by lia.
    zs. rewrite (Z.mod_small ml 32) by lia. replace (Z.shiftl 128 ml) with hs by (rewrite Ehs; enum_ml Hml). rewrite (bv_swrap32_id hs) by lia.
    zs. zs. zs. zs. zs. zs. zs. zs. zs.
    zs. replace (Z.shiftr (Z.land (Z.land (ml + 9) 255 * 171) 18446744073709551615) 9) with ((ml + 7 + MIN_MATCH - 1) / MIN_MATCH) by (enum_ml Hml).
    zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.

    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into mE2 end.
    assert (ENV2 : lx_env mE2 st1 ([(ps, As, 5968)]) LB (wz (bv_unsigned sp + -80)) (wz RATP) B lo errv1 canary)
      by (eapply (dinit_env_munchH mz mE2); [exact ENV1z| exact MU1| exact WM1| eassumption| left; reflexivity| rewrite E80; lia| lia| lia| lia]).
    assert (HPe2 : RHEAP st1 (([(ps, As, 5968)]) ++ LB) mz) by (destruct ENV1z as (HPx & _); exact HPx).
    assert (PR2 : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m mE2)
      by (eapply (dinit_pres_munchH LB _ m mz mE2 st1 ([(ps, As, 5968)])); [exact PR1z| exact MU1| exact WM1| exact HPe2| left; reflexivity| lia]).
    assert (AGs2 : agree_on (As + 212) (As + 5881) mz mE2)
      by (eapply (dinit_ags_munch mz mz mE2 S As); [exact AGs| exact MU1| exact WM1| lia| lia| lia]).
    pose proof ENV2 as (HPx2 & _ & _ & _ & _ & AUX2 & SPB2 & _ & STK2 & _ & _ & ERR2 & _ & MI2). rewrite E80 in STK2, SPB2. unfold errno_addr in ERR2.
    assert (HPc2 : RHEAP st1 ((ps, As, 5968) :: LB) mE2) by (exact HPx2).
    assert (INs2 : In (ps, As, 5968) ((ps, As, 5968) :: LB)) by (left; reflexivity).
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx =>
      change (implM usegs tm st1 (deflateInit2_postG2 lva wba ml st ra sp gp (wz RATP) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m) msx) end.
    eapply (dinit_mzalloc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc mE2 st1 ((ps, As, 5968) :: LB) ws 2 (2 * ws) lo B errv1);
      [ exact HPc2 | exact AUX2 | rewrite E80; exact SPB2 | rewrite E80; exact STK2 | exact CEIL | rewrite E80; unfold RMALLOC_STACK; lia | exact ERR2 | exact MI2
      | reflexivity | reflexivity | reflexivity | lia | lia | lia | lia | ].
    intros pw st2 v20 v21 v22 d20 d21 d22 d23 d24 d25 d26 d27 v23 v24 v25 v26 mP2 errv2 MIp2 STp2 ERRp2 AUXp2 HPR2 EFA2 ESO2 RES2.
    rewrite E80 in STp2, HPR2.
    destruct RES2 as (Aw & jkw & -> & BRw & HPp2 & CBw). pose proof (conj BRw CBw) as BUFrw.
    assert (HPc2p : RHEAP st2 (([(pw, Aw, 2 * ws)]) ++ (ps, As, 5968) :: LB) mP2) by exact HPp2.
    replace (ret_pc (wz 91756)) with (wz 91756) by (symmetry; rpc).
    assert (ENV2p : lx_env mP2 st2 (([(pw, Aw, 2 * ws)]) ++ [(ps, As, 5968)]) LB (wz (bv_unsigned sp + -80)) (wz RATP) B lo errv2 canary).
    { eapply (lx_env_heap mE2 mP2 st1 st2); [exact ENV2| rewrite E80; eapply rheap_pres_weaken; [exact HPR2| lia| intros bx Hb; first [right; exact Hb | apply in_or_app; right; right; exact Hb]]
        | rewrite <- app_assoc; cbn [app]; exact HPc2p| exact MIp2| rewrite E80; exact STp2| exact ERRp2| exact AUXp2]. }
    assert (PR2p : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m mP2).
    { eapply lx_pres_trans; [exact PR2|]. apply lx_pres_of_heap_pres. eapply rheap_pres_weaken; [exact HPR2| lia| intros bx Hb; first [right; exact Hb | apply in_or_app; right; right; exact Hb]]. }
    assert (AGs2p : agree_on (As + 212) (As + 5881) mz mP2).
    { eapply agree_on_trans; [exact AGs2|]. eapply (agree_on_hpres _ _ _ _ _ _ HPR2); [lia| lia|].
      intros a Ha. right; right. exists (ps, As, 5968). split; [exact INs2| cbn [blk_addr blk_size fst snd]; lia]. }
    pose proof (BK_refl (Some pw) Aw (2 * ws) mP2) as BKrw2p.
    assert (ESOs2 : ps_so st2 = ps_so s) by (rewrite ESO2; exact ESO1).
    assert (EFAs2 : ps_fa st2 = ps_fa s) by (rewrite EFA2; exact EFA1).
    tr_blk HPR2 GA GA2 (ps, As, 5968) INs2. tr_blk HPR2 GD GD2 (ps, As, 5968) INs2. tr_up HPR2 ZS1 ZS2. tr_up HPR2 FR1 FR2.
    clear GA GD ZS1 FR1.
    pose proof (munch_refl [(S, S + 112); (As, As + 212); (As + 5881, As + 5968)] mP2) as MU2. pose proof (wmono_refl usegs mP2) as WM2.
    unfold implM. iprefix.
    do 7 zs.

    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into mE3 end.
    assert (ENV3 : lx_env mE3 st2 (([(pw, Aw, 2 * ws)]) ++ [(ps, As, 5968)]) LB (wz (bv_unsigned sp + -80)) (wz RATP) B lo errv2 canary)
      by (eapply (dinit_env_munchH mP2 mE3); [exact ENV2p| exact MU2| exact WM2| eassumption| apply in_or_app; left; apply in_or_app; right; left; reflexivity| rewrite E80; lia| lia| lia| lia]).
    assert (HPe3 : RHEAP st2 ((([(pw, Aw, 2 * ws)]) ++ [(ps, As, 5968)]) ++ LB) mP2) by (destruct ENV2p as (HPx & _); exact HPx).
    assert (PR3 : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m mE3)
      by (eapply (dinit_pres_munchH LB _ m mP2 mE3 st2 (([(pw, Aw, 2 * ws)]) ++ [(ps, As, 5968)])); [exact PR2p| exact MU2| exact WM2| exact HPe3| apply in_or_app; right; left; reflexivity| lia]).
    assert (AGs3 : agree_on (As + 212) (As + 5881) mz mE3)
      by (eapply (dinit_ags_munch mz mP2 mE3 S As); [exact AGs2p| exact MU2| exact WM2| lia| lia| lia]).
    assert (BKrw3 : BK (Some pw) Aw (2 * ws) _ mE3)
      by (eapply BK_munch; [exact BKrw2p| exact MU2| exact WM2| intros q E; eapply (buf_disjH st2 ([(pw, Aw, 2 * ws)]) LB mP2 q Aw (2 * ws) S As ps lo); [exact HPc2p| in_owS E| lia| exact CEIL]]).
    pose proof ENV3 as (HPx3 & _ & _ & _ & _ & AUX3 & SPB3 & _ & STK3 & _ & _ & ERR3 & _ & MI3). rewrite E80 in STK3, SPB3. unfold errno_addr in ERR3.
    assert (HPc3 : RHEAP st2 (([(pw, Aw, 2 * ws)]) ++ (ps, As, 5968) :: LB) mE3) by (rewrite <- app_assoc in HPx3; cbn [app] in HPx3; exact HPx3).
    assert (INs3 : In (ps, As, 5968) (([(pw, Aw, 2 * ws)]) ++ (ps, As, 5968) :: LB)) by (apply in_or_app; right; left; reflexivity).
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx =>
      change (implM usegs tm st2 (deflateInit2_postG2 lva wba ml st ra sp gp (wz RATP) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m) msx) end.
    eapply (dinit_mzalloc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc mE3 st2 (([(pw, Aw, 2 * ws)]) ++ (ps, As, 5968) :: LB) ws 2 (2 * ws) lo B errv2);
      [ exact HPc3 | exact AUX3 | rewrite E80; exact SPB3 | rewrite E80; exact STK3 | exact CEIL | rewrite E80; unfold RMALLOC_STACK; lia | exact ERR3 | exact MI3
      | reflexivity | reflexivity | reflexivity | lia | lia | lia | lia | ].
    intros pp st3 v30 v31 v32 d30 d31 d32 d33 d34 d35 d36 d37 v33 v34 v35 v36 mP3 errv3 MIp3 STp3 ERRp3 AUXp3 HPR3 EFA3 ESO3 RES3.
    rewrite E80 in STp3, HPR3.
    destruct RES3 as (Ap & jkp & -> & BRp & HPp3 & CBp). pose proof (conj BRp CBp) as BUFrp.
    assert (HPc3p : RHEAP st3 (([(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ (ps, As, 5968) :: LB) mP3) by exact HPp3.
    replace (ret_pc (wz 91784)) with (wz 91784) by (symmetry; rpc).
    assert (ENV3p : lx_env mP3 st3 (([(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ [(ps, As, 5968)]) LB (wz (bv_unsigned sp + -80)) (wz RATP) B lo errv3 canary).
    { eapply (lx_env_heap mE3 mP3 st2 st3); [exact ENV3| rewrite E80; eapply rheap_pres_weaken; [exact HPR3| lia| intros bx Hb; first [right; exact Hb | apply in_or_app; right; right; exact Hb]]
        | rewrite <- app_assoc; cbn [app]; exact HPc3p| exact MIp3| rewrite E80; exact STp3| exact ERRp3| exact AUXp3]. }
    assert (PR3p : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m mP3).
    { eapply lx_pres_trans; [exact PR3|]. apply lx_pres_of_heap_pres. eapply rheap_pres_weaken; [exact HPR3| lia| intros bx Hb; first [right; exact Hb | apply in_or_app; right; right; exact Hb]]. }
    assert (AGs3p : agree_on (As + 212) (As + 5881) mz mP3).
    { eapply agree_on_trans; [exact AGs3|]. eapply (agree_on_hpres _ _ _ _ _ _ HPR3); [lia| lia|].
      intros a Ha. right; right. exists (ps, As, 5968). split; [exact INs3| cbn [blk_addr blk_size fst snd]; lia]. }
    assert (BKrw3p : BK (Some pw) Aw (2 * ws) _ mP3) by (eapply BK_hpres; [exact BKrw3| exact HPR3| intros q E; eapply buf_inH; [exact HPc3| in_owS E]]).
    pose proof (BK_refl (Some pp) Ap (2 * ws) mP3) as BKrp3p.
    assert (ESOs3 : ps_so st3 = ps_so s) by (rewrite ESO3; exact ESOs2).
    assert (EFAs3 : ps_fa st3 = ps_fa s) by (rewrite EFA3; exact EFAs2).
    tr_blk HPR3 GA2 GA3 (ps, As, 5968) INs3. tr_blk HPR3 GD2 GD3 (ps, As, 5968) INs3. tr_up HPR3 ZS2 ZS3. tr_up HPR3 FR2 FR3.
    clear GA2 GD2 ZS2 FR2.
    pose proof (munch_refl [(S, S + 112); (As, As + 212); (As + 5881, As + 5968)] mP3) as MU3. pose proof (wmono_refl usegs mP3) as WM3.
    unfold implM. iprefix.
    do 7 zs.

    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into mE4 end.
    assert (ENV4 : lx_env mE4 st3 (([(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ [(ps, As, 5968)]) LB (wz (bv_unsigned sp + -80)) (wz RATP) B lo errv3 canary)
      by (eapply (dinit_env_munchH mP3 mE4); [exact ENV3p| exact MU3| exact WM3| eassumption| apply in_or_app; left; apply in_or_app; right; left; reflexivity| rewrite E80; lia| lia| lia| lia]).
    assert (HPe4 : RHEAP st3 ((([(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ [(ps, As, 5968)]) ++ LB) mP3) by (destruct ENV3p as (HPx & _); exact HPx).
    assert (PR4 : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m mE4)
      by (eapply (dinit_pres_munchH LB _ m mP3 mE4 st3 (([(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ [(ps, As, 5968)])); [exact PR3p| exact MU3| exact WM3| exact HPe4| apply in_or_app; right; left; reflexivity| lia]).
    assert (AGs4 : agree_on (As + 212) (As + 5881) mz mE4)
      by (eapply (dinit_ags_munch mz mP3 mE4 S As); [exact AGs3p| exact MU3| exact WM3| lia| lia| lia]).
    assert (BKrw4 : BK (Some pw) Aw (2 * ws) _ mE4)
      by (eapply BK_munch; [exact BKrw3p| exact MU3| exact WM3| intros q E; eapply (buf_disjH st3 ([(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) LB mP3 q Aw (2 * ws) S As ps lo); [exact HPc3p| in_owS E| lia| exact CEIL]]).
    assert (BKrp4 : BK (Some pp) Ap (2 * ws) _ mE4)
      by (eapply BK_munch; [exact BKrp3p| exact MU3| exact WM3| intros q E; eapply (buf_disjH st3 ([(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) LB mP3 q Ap (2 * ws) S As ps lo); [exact HPc3p| in_owS E| lia| exact CEIL]]).
    pose proof ENV4 as (HPx4 & _ & _ & _ & _ & AUX4 & SPB4 & _ & STK4 & _ & _ & ERR4 & _ & MI4). rewrite E80 in STK4, SPB4. unfold errno_addr in ERR4.
    assert (HPc4 : RHEAP st3 (([(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ (ps, As, 5968) :: LB) mE4) by (rewrite <- app_assoc in HPx4; cbn [app] in HPx4; exact HPx4).
    assert (INs4 : In (ps, As, 5968) (([(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ (ps, As, 5968) :: LB)) by (apply in_or_app; right; left; reflexivity).
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx =>
      change (implM usegs tm st3 (deflateInit2_postG2 lva wba ml st ra sp gp (wz RATP) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m) msx) end.
    eapply (dinit_mzalloc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc mE4 st3 (([(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ (ps, As, 5968) :: LB) hs 2 (2 * hs) lo B errv3);
      [ exact HPc4 | exact AUX4 | rewrite E80; exact SPB4 | rewrite E80; exact STK4 | exact CEIL | rewrite E80; unfold RMALLOC_STACK; lia | exact ERR4 | exact MI4
      | reflexivity | reflexivity | reflexivity | lia | lia | lia | lia | ].
    intros ph st4 v40 v41 v42 d40 d41 d42 d43 d44 d45 d46 d47 v43 v44 v45 v46 mP4 errv4 MIp4 STp4 ERRp4 AUXp4 HPR4 EFA4 ESO4 RES4.
    rewrite E80 in STp4, HPR4.
    destruct RES4 as (Ah & jkh & -> & BRh & HPp4 & CBh). pose proof (conj BRh CBh) as BUFrh.
    assert (HPc4p : RHEAP st4 (([(ph, Ah, 2 * hs)] ++ [(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ (ps, As, 5968) :: LB) mP4) by exact HPp4.
    replace (ret_pc (wz 91812)) with (wz 91812) by (symmetry; rpc).
    assert (ENV4p : lx_env mP4 st4 (([(ph, Ah, 2 * hs)] ++ [(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ [(ps, As, 5968)]) LB (wz (bv_unsigned sp + -80)) (wz RATP) B lo errv4 canary).
    { eapply (lx_env_heap mE4 mP4 st3 st4); [exact ENV4| rewrite E80; eapply rheap_pres_weaken; [exact HPR4| lia| intros bx Hb; first [right; exact Hb | apply in_or_app; right; right; exact Hb]]
        | rewrite <- app_assoc; cbn [app]; exact HPc4p| exact MIp4| rewrite E80; exact STp4| exact ERRp4| exact AUXp4]. }
    assert (PR4p : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m mP4).
    { eapply lx_pres_trans; [exact PR4|]. apply lx_pres_of_heap_pres. eapply rheap_pres_weaken; [exact HPR4| lia| intros bx Hb; first [right; exact Hb | apply in_or_app; right; right; exact Hb]]. }
    assert (AGs4p : agree_on (As + 212) (As + 5881) mz mP4).
    { eapply agree_on_trans; [exact AGs4|]. eapply (agree_on_hpres _ _ _ _ _ _ HPR4); [lia| lia|].
      intros a Ha. right; right. exists (ps, As, 5968). split; [exact INs4| cbn [blk_addr blk_size fst snd]; lia]. }
    assert (BKrw4p : BK (Some pw) Aw (2 * ws) _ mP4) by (eapply BK_hpres; [exact BKrw4| exact HPR4| intros q E; eapply buf_inH; [exact HPc4| in_owS E]]).
    assert (BKrp4p : BK (Some pp) Ap (2 * ws) _ mP4) by (eapply BK_hpres; [exact BKrp4| exact HPR4| intros q E; eapply buf_inH; [exact HPc4| in_owS E]]).
    pose proof (BK_refl (Some ph) Ah (2 * hs) mP4) as BKrh4p.
    assert (ESOs4 : ps_so st4 = ps_so s) by (rewrite ESO4; exact ESOs3).
    assert (EFAs4 : ps_fa st4 = ps_fa s) by (rewrite EFA4; exact EFAs3).
    tr_blk HPR4 GA3 GA4 (ps, As, 5968) INs4. tr_blk HPR4 GD3 GD4 (ps, As, 5968) INs4. tr_up HPR4 ZS3 ZS4. tr_up HPR4 FR3 FR4.
    clear GA3 GD3 ZS3 FR3.
    pose proof (munch_refl [(S, S + 112); (As, As + 212); (As + 5881, As + 5968)] mP4) as MU4. pose proof (wmono_refl usegs mP4) as WM4.
    unfold implM. iprefix.
    do 5 zs. rewrite (Z.mod_small ml 32) by lia. replace (Z.shiftl 64 ml) with lb by (rewrite Elb; enum_ml Hml). rewrite (bv_swrap32_id lb) by lia.
    do 4 zs.

    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into mE5 end.
    assert (ENV5 : lx_env mE5 st4 (([(ph, Ah, 2 * hs)] ++ [(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ [(ps, As, 5968)]) LB (wz (bv_unsigned sp + -80)) (wz RATP) B lo errv4 canary)
      by (eapply (dinit_env_munchH mP4 mE5); [exact ENV4p| exact MU4| exact WM4| eassumption| apply in_or_app; left; apply in_or_app; right; left; reflexivity| rewrite E80; lia| lia| lia| lia]).
    assert (HPe5 : RHEAP st4 ((([(ph, Ah, 2 * hs)] ++ [(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ [(ps, As, 5968)]) ++ LB) mP4) by (destruct ENV4p as (HPx & _); exact HPx).
    assert (PR5 : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m mE5)
      by (eapply (dinit_pres_munchH LB _ m mP4 mE5 st4 (([(ph, Ah, 2 * hs)] ++ [(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ [(ps, As, 5968)])); [exact PR4p| exact MU4| exact WM4| exact HPe5| apply in_or_app; right; left; reflexivity| lia]).
    assert (AGs5 : agree_on (As + 212) (As + 5881) mz mE5)
      by (eapply (dinit_ags_munch mz mP4 mE5 S As); [exact AGs4p| exact MU4| exact WM4| lia| lia| lia]).
    assert (BKrw5 : BK (Some pw) Aw (2 * ws) _ mE5)
      by (eapply BK_munch; [exact BKrw4p| exact MU4| exact WM4| intros q E; eapply (buf_disjH st4 ([(ph, Ah, 2 * hs)] ++ [(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) LB mP4 q Aw (2 * ws) S As ps lo); [exact HPc4p| in_owS E| lia| exact CEIL]]).
    assert (BKrp5 : BK (Some pp) Ap (2 * ws) _ mE5)
      by (eapply BK_munch; [exact BKrp4p| exact MU4| exact WM4| intros q E; eapply (buf_disjH st4 ([(ph, Ah, 2 * hs)] ++ [(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) LB mP4 q Ap (2 * ws) S As ps lo); [exact HPc4p| in_owS E| lia| exact CEIL]]).
    assert (BKrh5 : BK (Some ph) Ah (2 * hs) _ mE5)
      by (eapply BK_munch; [exact BKrh4p| exact MU4| exact WM4| intros q E; eapply (buf_disjH st4 ([(ph, Ah, 2 * hs)] ++ [(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) LB mP4 q Ah (2 * hs) S As ps lo); [exact HPc4p| in_owS E| lia| exact CEIL]]).
    pose proof ENV5 as (HPx5 & _ & _ & _ & _ & AUX5 & SPB5 & _ & STK5 & _ & _ & ERR5 & _ & MI5). rewrite E80 in STK5, SPB5. unfold errno_addr in ERR5.
    assert (HPc5 : RHEAP st4 (([(ph, Ah, 2 * hs)] ++ [(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ (ps, As, 5968) :: LB) mE5) by (rewrite <- app_assoc in HPx5; cbn [app] in HPx5; exact HPx5).
    assert (INs5 : In (ps, As, 5968) (([(ph, Ah, 2 * hs)] ++ [(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ (ps, As, 5968) :: LB)) by (apply in_or_app; right; left; reflexivity).
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx =>
      change (implM usegs tm st4 (deflateInit2_postG2 lva wba ml st ra sp gp (wz RATP) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m) msx) end.
    eapply (dinit_mzalloc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc mE5 st4 (([(ph, Ah, 2 * hs)] ++ [(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ (ps, As, 5968) :: LB) lb 4 (lb * 4) lo B errv4);
      [ exact HPc5 | exact AUX5 | rewrite E80; exact SPB5 | rewrite E80; exact STK5 | exact CEIL | rewrite E80; unfold RMALLOC_STACK; lia | exact ERR5 | exact MI5
      | reflexivity | reflexivity | reflexivity | lia | lia | lia | lia | ].
    intros pb st5 v50 v51 v52 d50 d51 d52 d53 d54 d55 d56 d57 v53 v54 v55 v56 mP5 errv5 MIp5 STp5 ERRp5 AUXp5 HPR5 EFA5 ESO5 RES5.
    rewrite E80 in STp5, HPR5.
    destruct RES5 as (Ab & jkb & -> & BRb & HPp5 & CBb). pose proof (conj BRb CBb) as BUFrb.
    assert (HPc5p : RHEAP st5 (([(pb, Ab, lb * 4)] ++ [(ph, Ah, 2 * hs)] ++ [(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ (ps, As, 5968) :: LB) mP5) by exact HPp5.
    replace (ret_pc (wz 91848)) with (wz 91848) by (symmetry; rpc).
    assert (ENV5p : lx_env mP5 st5 (([(pb, Ab, lb * 4)] ++ [(ph, Ah, 2 * hs)] ++ [(pp, Ap, 2 * ws)] ++ [(pw, Aw, 2 * ws)]) ++ [(ps, As, 5968)]) LB (wz (bv_unsigned sp + -80)) (wz RATP) B lo errv5 canary).
    { eapply (lx_env_heap mE5 mP5 st4 st5); [exact ENV5| rewrite E80; eapply rheap_pres_weaken; [exact HPR5| lia| intros bx Hb; first [right; exact Hb | apply in_or_app; right; right; exact Hb]]
        | rewrite <- app_assoc; cbn [app]; exact HPc5p| exact MIp5| rewrite E80; exact STp5| exact ERRp5| exact AUXp5]. }
    assert (PR5p : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m mP5).
    { eapply lx_pres_trans; [exact PR5|]. apply lx_pres_of_heap_pres. eapply rheap_pres_weaken; [exact HPR5| lia| intros bx Hb; first [right; exact Hb | apply in_or_app; right; right; exact Hb]]. }
    assert (AGs5p : agree_on (As + 212) (As + 5881) mz mP5).
    { eapply agree_on_trans; [exact AGs5|]. eapply (agree_on_hpres _ _ _ _ _ _ HPR5); [lia| lia|].
      intros a Ha. right; right. exists (ps, As, 5968). split; [exact INs5| cbn [blk_addr blk_size fst snd]; lia]. }
    assert (BKrw5p : BK (Some pw) Aw (2 * ws) _ mP5) by (eapply BK_hpres; [exact BKrw5| exact HPR5| intros q E; eapply buf_inH; [exact HPc5| in_owS E]]).
    assert (BKrp5p : BK (Some pp) Ap (2 * ws) _ mP5) by (eapply BK_hpres; [exact BKrp5| exact HPR5| intros q E; eapply buf_inH; [exact HPc5| in_owS E]]).
    assert (BKrh5p : BK (Some ph) Ah (2 * hs) _ mP5) by (eapply BK_hpres; [exact BKrh5| exact HPR5| intros q E; eapply buf_inH; [exact HPc5| in_owS E]]).
    pose proof (BK_refl (Some pb) Ab (lb * 4) mP5) as BKrb5p.
    assert (ESOs5 : ps_so st5 = ps_so s) by (rewrite ESO5; exact ESOs4).
    assert (EFAs5 : ps_fa st5 = ps_fa s) by (rewrite EFA5; exact EFAs4).
    tr_blk HPR5 GA4 GA5 (ps, As, 5968) INs5. tr_blk HPR5 GD4 GD5 (ps, As, 5968) INs5. tr_up HPR5 ZS4 ZS5. tr_up HPR5 FR4 FR5.
    clear GA4 GD4 ZS4 FR4.
    pose proof (munch_refl [(S, S + 112); (As, As + 212); (As + 5881, As + 5968)] mP5) as MU5. pose proof (wmono_refl usegs mP5) as WM5.

    assert (EGZ : jw jkz 56 = wz 0) by (apply jw_zero; [lia| intros k Hk; apply HZz; lia]).
    rewrite EGZ in GA5.
    subst ws hs lb. subst wb. subst lv.
    pose proof (dinit2G_tail HND HBR HBD HFRAME HTRI lva wba ml st Hlva Hwba Hml Hst) as TL. cbv zeta in TL.
    eapply (TL ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m s LB S ni ai ti no ao to p1 p2 lo B canary
              ps As jkz mz pw pp ph pb Aw Ap Ah Ab jkw jkp jkh jkb mP2 mP3 mP4 mP5 st5 errv5 dt0 p30 adl0 resv0 _);
      [ exact SIF | exact LOSP | exact SP16 | exact FRM | exact ENV5p | exact PR5p | exact ESOs5 | exact EFAs5 | exact (unbox _ CBXz) | exact HZz | exact (unbox _ BRX) | exact AGs5p
      | exact BKrw5p | exact BKrp5p | exact BKrh5p | exact BUFrw | exact BUFrp | exact BUFrh | exact BUFrb | exact GA5 | exact GD5 | exact ZS5 | exact FR5 ].
Qed.
End DINITG.
End WithCeiling0.
