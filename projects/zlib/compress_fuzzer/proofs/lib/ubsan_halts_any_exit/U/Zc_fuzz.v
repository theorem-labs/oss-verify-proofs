(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zc_fuzz.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and addresses changed; 133 of its 527 lines of code are new or changed and 675 lines of the source are left out. *)
                 

(* Modified by Theorem Labs, 2026-12. Share the output buffer and length proof. *)
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.Contracts.Stream Require Codec.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP MonadX Frame.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.MallocU Require Import RMallocRep RMallocTree RMalloc_iface RCalloc_iface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim STree Malloc Monad Stdio ZApi ZHarness ZInst ZTarget ZApiL ZHarnessL ZApiC ZHarnessC ZInstC ZTargetC Target Prog.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.P Require Import Startup_glue Zc_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Layout Exit Printf_lib Drv_kit Drv_facts Zlib_iface Zh_kit F_memcpy F_memcmp F_atexit Exit_cb Zc_wkit Zc_iface Zc_fuzzH Zc_fuzzT.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import StoreFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation usegs := Image.usegs.
Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.
Ltac rpc := apply ret_pc_even; [lia| reflexivity].
Ltac nm n t := first [t | fail 100 "premise" n].
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_lia__].

Local Transparent the_zapi the_zapiC.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Notation za := the_zapi.
Notation zc := the_zapiC.

Section FZ.
  Variable R : zreps.
  Hypothesis ZOK : zlib_okC R.
  Hypothesis CBND : compressBound_stmt.
  Hypothesis CALLOC : rcalloc_stmt.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis FREE : rfree_stmt.
  Hypothesis C2 : rcompress2_stmt.
  Hypothesis UNC : runcompress_stmt.
  Hypothesis HFRAME : RHEAP_frame_stmt.
  Hypothesis HBR : RHEAP_block_range_stmt.
  Hypothesis HND : RHEAP_blocks_nodup_stmt.
  Hypothesis HBD : RHEAP_blocks_disjoint_stmt.

  (** The section's hypotheses, for the arguments of [Zc_fuzzT]'s closed lemmas. *)
  Local Ltac fz_hyp := first [ exact R | exact ZOK | exact CBND | exact CALLOC | exact MALLOC | exact FREE | exact C2 | exact UNC
                             | exact HFRAME | exact HBR | exact HND | exact HBD ].
  (** The last alternative of each premise list: a hypothesis of the goal's type, else report the goal. *)
  Local Ltac fz_last := first [ eassumption | (match goal with |- ?G => idtac "DBG-GOAL:" G end; fail) ].

  (** [Zc_fuzzT]'s frame and byte helpers, with this section's hypotheses supplied: whichever of them a closed
      helper takes, the walk below calls these names alone. *)
  Local Lemma frame_top24 : forall m A (c0 c1 c2 : cell) rest,
    rw_cells usegs m A (c0 :: c1 :: c2 :: rest) -> csize c0 = 8%nat -> csize c1 = 8%nat -> csize c2 = 8%nat ->
    rw_cells usegs m A (CB 24 (cells_bytes [c0; c1; c2]) :: rest).
  Proof. intros. eapply Zc_fuzzT.frame_top24; first [ fz_hyp | eassumption | fz_last ]. Qed.
  Local Lemma frame_split4 : forall m A (j0 : list byte) (c1 c2 : cell) rest,
    rw_cells usegs m A (CB 8 j0 :: c1 :: c2 :: rest) -> csize c1 = 8%nat -> csize c2 = 8%nat ->
    rw_cells usegs m A [CB 8 j0] /\ rw_cells usegs m (A + 8) [c1] /\ rw_cells usegs m (A + 16) [c2] /\ rw_cells usegs m (A + 24) rest.
  Proof. intros. eapply Zc_fuzzT.frame_split4; first [ fz_hyp | eassumption | fz_last ]. Qed.
  Local Lemma land255_small : forall x, 0 <= x < 256 -> Z.land x 255 = x.
  Proof. intros. eapply Zc_fuzzT.land255_small; first [ fz_hyp | eassumption | fz_last ]. Qed.
  Local Lemma zc_bound_mono : forall a b, 0 <= a <= b -> b <= 2^21 -> zc_bound zc a <= zc_bound zc b.
  Proof. intros. eapply Zc_fuzzT.zc_bound_mono; first [ fz_hyp | eassumption | fz_last ]. Qed.
  Local Lemma to_bytes_nth : forall (l : list Z) i, 0 <= i < zlength l -> nth_error (to_bytes l) (Z.to_nat i) = Some (Z_to_bv 8 (znth l i)).
  Proof. intros. eapply Zc_fuzzT.to_bytes_nth; first [ fz_hyp | eassumption | fz_last ]. Qed.
  Local Lemma znth_byte : forall (l : list Z) i, Forall (fun c => 0 <= c < 256) l -> 0 <= i < zlength l -> 0 <= znth l i < 256.
  Proof. intros. eapply Zc_fuzzT.znth_byte; first [ fz_hyp | eassumption | fz_last ]. Qed.
  Local Lemma unsigned8 : forall z, 0 <= z < 256 -> bv_unsigned (Z_to_bv 8 z) = z.
  Proof. intros. eapply Zc_fuzzT.unsigned8; first [ fz_hyp | eassumption | fz_last ]. Qed.

  (** A pointer-overflow trap of the UBSan build: a branch to [unimp] that is not taken. *)
  Local Ltac trap_not_taken K := if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia|].

  (** oss-fuzz #16582: the cases of a return code's word (the P k5 edition's fz_wint_cases: the statement of
      P/Zc_uncompress2's wint_cases under a new name; Zc_fuzz does not import Zc_uncompress2). *)
  Lemma fz_wint_cases : forall rc, - 2^31 <= rc < 2^31 ->
    (0 <= rc /\ bv_unsigned (wint rc) = rc) \/ (rc < 0 /\ bv_unsigned (wint rc) = rc + 2^64).
  Proof.
    intros rc Hrc. unfold wint. cbv beta delta [MallocRep.wz]. rewrite unsigned_lit by (apply Z.mod_pos_bound; lia).
    destruct (Z.lt_ge_cases rc 0) as [Ng|Ng]; [right| left]; (split; [lia|]).
    - symmetry. apply (Z.mod_unique_pos _ _ (-1)); lia.
    - apply Z.mod_small. lia.
  Qed.

  (* oss-fuzz #16582 branches: from the branch hypothesis K (after zify_cond) and the cases WC of a return code, the
     code is Z_MEM_ERROR (fz_rc_m4) or it is not (fz_rc_n4). *)
  Local Ltac fz_rc_m4 K WC :=
    lazymatch type of K with
    | bv_unsigned (wint ?rc) = ?r =>
        let v := eval vm_compute in r in change r with v in K;
        let WS := fresh "WS" in let WQ := fresh "WQ" in destruct WC as [[WS WQ]|[WS WQ]]; lia
    | ?r = bv_unsigned (wint ?rc) =>
        let v := eval vm_compute in r in change r with v in K;
        let WS := fresh "WS" in let WQ := fresh "WQ" in destruct WC as [[WS WQ]|[WS WQ]]; lia
    end.
  Local Ltac fz_rc_n4 K :=
    let CE := fresh "CE" in intros CE; rewrite CE in K; vm_compute in K;
    first [ exact (K eq_refl) | discriminate K | (apply K; reflexivity) ].

  Theorem fz_main : rfuzz_oneC_stmt.
  Proof.
    unfold rfuzz_oneC_stmt. intros until canary.
    intros HP0 LXS0 ZLS0 SEW0 SSP0 AUX0 SPB B63 ST0 LOC LOG LOSP ERR0 TP MI0 SP16 POK0 SOF0 ADP0 XCB0 FRM -> ->.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof LOSP as LOSP0. unfold LX_FUZZ_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
    pose proof POK0 as (DBY0 & DR & D0 & D63 & D30 & PIN0).
    assert (DL0 : 0 <= zlength d) by (unfold zlength; lia).
    assert (ENV0 : lx_env m s [] LB sp tp B lo errv canary).
    { unfold lx_env. cbn [app]. unfold GLOBALS_TOP. repeat (split; [eassumption|]). eassumption. }
    assert (LBR : forall b, In b LB -> rblock_range (blk_addr b) (blk_size b)) by (intros b Hb; exact (HBR _ _ _ _ HP0 Hb)).
    assert (PAYR : forall a, D <= a < D + zlength d -> a < lo /\ (a < 0x10000 \/ 0x5f000 <= a) /\ in_block LB a).
    { intros a Ha. destruct PIN0 as [EP|(bd & Hbd & B1 & B2)]; [rewrite EP in Ha; unfold zlength in Ha; cbn in Ha; lia|].
      pose proof (LBR bd Hbd) as (_ & _ & _ & BC & BI). split; [lia|]. split; [lia|]. exists bd. split; [exact Hbd| lia]. }
    pose proof ZLS0 as (_ & _ & (v1 & v2 & ZHC) & MRP). unfold ZH_STATICS in ZHC. unfold ZL_MREPL in MRP. cbv beta delta [MallocRep.wz] in MRP.
    unfold fuzz_oneC. cbn [bind ret unreachable lib_malloc lib_free lops Target.ops]. rewrite (norm8_id d DR).
    unfold LX_FUZZ. cbv beta delta [MallocRep.wz].
    pose proof (munch_refl [(bv_unsigned sp + -96, bv_unsigned sp); (0x3d810, 0x3d810 + 16)] m) as MU. pose proof (wmono_refl usegs m) as WM.
    assert (LD : Z.of_nat (length (to_bytes d)) = zlength d) by (rewrite to_bytes_len; reflexivity).
    set (RP := rfuzz_one_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB D d lo B canary m).
    assert (IMG : forall a, 0x2b240 <= a < 0x5f000 -> ~ (0x3d810 <= a < 0x3d810 + 16) -> outside [(bv_unsigned sp + -96, bv_unsigned sp); (0x3d810, 0x3d810 + 16)] a) by (intros a Ha Hz; cbn [outside]; lia).

    assert (OWN : forall mm (w1 w2 : word), munch [(bv_unsigned sp + -96, bv_unsigned sp); (0x3d810, 0x3d810 + 16)] m mm -> wmono usegs m mm -> mem_inv usegs mm ->
                    stk usegs mm lo (bv_unsigned sp + -96) -> rw_cells usegs mm 0x3d810 [C8 w1; C8 w2] ->
                    lx_env mm s [] LB (Z_to_bv 64 (bv_unsigned sp + -96)) tp B lo errv canary
                    /\ lx_pres LB (bv_unsigned sp) [LXW_ZH; LXW_STDERR] m mm /\ payload_ok mm LB D d
                    /\ stdout_file mm (ps_so s) /\ adp_cells_cb mm /\ xcb_cells mm).
    { intros mm w1 w2 MUm WMm MIm STm ZHm. pose proof (agree_on_of_munch _ _ _ MUm WMm) as AGm.
      split; [| split; [| split; [| split; [| split]]]].
      - eapply (lx_env_munch_gen _ m mm); [exact HFRAME| exact ENV0| exact MUm| exact WMm| exact MIm| rewrite unsigned_lit by lia; exact STm| rewrite unsigned_lit by lia; lia| | | | ].
        + constructor; [left; cbn [fst]; lia|]. constructor; [| constructor]. right; left. cbn [fst snd].
          unfold MallocU.RMallocRep.RLIBC, MallocU.RMallocRep.RCTX, MallocU.RMallocRep.RSSP_GUARD, MallocU.RMallocRep.RGOT_SSP.
          first [lia | (match goal with |- ?G => idtac "DBG-GOAL-99:" G end; fail)].
        + intros a Ha. cbn [outside]. unfold ZH_STATICS, stderr_addr in Ha. lia.
        + eapply stderr_wfile0_agree; [exact AGm| | exact SEW0]. intros a Ha. cbn [outside]. unfold stderr_addr in Ha. lia.
        + exists w1, w2. exact ZHm.
      - eapply lx_pres_of_munch; [exact MUm| exact WMm|]. intros a [HX [Ha|[(b & Hb & Hr)|[Ha _]]]]; cbn [outside].
        + lia.
        + pose proof (LBR b Hb) as (_ & _ & _ & BC & BI). lia.
        + split; [lia|]. split; [| exact I]. intros Hz. apply HX. cbn [rin_ivs]. left. unfold LXW_ZH, ZH_STATICS. cbn [fst snd]. lia.
      - eapply payload_ok_agree; [exact AGm| exact POK0|]. intros a Ha. destruct (PAYR a Ha) as (P1 & P2 & _). cbn [outside]. lia.
      - eapply stdout_file_agree; [exact AGm| | exact SOF0]. intros a Ha. apply IMG; unfold stdout_addr in Ha; lia.
      - destruct ADP0 as (A1 & A2 & A3 & A4 & A5 & A6). unfold adp_cells_cb.
        repeat split; (eapply rw_cells_agree; [exact AGm| eassumption| intros a Ha; cbn in Ha; apply IMG; unfold RINIT_FLAG, RIN_CB, RATX_FIN, RATX_LOCK, RATX_HEAD, RATX_A0 in *; lia]).
      - destruct XCB0 as (td0 & td1 & td2 & td3 & t & X1 & Ht & X2). exists td0, td1, td2, td3, t.
        split; [eapply rw_cells_agree; [exact AGm| exact X1| intros a Ha; cbn in Ha; apply IMG; unfold REXIT_LOCK in *; lia]|]. split; [exact Ht|].
        eapply rw_cells_agree; [exact AGm| exact X2| intros a Ha; cbn in Ha; apply IMG; unfold REXIT_LOCK in *; lia]. }
    apply box in DBY0.
    unfold implM. iprefix.
    (* 0x15f80: the frame, the size test *)
    zstep. carve_frame 96%nat ST0.
    apply (rw_cells_split_CB usegs _ _ [] 96 junk [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
    do 9 zstep. do 4 zstep. zstep. if_cases KSZ; zify_cond KSZ.
    {
      assert (OUTR : zlength d < 10 \/ 1048576 < zlength d) by (pose proof (proj2 (size_test_zc (zlength d) ltac:(lia))) as ST'; lia).
      replace ((zlength d <? ZC_MIN) || (ZC_MAX <? zlength d)) with true by (symmetry; apply orb_true_iff; unfold ZC_MIN, ZC_MAX; destruct OUTR; [left; apply Z.ltb_lt| right; apply Z.ltb_lt]; lia).
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => destruct (OWN mx v1 v2 MU WM MI0 ST0 ZHC) as (ENV1 & PRES1 & POK1 & _) end.
      lazymatch type of FR with rw_cells _ ?mx _ (?c0 :: ?c1 :: ?c2 :: ?rest) => pose proof (frame_top24 mx _ c0 c1 c2 rest FR eq_refl eq_refl eq_refl) as FR24 end.
      cbn [cells_bytes cbytes app] in FR24.
      eapply evt_mono; [eapply fz_exit; first [ fz_hyp | exact ENV1 | exact FR24 | exact PRES1 | reflexivity | exact FRM | (cbn; lia) | exact POK1 | exact SPB | exact LOSP0 | fz_last ]|].
      intros ms' H'. apply impl_ret_ok. apply evt_done. exact H'. }
    assert (SZ : 10 <= zlength d <= 1048576) by (apply (proj1 (size_test_zc (zlength d) ltac:(lia))); lia).
    replace ((zlength d <? ZC_MIN) || (ZC_MAX <? zlength d)) with false by (symmetry; apply orb_false_iff; unfold ZC_MIN, ZC_MAX; split; apply Z.ltb_ge; lia).

    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m1 end.
    assert (BY1 : bytes_at usegs m1 D (to_bytes d)).
    { eapply bytes_at_agree; [exact (agree_on_of_munch _ _ _ MU WM)| exact (unbox _ DBY0)|]. intros a Ha. rewrite LD in Ha. destruct (PAYR a Ha) as (P1 & P2 & _). cbn [outside]. lia. }
    apply box in BY1.
    pose proof (znth_byte d 0 DR ltac:(lia)) as RB0. pose proof (znth_byte d 1 DR ltac:(lia)) as RB1. pose proof (znth_byte d 2 DR ltac:(lia)) as RB2.
    set (c0 := Z_to_bv 8 (znth d 0)). set (c1 := Z_to_bv 8 (znth d 1)). set (c2 := Z_to_bv 8 (znth d 2)).
    assert (E0 : bv_unsigned c0 = znth d 0) by (apply unsigned8; exact RB0). assert (E1 : bv_unsigned c1 = znth d 1) by (apply unsigned8; exact RB1). assert (E2 : bv_unsigned c2 = znth d 2) by (apply unsigned8; exact RB2).
    pose proof (magic5_cells m1 ltac:(assumption)) as RO5. unfold A_MAGIC5 in RO5.

    (* 0x15fbc, 0x15fc4: the traps on the payload pointer and on payload + 1's base *)
    zstep. trap_not_taken KT0.
    zstep. zstep. trap_not_taken KT1.
    pose proof (u8ro_read usegs m1 _ _ 1 c1 (wa (D + 1)) (unbox _ BY1) (to_bytes_nth d 1 ltac:(lia)) ltac:(lia) eq_refl) as R1.
    zstep. clear R1. cbv beta.
    do 6 zstep.
    fold (mod5_mach (bv_unsigned c1)). rewrite (mod5_mach_ok (bv_unsigned c1)) by lia. rewrite E1.

    (* 0x15fe4: li a3,4; add a2,a0,1; the compression method's branch joins at 0x15ff4 *)
    lazymatch goal with |- evt _ ?Q _ =>
      assert (JOIN : forall r14' : word,
        evt usegs Q (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 (zlength d)) (Z_to_bv 64 (D + 1)) (Z_to_bv 64 4) r14' a5 a6 a7
                             s2 s3 (Z_to_bv 64 (sel_cm d)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x160ac) fc None m1 (seg_rom usegs)))
    end.
    2:{ zstep. zstep. zstep. if_cases KCM; zify_cond KCM; rewrite ?Z.mod_small in KCM by lia.
        - replace (znth d 1 mod 5) with (sel_cm d) by (unfold sel_cm; replace (znth d 1 mod 5 =? 4) with false by (symmetry; apply Z.eqb_neq; exact KCM); reflexivity). apply JOIN.
        - zstep. replace (Z_to_bv 64 8) with (Z_to_bv 64 (sel_cm d)) by (unfold sel_cm; rewrite KCM; reflexivity). apply JOIN. }
    intros r14'.

    (* 0x15ff4: the traps on payload + 1 and payload + 2 *)
    zstep. zstep. trap_not_taken KT2.
    zstep. zstep. trap_not_taken KT3.
    pose proof (u8ro_read usegs m1 _ _ 0 c0 (wa (D + 0)) (unbox _ BY1) (to_bytes_nth d 0 ltac:(lia)) ltac:(lia) eq_refl) as R0.
    zstep. clear R0. cbv beta.
    pose proof (u8ro_read usegs m1 _ _ 2 c2 (wa (D + 2)) (unbox _ BY1) (to_bytes_nth d 2 ltac:(lia)) ltac:(lia) eq_refl) as R2.
    zstep. clear R2. cbv beta.
    zstep. zstep. zstep. zstep.
    set (n := zlength d - 3) in *.
    replace (zlength d + -3) with n by lia.
    eapply evt_cut.
    { eapply CBND with (n := n); [lia| reflexivity| assumption]. }
    cbv beta. intros ms2 (u0 & u1 & u2 & b0' & b1' & b2' & b3' & b4' & b5' & b6' & b7' & u3 & u4 & u5 & u6 & -> & CBV).
    replace (ret_pc (Z_to_bv 64 0x160d4)) with (Z_to_bv 64 0x160d4) by (symmetry; rpc).
    specialize (CBV ltac:(unfold ZH_MAX; lia)). subst b0'.
    set (cl := zc_bound zc n) in *. change (z_bound za n) with cl.
    pose proof (zo_boundC zc the_zapiC_ok n ltac:(unfold ZC_MAX; lia)) as CLF. fold cl in CLF. unfold ZBC_MAX, ZC_MAX in CLF.

    cbv beta delta [MallocRep.wz].
    do 3 zstep. zs. zs. do 3 zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m2 end.
    replace (zlength d + -3) with n in ZHC by lia.
    destruct (OWN m2 _ _ MU WM MI0 ST0 ZHC) as (ENV2 & PRES2 & POK2 & SOF2 & ADP2 & XCB2).
    assert (E96 : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -96)) = bv_unsigned sp + -96) by (apply unsigned_lit; lia).
    assert (SPM : (bv_unsigned sp + -96) mod 16 = 0) by (clear - SP16 RSP; Z.div_mod_to_equations; lia).
    pose proof ENV2 as (HP2 & _ & _ & _ & _ & AUX2 & _ & _ & ST2 & _ & _ & ERR2 & _ & MI2). cbn [app] in HP2. rewrite E96 in ST2.
    assert (WLD2 : WLD sp LB D d n m s m2 s).
    { unfold WLD. split; [exact PRES2|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact POK2|].
      split; [unfold zhc_statics, ZH_STATICS; cbv beta delta [MallocRep.wz]; exact ZHC|]. split; [exact MRP|]. split; [exact SOF2|]. split; [exact ADP2| exact XCB2]. }
    clear PRES2 POK2 SOF2 ADP2 XCB2 MU WM.
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm s RP msx) end.
    eapply implM_bind.
    { eapply CALLOC with (s := s) (LB := LB) (n := cl) (lo := lo) (B := B) (errv := errv);
        rewrite ?E96; unfold RCALLOC_STACK, RMALLOC_STACK, RMALLOC_REPLACED;
        [ exact HP2 | exact AUX2 | lia | exact ST2 | exact LOC | lia | exact ERR2 | exact MRP | exact MI2 | exact TP | reflexivity | reflexivity | lia ]. }
    cbv beta. intros r ss3 ms3 PO. unfold rcalloc_post in PO.
    destruct PO as (x0 & x1' & x2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & x3 & x4 & x5 & x6 & m3 & errv3 & -> & MI3 & ST3 & ERR3 & AUX3 & HPR3 & EFA3 & ESO3 & RES).
    replace (ret_pc (Z_to_bv 64 0x160f4)) with (Z_to_bv 64 0x160f4) by (symmetry; rpc).
    pose proof HPR3 as HPR3r. rewrite E96 in HPR3r.
    assert (WLD3 : WLD sp LB D d n m s m3 ss3)
      by (eapply WLD_heap with (L := LB) (m := m2) (ss := s); first [ fz_hyp | exact PAYR | exact WLD2 | exact HPR3r | exact ESO3 | exact EFA3 | auto | fz_last ]).
    pose proof (agree_of_heap_pres _ _ _ _ HPR3r) as AG3.
    assert (FR3 : rw_cells usegs m3 (bv_unsigned sp + -96) [CB 8 (take 8 junk); CB 8 (take 8 (drop 8 junk)); CB 8 (take 8 (drop 8 (drop 8 junk))); C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { eapply rw_cells_agree; [exact AG3| exact FR| intros a Ha; cbn in Ha; left; lia]. }
    clear FR.
    destruct r as [cp|].
    2:{
      destruct RES as [-> HP3].
      assert (ENV3 : lx_env m3 ss3 [] LB (Z_to_bv 64 (bv_unsigned sp + -96)) tp B lo errv3 canary) by (eapply lx_env_heap; [exact ENV2| exact HPR3| exact HP3| exact MI3| exact ST3| exact ERR3| exact AUX3]).
      rewrite E96 in ST3.
      apply implM_ret.
      pose proof (munch_refl ([] : list (Z * Z)) m3) as MU. pose proof (wmono_refl usegs m3) as WM.
      zstep. zstep. if_true. zstep. zstep. zstep. zstep.
      eapply evt_cut; [eapply rfree_null_spec; reflexivity|]. cbv beta. intros ms4 ->.
      replace (ret_pc (Z_to_bv 64 0x16258)) with (Z_to_bv 64 0x16258) by (symmetry; rpc).
      zstep. zstep.
      eapply evt_cut; [eapply rfree_null_spec; reflexivity|]. cbv beta. intros ms5 ->.
      replace (ret_pc (Z_to_bv 64 0x16260)) with (Z_to_bv 64 0x16260) by (symmetry; rpc).
      destruct WLD3 as (PRES3 & ESO3' & EFA3' & POK3 & _).
      pose proof (frame_top24 m3 _ _ _ _ _ FR3 eq_refl eq_refl eq_refl) as FR24.
      eapply fz_exit; first [ fz_hyp | exact ENV3 | exact FR24 | exact PRES3 | exact ESO3' | exact EFA3' | exact FRM | (cbn; lia) | exact POK3 | exact SPB | exact LOSP0 | fz_last ]. }

    destruct RES as (C & -> & CR & HP3 & CZ3).
    pose proof CR as (C0 & _ & _ & CC & CI).
    assert (ENV3 : lx_env m3 ss3 [(cp, C, cl)] LB (Z_to_bv 64 (bv_unsigned sp + -96)) tp B lo errv3 canary) by (eapply lx_env_heap; [exact ENV2| exact HPR3| exact HP3| exact MI3| exact ST3| exact ERR3| exact AUX3]).
    destruct WLD3 as (PRES3 & ESO3' & EFA3' & POK3 & ZST3 & MRP3 & WREST3).
    rewrite E96 in ST3.

    unfold implM. iprefix.
    pose proof (munch_refl ([] : list (Z * Z)) m3) as MU. pose proof (wmono_refl usegs m3) as WM.
    zstep. zstep. if_cases KC; zify_cond KC; rewrite ?unsigned_lit in KC by lia; [exfalso; lia|]. do 3 zstep.
    clear MU WM.
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm ss3 RP msx) end.
    eapply implM_bind.
    { eapply CALLOC with (s := ss3) (LB := (cp, C, cl) :: LB) (n := n) (lo := lo) (B := B) (errv := errv3);
        rewrite ?E96; unfold RCALLOC_STACK, RMALLOC_STACK, RMALLOC_REPLACED;
        [ exact HP3 | exact AUX3 | lia | exact ST3 | exact LOC | lia | exact ERR3 | exact MRP3 | exact MI3 | exact TP | reflexivity | reflexivity | lia ]. }
    cbv beta. intros r ss4 ms4 PO. unfold rcalloc_post in PO.
    destruct PO as (y0 & y1 & y2 & f0 & f1 & f2 & f3 & f4 & f5 & f6 & f7 & y3 & y4 & y5 & y6 & m4 & errv4 & -> & MI4 & ST4 & ERR4 & AUX4 & HPR4 & EFA4 & ESO4 & RES).
    replace (ret_pc (Z_to_bv 64 0x16108)) with (Z_to_bv 64 0x16108) by (symmetry; rpc).
    pose proof HPR4 as HPR4r. rewrite E96 in HPR4r.
    assert (WLD4 : WLD sp LB D d n m s m4 ss4)
      by (eapply WLD_heap with (L := (cp, C, cl) :: LB) (m := m3) (ss := ss3);
          first [ fz_hyp | exact PAYR | exact (conj PRES3 (conj ESO3' (conj EFA3' (conj POK3 (conj ZST3 (conj MRP3 WREST3))))))
                | exact HPR4r | exact ESO4 | exact EFA4 | (intros b Hb; right; exact Hb) | fz_last ]).
    assert (HPR4' : rheap_pres LB (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -96))) m3 m4) by (rewrite E96; eapply rheap_pres_weaken; [exact HPR4r| lia| intros b Hb; right; exact Hb]).
    pose proof (agree_of_heap_pres _ _ _ _ HPR4r) as AG4.
    lazymatch type of FR3 with rw_cells _ _ _ ?cells => assert (FR4 : rw_cells usegs m4 (bv_unsigned sp + -96) cells) by (eapply rw_cells_agree; [exact AG4| exact FR3| intros a Ha; cbn in Ha; left; lia]) end.
    assert (CZ4 : rw_cells usegs m4 C [CB (Z.to_nat cl) (zeros (Z.to_nat cl))]).
    { eapply rw_cells_agree; [exact AG4| exact CZ3|]. intros a Ha. cbn [cells_size csize Nat.add] in Ha. rewrite Nat.add_0_r, Z2Nat.id in Ha by lia.
      right; right. exists (cp, C, cl). split; [left; reflexivity| cbn [blk_addr blk_size fst snd]; lia]. }
    clear FR3 CZ3 AG3 AG4.
    destruct r as [up|].
    2:{
      destruct RES as [-> HP4].
      assert (ENV4 : lx_env m4 ss4 [(cp, C, cl)] LB (Z_to_bv 64 (bv_unsigned sp + -96)) tp B lo errv4 canary) by (eapply lx_env_heap; [exact ENV3| exact HPR4'| exact HP4| exact MI4| exact ST4| exact ERR4| exact AUX4]).
      rewrite E96 in ST4.
      cbn [Target.lib_free_opt].
      unfold implM. iprefix.
      pose proof (munch_refl ([] : list (Z * Z)) m4) as MU. pose proof (wmono_refl usegs m4) as WM.
      zstep. if_true. zstep. zstep. zstep. zstep.
      clear MU WM. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm ss4 RP msx) end.
      eapply implM_bind.
      { eapply FREE with (s := ss4) (LB := (cp, C, cl) :: LB) (p := cp) (A := C) (n := cl) (lo := lo) (B := B) (errv := errv4);
          rewrite ?E96; unfold RFREE_STACK;
          [ exact HP4 | left; reflexivity | exact AUX4 | lia | exact ST4 | exact LOC | lia | exact ERR4 | exact MI4 | exact TP | reflexivity ]. }
      cbv beta. intros [] ss5 ms5 PO.
      destruct PO as (n0 & n1 & n2 & i0 & i1 & i2 & i3 & i4 & i5 & i6 & i7 & n3 & n4 & n5 & n6 & m5 & -> & MI5 & ST5 & ERR5 & AUX5 & HPR5 & EFA5 & ESO5 & HP5).
      replace (ret_pc (Z_to_bv 64 0x16258)) with (Z_to_bv 64 0x16258) by (symmetry; rpc).
      rewrite (lb_remove_head cp C cl _ (HND _ _ _ HP4)) in HPR5, HP5.
      pose proof HPR5 as HPR5r. rewrite E96 in HPR5r.
      assert (WLD5 : WLD sp LB D d n m s m5 ss5)
        by (eapply WLD_heap with (L := LB) (m := m4) (ss := ss4); first [ fz_hyp | exact PAYR | exact WLD4 | exact HPR5r | exact ESO5 | exact EFA5 | auto | fz_last ]).
      assert (ENV5 : lx_env m5 ss5 [] LB (Z_to_bv 64 (bv_unsigned sp + -96)) tp B lo errv4 canary).
      { eapply (lx_env_heap m4 m5 ss4 ss5); [exact ENV4| exact HPR5| exact HP5| exact MI5| exact ST5| exact ERR5| exact AUX5]. }
      lazymatch type of FR4 with rw_cells _ _ _ ?cells => assert (FR5 : rw_cells usegs m5 (bv_unsigned sp + -96) cells) by (eapply rw_cells_agree; [exact (agree_of_heap_pres _ _ _ _ HPR5r)| exact FR4| intros a Ha; cbn in Ha; left; lia]) end.
      rewrite E96 in ST5.
      apply implM_ret.
      pose proof (munch_refl ([] : list (Z * Z)) m5) as MU. pose proof (wmono_refl usegs m5) as WM.
      zstep. zstep.
      eapply evt_cut; [eapply rfree_null_spec; reflexivity|]. cbv beta. intros ms6 ->.
      replace (ret_pc (Z_to_bv 64 0x16260)) with (Z_to_bv 64 0x16260) by (symmetry; rpc).
      destruct WLD5 as (PRES5 & ESO5' & EFA5' & POK5 & _).
      pose proof (frame_top24 m5 _ _ _ _ _ FR5 eq_refl eq_refl eq_refl) as FR24.
      eapply fz_exit; first [ fz_hyp | exact ENV5 | exact FR24 | exact PRES5 | exact ESO5' | exact EFA5' | exact FRM | (cbn; lia) | exact POK5 | exact SPB | exact LOSP0 | fz_last ]. }

    destruct RES as (U & -> & UR & HP4 & UZ4).
    pose proof UR as (U0 & _ & _ & UC & UI).
    set (LB' := (up, U, n) :: (cp, C, cl) :: LB) in *.
    assert (ENV4 : lx_env m4 ss4 [] LB' (Z_to_bv 64 (bv_unsigned sp + -96)) tp B lo errv4 canary).
    { eapply lx_env_blocks; [eapply (lx_env_heap m3 m4 ss3 ss4 _ [(up, U, n); (cp, C, cl)] LB); [exact ENV3| exact HPR4'| exact HP4| exact MI4| exact ST4| exact ERR4| exact AUX4]| exact HP4]. }
    rewrite E96 in ST4.

    assert (NEQ : cp <> up).
    { pose proof (HND _ _ _ HP4) as ND. cbn [map blk_id fst] in ND. inversion ND as [|? ? NI _]; subst. intros E. apply NI. left. exact E. }
    assert (SEPC : forall b, In b LB -> blk_addr b + blk_size b <= C \/ C + cl <= blk_addr b).
    { intros b Hb. pose proof (heap_sep ss3 [(cp, C, cl)] LB m3 (cp, C, cl) b HND HBD HP3 ltac:(left; reflexivity) Hb) as X. cbn [blk_addr blk_size fst snd] in X. lia. }
    assert (SEPU : forall b, In b ((cp, C, cl) :: LB) -> blk_addr b + blk_size b <= U \/ U + n <= blk_addr b).
    { intros b Hb. pose proof (heap_sep ss4 [(up, U, n)] ((cp, C, cl) :: LB) m4 (up, U, n) b HND HBD HP4 ltac:(left; reflexivity) Hb) as X. cbn [blk_addr blk_size fst snd] in X. lia. }
    assert (DC : D + zlength d <= C \/ C + cl <= D).
    { destruct PIN0 as [EP|(bd & Hbd & B1 & B2)]; [rewrite EP in SZ; unfold zlength in SZ; cbn in SZ; lia|]. pose proof (SEPC bd Hbd). pose proof (LBR _ Hbd) as (_ & _ & BS & _). lia. }
    assert (DU : D + zlength d <= U \/ U + n <= D).
    { destruct PIN0 as [EP|(bd & Hbd & B1 & B2)]; [rewrite EP in SZ; unfold zlength in SZ; cbn in SZ; lia|]. pose proof (SEPU bd ltac:(right; exact Hbd)). pose proof (LBR _ Hbd) as (_ & _ & BS & _). lia. }
    assert (CU : U + n <= C \/ C + cl <= U) by (pose proof (SEPU (cp, C, cl) ltac:(left; reflexivity)) as X; cbn [blk_addr blk_size fst snd] in X; lia).
    pose proof (box _ WLD4) as WLD4b.
    destruct WLD4 as (PRES4 & ESO4' & EFA4' & POK4 & ZST4 & MRP4 & WREST4). unfold zhc_statics, ZH_STATICS in ZST4. cbv beta delta [MallocRep.wz] in ZST4.

    pose proof (munch_refl [(bv_unsigned sp + -96, bv_unsigned sp)] m4) as MU. pose proof (wmono_refl usegs m4) as WM.
    apply box in CZ4. apply box in UZ4.
    unfold implM. iprefix.
    zstep. if_cases KU; zify_cond KU; rewrite ?unsigned_lit in KU by lia; [exfalso; lia|].
    zstep. do 6 zstep.
    fold (mod10_mach (bv_unsigned c0)). rewrite (mod10_mach_ok (bv_unsigned c0)) by lia. rewrite E0.
    rewrite (swrap32_id' (znth d 0 mod 10)) by lia.
    zstep. zstep. zs. zstep. zs. zstep. zstep. zstep.
    rewrite (land255_small (znth d 0 mod 10)) by lia.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m4' end.
    pose proof (agree_on_of_munch _ _ _ MU WM) as AG4'.
    destruct (frame_split4 m4' _ _ _ _ _ FR4 eq_refl eq_refl) as (FRJ4 & ULC4 & CLC4 & FRH4). clear FR4.
    assert (ENV4' : lx_env m4' ss4 [] LB' (Z_to_bv 64 (bv_unsigned sp + -96)) tp B lo errv4 canary).
    { eapply (lx_env_munch [(bv_unsigned sp + -96, bv_unsigned sp)] m4 m4'); [exact HFRAME| exact ENV4| exact MU| exact WM| assumption| rewrite E96; assumption| rewrite E96; lia| |].
      - constructor; [left; cbn [fst]; lia| constructor].
      - intros a Ha. cbn [outside]. clear - Ha SPB LOG LOSP RSP. lia. }
    assert (WLD4' : WLD sp LB D d n m s m4' ss4).
    { eapply WLD_munch with (m := m4);
        first [ fz_hyp | exact PAYR | exact (unbox _ WLD4b) | exact MU | exact WM
              | (unfold zhc_statics, ZH_STATICS; cbv beta delta [MallocRep.wz]; exact ZST4)
              | (intros a Ha; cbn [outside]; split; [| exact I]; destruct Ha as [Ha|[(b & Hb & Hr)|[Ha _]]];
                 [lia| destruct (LBR b Hb) as (_ & _ & _ & BC & _); lia| lia]) | fz_last ]. }
    assert (CZ4' : u8arr usegs m4' C (to_bytes (zrepeat 0 cl))).
    { rewrite to_bytes_zrepeat0. apply (u8arr_of_rw_cells usegs _ _ (Z.to_nat cl)). eapply rw_cells_agree; [exact AG4'| exact (unbox _ CZ4)|]. intros a Ha. cbn [cells_size csize Nat.add] in Ha. rewrite Nat.add_0_r, Z2Nat.id in Ha by lia. cbn [outside]. lia. }
    assert (UZ4' : u8arr usegs m4' U (to_bytes (zrepeat 0 n))).
    { rewrite to_bytes_zrepeat0. apply (u8arr_of_rw_cells usegs _ _ (Z.to_nat n)). eapply rw_cells_agree; [exact AG4'| exact (unbox _ UZ4)|]. intros a Ha. cbn [cells_size csize Nat.add] in Ha. rewrite Nat.add_0_r, Z2Nat.id in Ha by lia. cbn [outside]. lia. }
    pose proof (box _ WLD4') as WLD4'b.
    destruct WLD4' as (PRES4' & _ & _ & POK4' & WR4'). pose proof POK4' as (DBY4 & _).
    assert (SRC4 : bytes_at usegs m4' (D + 3) (to_bytes (zdrop 3 d))).
    { unfold zdrop. rewrite to_bytes_skipn. pose proof DBY4 as X. rewrite <- (firstn_skipn 3 (to_bytes d)) in X. apply bytes_at_app in X. destruct X as [_ X].
      rewrite length_firstn, to_bytes_len, Nat.min_l in X by (unfold zlength in *; lia). exact X. }
    clear MU WM AG4' CZ4 UZ4.
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm ss4 RP msx) end.
    eapply implM_bind.
    { eapply C2 with (s := ss4) (LB := LB') (cp := cp) (C := C) (cl := cl) (PL := bv_unsigned sp + -96 + 16) (NI := D + 3) (n := n) (lv := sel_level d)
                     (oldc := zrepeat 0 cl) (src := zdrop 3 d) (lo := lo) (B := B) (errv := errv4) (canary := canary);
        rewrite ?E96; unfold ZC_WRAP_STACK, Z_INFLATE_STACK, RMALLOC_STACK, ZC_MIN, ZC_MAX;
        [ nm 1 ltac:(exact ENV4') | nm 2 ltac:(right; left; reflexivity) | nm 3 ltac:(exact CZ4') | nm 4 ltac:(unfold zrepeat, zlength; rewrite repeat_length; lia)
        | nm 5 ltac:(exact CLC4) | nm 6 ltac:(lia) | nm 7 ltac:(lia) | nm 8 ltac:(clear - SP16 RSP; Z.div_mod_to_equations; lia)
        | nm 9 ltac:(exact SRC4) | nm 10 ltac:(unfold zdrop; apply Forall_skipn_; exact DR) | nm 11 ltac:(unfold zdrop, zlength in *; rewrite length_skipn; lia)
        | nm 12 ltac:(destruct PIN0 as [EP|(bd & Hbd & B1 & B2)]; [exfalso; rewrite EP in SZ; unfold zlength in SZ; cbn in SZ; lia| exists bd; split; [right; right; exact Hbd| lia]])
        | nm 13 ltac:(lia) | nm 14 ltac:(lia) | nm 15 ltac:(reflexivity) | nm 16 ltac:(apply sel_level_range)
        | nm 17 ltac:(lia) | nm 18 ltac:(exact SPM) | nm 19 ltac:(exact FRM)
        | nm 20 ltac:(reflexivity) | nm 21 ltac:(unfold MallocRep.wz; f_equal; lia) | nm 22 ltac:(reflexivity) | nm 23 ltac:(reflexivity) | nm 24 ltac:(unfold sel_level; reflexivity) ]. }
    cbv beta. intros [[cout clen] crc] ss5 ms5 PO. unfold rcompress2_post in PO. cbn [fst snd] in PO.
    destruct PO as (z0 & z1 & z2 & g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & z3 & z4 & z5 & z6 & F5 & fc5 & m5 & rc5 & -> & ((errv5 & ENV5) & FRM5 & LXP5 & ESO5 & EFA5) & -> & -> & RCR5 & Packed).
    apply Codec.compress_size in Packed.
    destruct Packed as (CARR5 & ECL & [_ LCL] & CF & CLC5).
    change (clen = zlength cout) in ECL. rewrite ECL in LCL.
    replace (ret_pc (Z_to_bv 64 0x16148)) with (Z_to_bv 64 0x16148) by (symmetry; rpc).
    rewrite E96 in LXP5.
    assert (HL' : forall b, In b LB -> In b LB') by (intros b Hb; right; right; exact Hb).
    assert (WLD5 : WLD sp LB D d n m s m5 ss5).
    { eapply WLD_lx with (LB' := LB') (A := C) (k := cl) (m := m4') (ss := ss4);
        first [ fz_hyp | exact PAYR | exact LBR | exact LOC | exact (unbox _ WLD4'b) | exact LXP5 | exact HL' | exact SEPC
              | exact CI | exact CC | exact ESO5 | exact EFA5 | (intros a Ha; cbn [rin_ivs fst snd] in Ha; lia) | lia | fz_last ]. }
    pose proof (agree_of_lx_pres _ _ _ _ _ LXP5) as AG5.
    assert (NX5 : forall a, bv_unsigned sp + -96 <= a -> ~ (bv_unsigned sp + -96 + 16 <= a < bv_unsigned sp + -96 + 24) -> lx_client LB' (bv_unsigned sp + -96) [(C, C + cl); (bv_unsigned sp + -96 + 16, bv_unsigned sp + -96 + 16 + 8)] a).
    { intros a Ha Hn. apply stack_client; [exact Ha|]. cbn [rin_ivs fst snd]. lia. }
    assert (FRJ5 : rw_cells usegs m5 (bv_unsigned sp + -96) [CB 8 (take 8 junk)]) by (eapply rw_cells_agree; [exact AG5| exact FRJ4| intros a Ha; cbn in Ha; apply NX5; lia]).
    assert (ULC5 : rw_cells usegs m5 (bv_unsigned sp + -96 + 8) [C8 (Z_to_bv 64 n)]) by (eapply rw_cells_agree; [exact AG5| exact ULC4| intros a Ha; cbn in Ha; apply NX5; lia]).
    assert (FRH5 : rw_cells usegs m5 (bv_unsigned sp + -96 + 24) [C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]) by (eapply rw_cells_agree; [exact AG5| exact FRH4| intros a Ha; cbn in Ha; apply NX5; lia]).
    assert (UZ5 : u8arr usegs m5 U (to_bytes (zrepeat 0 n))).
    { eapply u8arr_agree; [exact AG5| exact UZ4'|]. intros a Ha. rewrite to_bytes_len in Ha. unfold zrepeat in Ha. rewrite repeat_length, Z2Nat.id in Ha by lia.
      eapply block_client; [left; reflexivity| cbn [blk_addr blk_size fst snd]; lia|]. cbn [rin_ivs fst snd]. lia. }
    clear AG5 NX5 FRJ4 ULC4 FRH4 UZ4' CZ4' SRC4 CLC4.
    pose proof ENV5 as (HP5 & _ & _ & _ & _ & _ & _ & _ & ST5 & _ & _ & _ & _ & MI5). rewrite E96 in ST5.
    assert (ZL0 : 0 <= zlength cout) by (unfold zlength; lia).
    assert (CST : zstore (zrepeat 0 cl) 0 cout = cout ++ skipn (length cout) (zrepeat 0 cl)) by (apply zstore0_app; unfold zrepeat; rewrite repeat_length; unfold zlength in *; lia).

    pose proof (munch_refl ([] : list (Z * Z)) m5) as MU. pose proof (wmono_refl usegs m5) as WM.
    cbv beta delta [MallocRep.wz] in CLC5. replace (bv_unsigned sp + -96 + 16) with (bv_unsigned sp + -80) in CLC5 by (clear; lia).
    replace (bv_unsigned sp + -96 + 8) with (bv_unsigned sp + -88) in ULC5 by (clear; lia). replace (bv_unsigned sp + -96 + 24) with (bv_unsigned sp + -72) in FRH5 by (clear; lia).
    unfold runcompress_stmt in UNC.
    pose proof (fz_wint_cases crc RCR5) as WC5.
    pose proof WLD5 as (_ & _ & _ & _ & ZST5 & _). unfold zhc_statics, ZH_STATICS in ZST5. cbv beta delta [MallocRep.wz] in ZST5.
    unfold implM. iprefix. zstep. zstep. if_cases KM5; zify_cond KM5.
    2:{
      (* oss-fuzz #16582: compress2 returned Z_MEM_ERROR (bne a0,s7 not taken): ld s3,8(s6) (s3 = n), then j to the
         check_decompress block, as the model does. *)
      assert (CRC5 : crc = -4) by fz_rc_m4 KM5 WC5.
      lazymatch goal with |- context [crc =? ?e] =>
        replace (crc =? e) with true by (symmetry; apply Z.eqb_eq; rewrite CRC5; vm_compute; reflexivity) end.
      zstep. zstep. clear MU WM.
      apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm ss5 RP msx) end.
      cbn [negb]. rewrite ?E2.
      eapply fz_decomp with (m0 := m) (s0 := s) (mm := m5) (ss := ss5) (cout := cout) (n := n) (cl := cl);
        first [ exact ENV5 | exact WLD5 | exact FRM5 | exact FRJ5 | exact ULC5 | exact CLC5 | exact FRH5 | exact CARR5 | exact CF | exact SZ | exact DR | exact PAYR | exact LBR
              | exact CR | exact UR | exact NEQ | exact SEPC | exact SEPU | exact DC | exact LOC | exact LOSP0 | exact SPB | exact B63 | exact TP | exact SP16
              | fz_hyp | reflexivity | (apply zc_bound_mono; lia) | lia | fz_last ]. }
    assert (CRN5 : crc <> -4) by fz_rc_n4 KM5.
    lazymatch goal with |- context [crc =? ?e] =>
      replace (crc =? e) with false by (symmetry; apply Z.eqb_neq; intros CE; apply CRN5; rewrite CE; vm_compute; reflexivity) end.
    cbn [negb].
    do 5 zstep. clear MU WM.
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm ss5 RP msx) end.
    rewrite (norm8_id cout CF).
    eapply implM_bind.
    { eapply UNC with (s := ss5) (LB := LB') (up := up) (cpS := cp) (U := U) (dlen := n) (PL := bv_unsigned sp + -88) (C := C) (cl := cl) (slen := clen)
                      (uc := zrepeat 0 n) (comprc := zstore (zrepeat 0 cl) 0 cout) (src := cout) (lo := lo) (B := B) (errv := errv5) (canary := canary);
        rewrite ?E96; unfold ZC_UNC_STACK, ZC_WRAP_STACK, Z_INFLATE_STACK, RMALLOC_STACK, ZC_MAX;
        [ nm 1 ltac:(exact ENV5) | nm 2 ltac:(left; reflexivity) | nm 3 ltac:(exact UZ5) | nm 4 ltac:(unfold zrepeat, zlength; rewrite repeat_length; lia)
        | nm 5 ltac:(exact ULC5) | nm 6 ltac:(lia) | nm 7 ltac:(lia) | nm 8 ltac:(clear - SP16 RSP; Z.div_mod_to_equations; lia)
        | nm 9 ltac:(right; left; reflexivity) | nm 10 ltac:(exact CARR5) | nm 11 ltac:(rewrite zstore_length; unfold zrepeat, zlength; rewrite repeat_length; lia)
        | nm 12 ltac:(rewrite CST; apply Forall_app; split; [exact CF| apply Forall_skipn_; unfold zrepeat; apply Forall_forall; intros x Hx; apply repeat_spec in Hx; lia])
        | nm 13 ltac:(lia)
        | nm 14 ltac:(rewrite CST; unfold ztake; rewrite ECL; unfold zlength; rewrite Nat2Z.id, firstn_app, firstn_all, Nat.sub_diag; cbn [firstn]; rewrite app_nil_r; reflexivity)
        | nm 15 ltac:(intros E; apply NEQ; symmetry; exact E)
        | nm 16 ltac:(pose proof (zo_boundC zc the_zapiC_ok (1048576 - 3) ltac:(unfold ZC_MAX; lia)); lia)
        | nm 17 ltac:(apply zc_bound_mono; lia)
        | nm 18 ltac:(lia) | nm 19 ltac:(exact SPM) | nm 20 ltac:(exact FRM5)
        | nm 21 ltac:(reflexivity) | nm 22 ltac:(unfold MallocRep.wz; f_equal; lia) | nm 23 ltac:(reflexivity) | nm 24 ltac:(reflexivity) ]. }
    cbv beta. intros [[uout ulen] urc] ss6 ms6 PO. unfold runcompress_post in PO. cbn [fst snd] in PO.
    destruct PO as (k0 & k1 & k2 & h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & k3 & k4 & k5 & k6 & F6 & fc6 & m6 & rc6 & -> & ((errv6 & ENV6) & FRM6 & LXP6 & ESO6 & EFA6) & -> & -> & RCR6 & Decoded).
    apply Codec.expand_size in Decoded.
    destruct Decoded as (UARR6 & [_ LUL] & UL64 & ULC6).
    change (zlength uout <= n) in LUL.
    replace (ret_pc (Z_to_bv 64 0x16174)) with (Z_to_bv 64 0x16174) by (symmetry; rpc).
    rewrite E96 in LXP6.
    assert (WLD6 : WLD sp LB D d n m s m6 ss6).
    { eapply WLD_lx with (LB' := LB') (A := U) (k := n) (m := m5) (ss := ss5);
        first [ fz_hyp | exact PAYR | exact LBR | exact LOC | exact WLD5 | exact LXP6 | exact HL' | exact UI | exact UC
              | exact ESO6 | exact EFA6 | (intros b Hb; apply SEPU; right; exact Hb) | (intros a Ha; cbn [rin_ivs fst snd] in Ha; lia)
              | lia | fz_last ]. }
    pose proof (agree_of_lx_pres _ _ _ _ _ LXP6) as AG6.
    assert (NX6 : forall a, bv_unsigned sp + -96 <= a -> ~ (bv_unsigned sp + -88 <= a < bv_unsigned sp + -80) -> lx_client LB' (bv_unsigned sp + -96) [(U, U + n); (bv_unsigned sp + -88, bv_unsigned sp + -88 + 8)] a).
    { intros a Ha Hn. apply stack_client; [exact Ha|]. cbn [rin_ivs fst snd]. lia. }
    assert (FRJ6 : rw_cells usegs m6 (bv_unsigned sp + -96) [CB 8 (take 8 junk)]) by (eapply rw_cells_agree; [exact AG6| exact FRJ5| intros a Ha; cbn in Ha; apply NX6; lia]).
    assert (CLC6 : rw_cells usegs m6 (bv_unsigned sp + -80) [C8 (Z_to_bv 64 clen)]) by (eapply rw_cells_agree; [exact AG6| exact CLC5| intros a Ha; cbn in Ha; apply NX6; lia]).
    assert (FRH6 : rw_cells usegs m6 (bv_unsigned sp + -72) [C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]) by (eapply rw_cells_agree; [exact AG6| exact FRH5| intros a Ha; cbn in Ha; apply NX6; lia]).
    assert (LCC : Z.of_nat (length (to_bytes (zstore (zrepeat 0 cl) 0 cout))) = cl) by (rewrite to_bytes_len; pose proof (zstore_length cout (zrepeat 0 cl) 0) as X; unfold zlength in X; unfold zrepeat in *; rewrite repeat_length in X; lia).
    assert (CARR6 : u8arr usegs m6 C (to_bytes (zstore (zrepeat 0 cl) 0 cout))).
    { eapply u8arr_agree; [exact AG6| exact CARR5|]. intros a Ha. rewrite LCC in Ha.
      eapply block_client; [right; left; reflexivity| cbn [blk_addr blk_size fst snd]; lia|]. cbn [rin_ivs fst snd]. lia. }
    clear AG6 NX6 FRJ5 CLC5 FRH5 CARR5 UZ5.
    pose proof ENV6 as (HP6 & LXS6 & ZLS6 & SEW6 & SSP6 & _ & _ & _ & ST6 & _ & _ & _ & _ & MI6). rewrite E96 in ST6.
    pose proof (box _ WLD6) as WLD6b.
    destruct WLD6 as (PRES6 & ESO6' & EFA6' & POK6 & ZST6 & MRP6 & SOF6 & ADP6 & XCB6). unfold zhc_statics, ZH_STATICS in ZST6. cbv beta delta [MallocRep.wz] in ZST6.
    cbv beta delta [MallocRep.wz] in ULC6.
    assert (LUC : Z.of_nat (length (to_bytes (zstore (zrepeat 0 n) 0 uout))) = n) by (rewrite to_bytes_len; pose proof (zstore_length uout (zrepeat 0 n) 0) as X; unfold zlength in X; unfold zrepeat in *; rewrite repeat_length in X; lia).
    assert (LND : Z.of_nat (length (to_bytes (zdrop 3 d))) = n) by (rewrite to_bytes_len; unfold zdrop; rewrite length_skipn; unfold zlength in *; lia).

    (* 0x160a4: the first check (dataLen == uncomprLen) *)
    pose proof (munch_refl ([] : list (Z * Z)) m6) as MU. pose proof (wmono_refl usegs m6) as WM.
    pose proof (fz_wint_cases urc RCR6) as WC6.
    unfold implM. iprefix. zstep. zstep. if_cases KM6; zify_cond KM6.
    {
      (* oss-fuzz #16582: uncompress returned Z_MEM_ERROR (beq a0,s7 taken; s3 = n was loaded just before): the
         check_decompress block, as the model does. *)
      assert (URC6 : urc = -4) by fz_rc_m4 KM6 WC6.
      lazymatch goal with |- context [urc =? ?e] =>
        replace (urc =? e) with true by (symmetry; apply Z.eqb_eq; rewrite URC6; vm_compute; reflexivity) end.
      clear MU WM.
      apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm ss6 RP msx) end.
      cbn [negb]. rewrite ?E2.
      eapply fz_decomp with (m0 := m) (s0 := s) (mm := m6) (ss := ss6) (cout := cout) (n := n) (cl := cl);
        first [ exact ENV6 | exact (unbox _ WLD6b) | exact FRM6 | exact FRJ6 | exact ULC6 | exact CLC6 | exact FRH6 | exact CARR6 | exact CF | exact SZ | exact DR | exact PAYR | exact LBR
              | exact CR | exact UR | exact NEQ | exact SEPC | exact SEPU | exact DC | exact LOC | exact LOSP0 | exact SPB | exact B63 | exact TP | exact SP16
              | fz_hyp | reflexivity | (apply zc_bound_mono; lia) | lia | fz_last ]. }
    assert (URN6 : urc <> -4) by fz_rc_n4 KM6.
    lazymatch goal with |- context [urc =? ?e] =>
      replace (urc =? e) with false by (symmetry; apply Z.eqb_neq; intros CE; apply URN6; rewrite CE; vm_compute; reflexivity) end.
    cbn [negb].
    zstep. zstep.
    if_cases KQ; zify_cond KQ; rewrite ?unsigned_lit in KQ by lia.
    {
      replace (n =? ulen) with false by (symmetry; apply Z.eqb_neq; exact KQ). cbn [negb].
      apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm ss6 RP msx) end.
      apply fz_check. }
    replace (n =? ulen) with true by (symmetry; apply Z.eqb_eq; exact KQ). cbn [negb].

    do 4 zstep. clear MU WM.
    rewrite <- LND.
    eapply evt_cut.
    { eapply (bcmp_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F6 fc6 m6 (D + 3) U (to_bytes (zdrop 3 d)) (to_bytes (zstore (zrepeat 0 (Z.of_nat (length (to_bytes (zdrop 3 d))))) 0 uout)));
        rewrite ?LND; [ | destruct UARR6 as [X _]; exact X | rewrite !to_bytes_len in *; unfold zlength in *; lia | lia | lia | lia | lia | exact MI6 ].
      pose proof POK6 as (DBY6 & _). unfold zdrop. rewrite to_bytes_skipn. pose proof DBY6 as X. rewrite <- (firstn_skipn 3 (to_bytes d)) in X. apply bytes_at_app in X. destruct X as [_ X].
      rewrite length_firstn, to_bytes_len, Nat.min_l in X by (unfold zlength in *; lia). exact X. }
    cbv beta. rewrite !LND. intros ms7 (w0 & w1 & w2 & e0' & e1' & e2' & e3' & e4' & e5' & e6' & e7' & w3 & w4 & w5 & w6 & m7 & -> & MU7 & WM7 & MI7 & CMP).
    replace (ret_pc (Z_to_bv 64 0x16194)) with (Z_to_bv 64 0x16194) by (symmetry; rpc).

    pose proof (agree_on_of_munch _ _ _ MU7 WM7) as AG7.
    assert (ENV7 : lx_env m7 ss6 [] LB' (Z_to_bv 64 (bv_unsigned sp + -96)) tp B lo errv6 canary).
    { eapply (lx_env_munch [] m6 m7); [exact HFRAME| exact ENV6| exact MU7| exact WM7| exact MI7| rewrite E96; eapply stk_agree; [exact AG7| exact ST6| intros a Ha; exact I]| rewrite E96; lia| constructor| intros a Ha; exact I]. }
    assert (FRJ7 : rw_cells usegs m7 (bv_unsigned sp + -96) [CB 8 (take 8 junk)]) by (eapply rw_cells_agree; [exact AG7| exact FRJ6| intros a Ha; exact I]).
    assert (ULC7 : rw_cells usegs m7 (bv_unsigned sp + -88) [C8 (Z_to_bv 64 ulen)]) by (eapply rw_cells_agree; [exact AG7| exact ULC6| intros a Ha; exact I]).
    assert (CLC7 : rw_cells usegs m7 (bv_unsigned sp + -80) [C8 (Z_to_bv 64 clen)]) by (eapply rw_cells_agree; [exact AG7| exact CLC6| intros a Ha; exact I]).
    assert (FRH7 : rw_cells usegs m7 (bv_unsigned sp + -72) [C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]) by (eapply rw_cells_agree; [exact AG7| exact FRH6| intros a Ha; exact I]).
    assert (CARR7 : u8arr usegs m7 C (to_bytes (zstore (zrepeat 0 cl) 0 cout))) by (eapply u8arr_agree; [exact AG7| exact CARR6| intros a Ha; exact I]).
    assert (ZST7 : rw_cells usegs m7 251920 [C8 (Z_to_bv 64 (D + 3)); C8 (Z_to_bv 64 n)]) by (eapply rw_cells_agree; [exact AG7| exact ZST6| intros a Ha; exact I]).
    assert (WLD7 : WLD sp LB D d n m s m7 ss6).
    { eapply WLD_munch with (m := m6);
        first [ fz_hyp | exact PAYR | exact (unbox _ WLD6b) | exact MU7 | exact WM7
              | (unfold zhc_statics, ZH_STATICS; cbv beta delta [MallocRep.wz]; exact ZST7) | (intros a Ha; exact I) | fz_last ]. }
    pose proof ENV7 as (HP7 & _ & _ & _ & _ & AUX7 & _ & _ & ST7 & _ & _ & ERR7 & _ & _). rewrite E96 in ST7. cbn [app] in HP7.
    clear AG7 FRJ6 ULC6 CLC6 FRH6 CARR6 ZST6 UARR6 HP6 LXS6 ZLS6 SEW6 SSP6 ST6 MI6.

    assert (EQV : to_bytes (zdrop 3 d) = to_bytes (zstore (zrepeat 0 n) 0 uout) <-> zlist_eqb (zdrop 3 d) (norm8 (bufC uout n)) = true).
    { rewrite zlist_eqb_eq, to_bytes_eq_norm8, (norm8_id (zdrop 3 d)) by (unfold zdrop; apply Forall_skipn_; exact DR).
      rewrite (bufC_store uout n) by lia. split; intros HH; exact HH. }

    (* 0x160c0: the second check (the round trip's bytes) *)
    pose proof (munch_refl ([] : list (Z * Z)) m7) as MU. pose proof (wmono_refl usegs m7) as WM.
    zstep. if_cases KNE; zify_cond KNE.
    {
      assert (NEQL : to_bytes (zdrop 3 d) <> to_bytes (zstore (zrepeat 0 n) 0 uout)).
      { destruct CMP as [[E ->]|[NE _]]; [exfalso; apply KNE; unfold MallocRep.wz; rewrite unsigned_lit by lia; reflexivity| exact NE]. }
      replace (zlist_eqb (zdrop 3 d) (norm8 (bufC uout n))) with false.
      2:{ symmetry. destruct (zlist_eqb (zdrop 3 d) (norm8 (bufC uout n))) eqn:EZ; [| reflexivity]. exfalso. apply NEQL. apply (proj2 EQV). reflexivity. }
      cbn [negb]. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm ss6 RP msx) end.
      apply fz_check. }
    assert (EQL : to_bytes (zdrop 3 d) = to_bytes (zstore (zrepeat 0 n) 0 uout)).
    { destruct CMP as [[E _]|[NE HNZ]]; [exact E| exfalso; apply HNZ; exact KNE]. }
    replace (zlist_eqb (zdrop 3 d) (norm8 (bufC uout n))) with true by (symmetry; apply EQV; exact EQL). cbn [negb].
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm ss6 RP msx) end.
    rewrite E2.
    eapply fz_decomp with (m0 := m) (s0 := s) (mm := m7) (ss := ss6) (cout := cout) (n := n) (cl := cl);
      first [ exact ENV7 | exact WLD7 | exact FRM6 | exact FRJ7 | exact ULC7 | exact CLC7 | exact FRH7 | exact CARR7 | exact CF | exact SZ | exact DR | exact PAYR | exact LBR
            | exact CR | exact UR | exact NEQ | exact SEPC | exact SEPU | exact DC | exact LOC | exact LOSP0 | exact SPB | exact B63 | exact TP | exact SP16
            | fz_hyp | reflexivity | (apply zc_bound_mono; lia) | lia | fz_last ].
  Qed.
End FZ.
End WithCeiling0.
