                 
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/compress_fuzzer. *)
(* u_nock: the failed check is an unreachable leaf *)



From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP MonadX Frame.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.MallocU Require Import RMallocRep RMallocTree RMalloc_iface RCalloc_iface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim STree Malloc Monad Stdio ZApi ZHarness ZInst ZTarget ZApiL ZHarnessL ZApiC ZHarnessC ZInstC ZTargetC Target Prog.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.P Require Import Startup_glue Zc_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Layout Exit Printf_lib Drv_kit Drv_facts Zlib_iface Zh_kit F_memcpy F_memcmp F_atexit Exit_cb Zc_wkit Zc_iface Zc_fuzzH.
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
  Hypothesis CKF : rcheck_failed_stmt.
  Hypothesis HFRAME : RHEAP_frame_stmt.
  Hypothesis HBR : RHEAP_block_range_stmt.
  Hypothesis HND : RHEAP_blocks_nodup_stmt.
  Hypothesis HBD : RHEAP_blocks_disjoint_stmt.

  Lemma frame_top24 : forall m A (c0 c1 c2 : cell) rest,
    rw_cells usegs m A (c0 :: c1 :: c2 :: rest) -> csize c0 = 8%nat -> csize c1 = 8%nat -> csize c2 = 8%nat ->
    rw_cells usegs m A (CB 24 (cells_bytes [c0; c1; c2]) :: rest).
  Proof.
    intros m A c0 c1 c2 rest H E0 E1 E2. pose proof H as [[WF _] _].
    assert (WF3 : cells_wf [c0; c1; c2]) by (cbn [cells_wf] in WF |- *; tauto).
    eapply rw_cells_recast; [exact H| |].
    - cbn [cells_wf cell_wf]. split; [rewrite (cells_bytes_length _ WF3); cbn; lia|]. cbn [cells_wf] in WF. tauto.
    - change (c0 :: c1 :: c2 :: rest) with ([c0; c1; c2] ++ rest). rewrite cells_bytes_app. cbn [cells_bytes cbytes app]. rewrite app_nil_r, <- !app_assoc. reflexivity.
  Qed.

  Lemma fz_ret : forall (ra sp gp tp S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 x1 t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (j : list byte) (lo : Z) (Q : machine_state -> Prop),
    rw_cells usegs m (bv_unsigned sp + -96) [CB 24 j; C8 S7; C8 S6; C8 S5; C8 S4; C8 S3; C8 S2; C8 S1; C8 S0; C8 ra] ->
    stk usegs m lo (bv_unsigned sp + -96) -> lo <= bv_unsigned sp + -96 -> mem_inv usegs m -> bv_unsigned sp < 2^63 -> 96 <= bv_unsigned sp ->
    (forall t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6', stk usegs m lo (bv_unsigned sp) ->
       Q (MS (mkR ra sp gp tp t0' t1' t2' S0 S1 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 t3' t4' t5' t6')
             F (ret_pc ra) fc None m (seg_rom usegs))) ->
    evt usegs Q (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v S8 S9 S10 S11 t3 t4 t5 t6)
                    F (Z_to_bv 64 0x16260) fc None m (seg_rom usegs)).
  Proof.
    intros until Q. intros FR ST LO MI SPH SPL KK.
    pose proof (munch_refl ([] : list (Z * Z)) m) as MU. pose proof (wmono_refl usegs m) as WM.
    do 10 zstep. release_frame FR ST (bv_unsigned sp). zstep. zstep. apply evt_done. apply KK. exact ST.
  Qed.

  Lemma land255_small : forall x, 0 <= x < 256 -> Z.land x 255 = x.
  Proof.
   intros x Hx. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.
  Lemma land32_cases : forall x, 0 <= x < 256 -> Z.land x 32 = 0 \/ Z.land x 32 = 32.
  Proof.
    intros x Hx. pose proof (zall_below_ok 256 (fun x => (Z.land x 32 =? 0) || (Z.land x 32 =? 32)) ltac:(vm_compute; reflexivity) x ltac:(lia)) as H.
    apply orb_true_iff in H. destruct H as [H|H]; apply Z.eqb_eq in H; [left| right]; exact H.
  Qed.
  Lemma zc_bound_mono : forall a b, 0 <= a <= b -> b <= 2^21 -> zc_bound zc a <= zc_bound zc b.
  Proof.
    intros a b Hab Hb. cbn [zc_bound the_zapiC ZApiInstC.zinstC]. unfold Deflate.compressBound_m, Deflate.sat_bound64, ZIface.wrap64.
    rewrite !Z.shiftr_div_pow2 by lia.
    pose proof (Z.div_le_mono a b (2^12) ltac:(lia) ltac:(lia)). pose proof (Z.div_le_mono a b (2^14) ltac:(lia) ltac:(lia)). pose proof (Z.div_le_mono a b (2^25) ltac:(lia) ltac:(lia)).
    pose proof (Z.div_pos a (2^12) ltac:(lia) ltac:(lia)). pose proof (Z.div_pos a (2^14) ltac:(lia) ltac:(lia)). pose proof (Z.div_pos a (2^25) ltac:(lia) ltac:(lia)).
    assert (b / 2^12 <= 2^9) by (apply Z.div_le_upper_bound; lia). assert (b / 2^14 <= 2^7) by (apply Z.div_le_upper_bound; lia). assert (b / 2^25 <= 1) by (apply Z.div_le_upper_bound; lia).
    change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia. rewrite !Z.mod_small by lia.
    repeat match goal with |- context [if ?x <? ?y then _ else _] => replace (x <? y) with false by (symmetry; apply Z.ltb_ge; lia) end.
    lia.
  Qed.

  Section World.
    Variables (sp : word) (LB : list block) (D : Z) (d : list Z) (n : Z) (m0 : mem) (s0 : PState) (lo : Z).
    Notation usp := (bv_unsigned sp).
    Notation SP_ := (usp + -96).
    Notation PAYR_ := (forall a, D <= a < D + zlength d -> a < lo /\ (a < 0x10000 \/ 0x5f000 <= a) /\ in_block LB a).
    Notation LBR_ := (forall b, In b LB -> rblock_range (blk_addr b) (blk_size b)).

    Definition WLD (m : mem) (ss : PState) : Prop :=
      lx_pres LB usp [LXW_ZH; LXW_STDERR] m0 m /\ ps_so ss = ps_so s0 /\ ps_fa ss = ps_fa s0 /\ payload_ok m LB D d
      /\ zhc_statics m (D + 3) n /\ rw_cells usegs m ZL_MREPL [C4 (Z_to_bv 64 0)]
      /\ stdout_file m (ps_so s0) /\ adp_cells_cb m /\ xcb_cells m.

    Definition wst_addr (a : Z) : Prop :=
      (ZH_STATICS <= a < ZH_STATICS + 16) \/ (ZL_MREPL <= a < ZL_MREPL + 4) \/ stdout_addr a
      \/ (RINIT_FLAG <= a < RINIT_FLAG + 1) \/ (RIN_CB <= a < RIN_CB + 1) \/ (RATX_FIN <= a < RATX_FIN + 1) \/ (RATX_LOCK <= a < RATX_LOCK + 8)
      \/ (RATX_HEAD <= a < RATX_HEAD + 24) \/ (RATX_A0 <= a < RATX_A0 + 8) \/ xcb_addr a.
    Lemma wst_image : forall a, wst_addr a -> 0x2c000 <= a < 0x5f000 /\ ~ ralloc_static a /\ ~ stderr_addr a.
    Proof.
      intros a Ha. unfold wst_addr, xcb_addr, stdout_addr, stderr_addr, ZH_STATICS, ZL_MREPL, RINIT_FLAG, RIN_CB, RATX_FIN, RATX_LOCK, RATX_HEAD, RATX_A0, REXIT_LOCK,
        ralloc_static, OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RLIBC, OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RCTX, OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RERRNO, OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RSSP_GUARD, OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RGOT_SSP in *. lia.
    Qed.

    Lemma WLD_agree : forall (P : Z -> Prop) m m' ss, WLD m ss -> agree_on P m m' ->
      (forall a, wst_addr a -> P a) -> (forall a, D <= a < D + zlength d -> P a) -> lx_pres LB usp [LXW_ZH; LXW_STDERR] m m' -> WLD m' ss.
    Proof.
      intros P m m' ss (PR & ESO & EFA & POK & ZST & MRP & SOF & ADP & XCB) AG HS HD LXP. unfold WLD.
      split; [eapply lx_pres_trans; [exact PR| exact LXP]|]. split; [exact ESO|]. split; [exact EFA|].
      split; [eapply payload_ok_agree; [exact AG| exact POK| exact HD]|].
      split; [unfold zhc_statics in *; eapply rw_cells_agree; [exact AG| exact ZST| intros a Ha; cbn in Ha; apply HS; unfold wst_addr; lia]|].
      split; [eapply rw_cells_agree; [exact AG| exact MRP| intros a Ha; cbn in Ha; apply HS; unfold wst_addr; lia]|].
      split; [eapply stdout_file_agree; [exact AG| intros a Ha; apply HS; unfold wst_addr; tauto| exact SOF]|].
      split.
      - destruct ADP as (A1 & A2 & A3 & A4 & A5 & A6). unfold adp_cells_cb.
        repeat split; (eapply rw_cells_agree; [exact AG| eassumption| intros a Ha; cbn in Ha; apply HS; unfold wst_addr; lia]).
      - destruct XCB as (td0 & td1 & td2 & td3 & t & X1 & Ht & X2). exists td0, td1, td2, td3, t.
        split; [eapply rw_cells_agree; [exact AG| exact X1| intros a Ha; cbn in Ha; apply HS; unfold wst_addr, xcb_addr; lia]|]. split; [exact Ht|].
        eapply rw_cells_agree; [exact AG| exact X2| intros a Ha; cbn in Ha; apply HS; unfold wst_addr, xcb_addr; lia].
    Qed.

    Lemma WLD_heap : forall L m m' ss ss', PAYR_ -> WLD m ss -> rheap_pres L SP_ m m' -> (forall b, In b LB -> In b L) ->
      ps_so ss' = ps_so ss -> ps_fa ss' = ps_fa ss -> WLD m' ss'.
    Proof.
      intros L m m' ss ss' PAYR W HPR HL ESO' EFA'.
      assert (W' : WLD m' ss).
      { eapply (WLD_agree _ m m' ss W (agree_of_heap_pres _ _ _ _ HPR)).
        - intros a Ha. destruct (wst_image a Ha) as (I1 & I2 & _). right; left. split; [exact I1| exact I2].
        - intros a Ha. destruct (PAYR a Ha) as (_ & _ & (b & Hb & Hr)). right; right. exists b. split; [apply HL; exact Hb| exact Hr].
        - eapply lx_pres_weaken; [apply (lx_pres_of_heap_pres L _ [LXW_ZH; LXW_STDERR]); exact HPR| lia| exact HL| auto]. }
      destruct W' as (PR & ESO & EFA & REST). split; [exact PR|]. split; [rewrite ESO'; exact ESO|]. split; [rewrite EFA'; exact EFA| exact REST].
    Qed.

    Lemma WLD_lx : forall LB' X (A k : Z) m m' ss ss', PAYR_ -> LBR_ -> alloc_ceiling <= lo -> 0x5f000 <= lo -> lo + 96 <= usp ->
      WLD m ss -> lx_pres LB' SP_ X m m' -> (forall b, In b LB -> In b LB') ->
      (forall a, rin_ivs X a -> (A <= a < A + k) \/ (SP_ <= a < usp)) ->
      (forall b, In b LB -> blk_addr b + blk_size b <= A \/ A + k <= blk_addr b) -> (A + k <= 0x10000 \/ 0x5f000 <= A) -> A + k <= alloc_ceiling ->
      ps_so ss' = ps_so ss -> ps_fa ss' = ps_fa ss -> WLD m' ss'.
    Proof.
      intros LB' X A k m m' ss ss' PAYR LBR LOC LOG LOSP W LXP HL HX SEP AI AC ESO' EFA'.
      assert (NX : forall a, (usp <= a \/ in_block LB a \/ (0x2c000 <= a < 0x5f000)) -> ~ rin_ivs X a).
      { intros a Ha Hi. destruct (HX a Hi) as [H1|H1]; destruct Ha as [Ha|[(b & Hb & Hr)|Ha]];
          first [lia | pose proof (SEP b Hb); pose proof (LBR b Hb) as (_ & _ & _ & BC & _); lia]. }
      assert (W' : WLD m' ss).
      { eapply (WLD_agree _ m m' ss W (agree_of_lx_pres _ _ _ _ _ LXP)).
        - intros a Ha. destruct (wst_image a Ha) as (I1 & I2 & _). split; [apply NX; lia| right; right; split; [exact I1| exact I2]].
        - intros a Ha. destruct (PAYR a Ha) as (_ & _ & (b & Hb & Hr)). split; [apply NX; right; left; exists b; auto| right; left; exists b; split; [apply HL; exact Hb| exact Hr]].
        - eapply lx_pres_sub; [exact LXP|]. intros a [HXa Hc]. split.
          + apply NX. destruct Hc as [Hc|[Hc|[Hc _]]]; [left; exact Hc| right; left; exact Hc| right; right; exact Hc].
          + destruct Hc as [Hc|[(b & Hb & Hr)|Hc]]; [left; lia| right; left; exists b; split; [apply HL; exact Hb| exact Hr]| right; right; exact Hc]. }
      destruct W' as (PR & ESO & EFA & REST). split; [exact PR|]. split; [rewrite ESO'; exact ESO|]. split; [rewrite EFA'; exact EFA| exact REST].
    Qed.

    Lemma WLD_munch : forall W m m' ss, PAYR_ -> WLD m ss -> munch W m m' -> wmono usegs m m' ->
      (forall a, (usp <= a \/ in_block LB a \/ (0x2c000 <= a < 0x5f000 /\ ~ (ZH_STATICS <= a < ZH_STATICS + 16))) -> outside W a) ->
      zhc_statics m' (D + 3) n -> WLD m' ss.
    Proof.
      intros W m m' ss PAYR (PR & ESO & EFA & POK & ZST & MRP & SOF & ADP & XCB) MU WM OUT ZST'.
      pose proof (agree_on_of_munch _ _ _ MU WM) as AG.
      assert (HS : forall a, wst_addr a -> ~ (ZH_STATICS <= a < ZH_STATICS + 16) -> outside W a).
      { intros a Ha Hz. destruct (wst_image a Ha) as (I1 & _). apply OUT. right; right. split; [exact I1| exact Hz]. }
      unfold WLD. split.
      { eapply lx_pres_trans; [exact PR|]. eapply lx_pres_of_munch; [exact MU| exact WM|]. intros a [HXa Hc]. apply OUT.
        destruct Hc as [Hc|[Hc|[Hc _]]]; [left; exact Hc| right; left; exact Hc| right; right]. split; [exact Hc|].
        intros Hz. apply HXa. cbn [rin_ivs]. left. unfold LXW_ZH. cbn [fst snd]. exact Hz. }
      split; [exact ESO|]. split; [exact EFA|].
      split; [eapply payload_ok_agree; [exact AG| exact POK| intros a Ha; apply OUT; right; left; exact (proj2 (proj2 (PAYR a Ha)))]|].
      split; [exact ZST'|].
      split; [eapply rw_cells_agree; [exact AG| exact MRP| intros a Ha; cbn in Ha; apply HS; unfold wst_addr, ZL_MREPL, ZH_STATICS in *; lia]|].
      split; [eapply stdout_file_agree; [exact AG| intros a Ha; apply HS; [unfold wst_addr; tauto| unfold stdout_addr, ZH_STATICS in *; lia]| exact SOF]|].
      split.
      - destruct ADP as (A1 & A2 & A3 & A4 & A5 & A6). unfold adp_cells_cb.
        repeat split; (eapply rw_cells_agree; [exact AG| eassumption| intros a Ha; cbn in Ha; apply HS; unfold wst_addr, RINIT_FLAG, RIN_CB, RATX_FIN, RATX_LOCK, RATX_HEAD, RATX_A0, ZH_STATICS in *; lia]).
      - destruct XCB as (td0 & td1 & td2 & td3 & t & X1 & Ht & X2). exists td0, td1, td2, td3, t.
        split; [eapply rw_cells_agree; [exact AG| exact X1| intros a Ha; cbn in Ha; apply HS; unfold wst_addr, xcb_addr, REXIT_LOCK, ZH_STATICS in *; lia]|]. split; [exact Ht|].
        eapply rw_cells_agree; [exact AG| exact X2| intros a Ha; cbn in Ha; apply HS; unfold wst_addr, xcb_addr, REXIT_LOCK, ZH_STATICS in *; lia].
    Qed.
  End World.

  Lemma frame_join4 : forall m A (j0 : list byte) (c1 c2 : cell) rest,
    rw_cells usegs m A [CB 8 j0] -> rw_cells usegs m (A + 8) [c1] -> rw_cells usegs m (A + 16) [c2] -> rw_cells usegs m (A + 24) rest ->
    csize c1 = 8%nat -> csize c2 = 8%nat ->
    rw_cells usegs m A (CB 24 (cells_bytes [CB 8 j0; c1; c2]) :: rest).
  Proof.
    intros m A j0 c1 c2 rest H0 H1 H2 HR E1 E2. apply frame_top24; [| reflexivity| exact E1| exact E2].
    change (CB 8 j0 :: c1 :: c2 :: rest) with ([CB 8 j0] ++ [c1] ++ [c2] ++ rest).
    apply (proj2 (rw_cells_app usegs _ _ _ _)). split; [exact H0|]. cbn [cells_size csize Nat.add].
    apply (proj2 (rw_cells_app usegs _ _ _ _)). split; [eapply rw_cells_addr_eq; [exact H1| lia]|]. cbn [cells_size Nat.add]. rewrite E1.
    apply (proj2 (rw_cells_app usegs _ _ _ _)). split; [eapply rw_cells_addr_eq; [exact H2| lia]|]. cbn [cells_size Nat.add]. rewrite E2.
    eapply rw_cells_addr_eq; [exact HR| lia].
  Qed.

  Lemma to_bytes_nth : forall (l : list Z) i, 0 <= i < zlength l -> nth_error (to_bytes l) (Z.to_nat i) = Some (Z_to_bv 8 (znth l i)).
  Proof.
    intros l i Hi. unfold to_bytes, znth. replace (i <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
    rewrite nth_error_map. unfold zlength in Hi.
    destruct (nth_error l (Z.to_nat i)) as [x|] eqn:E.
    - cbn. f_equal. f_equal. symmetry. apply nth_error_nth. exact E.
    - apply nth_error_None in E. lia.
  Qed.
  Lemma znth_byte : forall (l : list Z) i, Forall (fun c => 0 <= c < 256) l -> 0 <= i < zlength l -> 0 <= znth l i < 256.
  Proof.
   intros l i HF Hi. apply (proj1 (Forall_forall _ _) HF). apply znth_range. exact Hi. Qed.
  Lemma unsigned8 : forall z, 0 <= z < 256 -> bv_unsigned (Z_to_bv 8 z) = z.
  Proof.
   intros z Hz. rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus. cbn. lia. Qed.

  Notation POSTF ra sp gp tp S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 := (rfuzz_one_post ra sp gp tp S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11).

  Lemma fz_exit : forall (ra sp gp tp S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 x1 t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m0 m : mem) (s0 s : PState) (LB LK : list block) (D : Z) (d : list Z) (j : list byte) (lo B : Z) (errv canary : word),
    lx_env m s LK LB (Z_to_bv 64 (bv_unsigned sp + -96)) tp B lo errv canary ->
    rw_cells usegs m (bv_unsigned sp + -96) [CB 24 j; C8 S7; C8 S6; C8 S5; C8 S4; C8 S3; C8 S2; C8 S1; C8 S0; C8 ra] ->
    lx_pres LB (bv_unsigned sp) [LXW_ZH; LXW_STDERR] m0 m -> ps_so s = ps_so s0 -> ps_fa s = ps_fa s0 -> frm0 fc ->
    (length LK <= 2)%nat -> payload_ok m LB D d ->
    bv_unsigned sp <= B -> lo <= bv_unsigned sp - LX_FUZZ_STACK ->
    evt usegs (rfuzz_one_post ra sp gp tp S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 s0 LB D d lo B canary m0 0 s)
        (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v S8 S9 S10 S11 t3 t4 t5 t6)
            F (Z_to_bv 64 0x16260) fc None m (seg_rom usegs)).
  Proof.
    intros until canary. intros ENV FR PRES ESO EFA FRM LKL POK SPB LOSP.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof ENV as (_ & _ & _ & _ & _ & _ & _ & B63 & ST & LOC & _ & _ & _ & MI).
    unfold LX_FUZZ_STACK, ZH_TEST_STACK, LX_PRINTF_STACK in LOSP.
    rewrite unsigned_lit in ST by lia.
    eapply fz_ret; [exact FR| exact ST| lia| exact MI| lia| lia|]. intros. unfold rfuzz_one_post.
    do 15 eexists. exists F, fc, m, LK. split; [reflexivity|].
    split; [| split; [exact LKL| split; [reflexivity| split; [reflexivity| exact POK]]]].
    unfold lx_post_env. split; [exists errv; eapply lx_env_sp; [exact ENV| assumption| exact SPB]|].
    split; [exact FRM|]. split; [exact PRES|]. split; [exact ESO| exact EFA].
  Qed.

  Lemma frame_split4 : forall m A (j0 : list byte) (c1 c2 : cell) rest,
    rw_cells usegs m A (CB 8 j0 :: c1 :: c2 :: rest) -> csize c1 = 8%nat -> csize c2 = 8%nat ->
    rw_cells usegs m A [CB 8 j0] /\ rw_cells usegs m (A + 8) [c1] /\ rw_cells usegs m (A + 16) [c2] /\ rw_cells usegs m (A + 24) rest.
  Proof.
    intros m A j0 c1 c2 rest H E1 E2.
    change (CB 8 j0 :: c1 :: c2 :: rest) with ([CB 8 j0] ++ [c1] ++ [c2] ++ rest) in H.
    apply (proj1 (rw_cells_app usegs _ _ _ _)) in H. destruct H as [H0 H]. cbn [cells_size csize Nat.add] in H.
    apply (proj1 (rw_cells_app usegs _ _ _ _)) in H. destruct H as [H1 H]. cbn [cells_size Nat.add] in H. rewrite E1 in H.
    apply (proj1 (rw_cells_app usegs _ _ _ _)) in H. destruct H as [H2 H]. cbn [cells_size Nat.add] in H. rewrite E2 in H.
    split; [exact H0|]. split; [eapply rw_cells_addr_eq; [exact H1| lia]|]. split; [eapply rw_cells_addr_eq; [exact H2| lia]| eapply rw_cells_addr_eq; [exact H| lia]].
  Qed.

  Section Tail.
    Variables (ra sp gp tp : word) (S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 : word).
    Variables (LB : list block) (D : Z) (d : list Z) (lo B : Z) (canary : word) (m0 : mem) (s0 : PState).
    Variables (n cl C U : Z) (cp up : bptr) (junk : list byte).
    Notation usp := (bv_unsigned sp).
    Notation SP_ := (usp + -96).
    Notation LB' := ((up, U, n) :: (cp, C, cl) :: LB).
    Notation RP := (rfuzz_one_post ra sp gp tp S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 s0 LB D d lo B canary m0).
    Hypothesis SZ : 10 <= zlength d <= 1048576.
    Hypothesis EN : n = zlength d - 3.
    Hypothesis CLF : n < cl <= 2097152.
    Hypothesis CLM : cl <= zc_bound zc (1048576 - 3).
    Hypothesis DR : Forall (fun c => 0 <= c < 256) d.
    Hypothesis D0 : 0 < D.
    Hypothesis PAYR : forall a, D <= a < D + zlength d -> a < lo /\ (a < 0x10000 \/ 0x5f000 <= a) /\ in_block LB a.
    Hypothesis LBR : forall b, In b LB -> rblock_range (blk_addr b) (blk_size b).
    Hypothesis CR : rblock_range C cl.
    Hypothesis UR : rblock_range U n.
    Hypothesis NEQ : cp <> up.
    Hypothesis SEPC : forall b, In b LB -> blk_addr b + blk_size b <= C \/ C + cl <= blk_addr b.
    Hypothesis SEPU : forall b, In b ((cp, C, cl) :: LB) -> blk_addr b + blk_size b <= U \/ U + n <= blk_addr b.
    Hypothesis DC : D + zlength d <= C \/ C + cl <= D.
    Hypothesis LOC : alloc_ceiling <= lo.
    Hypothesis LOG : 389120 <= lo.
    Hypothesis LOSP : lo <= usp - LX_FUZZ_STACK.
    Hypothesis SPB : usp <= B.
    Hypothesis B63 : B < 2^63.
    Hypothesis TP : tp = wz RATP.
    Hypothesis SP16 : usp mod 16 = 0.

    Lemma tail_facts : 0 <= usp < 2^64 /\ lo <= usp - 12496 /\ bv_unsigned (Z_to_bv 64 SP_) = SP_ /\ SP_ mod 16 = 0.
    Proof.
      pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
      unfold LX_FUZZ_STACK, ZH_TEST_STACK, LX_PRINTF_STACK in LOSP.
      split; [lia|]. split; [lia|]. split; [apply unsigned_lit; lia| clear - SP16 RSP; Z.div_mod_to_equations; lia].
    Qed.

    Lemma fz_frees : forall mm ss errvx (x1 w0 w1 w2 e0 e1 e2 e3 e4 e5 e6 e7 s2v s3v s4v s5v s6v s7v w3 w4 w5 w6 : word) Fx fcx (cu cc : cell),
      lx_env mm ss [] LB' (Z_to_bv 64 SP_) tp B lo errvx canary -> WLD sp LB D d n m0 s0 mm ss -> frm0 fcx ->
      rw_cells usegs mm SP_ [CB 8 (take 8 junk)] -> rw_cells usegs mm (usp + -88) [cu] -> rw_cells usegs mm (usp + -80) [cc] ->
      csize cu = 8%nat -> csize cc = 8%nat ->
      rw_cells usegs mm (usp + -72) [C8 S7; C8 S6; C8 S5; C8 S4; C8 S3; C8 S2; C8 S1; C8 S0; C8 ra] ->
      implM usegs (mbind (Target.lib_free_opt raw_free (Some cp)) (fun _ => mbind (Target.lib_free_opt raw_free (Some up)) (fun _ => mret 0))) ss RP
        (MS (mkR x1 (Z_to_bv 64 SP_) gp tp w0 w1 w2 (Z_to_bv 64 C) (Z_to_bv 64 U) e0 e1 e2 e3 e4 e5 e6 e7 s2v s3v s4v s5v s6v s7v S8 S9 S10 S11 w3 w4 w5 w6)
            Fx (Z_to_bv 64 0x16250) fcx None mm (seg_rom usegs)).
    Proof.
      intros until cc. intros ENVm WLDm FRMm FJ FU FC EU EC FH.
      pose proof tail_facts as (RSP & LOSP' & E96 & SPM).
      cbn [Target.lib_free_opt].
      pose proof ENVm as (HPm & _ & _ & _ & _ & AUXm & _ & _ & STm & _ & _ & ERRm & _ & MIm). rewrite E96 in STm. cbn [app] in HPm.
      assert (HPm' : RHEAP ss ((cp, C, cl) :: (up, U, n) :: LB) mm) by (eapply RHEAP_perm; [exact HPm| apply perm_swap]).
      assert (ENVm' : lx_env mm ss [(cp, C, cl); (up, U, n)] LB (Z_to_bv 64 SP_) tp B lo errvx canary) by (eapply lx_env_blocks; [exact ENVm| exact HPm']).
      pose proof (munch_refl ([] : list (Z * Z)) mm) as MU. pose proof (wmono_refl usegs mm) as WM.
      unfold implM. iprefix. zstep. zstep. clear MU WM. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm ss RP msx) end.
      eapply implM_bind.
      { eapply FREE with (s := ss) (LB := (cp, C, cl) :: (up, U, n) :: LB) (p := cp) (A := C) (n := cl) (lo := lo) (B := B) (errv := errvx);
          rewrite ?E96; unfold RFREE_STACK;
          [ exact HPm' | left; reflexivity | exact AUXm | lia | exact STm | exact LOC | lia | exact ERRm | exact MIm | exact TP | reflexivity ]. }
      cbv beta. intros [] ss' ms' PO.
      destruct PO as (n0 & n1 & n2 & i0 & i1 & i2 & i3 & i4 & i5 & i6 & i7 & n3 & n4 & n5 & n6 & mm' & -> & MI' & ST' & ERR' & AUX' & HPR' & EFA' & ESO' & HP').
      replace (ret_pc (Z_to_bv 64 0x16258)) with (Z_to_bv 64 0x16258) by (symmetry; rpc).
      rewrite (lb_remove_head cp C cl _ (HND _ _ _ HPm')) in HPR', HP'.
      pose proof HPR' as HPRr. rewrite E96 in HPRr.
      pose proof (WLD_heap sp LB D d n m0 s0 lo _ mm mm' ss ss' PAYR WLDm HPRr ltac:(intros b Hb; right; exact Hb) ESO' EFA') as WLD'.
      assert (ENV' : lx_env mm' ss' [(up, U, n)] LB (Z_to_bv 64 SP_) tp B lo errvx canary).
      { eapply (lx_env_heap mm mm' ss ss'); [exact ENVm'| rewrite E96; eapply rheap_pres_weaken; [exact HPRr| lia| intros b Hb; right; exact Hb]| exact HP'| exact MI'| exact ST'| exact ERR'| exact AUX']. }
      pose proof (agree_of_heap_pres _ _ _ _ HPRr) as AG'.
      assert (FJ' : rw_cells usegs mm' SP_ [CB 8 (take 8 junk)]) by (eapply rw_cells_agree; [exact AG'| exact FJ| intros a Ha; cbn in Ha; left; lia]).
      assert (FU' : rw_cells usegs mm' (usp + -88) [cu]) by (eapply rw_cells_agree; [exact AG'| exact FU| intros a Ha; cbn [cells_size Nat.add] in Ha; rewrite EU in Ha; left; lia]).
      assert (FC' : rw_cells usegs mm' (usp + -80) [cc]) by (eapply rw_cells_agree; [exact AG'| exact FC| intros a Ha; cbn [cells_size Nat.add] in Ha; rewrite EC in Ha; left; lia]).
      assert (FH' : rw_cells usegs mm' (usp + -72) [C8 S7; C8 S6; C8 S5; C8 S4; C8 S3; C8 S2; C8 S1; C8 S0; C8 ra]) by (eapply rw_cells_agree; [exact AG'| exact FH| intros a Ha; cbn in Ha; left; lia]).
      rewrite E96 in ST'.
      pose proof (munch_refl ([] : list (Z * Z)) mm') as MU. pose proof (wmono_refl usegs mm') as WM.
      unfold implM. iprefix. zstep. zstep. clear MU WM. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm ss' RP msx) end.
      eapply implM_bind.
      { eapply FREE with (s := ss') (LB := (up, U, n) :: LB) (p := up) (A := U) (n := n) (lo := lo) (B := B) (errv := errvx);
          rewrite ?E96; unfold RFREE_STACK;
          [ exact HP' | left; reflexivity | exact AUX' | lia | exact ST' | exact LOC | lia | exact ERR' | exact MI' | exact TP | reflexivity ]. }
      cbv beta. intros [] ss'' ms'' PO.
      destruct PO as (o0 & o1 & o2 & l0 & l1 & l2 & l3 & l4 & l5 & l6 & l7 & o3 & o4 & o5 & o6 & mm'' & -> & MI'' & ST'' & ERR'' & AUX'' & HPR'' & EFA'' & ESO'' & HP'').
      replace (ret_pc (Z_to_bv 64 0x16260)) with (Z_to_bv 64 0x16260) by (symmetry; rpc).
      rewrite (lb_remove_head up U n _ (HND _ _ _ HP')) in HPR'', HP''.
      pose proof HPR'' as HPRr2. rewrite E96 in HPRr2.
      pose proof (WLD_heap sp LB D d n m0 s0 lo _ mm' mm'' ss' ss'' PAYR WLD' HPRr2 ltac:(auto) ESO'' EFA'') as WLD''.
      assert (ENV'' : lx_env mm'' ss'' [] LB (Z_to_bv 64 SP_) tp B lo errvx canary).
      { eapply (lx_env_heap mm' mm'' ss' ss''); [exact ENV'| rewrite E96; eapply rheap_pres_weaken; [exact HPRr2| lia| auto]| exact HP''| exact MI''| exact ST''| exact ERR''| exact AUX'']. }
      pose proof (agree_of_heap_pres _ _ _ _ HPRr2) as AG''.
      assert (FJ'' : rw_cells usegs mm'' SP_ [CB 8 (take 8 junk)]) by (eapply rw_cells_agree; [exact AG''| exact FJ'| intros a Ha; cbn in Ha; left; lia]).
      assert (FU'' : rw_cells usegs mm'' (usp + -88) [cu]) by (eapply rw_cells_agree; [exact AG''| exact FU'| intros a Ha; cbn [cells_size Nat.add] in Ha; rewrite EU in Ha; left; lia]).
      assert (FC'' : rw_cells usegs mm'' (usp + -80) [cc]) by (eapply rw_cells_agree; [exact AG''| exact FC'| intros a Ha; cbn [cells_size Nat.add] in Ha; rewrite EC in Ha; left; lia]).
      assert (FH'' : rw_cells usegs mm'' (usp + -72) [C8 S7; C8 S6; C8 S5; C8 S4; C8 S3; C8 S2; C8 S1; C8 S0; C8 ra]) by (eapply rw_cells_agree; [exact AG''| exact FH'| intros a Ha; cbn in Ha; left; lia]).
      pose proof (frame_join4 mm'' SP_ _ cu cc _ FJ'' ltac:(eapply rw_cells_addr_eq; [exact FU''| lia]) ltac:(eapply rw_cells_addr_eq; [exact FC''| lia]) ltac:(eapply rw_cells_addr_eq; [exact FH''| lia]) EU EC) as FR24.
      destruct WLD'' as (PRES'' & ESOw & EFAw & POK'' & _).
      apply implM_ret.
      eapply fz_exit; [exact ENV''| exact FR24| exact PRES''| exact ESOw| exact EFAw| exact FRMm| cbn; lia| exact POK''| exact SPB| exact LOSP].
    Qed.

    (** A failed check: the issued binary calls __assert_fail and aborts, and the model has an unreachable leaf
        there ([ZTargetC.check_failM]), so the walk stops at the branch (the model's safety proof,
        [TargetSafeR.fuzz_one_R], shows the leaf is never reached).  As [fz_check] of projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zc_fuzz.v. *)
    Lemma fz_check : forall (k : ckfail) ss (Q : Z -> PState -> machine_state -> Prop) ms,
      implM usegs (check_failM lops (@Target.err_pieces PState) (Target.cb_exit ps_so set_so_ps) k) ss Q ms.
    Proof. intros k ss Q ms. unfold check_failM, lops. cbv zeta. cbn [unreachable Target.ops]. apply implM_unr. Qed.

    Lemma fz_decomp : forall mm ss errvx (x1 w0 w1 w2 e0 e1 e2 e3 e4 e5 e6 e7 w3 w4 w5 w6 v7s vu vc : word) Fx fcx (cout : list Z),
      lx_env mm ss [] LB' (Z_to_bv 64 SP_) tp B lo errvx canary -> WLD sp LB D d n m0 s0 mm ss -> frm0 fcx ->
      rw_cells usegs mm SP_ [CB 8 (take 8 junk)] -> rw_cells usegs mm (usp + -88) [C8 vu] -> rw_cells usegs mm (usp + -80) [C8 vc] ->
      rw_cells usegs mm (usp + -72) [C8 S7; C8 S6; C8 S5; C8 S4; C8 S3; C8 S2; C8 S1; C8 S0; C8 ra] ->
      u8arr usegs mm C (to_bytes (zstore (zrepeat 0 cl) 0 cout)) -> Forall (fun c => 0 <= c < 256) cout -> zlength cout <= cl ->
      implM usegs (mbind (check_decompressM lops zc (zdrop 3 d) n cl (sel_cm d) (sel_flags d))
                        (fun _ => mbind (Target.lib_free_opt raw_free (Some cp)) (fun _ => mbind (Target.lib_free_opt raw_free (Some up)) (fun _ => mret 0)))) ss RP
        (MS (mkR x1 (Z_to_bv 64 SP_) gp tp w0 w1 w2 (Z_to_bv 64 C) (Z_to_bv 64 U) e0 e1 e2 e3 e4 e5 e6 e7
                 (Z_to_bv 64 cl) (Z_to_bv 64 n) (Z_to_bv 64 (sel_cm d)) (Z_to_bv 64 (znth d 2)) (Z_to_bv 64 251920) v7s S8 S9 S10 S11 w3 w4 w5 w6)
            Fx (Z_to_bv 64 0x16198) fcx None mm (seg_rom usegs)).
    Proof.
      intros until cout. intros ENVm WLDm FRMm FJ FU FC FH CARR CF LCL.
      pose proof tail_facts as (RSP & LOSP' & E96 & SPM).
      pose proof CR as (C0 & _ & _ & CC & CI). pose proof UR as (U0 & _ & _ & UC & UI).
      pose proof (znth_byte d 2 DR ltac:(lia)) as RB2. pose proof (znth_byte d 1 DR ltac:(lia)) as RB1.
      assert (DHI : D + zlength d <= lo) by (destruct (PAYR (D + zlength d - 1) ltac:(lia)) as (X & _); lia).
      assert (LCC : Z.of_nat (length (to_bytes (zstore (zrepeat 0 cl) 0 cout))) = cl) by (rewrite to_bytes_len; pose proof (zstore_length cout (zrepeat 0 cl) 0) as X; unfold zlength in X; unfold zrepeat in *; rewrite repeat_length in X; lia).
      assert (LND : Z.of_nat (length (to_bytes (zdrop 3 d))) = n) by (rewrite to_bytes_len; unfold zdrop; rewrite length_skipn; unfold zlength in *; lia).
      pose proof ENVm as (HPm & _ & _ & _ & _ & AUXm & _ & _ & STm & _ & _ & ERRm & _ & MIm). rewrite E96 in STm. cbn [app] in HPm.
      pose proof (box _ WLDm) as WLDb. destruct WLDm as (PRm & ESOm & EFAm & POKm & ZSTm & MRPm & RESTm). unfold zhc_statics, ZH_STATICS in ZSTm. cbv beta delta [MallocRep.wz] in ZSTm.
      unfold check_decompressM. cbn [bind ret unreachable lib_malloc lib_free lops Target.ops].
      apply implM_bind_assoc.

      apply box in CARR.
      pose proof (munch_refl [(usp + -80, usp + -72)] mm) as MU. pose proof (wmono_refl usegs mm) as WM.
      unfold implM. iprefix. zs. zstep. zstep. zstep.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m1 end.
      pose proof (agree_on_of_munch _ _ _ MU WM) as AG1.
      assert (ENV1 : lx_env m1 ss [] LB' (Z_to_bv 64 SP_) tp B lo errvx canary).
      { eapply (lx_env_munch [(usp + -80, usp + -72)] mm m1); [exact HFRAME| exact ENVm| exact MU| exact WM| assumption| rewrite E96; assumption| rewrite E96; lia| |].
        - constructor; [left; cbn [fst]; lia| constructor].
        - intros a Ha. cbn [outside]. clear - Ha SPB LOG LOSP' RSP. lia. }
      assert (WLD1 : WLD sp LB D d n m0 s0 m1 ss).
      { eapply (WLD_munch sp LB D d n m0 s0 lo _ mm m1 ss PAYR (unbox _ WLDb) MU WM).
        - intros a Ha. cbn [outside]. split; [| exact I]. destruct Ha as [Ha|[(b & Hb & Hr)|[Ha _]]]; [lia| destruct (LBR b Hb) as (_ & _ & _ & BC & _); lia| lia].
        - unfold zhc_statics, ZH_STATICS. cbv beta delta [MallocRep.wz]. exact ZSTm. }
      assert (CARR1 : u8arr usegs m1 C (to_bytes (zstore (zrepeat 0 cl) 0 cout))) by (eapply u8arr_agree; [exact AG1| exact (unbox _ CARR)| intros a Ha; rewrite LCC in Ha; cbn [outside]; lia]).
      pose proof ENV1 as (HP1 & _ & _ & _ & _ & AUX1 & _ & _ & ST1 & _ & _ & ERR1 & _ & MI1). rewrite E96 in ST1. cbn [app] in HP1.
      clear AG1 MU WM CARR.
      apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm ss RP msx) end.
      eapply implM_bind.
      { eapply MALLOC with (s := ss) (LB := LB') (n := n + 2) (lo := lo) (B := B) (errv := errvx);
          rewrite ?E96; unfold RMALLOC_STACK;
          [ exact HP1 | exact AUX1 | lia | exact ST1 | exact LOC | lia | exact ERR1 | exact MI1 | exact TP | unfold MallocRep.wz; f_equal; lia | lia ]. }
      cbv beta. intros r ss2 ms2 PO. unfold rmalloc_post in PO.
      destruct PO as (y0 & y1 & y2 & f0 & f1 & f2 & f3 & f4 & f5 & f6 & f7 & y3 & y4 & y5 & y6 & m2 & errv2 & -> & MI2 & ST2 & ERR2 & AUX2 & HPR2 & EFA2 & ESO2 & RES).
      replace (ret_pc (Z_to_bv 64 0x161a8)) with (Z_to_bv 64 0x161a8) by (symmetry; rpc).
      pose proof HPR2 as HPR2r. rewrite E96 in HPR2r.
      pose proof (WLD_heap sp LB D d n m0 s0 lo LB' m1 m2 ss ss2 PAYR WLD1 HPR2r ltac:(intros b Hb; right; right; exact Hb) ESO2 EFA2) as WLD2.
      pose proof (agree_of_heap_pres _ _ _ _ HPR2r) as AG2.
      lazymatch goal with FJ1 : rw_cells usegs m1 SP_ _ |- _ => assert (FJ2 : rw_cells usegs m2 SP_ [CB 8 (take 8 junk)]) by (eapply rw_cells_agree; [exact AG2| exact FJ1| intros a Ha; cbn in Ha; left; lia]) end
        || assert (FJ2 : rw_cells usegs m2 SP_ [CB 8 (take 8 junk)]) by (eapply rw_cells_agree; [exact AG2| exact FJ| intros a Ha; cbn in Ha; left; lia]).
      assert (FU2 : rw_cells usegs m2 (usp + -88) [C8 vu]) by (eapply rw_cells_agree; [exact AG2| exact FU| intros a Ha; cbn in Ha; left; lia]).
      lazymatch goal with FC1 : rw_cells usegs m1 (usp + -80) _ |- _ => assert (FC2 : rw_cells usegs m2 (usp + -80) [C8 (Z_to_bv 64 cl)]) by (eapply rw_cells_agree; [exact AG2| exact FC1| intros a Ha; cbn in Ha; left; lia]) end.
      assert (FH2 : rw_cells usegs m2 (usp + -72) [C8 S7; C8 S6; C8 S5; C8 S4; C8 S3; C8 S2; C8 S1; C8 S0; C8 ra]) by (eapply rw_cells_agree; [exact AG2| exact FH| intros a Ha; cbn in Ha; left; lia]).
      assert (CARR2 : u8arr usegs m2 C (to_bytes (zstore (zrepeat 0 cl) 0 cout))).
      { eapply u8arr_agree; [exact AG2| exact CARR1|]. intros a Ha. rewrite LCC in Ha. right; right. exists (cp, C, cl). split; [right; left; reflexivity| cbn [blk_addr blk_size fst snd]; lia]. }
      destruct r as [kp|].
      2:{
        destruct RES as [-> HP2].
        assert (ENV2 : lx_env m2 ss2 [] LB' (Z_to_bv 64 SP_) tp B lo errv2 canary) by (eapply lx_env_heap; [exact ENV1| exact HPR2| exact HP2| exact MI2| exact ST2| exact ERR2| exact AUX2]).
        apply implM_retb.
        pose proof (munch_refl ([] : list (Z * Z)) m2) as MU. pose proof (wmono_refl usegs m2) as WM.
        unfold implM. iprefix. zstep. if_true. apply evt_done.
        eapply (fz_frees m2 ss2 errv2); [exact ENV2| exact WLD2| exact FRMm| exact FJ2| exact FU2| exact FC2| reflexivity| reflexivity| exact FH2]. }

      destruct RES as (A & junkA & -> & AR & HP2 & KB & _).
      pose proof AR as (A0 & _ & _ & AC & AI).
      assert (ENV2 : lx_env m2 ss2 [(kp, A, n + 2)] LB' (Z_to_bv 64 SP_) tp B lo errv2 canary) by (eapply lx_env_heap; [exact ENV1| exact HPR2| exact HP2| exact MI2| exact ST2| exact ERR2| exact AUX2]).
      assert (SEPA : forall b, In b LB' -> blk_addr b + blk_size b <= A \/ A + (n + 2) <= blk_addr b).
      { intros b Hb. pose proof (heap_sep ss2 [(kp, A, n + 2)] LB' m2 (kp, A, n + 2) b HND HBD HP2 ltac:(left; reflexivity) Hb) as X. cbn [blk_addr blk_size fst snd] in X. lia. }
      assert (DA : D + zlength d <= A \/ A + (n + 2) <= D).
      { destruct (PAYR D ltac:(lia)) as (_ & _ & (bd & Hbd & Hr)). pose proof (SEPA bd ltac:(right; right; exact Hbd)). pose proof (LBR _ Hbd) as (_ & _ & BS & _).
        destruct (PAYR (D + zlength d - 1) ltac:(lia)) as (_ & _ & (bd' & Hbd' & Hr')). pose proof (SEPA bd' ltac:(right; right; exact Hbd')). lia. }
      assert (NEQK : cp <> kp).
      { pose proof (HND _ _ _ HP2) as ND. cbn [map blk_id fst] in ND. inversion ND as [|? ? NI _]; subst. intros E. apply NI. right. left. exact E. }
      rewrite E96 in ST2.
      pose proof (box _ WLD2) as WLD2b. destruct WLD2 as (PR2 & ESO2' & EFA2' & POK2 & ZST2 & MRP2 & REST2). unfold zhc_statics, ZH_STATICS in ZST2. cbv beta delta [MallocRep.wz] in ZST2.
      pose proof POK2 as (DBY2 & _).
      assert (SRC2 : bytes_at usegs m2 (D + 3) (to_bytes (zdrop 3 d))).
      { unfold zdrop. rewrite to_bytes_skipn. pose proof DBY2 as X. rewrite <- (firstn_skipn 3 (to_bytes d)) in X. apply bytes_at_app in X. destruct X as [_ X].
        rewrite length_firstn, to_bytes_len, Nat.min_l in X by (unfold zlength in *; lia). exact X. }

      apply (rw_cells_split_CB usegs _ _ [] (Z.to_nat (n + 2)) junkA [] [2; Z.to_nat n]%nat) in KB; [| cbn [sum_nat]; lia]. cbn [mk_CB_cells app] in KB.
      apply (proj1 (rw_cells_app usegs _ _ [_] _)) in KB. destruct KB as [KB01 KBD]. cbn [cells_size csize Nat.add] in KBD.
      apply implM_bind_assoc.

      pose proof (munch_refl ([] : list (Z * Z)) m2) as MU. pose proof (wmono_refl usegs m2) as WM.
      apply box in CARR2. apply box in SRC2.
      unfold implM. iprefix.
      zstep. if_cases KK; zify_cond KK; rewrite ?unsigned_lit in KK by lia; [exfalso; lia|].
      (* UBSan 1.4 (0x16130): mv s3,a0; li a0,-2; bgeu s3,a0,0x1621c (the pointer-overflow trap for hdr + 2: the
         block address is below 2^64 - 2); ld a1,0(s6); ld a2,8(s6); and s5,s5,32; add a0,s3,2; jal memcpy *)
      zstep. zstep.
      zstep. if_cases KUB; zify_cond KUB; rewrite ?unsigned_lit in KUB by lia; [exfalso; lia|].
      zstep. zstep. zstep. zstep. zstep. clear MU WM.
      eapply evt_cut.
      { eapply (memcpy_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fx fcx m2 (to_bytes (zdrop 3 d))); rewrite ?unsigned_lit by lia;
          [ exact (unbox _ SRC2) | rewrite to_bytes_len; unfold zdrop; rewrite length_skipn; unfold zlength in *; lia
          | eapply rw_cells_addr_eq; [exact KBD| lia] | lia | exact MI2 ]. }
      cbv beta. intros ms3 (v0 & v1 & v2 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & v3 & v4 & v5 & v6 & m3 & -> & MU3 & WM3 & MI3 & KBD3 & SRC3).
      replace (ret_pc (Z_to_bv 64 0x161cc)) with (Z_to_bv 64 0x161cc) by (symmetry; rpc).
      rewrite ?unsigned_lit in MU3, KBD3, SRC3 by lia. rewrite ?(unsigned_lit n) in KBD3 by lia. rewrite ?(unsigned_lit n) in MU3 by lia.
      pose proof (agree_on_of_munch _ _ _ MU3 WM3) as AG3.
      lazymatch type of MU3 with munch ?W _ _ => assert (OUT3 : forall a, ~ (A + 2 <= a < A + 2 + n) -> outside W a) by (intros a Ha; cbn [outside]; rewrite ?unsigned_lit by lia; lia) end.
      assert (KB013 : rw_cells usegs m3 A [CB 2 (take 2 junkA)]) by (eapply rw_cells_agree; [exact AG3| exact KB01| intros a Ha; cbn in Ha; apply OUT3; lia]).
      assert (ST3 : stk usegs m3 lo SP_) by (eapply stk_agree; [exact AG3| exact ST2| intros a Ha; apply OUT3; lia]).

      pose proof (land32_cases (znth d 2) RB2) as FLC.
      assert (CMC : sel_cm d = 0 \/ sel_cm d = 1 \/ sel_cm d = 2 \/ sel_cm d = 3 \/ sel_cm d = 8).
      { unfold sel_cm. pose proof (Z.mod_pos_bound (znth d 1) 5 ltac:(lia)) as M5. destruct (Z.eqb_spec (znth d 1 mod 5) 4); lia. }
      assert (FJ3 : rw_cells usegs m3 SP_ [CB 8 (take 8 junk)]) by (eapply rw_cells_agree; [exact AG3| exact FJ2| intros a Ha; cbn in Ha; apply OUT3; lia]).
      assert (FU3 : rw_cells usegs m3 (usp + -88) [C8 vu]) by (eapply rw_cells_agree; [exact AG3| exact FU2| intros a Ha; cbn in Ha; apply OUT3; lia]).
      assert (FC3 : rw_cells usegs m3 (usp + -80) [C8 (Z_to_bv 64 cl)]) by (eapply rw_cells_agree; [exact AG3| exact FC2| intros a Ha; cbn in Ha; apply OUT3; lia]).
      assert (FH3 : rw_cells usegs m3 (usp + -72) [C8 S7; C8 S6; C8 S5; C8 S4; C8 S3; C8 S2; C8 S1; C8 S0; C8 ra]) by (eapply rw_cells_agree; [exact AG3| exact FH2| intros a Ha; cbn in Ha; apply OUT3; lia]).
      assert (ZST3 : rw_cells usegs m3 251920 [C8 (Z_to_bv 64 (D + 3)); C8 (Z_to_bv 64 n)]) by (eapply rw_cells_agree; [exact AG3| exact ZST2| intros a Ha; cbn in Ha; apply OUT3; lia]).
      pose proof (SEPA (cp, C, cl) ltac:(right; left; reflexivity)) as SCA. cbn [blk_addr blk_size fst snd] in SCA.
      assert (CARR3 : u8arr usegs m3 C (to_bytes (zstore (zrepeat 0 cl) 0 cout))) by (eapply u8arr_agree; [exact AG3| exact (unbox _ CARR2)| intros a Ha; rewrite LCC in Ha; apply OUT3; lia]).
      apply box in CARR3. apply box in KBD3. clear FJ2 FU2 FC2 FH2 ZST2 CARR2 SRC2 SRC3.

      apply box in MU3. apply box in WM3.
      pose proof KB013 as [[WFK _] _]. cbn [cells_wf cell_wf] in WFK. destruct WFK as [LK2 _].
      destruct (list2_of_len _ LK2) as (bj0 & bj1 & EJ). rewrite EJ in KB013.
      assert (KC0 : rw_cells usegs m3 A [C1 bj0; C1 bj1]) by (eapply rw_cells_recast; [exact KB013| cbn; repeat split| reflexivity]).
      clear KB013.
      (* UBSan 1.4: the header bytes (0x161b0 .. 0x161b8) are Zc_fuzzH's hdr_walkU, which includes the two byte
         stores and UBSan's pointer-overflow branch; the plain text used hdr_steps and stored by hand. *)
      eapply hdr_walkU with (cm := sel_cm d) (fl := Z.land (znth d 2) 32) (bj0 := bj0) (bj1 := bj1);
        [exact MI3| exact CMC| exact FLC| exact KC0| lia| lia|].
      intros v10 v11 v12 v20 v21 m4 MU WM MI4 KC. clear CMC FLC KC0.
      pose proof (agree_on_of_munch _ _ _ MU WM) as AG4.
      assert (ST4 : stk usegs m4 lo SP_) by (eapply stk_agree; [exact AG4| exact ST3| intros a Ha; cbn [outside]; lia]).
      (* the facts the plain text's stepper carried over its two byte stores, carried here over hdr_walkU's memory *)
      assert (FJ4 : rw_cells usegs m4 SP_ [CB 8 (take 8 junk)]) by (eapply rw_cells_agree; [exact AG4| exact FJ3| intros a Ha; cbn in Ha; cbn [outside]; lia]).
      assert (FU4 : rw_cells usegs m4 (usp + -88) [C8 vu]) by (eapply rw_cells_agree; [exact AG4| exact FU3| intros a Ha; cbn in Ha; cbn [outside]; lia]).
      assert (FC4 : rw_cells usegs m4 (usp + -80) [C8 (Z_to_bv 64 cl)]) by (eapply rw_cells_agree; [exact AG4| exact FC3| intros a Ha; cbn in Ha; cbn [outside]; lia]).
      assert (FH4 : rw_cells usegs m4 (usp + -72) [C8 S7; C8 S6; C8 S5; C8 S4; C8 S3; C8 S2; C8 S1; C8 S0; C8 ra]) by (eapply rw_cells_agree; [exact AG4| exact FH3| intros a Ha; cbn in Ha; cbn [outside]; lia]).
      assert (ZST4 : rw_cells usegs m4 251920 [C8 (Z_to_bv 64 (D + 3)); C8 (Z_to_bv 64 n)]) by (eapply rw_cells_agree; [exact AG4| exact ZST3| intros a Ha; cbn in Ha; cbn [outside]; lia]).
      clear FJ3 FU3 FC3 FH3 ZST3 ST3. rename FJ4 into FJ3. rename FU4 into FU3. rename FC4 into FC3. rename FH4 into FH3. rename ZST4 into ZST3. rename ST4 into ST3.
      assert (KBD4 : rw_cells usegs m4 (A + 2) [CB (Z.to_nat n) (to_bytes (zdrop 3 d))]) by (eapply rw_cells_agree; [exact AG4| exact (unbox _ KBD3)| intros a Ha; cbn [cells_size csize Nat.add] in Ha; cbn [outside]; lia]).
      assert (CARR4 : u8arr usegs m4 C (to_bytes (zstore (zrepeat 0 cl) 0 cout))) by (eapply u8arr_agree; [exact AG4| exact (unbox _ CARR3)| intros a Ha; rewrite LCC in Ha; cbn [outside]; lia]).
      assert (MU24 : munch [(A, A + (n + 2))] m2 m4).
      { eapply munch_trans; [eapply munch_weaken; [| exact (unbox _ MU3)]| eapply munch_weaken; [| exact MU]]; intros a Ha; cbn [outside] in Ha |- *; rewrite ?unsigned_lit by lia; (split; [lia| exact I]). }
      assert (WM24 : wmono usegs m2 m4) by (eapply wmono_trans; [exact (unbox _ WM3)| exact WM]).
      assert (ENV4 : lx_env m4 ss2 [] ((kp, A, n + 2) :: LB') (Z_to_bv 64 SP_) tp B lo errv2 canary).
      { eapply lx_env_blocks with (OW := [(kp, A, n + 2)]) (LB := LB'); [| destruct ENV2 as [HPx _]; eapply HFRAME; [exact HPx| exact MU24| exact WM24|]; constructor; [right; right; exists (kp, A, n + 2); split; [left; reflexivity| cbn; lia]| constructor]].
        eapply (lx_env_munch [(A, A + (n + 2))] m2 m4); [exact HFRAME| exact ENV2| exact MU24| exact WM24| assumption| rewrite E96; assumption| rewrite E96; lia| |].
        - constructor; [right; right; exists (kp, A, n + 2); split; [left; reflexivity| cbn; lia]| constructor].
        - intros a Ha. cbn [outside]. clear - Ha AC AI A0 LOC LOSP' SPB. lia. }
      assert (WLD4 : WLD sp LB D d n m0 s0 m4 ss2).
      { eapply (WLD_munch sp LB D d n m0 s0 lo _ m2 m4 ss2 PAYR (unbox _ WLD2b) MU24 WM24).
        - intros a Ha. cbn [outside]. split; [| exact I]. destruct Ha as [Ha|[(b & Hb & Hr)|[Ha _]]]; [lia| pose proof (SEPA b ltac:(right; right; exact Hb)); lia| lia].
        - unfold zhc_statics, ZH_STATICS. cbv beta delta [MallocRep.wz]. exact ZST3. }
      pose proof (zhdr_bytes_ok (sel_cm d) (Z.land (znth d 2) 32)) as [HDRF HDRL]. pose proof HDRF as HDRF2. rewrite zhdr_bytes_eq in HDRF2.
      pose proof (Forall_inv HDRF2) as R0. pose proof (Forall_inv (Forall_inv_tail HDRF2)) as R1. cbv beta in R0, R1.
      assert (KALL : u8arr usegs m4 A (to_bytes (zhdr_bytes (sel_cm d) (Z.land (znth d 2) 32) ++ zdrop 3 d))).
      { rewrite zhdr_bytes_eq, to_bytes_app. cbn [to_bytes map app].
        apply (u8arr_of_rw_cells usegs _ _ (Z.to_nat (n + 2))).
        eapply rw_cells_recast.
        - apply (proj2 (rw_cells_app usegs m4 A [C1 (Z_to_bv 8 (hdr0 (sel_cm d) (Z.land (znth d 2) 32))); C1 (Z_to_bv 8 (hdr1 (sel_cm d) (Z.land (znth d 2) 32)))] [CB (Z.to_nat n) (to_bytes (zdrop 3 d))])).
          split; [exact KC| cbn [cells_size csize Nat.add]; exact KBD4].
        - cbn. split; [| exact I]. cbn [length]. rewrite to_bytes_len. unfold zdrop. rewrite length_skipn. unfold zlength in *. lia.
        - cbn [cells_bytes cbytes app]. rewrite app_nil_r. reflexivity. }
      clear AG4 KBD3 KBD4 CARR3 MU WM.

      pose proof (munch_refl ([] : list (Z * Z)) m4) as MU. pose proof (wmono_refl usegs m4) as WM.
      zstep. zstep. zstep. zstep. zstep. clear MU WM.
      apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm ss2 RP msx) end.
      unfold runcompress_stmt in UNC.
      eapply implM_bind.
      { eapply UNC with (s := ss2) (LB := (kp, A, n + 2) :: LB') (up := cp) (cpS := kp) (U := C) (dlen := cl) (PL := usp + -80) (C := A) (cl := n + 2) (slen := n + 2)
                        (uc := zstore (zrepeat 0 cl) 0 cout) (comprc := zhdr_bytes (sel_cm d) (Z.land (znth d 2) 32) ++ zdrop 3 d) (lo := lo) (B := B) (errv := errv2) (canary := canary);
          rewrite ?E96; unfold ZC_UNC_STACK, ZC_WRAP_STACK, Z_INFLATE_STACK, RMALLOC_STACK, ZC_MAX;
          [ nm 1 ltac:(exact ENV4) | nm 2 ltac:(right; right; left; reflexivity) | nm 3 ltac:(exact CARR4)
          | nm 4 ltac:(rewrite zstore_length; unfold zrepeat, zlength; rewrite repeat_length; lia)
          | nm 5 ltac:(exact FC3) | nm 6 ltac:(lia) | nm 7 ltac:(lia) | nm 8 ltac:(clear - SP16 RSP; Z.div_mod_to_equations; lia)
          | nm 9 ltac:(left; reflexivity) | nm 10 ltac:(exact KALL)
          | nm 11 ltac:(rewrite zlength_app', HDRL; unfold zdrop; unfold zlength; rewrite length_skipn; clear - SZ EN; unfold zlength in *; lia)
          | nm 12 ltac:(apply Forall_app; split; [exact HDRF| unfold zdrop; apply Forall_skipn_; exact DR])
          | nm 13 ltac:(lia)
          | nm 14 ltac:(unfold ztake; apply firstn_all2; rewrite zhdr_bytes_eq; cbn [length app]; unfold zdrop; rewrite length_skipn; clear - SZ EN; unfold zlength in *; lia)
          | nm 15 ltac:(exact NEQK)
          | nm 16 ltac:(lia) | nm 17 ltac:(replace (zc_bound zc (1048576 - 3)) with 1048904 by (vm_compute; reflexivity); clear - SZ EN; lia)
          | nm 18 ltac:(lia) | nm 19 ltac:(exact SPM) | nm 20 ltac:(exact FRMm)
          | nm 21 ltac:(reflexivity) | nm 22 ltac:(unfold MallocRep.wz; f_equal; lia) | nm 23 ltac:(reflexivity) | nm 24 ltac:(reflexivity) ]. }
      cbv beta. intros [[ko kt] krc] ss3 ms3' PO. unfold runcompress_post in PO. cbn [fst snd] in PO.
      destruct PO as (z0 & z1 & z2 & g0' & g1' & g2' & g3' & g4' & g5' & g6' & g7' & z3 & z4 & z5 & z6 & F5 & fc5 & m5 & rc5 & -> & ((errv5 & ENV5) & FRM5 & LXP5 & ESO5 & EFA5) & -> & _ & _ & _ & _ & _ & FC5).
      replace (ret_pc (Z_to_bv 64 0x16248)) with (Z_to_bv 64 0x16248) by (symmetry; rpc).
      rewrite E96 in LXP5. cbv beta delta [MallocRep.wz] in FC5.
      assert (HLk : forall b, In b LB -> In b ((kp, A, n + 2) :: LB')) by (intros b Hb; right; right; right; exact Hb).
      assert (WLD5 : WLD sp LB D d n m0 s0 m5 ss3).
      { eapply (WLD_lx sp LB D d n m0 s0 lo _ _ C cl m4 m5 ss2 ss3 PAYR LBR LOC LOG ltac:(lia) WLD4 LXP5 HLk);
          [ intros a Ha; cbn [rin_ivs fst snd] in Ha; lia | exact SEPC | exact CI | exact CC | exact ESO5 | exact EFA5 ]. }
      pose proof (agree_of_lx_pres _ _ _ _ _ LXP5) as AG5.
      assert (NX5 : forall a, SP_ <= a -> ~ (usp + -80 <= a < usp + -72) -> lx_client ((kp, A, n + 2) :: LB') SP_ [(C, C + cl); (usp + -80, usp + -80 + 8)] a).
      { intros a Ha Hn. apply stack_client; [exact Ha|]. cbn [rin_ivs fst snd]. lia. }
      assert (FJ5 : rw_cells usegs m5 SP_ [CB 8 (take 8 junk)]) by (eapply rw_cells_agree; [exact AG5| exact FJ3| intros a Ha; cbn in Ha; apply NX5; lia]).
      assert (FU5 : rw_cells usegs m5 (usp + -88) [C8 vu]) by (eapply rw_cells_agree; [exact AG5| exact FU3| intros a Ha; cbn in Ha; apply NX5; lia]).
      assert (FH5 : rw_cells usegs m5 (usp + -72) [C8 S7; C8 S6; C8 S5; C8 S4; C8 S3; C8 S2; C8 S1; C8 S0; C8 ra]) by (eapply rw_cells_agree; [exact AG5| exact FH3| intros a Ha; cbn in Ha; apply NX5; lia]).
      pose proof ENV5 as (HP5 & _ & _ & _ & _ & AUX5 & _ & _ & ST5 & _ & _ & ERR5 & _ & MI5). rewrite E96 in ST5. cbn [app] in HP5.
      clear AG5 NX5 FJ3 FU3 FH3 FC3 KALL KC CARR4.

      pose proof (munch_refl ([] : list (Z * Z)) m5) as MU. pose proof (wmono_refl usegs m5) as WM.
      unfold implM. iprefix. zstep. zstep. clear MU WM. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm ss3 RP msx) end.
      eapply implM_bind.
      { eapply FREE with (s := ss3) (LB := (kp, A, n + 2) :: LB') (p := kp) (A := A) (n := n + 2) (lo := lo) (B := B) (errv := errv5);
          rewrite ?E96; unfold RFREE_STACK;
          [ exact HP5 | left; reflexivity | exact AUX5 | lia | exact ST5 | exact LOC | lia | exact ERR5 | exact MI5 | exact TP | reflexivity ]. }
      cbv beta. intros [] ss4 ms4' PO.
      destruct PO as (n0 & n1 & n2 & i0 & i1 & i2 & i3 & i4 & i5 & i6 & i7 & n3 & n4 & n5 & n6 & m6 & -> & MI6 & ST6 & ERR6 & AUX6 & HPR6 & EFA6 & ESO6 & HP6).
      replace (ret_pc (Z_to_bv 64 0x16250)) with (Z_to_bv 64 0x16250) by (symmetry; rpc).
      rewrite (lb_remove_head kp A (n + 2) _ (HND _ _ _ HP5)) in HPR6, HP6.
      pose proof HPR6 as HPR6r. rewrite E96 in HPR6r.
      pose proof (WLD_heap sp LB D d n m0 s0 lo LB' m5 m6 ss3 ss4 PAYR WLD5 HPR6r ltac:(intros b Hb; right; right; exact Hb) ESO6 EFA6) as WLD6.
      assert (ENV5' : lx_env m5 ss3 [(kp, A, n + 2)] LB' (Z_to_bv 64 SP_) tp B lo errv5 canary) by (eapply lx_env_blocks; [exact ENV5| exact HP5]).
      assert (ENV6 : lx_env m6 ss4 [] LB' (Z_to_bv 64 SP_) tp B lo errv5 canary).
      { eapply (lx_env_heap m5 m6 ss3 ss4); [exact ENV5'| exact HPR6| exact HP6| exact MI6| exact ST6| exact ERR6| exact AUX6]. }
      pose proof (agree_of_heap_pres _ _ _ _ HPR6r) as AG6.
      assert (FJ6 : rw_cells usegs m6 SP_ [CB 8 (take 8 junk)]) by (eapply rw_cells_agree; [exact AG6| exact FJ5| intros a Ha; cbn in Ha; left; lia]).
      assert (FU6 : rw_cells usegs m6 (usp + -88) [C8 vu]) by (eapply rw_cells_agree; [exact AG6| exact FU5| intros a Ha; cbn in Ha; left; lia]).
      assert (FC6 : rw_cells usegs m6 (usp + -80) [C8 (Z_to_bv 64 kt)]) by (eapply rw_cells_agree; [exact AG6| exact FC5| intros a Ha; cbn in Ha; left; lia]).
      assert (FH6 : rw_cells usegs m6 (usp + -72) [C8 S7; C8 S6; C8 S5; C8 S4; C8 S3; C8 S2; C8 S1; C8 S0; C8 ra]) by (eapply rw_cells_agree; [exact AG6| exact FH5| intros a Ha; cbn in Ha; left; lia]).
      rewrite E96 in ST6.

      pose proof (munch_refl ([] : list (Z * Z)) m6) as MU. pose proof (wmono_refl usegs m6) as WM.
      clear MU WM.
      eapply (fz_frees m6 ss4 errv5); [exact ENV6| exact WLD6| exact FRM5| exact FJ6| exact FU6| exact FC6| reflexivity| reflexivity| exact FH6].
    Qed.
  End Tail.
End FZ.
End WithCeiling0.
