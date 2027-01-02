(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

(* Modified by Theorem Labs, 2026-12. Use the shared stream postcondition. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit and ubsan_halts_any_exit. *)
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.Contracts.Framework Require Spatial.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.Contracts.Stream Require Private.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.Contracts.Adler Require ShortUbsan.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.ZBridge
  asan_agrees_alloc_forced_only.Lib.Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks
  Malloc_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU Require Import RMalloc_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Malloc.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.Monad
  asan_agrees_alloc_forced_only.Spec.Stdio.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApi ZHarness.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZInst.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZTarget.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.Target
  asan_agrees_alloc_forced_only.Spec.Prog.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Rnd
  asan_agrees_alloc_forced_only.P.Z_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Layout Drv_kit F_fwrite Zlib_iface Zh_kit Z_irep Z_ikit Z_ukit Zg_adler32_iface
  Z_updwin_pure Z_updwin Zg_updwin_pure Zg_updwin_iface Zg_infl_pure Zg_inflate_glue Z_inflate_mem Zg_zlib_iface Zd_iface_infl.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface ZChkAdl AdlerModel InflateState.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import Inflate HarnessSmall
  ZApiInst ZTaintI RefUpdWin1 RefInflateRel RefInflateSafeD RefInflateSafeS2 RefInflateSafeTY RefInflateEqD
  RefInflateEqS RefInflateEqU ZInflDict.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Transparent the_zapi.

Definition ZD_ISD_EPI : Z := 0x21fe4.

Lemma bZ_to_bytes : forall l, Forall (fun c => 0 <= c < 256) l -> bZ (to_bytes l) = l.
Proof.
  induction l as [|c l IH]; intros H; [reflexivity|]. inversion H; subst.
  unfold bZ, to_bytes in *. cbn [map]. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256.
  rewrite Z.mod_small by lia. f_equal. exact (IH ltac:(assumption)).
Qed.

Lemma to_bytes_length : forall l, Z.of_nat (length (to_bytes l)) = zlength l.
Proof. intros l. unfold to_bytes, zlength. rewrite length_map. reflexivity. Qed.

Lemma dictid_eq : forall D dict, 0 < D -> Forall (fun c => 0 <= c < 256) dict ->
  adler32_z_spec 1 D (to_bytes dict) = iadler32_upd iadler32_init dict.
Proof.
  intros D dict HD HR. unfold iadler32_upd, iadler32_init.
  rewrite (adler32_z_spec_any 1 D (to_bytes dict) adler_canon_1) by lia. rewrite bZ_to_bytes by exact HR. reflexivity.
Qed.

Lemma dictid_range : forall dict, 0 <= iadler32_upd iadler32_init dict < 2 ^ 32.
Proof. intros dict. unfold iadler32_upd. destruct (adler32_model_canon iadler32_init dict) as (H & _). exact H. Qed.

Lemma arr_get_of_list_nth0 : forall l i, 0 <= i -> arr_get (arr_of_list l) i = nth (Z.to_nat i) l 0.
Proof.
  intros l i Hi. unfold arr_of_list, parr_of_list. rewrite (arr_get_upd l _ 0 i 0).
  unfold arr_inb. rewrite arr_len_make, arr_get_make. rewrite Z.sub_0_r.
  destruct (Z.ltb_spec i (0 + zlength l)).
  - destruct (Z.leb_spec 0 i); [|lia]. destruct (Z.ltb_spec i (zlength l)); [|lia]. reflexivity.
  - cbn [andb]. rewrite Bool.andb_false_r. symmetry. apply nth_overflow. unfold zlength in *. lia.
Qed.
Lemma arr_slice_of_list_all : forall l, arr_slice (arr_of_list l) 0 (zlength l) = l.
Proof.
  intros l. apply (nth_ext _ _ 0 0).
  - unfold arr_slice. rewrite arr_slice_nat_length. unfold zlength. lia.
  - intros k Hk. unfold arr_slice in *. rewrite arr_slice_nat_length in Hk. rewrite arr_slice_nat_nth by exact Hk.
    rewrite arr_get_of_list_nth0 by lia. f_equal. lia.
Qed.

Lemma updw_core_frame : forall s src e c, let s' := updw_core s src e c in
  is_sane s' = is_sane s /\ is_back s' = is_back s /\ is_was s' = is_was s /\ is_work s' = is_work s
  /\ is_lens s' = is_lens s /\ is_codes s' = is_codes s /\ is_self_blk s' = is_self_blk s /\ arr_len (is_window s') = arr_len (is_window s).
Proof.
  intros s src e c. cbv zeta. unfold updw_core, sA.
  destruct (is_wsize s =? 0); cbn -[Z.add Z.sub Z.mul Z.ltb Z.leb Z.eqb arr_blit arr_len wrap32 shl32];
  repeat (match goal with |- context [if ?cnd then _ else _] => destruct cnd end; cbn -[Z.add Z.sub Z.mul Z.ltb Z.leb Z.eqb arr_blit arr_len wrap32 shl32]);
  rewrite ?arr_len_blit; repeat split; reflexivity.
Qed.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_lia__].

Section ISD.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis HFRAME : RHEAP_frame_stmt.
  Hypothesis HBR : RHEAP_block_range_stmt.
  Hypothesis HND : RHEAP_blocks_nodup_stmt.
  Hypothesis HBD : RHEAP_blocks_disjoint_stmt.
  Hypothesis ADLER32 : adler32_stmt.
  Hypothesis UPDW_HAVE : updwin_have_stmt.
  Hypothesis UPDW_BLOCK : updwin_ret_block_stmt.

  Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem).
  Variables (st : PState) (LB : list block) (S D : Z) (dict : list Z) (x : istream).
  Variables (w : option bptr) (Aw : Z) (sp_ : bptr) (As : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte) (lo B : Z) (errv canary : word).
  Variables (s_a : inflate_state) (Awl : Z).

  Notation usp := (bv_unsigned sp).
  Notation len := (zlength dict).
  Notation OW := (iblk_list w Awl sp_ As).
  Notation L := (U.Z_irep.mkIL S As Awl ni no).

  Hypothesis ENV : lx_env m st OW LB sp tp B lo errv canary.
  Hypothesis IND : exists b, In b LB /\ blk_addr b <= D /\ D + len <= blk_addr b + blk_size b.
  Hypothesis DBY : bytes_at usegs m D (to_bytes dict).
  Hypothesis DRNG : Forall (fun c => 0 <= c < 256) dict.
  Hypothesis DLEN : len < 2 ^ 31.
  Hypothesis D0 : 0 < D.
  Hypothesis SIF : strm_in_frame sp S B.
  Hypothesis LOSP : lo <= usp - Z_ISETDICT_STACK.
  Hypothesis HWA : w <> None -> Awl = Aw.
  Hypothesis HWb : w = None <-> is_window_blk s_a = None.
  Hypothesis HZQ : izq m L (iz_z x).
  Hypothesis HIST : IST m L s_a.
  Hypothesis HIREL : IREL s_a x.
  Hypothesis HATY : ATY s_a.
  Hypothesis HPQ : PATIq s_a.
  Hypothesis PUB : rw_cells usegs m S (zs_pub ni ai ti no ao to p1 p2).
  Hypothesis CHKc : isd_chk x.

  Lemma isd_blocks :
    blk_ok As 7176 /\ As + 7176 <= lo
    /\ (forall b, In b LB -> apart As 7176 (blk_addr b) (blk_size b))
    /\ (w <> None -> blk_ok Awl 32768 /\ Awl + 32768 <= lo /\ apart As 7176 Awl 32768 /\ (forall b, In b LB -> apart Awl 32768 (blk_addr b) (blk_size b)))
    /\ (forall b, In b LB -> 0 < blk_addr b /\ 0 <= blk_size b /\ blk_addr b + blk_size b <= lo).
  Proof using HWb HWA ENV s_a canary errv B sp_ Aw st m tp sp HBD HND HBR RN__ CE__.
    pose proof ENV as E0. unfold lx_env in E0. destruct E0 as (HP & _ & _ & _ & _ & _ & _ & _ & _ & LOC & _).
    pose proof alloc_ceiling_range as CR.
    assert (RB : forall b, In b (OW ++ LB) -> rblock_range (blk_addr b) (blk_size b)) by (intros b Hb; exact (HBR _ _ _ b HP Hb)).
    assert (INS : In (sp_, As, 7176) OW) by (unfold iblk_list; apply in_or_app; right; left; reflexivity).
    pose proof (RB _ (in_or_app _ _ _ (or_introl INS))) as (R1 & R2 & R3 & R4 & R5). cbn [blk_addr blk_size fst snd] in *.
    split; [unfold blk_ok; repeat split; try assumption; lia|]. split; [lia|].
    split. { intros b Hb. pose proof (heap_sep _ _ _ _ _ b HND HBD HP INS Hb) as X. cbn [blk_addr blk_size fst snd] in X. unfold apart. lia. }
    split.
    { intros NE. destruct w as [wp|] eqn:EW; [|exfalso; apply NE; reflexivity].
      assert (INW : In (wp, Awl, 32768) (iblk_list (Some wp) Awl sp_ As)) by (unfold iblk_list; apply in_or_app; left; left; reflexivity).
      pose proof (RB _ (in_or_app _ _ _ (or_introl INW))) as (Q1 & Q2 & Q3 & Q4 & Q5). cbn [blk_addr blk_size fst snd] in *.
      split; [unfold blk_ok; repeat split; try assumption; lia|]. split; [lia|]. split.
      - pose proof (HND _ _ _ HP) as NDl. pose proof (HBD _ _ _ (sp_, As, 7176) (wp, Awl, 32768) HP (in_or_app _ _ _ (or_introl INS)) (in_or_app _ _ _ (or_introl INW))) as X.
        cbn [blk_id blk_addr blk_size fst snd] in X. unfold apart. apply X. intros E. subst wp.
        unfold iblk_list in NDl. cbn [app map blk_id fst] in NDl. inversion NDl as [|? ? NI _]; subst. apply NI. left. reflexivity.
      - intros b Hb. pose proof (heap_sep _ _ _ _ _ b HND HBD HP INW Hb) as X. cbn [blk_addr blk_size fst snd] in X. unfold apart. lia. }
    intros b Hb. pose proof (RB _ (in_or_app _ _ _ (or_intror Hb))) as (Q1 & Q2 & Q3 & Q4 & Q5). lia.
  Qed.

  Lemma isd_dfacts : D + len <= lo /\ apart As 7176 D len /\ (w <> None -> apart Awl 32768 D len) /\ 0 <= len /\ D + len < 2 ^ 63.
  Proof using HWb HWA LOSP IND ENV s_a canary errv B sp_ Aw LB st m tp sp HBD HND HBR RN__ CE__.
    destruct isd_blocks as (BS & BSlo & SEPS & BW & BLB). destruct IND as (bd & Hbd & E1 & E2).
    pose proof (BLB _ Hbd) as RB. pose proof (SEPS _ Hbd) as SB. pose proof (ZIface.zlength_nonneg dict) as L0.
    pose proof ENV as E0. unfold lx_env in E0. destruct E0 as (_ & _ & _ & _ & _ & _ & SPB & B63 & _).
    split; [lia|]. split; [unfold apart in *; lia|]. split; [| split; [lia| unfold Z_ISETDICT_STACK, RMALLOC_STACK in LOSP; lia]].
    intros NE. destruct (BW NE) as (_ & _ & _ & Q). pose proof (Q _ Hbd) as QB. unfold apart in *. lia.
  Qed.

  Lemma isd_sfacts :
    inflateStateCheck s_a = false /\ 16180 <= is_mode s_a <= 16211 /\ is_wrap s_a = 5 /\ is_wbits s_a = 15
    /\ (is_wsize s_a <> 0 -> is_wsize s_a = 32768) /\ 0 <= uw_wnext0 s_a < 32768 /\ 0 <= uw_whave0 s_a <= 32768
    /\ (is_window_blk s_a <> None -> arr_len (is_window s_a) = 32768)
    /\ (forall i, 0 <= i < arr_len (is_window s_a) -> 0 <= arr_get (is_window s_a) i < 256)
    /\ INV s_a.
  Proof using HPQ HIREL x.
    destruct HIREL as (HQ & HU & I1 & I2). pose proof (INV_check _ I1) as CK.
    destruct HPQ as (Pw & Pwb & Phd & Pfl & Pgz & Plast & Phv & Pwin & Pbk).
    pose proof I1 as (HCORE & _ & HMF). pose proof (MF_mode_range _ _ _ _ HMF) as RM. unfold HEAD, MEM in RM.
    destruct HCORE as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & _).
    split; [exact CK|]. split; [lia|]. split; [exact Pw|]. split; [exact Pwb|].
    assert (W32 : is_wsize s_a <> 0 -> is_wsize s_a = 32768) by (intros NE; rewrite (C3 NE), Pwb; reflexivity).
    split; [exact W32|].
    unfold uw_wnext0, uw_whave0.
    destruct (Z.eqb_spec (is_wsize s_a) 0) as [E|NE].
    - split; [lia|]. split; [lia|]. split; [intros NB; destruct (C2 NB) as [E2 _]; rewrite E2, Pwb; reflexivity|]. split; [exact Pwin| exact I1].
    - pose proof (W32 NE) as E3. pose proof (C7 NE). split; [lia|]. split; [lia|].
      split; [intros NB; destruct (C2 NB) as [E2 _]; rewrite E2, Pwb; reflexivity|]. split; [exact Pwin| exact I1].
  Qed.

  Lemma isd_chk_a : is_mode s_a = DICT -> 0 <= is_check s_a < 2 ^ 32.
  Proof using CHKc HIREL x.
    intros ED. destruct HIREL as (HQ & HU & I1 & I2). destruct HQ as (HE & HC & _). cbv zeta in HC.
    destruct HE as (Em & _ & _ & _ & Ef & _).
    destruct HU as (_ & _ & HF). unfold HEAD, BAD, MEM, DICT in *.
    assert (F0 : is_flags s_a = 0) by (destruct HF as [Fq|(Fq & [M|[M|M]])]; [exact Fq| lia| lia| lia]).
    rewrite <- (HC F0). apply CHKc. unfold isd_chk. rewrite Em. exact ED.
  Qed.

  Definition isd_fin (rc : Z) (s' : inflate_state) : inflate_state := if rc =? 0 then iset_havedict s' 1 else iset_mode s' MEM.
  Definition isd_rcw (rc : Z) : word := if rc =? 0 then wz 0 else wz (-4).

  Definition ISD_RET (L' : ilay) (s'' : inflate_state) (a0v : word) (W : list (Z * Z)) (m2 : mem) : machine_state -> Prop :=
    fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0v a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom usegs)
      /\ munch W m2 m' /\ wmono usegs m2 m' /\ mem_inv usegs m'
      /\ stk usegs m' lo usp /\ isA m' L' s'' /\ iwin m' L' s''.

  Lemma isd_tail : forall (L' : ilay) (s' : inflate_state) (rc : Z) (m2 : mem) (jk : list byte)
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    (rc = 0 \/ rc = 1) -> il_As L' = As ->
    rw_cells usegs m2 (usp + -48) [CB 8 jk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    stk usegs m2 lo (usp + -48) -> isA m2 L' s' -> mem_inv usegs m2 ->
    16180 <= is_mode s' <= 16211 -> (is_havedict s' = 0 \/ is_havedict s' = 1) ->
    iwin m2 L' s' -> (is_window_blk s' <> None -> arr_len (is_window s') = 32768 /\ 0 < il_Aw L' /\ il_Aw L' + 32768 <= lo /\ apart As 7176 (il_Aw L') 32768) ->
    evt usegs (ISD_RET L' (isd_fin rc s') (isd_rcw rc) [(lo, usp); (As, As + 168)] m2)
      (MS (mkR (wz ZD_ISD_RA_UPDW) (wz (usp + -48)) gp tp t0 t1 t2 (wz D) (wz len) (wz rc) a1 a2 a3 a4 a5 a6 a7 (wz As) (wz S) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ZD_ISD_RA_UPDW) fc None m2 (seg_rom usegs)).
  Proof using HWb HWA LOSP SIF ENV Awl s_a canary errv B sp_ Aw w LB st m HBD HND HBR RN__ CE__.
    intros L' s' rc m2 jk t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 RC EAs FR STK GA MI RM RH GW SEPW.
    destruct isd_blocks as ((BS1 & BS2 & BS3 & BS4) & BSlo & _). destruct SIF as (SF1 & SF2 & SF3). unfold ZS_SIZEOF in SF2.
    pose proof ENV as E0. unfold lx_env in E0. destruct E0 as (_ & _ & _ & _ & _ & _ & SPB & B63 & _).
    unfold Z_ISETDICT_STACK, RMALLOC_STACK in LOSP.
    pose proof (munch_refl [(lo, usp); (As, As + 168)] m2) as MU. pose proof (wmono_refl usegs m2) as WM.

    assert (GWK : forall m', munch [(lo, usp); (As, As + 168)] m2 m' -> wmono usegs m2 m' -> iwin m' L' (isd_fin rc s')).
    { intros m' MU' WM'. assert (EWF : iwin m' L' (isd_fin rc s') = iwin m' L' s') by (unfold isd_fin; destruct (rc =? 0); reflexivity). rewrite EWF.
      apply (iwin_munch m2 m' L' s' _ GW MU' WM'). intros NE. destruct (SEPW NE) as (WL & Q0 & Q1 & Q2). unfold apart in Q2. cbn [disjoint_from]. repeat split; lia. }
    clear GW. open_isA GA. rewrite EAs in GA.
    unfold ZD_ISD_RA_UPDW. zs.
    destruct RC as [-> | ->].
    - br_true. do 3 zs. do 7 zs. release_frame FR STK (bv_unsigned sp).
      apply evt_done. unfold ISD_RET. do 15 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
      split; [| exact (GWK _ MU WM)]. unfold isd_fin, isA, isA_cells. cbn [Z.eqb]. rewrite EAs. inorm. close_cells GA.
    - br_false. do 5 zs. do 7 zs. release_frame FR STK (bv_unsigned sp).
      apply evt_done. unfold ISD_RET. do 15 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
      split; [| exact (GWK _ MU WM)]. unfold isd_fin, isA, isA_cells. cbn [Z.eqb]. rewrite EAs. inorm. close_cells GA.
  Qed.

  Definition ISD_RET0 (a0v : word) : machine_state -> Prop :=
    fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0v a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom usegs)
      /\ munch [(lo, usp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m' /\ stk usegs m' lo usp.

  Definition ISD_UPDW : machine_state -> Prop :=
    fun ms' => exists t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m1 jk,
      ms' = MS (mkR (wz ZD_ISD_RA_UPDW) (wz (usp + -48)) gp tp t0 t1 t2 (wz D) (wz len) (wz S) (wz (D + len)) (wz len) a3 a4 a5 a6 a7
                    (wz As) (wz S) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (wz Z_UPDATEWINDOW) fc None m1 (seg_rom usegs)
      /\ rw_cells usegs m1 (usp + -48) [CB 8 jk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
      /\ stk usegs m1 lo (usp + -48)
      /\ munch [(lo, usp)] m m1 /\ wmono usegs m m1 /\ mem_inv usegs m1.

  Definition isd_erc : word := if is_mode s_a =? DICT then wz (-3) else wz (-2).

  Lemma isd_pre : forall (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    evt usegs (fun ms' => if isd_reach s_a dict then ISD_UPDW ms' else ISD_RET0 isd_erc ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (wz D) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ZD_ISETDICT) fc None m (seg_rom usegs)).
  Proof using CHKc PUB HPQ HIREL HIST HZQ HWb HWA LOSP SIF D0 DLEN DRNG DBY IND ENV Awl canary errv B p2 p1 to ao no ti ai ni sp_ Aw w x LB st ADLER32 HBD HND HBR RN__ CE__.
    intros.
    destruct isd_blocks as ((BS1 & BS2 & BS3 & BS4) & BSlo & _). destruct isd_dfacts as (DLO & DSA & DSW & L0 & D63).
    destruct isd_sfacts as (CK & RM & WR & _).
    destruct SIF as (SF1 & SF2 & SF3). unfold ZS_SIZEOF in SF2.
    pose proof ENV as E0. unfold lx_env in E0. destruct E0 as (_ & _ & _ & _ & _ & _ & SPB & B63 & STK & LOC & LOG & _ & _ & MI).
    unfold Z_ISETDICT_STACK, RMALLOC_STACK in LOSP. unfold GLOBALS_TOP in LOG.
    pose proof (munch_refl [(lo, usp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
    pose proof (to_bytes_length dict) as LDB.
    assert (E48 : bv_unsigned (wz (usp + -48)) = usp + -48) by (apply unsigned_lit; lia).
    pose proof HIST as ST. open_IST ST. open_isA GA. cbn [il_S il_As il_Aw il_NI il_NO] in GA.
    pose proof HZQ as ZQ. destruct ZQ as (zdt & zp3 & zresv & ZQ). unfold izs_priv_cells, Z_ZCALLOC, Z_ZCFREE in ZQ. cbn [il_S il_As] in ZQ.
    clear GT Gl Gw Gc Gwin.
    unfold ZD_ISETDICT. carve_frame 48%nat STK.

    do 9 zs. br_false. zs. al8 S. gF.

    do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. zs. al8 As. gF. do 2 zs. br_true.

    zs. br_false.
    do 5 zs. rewrite (swrap32_sub (is_mode s_a) 16212) by lia. zs.
    replace (bv_ltu (wz (is_mode s_a - 16212)) (wz (-32))) with false by (unfold bv_ltu; rewrite !unsigned_lit_wrap; symmetry; apply Z.ltb_ge; lia); cbv iota.

    do 2 zs. br_false. do 3 zs.
    unfold isd_reach, isd_erc. rewrite CK, WR. cbn [negb andb Z.eqb].
    br_cases K.
    1:{
        replace (is_mode s_a =? DICT) with false by (symmetry; apply Z.eqb_neq; unfold DICT; lia). cbn [negb andb].
        do 7 zs. release_frame FR STK (bv_unsigned sp).
        apply evt_done. unfold ISD_RET0. do 15 eexists.
        split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STK]. }
    replace (is_mode s_a =? DICT) with true by (symmetry; apply Z.eqb_eq; unfold DICT; lia). cbn [negb andb].

    do 8 zs. call (ShortUbsan.adler32_null_spec lo 0 0); [lia| lia| lia| assumption| rewrite E48; exact STK| rewrite E48; unfold ShortUbsan.ADLER32_FRAME; lia|].
    rename POST into STK. rewrite E48 in STK.

    do 3 zs. rewrite <- LDB.
    call (ADLER32 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 1 D lo (to_bytes dict));
      [lia| lia| lia| lia| exact DBY| assumption| rewrite E48; exact STK| rewrite E48; lia| rewrite E48; lia| left; lia|].
    rewrite !LDB. rewrite (dictid_eq D dict D0 DRNG). rename POST into STK. rewrite E48 in STK.
    pose proof (dictid_range dict) as RDI. pose proof (isd_chk_a ltac:(unfold DICT; lia)) as RCK.

    do 5 zs. br_cases K2.
    -
      replace (iadler32_upd iadler32_init dict =? is_check s_a) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb andb].
      do 2 zs. do 7 zs. release_frame FR STK (bv_unsigned sp).
      apply evt_done. unfold ISD_RET0. do 15 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STK].
    - replace (iadler32_upd iadler32_init dict =? is_check s_a) with true by (symmetry; apply Z.eqb_eq; lia). cbn [negb andb].

      do 3 zs. replace (Z.land len 4294967295) with len by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
      try replace (len + D) with (D + len) by lia.

      gF. gF.

      do 3 zs. apply evt_done. unfold ISD_UPDW. do 14 eexists.
      split; [reflexivity|]. split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| assumption].
  Qed.

  Lemma isd_relay : forall m1, munch [(lo, usp)] m m1 -> wmono usegs m m1 ->
    IST m1 L s_a /\ izq m1 L (iz_z x) /\ rw_cells usegs m1 S (zs_pub ni ai ti no ao to p1 p2) /\ bytes_at usegs m1 D (to_bytes dict).
  Proof using PUB HIST HZQ HWb HWA LOSP SIF D0 DBY IND ENV canary errv B sp_ Aw w LB st tp HBD HND HBR RN__ CE__.
    intros m1 MU WM.
    destruct isd_blocks as ((BS1 & BS2 & BS3 & BS4) & BSlo & SEPS & BW & BLB). destruct isd_dfacts as (DLO & DSA & DSW & L0 & D63).
    destruct SIF as (SF1 & SF2 & SF3). unfold ZS_SIZEOF in SF2.
    pose proof ENV as E0. unfold lx_env in E0. destruct E0 as (_ & _ & _ & _ & _ & _ & SPB & B63 & _ & LOC & _).
    unfold Z_ISETDICT_STACK, RMALLOC_STACK in LOSP.
    pose proof (to_bytes_length dict) as LDB.
    assert (AG : forall A n, 0 <= A -> A + n <= 2^64 -> (A + n <= lo \/ usp <= A) -> agree_on A (A + n) m m1).
    { intros A n H1 H2 H3. apply (agree_on_of_munch [(lo, usp)]); [exact MU| exact WM| exact H1| exact H2|]. cbn [disjoint_from]. split; [lia| exact I]. }
    split.
    - apply (IST_agree m m1 L s_a HIST). split; cbn [il_As il_Aw].
      + apply AG; lia.
      + intros NE. assert (NW : w <> None) by (intros Ew; apply NE; apply (proj1 HWb); exact Ew).
        destruct (BW NW) as ((Q1 & _ & Q3 & _) & Q2 & _). apply AG; lia.
    - split. { eapply izq_agree; [exact HZQ|]. cbn [il_S]. apply (AG (S + 48) 64); lia. }
      split. { eapply U.Z_dview.rw_cells_agree; [exact PUB|]. cbn [cells_size csize zs_pub Nat.add]. apply AG; lia. }
      eapply bytes_at_agree; [exact DBY|]. rewrite LDB. apply AG; lia.
  Qed.

  Lemma isd_sprops : forall sx, is_wbits sx = 15 -> (is_wsize sx <> 0 -> is_wsize sx = 32768) -> 0 <= uw_wnext0 sx < 32768 -> 0 <= uw_whave0 sx <= 32768 ->
    (forall i, 0 <= i < arr_len (is_window sx) -> 0 <= arr_get (is_window sx) i < 256) ->
    is_mode sx = is_mode s_a -> is_havedict sx = is_havedict s_a -> is_wrap sx = is_wrap s_a -> is_head sx = is_head s_a -> is_flags sx = is_flags s_a ->
    let s' := updw_core sx (arr_of_list dict) len len in
    16180 <= is_mode s' <= 16211 /\ (is_havedict s' = 0 \/ is_havedict s' = 1)
    /\ is_wrap s' = 5 /\ is_wbits s' = 15 /\ is_head s' = 0 /\ is_flags s' = is_flags s_a /\ is_mode s' = is_mode s_a
    /\ (forall i, 0 <= i < arr_len (is_window s') -> 0 <= arr_get (is_window s') i < 256)
    /\ is_window_blk s' = is_window_blk sx.
  Proof using HPQ HIREL DLEN DRNG x.
    intros sx Hwb Hws Hwn Hwh HW Em Eh Ewr Ehd Efl. cbv zeta.
    destruct isd_sfacts as (CK & RM & WR & WB & _). destruct HPQ as (Pw & Pwb & Phd & Pfl & Pgz & Plast & Phv & Pwin & Pbk).
    destruct (updw_core_facts sx (arr_of_list dict) len len Hwb Hws Hwn Hwh ltac:(pose proof (ZIface.zlength_nonneg dict); lia) HW
                ltac:(intros j Hj; rewrite arr_get_of_list_nth0 by lia; apply (proj1 (Forall_nth _ _) DRNG); unfold zlength in Hj; lia))
      as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9).
    rewrite G1, G2, G3, G4, G5, G7, G9, Em, Eh, Ewr, Ehd, Efl. repeat split; try lia; try assumption; apply G8; assumption.
  Qed.

  Lemma isd_have : forall (m1 : mem) (jk : list byte) (b : ZProg.blk) (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    is_window_blk s_a = Some b ->
    rw_cells usegs m1 (usp + -48) [CB 8 jk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    stk usegs m1 lo (usp + -48) -> munch [(lo, usp)] m m1 -> wmono usegs m m1 -> mem_inv usegs m1 ->
    evt usegs (ISD_RET L (isd_fin 0 (updw_core s_a (arr_of_list dict) len len)) (wz 0) [(lo, usp); (As, As + 168); (Awl, Awl + 32768)] m)
      (MS (mkR (wz ZD_ISD_RA_UPDW) (wz (usp + -48)) gp tp t0 t1 t2 (wz D) (wz len) (wz S) (wz (D + len)) (wz len) a3 a4 a5 a6 a7
               (wz As) (wz S) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_UPDATEWINDOW) fc None m1 (seg_rom usegs)).
  Proof using PUB HPQ HIREL HIST HZQ HWb HWA LOSP SIF D0 DLEN DRNG DBY IND ENV canary errv B p2 p1 to ao ti ai sp_ Aw w x LB st UPDW_HAVE HBD HND HBR RN__ CE__.
    intros m1 jk b t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 HB FR STK MU1 WM1 MI1.
    destruct isd_blocks as ((BS1 & BS2 & BS3 & BS4) & BSlo & SEPS & BW & BLB). destruct isd_dfacts as (DLO & DSA & DSW & L0 & D63).
    destruct isd_sfacts as (CK & RM & WR & WB & WS & WN & WH & WL & WBY & I1).
    destruct SIF as (SF1 & SF2 & SF3). unfold ZS_SIZEOF in SF2.
    pose proof ENV as E0. unfold lx_env in E0. destruct E0 as (_ & _ & _ & _ & _ & _ & SPB & B63 & _ & LOC & LOG & _).
    unfold Z_ISETDICT_STACK, RMALLOC_STACK in LOSP. unfold GLOBALS_TOP in LOG.
    assert (NW : w <> None) by (intros Ew; pose proof (proj1 HWb Ew) as X; rewrite HB in X; discriminate X).
    destruct (BW NW) as ((BW1 & BW2 & BW3 & BW4) & BWlo & BWS & _). pose proof (DSW NW) as DSWa. unfold apart in DSA, DSWa, BWS.
    pose proof (to_bytes_length dict) as LDB.
    assert (E48 : bv_unsigned (wz (usp + -48)) = usp + -48) by (apply unsigned_lit; lia).

    destruct (isd_relay m1 MU1 WM1) as (ST1 & ZQ1 & PB1 & DB1).
    pose proof (munch_weaken [(lo, usp)] [(lo, usp); (il_As L, il_As L + 168); (il_Aw L, il_Aw L + 32768)] m m1 ltac:(intros xx Hx; clear -Hx; cbn [outside il_As il_Aw] in *; tauto) MU1) as MU.
    pose proof WM1 as WM. clear MU1.
    pose proof ST1 as ST. open_IST ST. cbn [il_S il_As il_Aw il_NI il_NO] in GA, Gwin. pose proof (ist_lay _ _ _ ST1) as [_ HLW].
    assert (ZS1 : izs m1 L (mkIC (arr_of_list []) 0 ai (arr_make 0 0) 0 ao ti to (zs_adler (iz_z x)) 0 (zs_msg (iz_z x)))).
    { apply (izs_of_pub m1 L _ (iz_z x) p1 p2); [| exact ZQ1| reflexivity| reflexivity]. cbn [il_S il_NI il_NO ic_next_in ic_avail_in ic_total_in ic_next_out ic_avail_out ic_total_out].
      rewrite !Z.add_0_r. exact PB1. }
    assert (SRC : bytes_at usegs m1 (D + len - len) (map (Z_to_bv 8) (arr_slice (arr_of_list dict) (len - len) len))).
    { replace (D + len - len) with D by lia. replace (len - len) with 0 by lia. rewrite arr_slice_of_list_all. exact DB1. }
    specialize (WL ltac:(rewrite HB; discriminate)).
    assert (EAs : il_As L = As) by reflexivity. assert (EAw : il_Aw L = Awl) by reflexivity. assert (ES : il_S L = S) by reflexivity.
    call (UPDW_HAVE L s_a _ (arr_of_list dict) len len (D + len) lo b);
      [ rewrite E48; exact STK | exact ZS1 | exact GA | exact HB | exact Gwin | exact WL | exact SRC | exact WB | lia | exact WS | exact WN | exact WH
      | rewrite E48; lia | lia | rewrite E48; cbn [il_S]; lia | cbn [il_S]; lia
      | cbn [il_As]; lia | cbn [il_As]; lia | cbn [il_Aw]; lia | cbn [il_Aw]; lia | cbn [il_As il_Aw]; exact BWS || (unfold apart; lia)
      | lia | lia | cbn [il_Aw]; lia | cbn [il_As]; lia | exact MI1 | cbn [il_S]; exact SF3 | cbn [il_As]; exact BS2 | ].
    rename PC into STK2. rename PC0 into GA2. rewrite E48 in STK2.
    destruct (isd_sprops s_a WB WS WN WH WBY eq_refl eq_refl eq_refl eq_refl eq_refl) as (Q1 & Q2 & _).
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      eapply evt_mono; [eapply (isd_tail L _ 0 mx); [left; reflexivity| reflexivity| eassumption| exact STK2| exact GA2| assumption| exact Q1| exact Q2| exact POST
        | intros _; cbn [il_Aw]; split; [pose proof (updw_core_frame s_a (arr_of_list dict) len len) as (_ & _ & _ & _ & _ & _ & _ & EL); cbv zeta in EL; rewrite EL; exact WL| split; [lia| split; [lia| unfold apart; lia]]]]|]
    end.
    intros ms' (u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & m' & -> & MU' & WM' & MI' & STK' & GA' & GW').
    unfold ISD_RET. do 15 eexists. split; [unfold isd_rcw; cbn [Z.eqb]; reflexivity|].
    cbn [il_As il_Aw] in MU.
    split; [eapply munch_trans; [exact MU|]; eapply munch_weaken; [| exact MU']; intros xx Hx; clear -Hx; cbn [outside] in *; tauto|].
    split; [eapply wmono_trans; [exact WM| exact WM']|]. split; [exact MI'|]. split; [exact STK'|]. split; [exact GA'| exact GW'].
  Qed.

  Definition ISD_ATM : machine_state -> Prop :=
    fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m2 jk fj,
      ms' = MS (mkR (wz PC_UW_RET) (wz (usp + -112)) gp tp t0 t1 t2 (wz (D + len)) (wz len) (wz 32768) a1 a2 a3 a4 a5 a6 a7
                    (wz 1) (wz As) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (wz PC_MALLOC) fc None m2 (seg_rom usegs)
      /\ rw_cells usegs m2 (usp + -112) [CB 8 fj; C8 s5; C8 s4; C8 (wz S); C8 (wz As); C8 (wz len); C8 (wz D); C8 (wz ZD_ISD_RA_UPDW)]
      /\ rw_cells usegs m2 (usp + -48) [CB 8 jk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
      /\ stk usegs m2 lo (usp + -112)
      /\ munch [(lo, usp)] m m2 /\ wmono usegs m m2 /\ mem_inv usegs m2.

  Lemma isd_tomalloc : forall (m1 : mem) (jk : list byte) (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    is_window_blk s_a = None ->
    rw_cells usegs m1 (usp + -48) [CB 8 jk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    stk usegs m1 lo (usp + -48) -> munch [(lo, usp)] m m1 -> wmono usegs m m1 -> mem_inv usegs m1 ->
    evt usegs ISD_ATM
      (MS (mkR (wz ZD_ISD_RA_UPDW) (wz (usp + -48)) gp tp t0 t1 t2 (wz D) (wz len) (wz S) (wz (D + len)) (wz len) a3 a4 a5 a6 a7
               (wz As) (wz S) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_UPDATEWINDOW) fc None m1 (seg_rom usegs)).
  Proof using PUB HPQ HIREL HIST HZQ HWb HWA LOSP SIF D0 DBY IND ENV Awl canary errv B p2 p1 to ao no ti ai ni sp_ Aw w x LB st HBD HND HBR RN__ CE__.
    intros m1 jk t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 HB FR STK MU1 WM1 MI1.
    destruct isd_blocks as ((BS1 & BS2 & BS3 & BS4) & BSlo & SEPS & BW & BLB). destruct isd_dfacts as (DLO & DSA & DSW & L0 & D63).
    destruct isd_sfacts as (CK & RM & WR & WB & _).
    destruct SIF as (SF1 & SF2 & SF3). unfold ZS_SIZEOF in SF2.
    pose proof ENV as E0. unfold lx_env in E0. destruct E0 as (_ & _ & _ & _ & _ & _ & SPB & B63 & _ & LOC & LOG & _).
    unfold Z_ISETDICT_STACK, RMALLOC_STACK in LOSP. unfold GLOBALS_TOP in LOG.
    assert (E48 : bv_unsigned (wz (usp + -48)) = usp + -48) by (apply unsigned_lit; lia).
    destruct (isd_relay m1 MU1 WM1) as (ST1 & ZQ1 & PB1 & DB1).
    pose proof ST1 as ST. open_IST ST. cbn [il_S il_As il_Aw il_NI il_NO] in GA.
    assert (ZS1 : izs m1 L (mkIC (arr_of_list []) 0 ai (arr_make 0 0) 0 ao ti to (zs_adler (iz_z x)) 0 (zs_msg (iz_z x)))).
    { apply (izs_of_pub m1 L _ (iz_z x) p1 p2); [| exact ZQ1| reflexivity| reflexivity]. cbn [il_S il_NI il_NO ic_next_in ic_avail_in ic_total_in ic_next_out ic_avail_out ic_total_out].
      rewrite !Z.add_0_r. exact PB1. }
    eapply evt_mono.
    { eapply (updwin_to_malloc L s_a _ len (D + len) lo); cbn [il_S il_As];
        [ rewrite E48; exact STK | exact ZS1 | exact GA | exact HB | exact WB | rewrite E48; lia | lia | rewrite E48; lia | lia | lia | lia | exact MI1
        | cbn [il_S]; exact SF3 | cbn [il_As]; exact BS2 ]. }
    intros ms' (u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & m2 & fj & -> & FR2 & STK2 & MU2 & WM2 & MI2).
    rewrite E48 in FR2, STK2, MU2 |- *. cbn [il_As] in FR2 |- *. replace (usp + -48 + -64) with (usp + -112) in FR2, STK2 |- * by lia.
    unfold ISD_ATM. do 17 eexists. split; [reflexivity|]. split; [exact FR2|].
    split. { eapply U.Z_dview.rw_cells_agree; [exact FR|]. apply (agree_on_of_munch [(lo, usp + -48)]); [exact MU2| exact WM2| lia| cbn [cells_size csize Nat.add]; lia|].
             cbn [disjoint_from cells_size csize Nat.add]. split; [lia| exact I]. }
    split; [exact STK2|].
    split. { eapply munch_trans; [exact MU1|]. eapply munch_weaken; [| exact MU2]. intros xx Hx; clear -Hx LOSP; cbn [outside] in *; destruct Hx as [Hx _]; split; [lia| exact I]. }
    split; [eapply wmono_trans; [exact WM1| exact WM2]| exact MI2].
  Qed.

  Lemma isd_wants_eq : isd_wants x dict w = isd_reach s_a dict && match is_window_blk s_a with None => true | Some _ => false end.
  Proof using HIREL HWb HWA ENV Awl canary errv B lo As sp_ Aw LB st m tp sp RN__ CE__.
    unfold isd_wants, zi_setdict_asks.
    destruct (IREL_zi_setdict s_a x dict g0 true HIREL) as (_ & E2 & _). rewrite <- E2. rewrite isetdict_p_pure.
    assert (EWB : match w with None => true | Some _ => false end = match is_window_blk s_a with None => true | Some _ => false end).
    { pose proof HWb as HWb'. destruct w as [wp|]; destruct (is_window_blk s_a) as [b|]; try reflexivity; exfalso.
      - pose proof (proj2 HWb' eq_refl) as X. discriminate X.
      - pose proof (proj1 HWb' eq_refl) as X. discriminate X. }
    unfold isd_pure, isd_asked. rewrite EWB. destruct (isd_reach s_a dict); cbn [andb]; [|reflexivity].
    destruct (uw_pure _ _ _ _ _); cbn [snd]; destruct (is_window_blk s_a); reflexivity.
  Qed.

  Lemma isd_model : forall gw ok,
    let r_a := isd_pure (wans_g gw ok) s_a (iz_z x) dict in
    snd (zi_setdict x dict ok) = zr_rc (snd (fst r_a)) /\ IREL (fst (fst r_a)) (fst (zi_setdict x dict ok)) /\ iz_z (fst (zi_setdict x dict ok)) = iz_z x.
  Proof using HIREL.
    intros gw ok. cbv zeta. destruct (IREL_zi_setdict s_a x dict gw ok HIREL) as (E1 & _ & E3). rewrite isetdict_p_pure in E1, E3.
    split; [symmetry; exact E1|]. split; [exact E3|].
    unfold zi_setdict. destruct (isetdict_p (wans ok) (iz_s x) (iz_z x) dict) as [[sc zr] b] eqn:EP. cbn [fst snd iz_z].
    pose proof (isetdict_p_strm (wans ok) (iz_s x) (iz_z x) dict) as ES. rewrite EP in ES. exact ES.
  Qed.

  Definition WCLS (W : list (Z * Z)) (A' : Z) : Prop :=
    W = [(lo, usp)] \/ W = [(lo, usp); (As, As + 168)]
    \/ (W = [(lo, usp); (As, As + 168); (A', A' + 32768)] /\ blk_ok A' 32768 /\ A' + 32768 <= lo /\ apart As 7176 A' 32768
        /\ (forall b, In b LB -> apart A' 32768 (blk_addr b) (blk_size b))).

  Lemma isd_pres : forall W A' mb m', munch W mb m' -> wmono usegs mb m' -> WCLS W A' -> lx_pres LB usp [] mb m'.
  Proof using HWb HWA LOSP ENV Awl s_a canary errv B sp_ Aw w st m tp HBD HND HBR RN__ CE__.
    intros W A' mb m' MU WM HW a Ra (NX & HC).
    destruct isd_blocks as ((BS1 & _ & _ & BS4) & BSlo & SEPS & BW & BLB). unfold Z_ISETDICT_STACK, RMALLOC_STACK in LOSP.
    assert (OUTW : outside W a).
    { assert (CL : usp <= a \/ (exists b, In b LB /\ blk_addr b <= a < blk_addr b + blk_size b) \/ 0x2c000 <= a < 0x5f000).
      { destruct HC as [H|[H|[H _]]]; [left; exact H| right; left; exact H| right; right; exact H]. }
      assert (OS : a < As \/ As + 7176 <= a).
      { destruct CL as [H|[(b & Hb & Hr)|H]]; [lia| pose proof (SEPS _ Hb) as Q; unfold apart in Q; lia| lia]. }
      assert (OL : a < lo \/ usp <= a).
      { destruct CL as [H|[(b & Hb & Hr)|H]]; [lia| pose proof (BLB _ Hb); lia| pose proof ENV as E0; unfold lx_env in E0; destruct E0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LOG & _); unfold GLOBALS_TOP in LOG; lia]. }
      destruct HW as [-> |[-> |(-> & (Q1 & _ & _ & Q4) & Q2 & _ & Q5)]]; cbn [outside].
      - repeat split; lia.
      - repeat split; lia.
      - assert (OWn : a < A' \/ A' + 32768 <= a).
        { destruct CL as [H|[(b & Hb & Hr)|H]]; [lia| pose proof (Q5 _ Hb) as Q; unfold apart in Q; lia| lia]. }
        repeat split; lia. }
    split; [apply MU; unfold wa; rewrite unsigned_lit by lia; exact OUTW| apply WM].
  Qed.

  Lemma isd_env : forall W A' mb m' (spb spx : word) (stx : PState) (errx : word) (OWx : list block),
    In (sp_, As, 7176) OWx ->
    lx_env mb stx OWx LB spb tp B lo errx canary ->
    munch W mb m' -> wmono usegs mb m' -> mem_inv usegs m' -> stk usegs m' lo (bv_unsigned spx) -> bv_unsigned spx <= usp ->
    WCLS W A' -> (forall A2 n2, W = [(lo, usp); (As, As + 168); (A2, n2)] -> exists bb, In bb OWx /\ blk_addr bb = A' /\ blk_size bb = 32768) ->
    lx_env m' stx OWx LB spx tp B lo errx canary.
  Proof using HWb HWA LOSP ENV Awl s_a errv Aw w st m HBD HND HBR HFRAME.
    intros W A' mb m' spb spx stx errx OWx INS ENVx MU WM MI' STK' SPX HWc HIN.
    destruct isd_blocks as ((BS1 & _ & _ & BS4) & BSlo & SEPS & BW & BLB). unfold Z_ISETDICT_STACK, RMALLOC_STACK in LOSP.
    pose proof ENVx as E0. unfold lx_env in E0. destruct E0 as (_ & _ & _ & _ & _ & _ & SPB & B63 & _ & LOC & _).
    pose proof ENV as E1. unfold lx_env in E1. destruct E1 as (_ & _ & _ & _ & _ & _ & SPB1 & _ & _ & _ & LOG & _). unfold GLOBALS_TOP in LOG.
    assert (OK0 : rclient_write_ok (OWx ++ LB) (lo, usp)) by (left; cbn [fst]; exact LOC).
    assert (OK1 : rclient_write_ok (OWx ++ LB) (As, As + 168)).
    { right; right. exists (sp_, As, 7176). split; [apply in_or_app; left; exact INS|]. cbn [blk_addr blk_size fst snd]. lia. }
    eapply (lx_env_munch W mb m' stx OWx LB spb spx tp B lo errx canary HFRAME ENVx MU WM MI' STK'); [lia| |].
    - destruct HWc as [-> |[-> |(-> & BOK & BLO & BAP & BSEP)]].
      + constructor; [exact OK0| constructor].
      + constructor; [exact OK0| constructor; [exact OK1| constructor]].
      + destruct (HIN _ _ eq_refl) as (bb & Hbb & Ebb1 & Ebb2).
        constructor; [exact OK0| constructor; [exact OK1| constructor; [| constructor]]].
        right; right. exists bb. split; [apply in_or_app; left; exact Hbb|]. cbn [fst snd]. rewrite Ebb1, Ebb2. lia.
    - intros a Ha. pose proof alloc_ceiling_range as CR.
      destruct HWc as [-> |[-> |(-> & BOK & BLO & BAP & BSEP)]]; unfold blk_ok in *; cbn [outside]; repeat split; lia.
  Qed.

  Lemma isd_grp : forall W A' mb m', WCLS W A' -> munch W mb m' -> wmono usegs mb m' ->
    isT mb L s_a -> ilens mb L s_a -> iwork mb L s_a -> icodes mb L s_a -> izq mb L (iz_z x) ->
    rw_cells usegs mb S (zs_pub ni ai ti no ao to p1 p2) -> bytes_at usegs mb D (to_bytes dict) ->
    isT m' L s_a /\ ilens m' L s_a /\ iwork m' L s_a /\ icodes m' L s_a /\ izq m' L (iz_z x)
    /\ rw_cells usegs m' S (zs_pub ni ai ti no ao to p1 p2) /\ bytes_at usegs m' D (to_bytes dict).
  Proof using HWb HWA LOSP SIF D0 IND ENV canary errv B sp_ Aw w st m tp HBD HND HBR RN__ CE__.
    intros W A' mb m' HW MU WM GT Gl Gw Gc ZQ PB DB.
    destruct isd_blocks as ((BS1 & BS2 & BS3 & BS4) & BSlo & SEPS & BW & BLB). destruct isd_dfacts as (DLO & DSA & DSW & L0 & D63).
    destruct SIF as (SF1 & SF2 & SF3). unfold ZS_SIZEOF in SF2. unfold Z_ISETDICT_STACK, RMALLOC_STACK in LOSP.
    pose proof ENV as E0. unfold lx_env in E0. destruct E0 as (_ & _ & _ & _ & _ & _ & SPB & B63 & _ & LOC & _).
    pose proof (to_bytes_length dict) as LDB. destruct IND as (bd & Hbd & Ebd1 & Ebd2).
    assert (AG : forall A n, 0 <= A -> A + n <= 2^64 ->
              ((A + n <= lo \/ usp <= A) /\ (A + n <= As \/ As + 168 <= A) /\ (forall A2, WCLS W A2 -> W = [(lo, usp); (As, As + 168); (A2, A2 + 32768)] -> A + n <= A2 \/ A2 + 32768 <= A)) ->
              agree_on A (A + n) mb m').
    { intros A n H1 H2 (H3 & H4 & H5). apply (agree_on_of_munch W); [exact MU| exact WM| exact H1| exact H2|].
      destruct HW as [-> |[-> |(-> & BOK & BLO & BAP & BSEP)]]; cbn [disjoint_from]; repeat split; try lia.
      pose proof (H5 A' ltac:(right; right; split; [reflexivity|]; split; [exact BOK|]; split; [exact BLO|]; split; [exact BAP| exact BSEP]) eq_refl). lia. }
    assert (SA : forall A2, WCLS W A2 -> W = [(lo, usp); (As, As + 168); (A2, A2 + 32768)] -> apart As 7176 A2 32768 /\ apart A2 32768 (blk_addr bd) (blk_size bd) /\ A2 + 32768 <= lo).
    { intros A2 HW2 EW. destruct HW2 as [E |[E |(_ & BOK & BLO & BAP & BSEP)]]; [rewrite EW in E; discriminate E| rewrite EW in E; discriminate E|].
      split; [exact BAP|]. split; [apply BSEP; exact Hbd| exact BLO]. }
    cbn [il_S il_As] in *.
    split. { apply (isT_agree mb m' L s_a GT). cbn [il_As]. apply AG; [lia| lia|]. split; [lia|]. split; [lia|]. intros A2 HW2 EW. destruct (SA A2 HW2 EW) as (Q & _). unfold apart in Q. lia. }
    split. { apply (ilens_agree mb m' L s_a Gl). cbn [il_As]. apply AG; [lia| lia|]. split; [lia|]. split; [lia|]. intros A2 HW2 EW. destruct (SA A2 HW2 EW) as (Q & _). unfold apart in Q. lia. }
    split. { apply (iwork_agree mb m' L s_a Gw). cbn [il_As]. apply AG; [lia| lia|]. split; [lia|]. split; [lia|]. intros A2 HW2 EW. destruct (SA A2 HW2 EW) as (Q & _). unfold apart in Q. lia. }
    split. { apply (icodes_agree mb m' L s_a Gc). cbn [il_As]. apply AG; [lia| lia|]. split; [lia|]. split; [lia|]. intros A2 HW2 EW. destruct (SA A2 HW2 EW) as (Q & _). unfold apart in Q. lia. }
    split. { eapply izq_agree; [exact ZQ|]. cbn [il_S]. apply (AG (S + 48) 64); [lia| lia|]. split; [lia|]. split; [lia|]. intros A2 HW2 EW. destruct (SA A2 HW2 EW) as (_ & _ & Q). lia. }
    split. { eapply U.Z_dview.rw_cells_agree; [exact PB|]. cbn [cells_size csize zs_pub Nat.add]. apply AG; [lia| lia|]. split; [lia|]. split; [lia|]. intros A2 HW2 EW. destruct (SA A2 HW2 EW) as (_ & _ & Q). lia. }
    eapply bytes_at_agree; [exact DB|]. rewrite LDB. pose proof (BLB _ Hbd). pose proof (SEPS _ Hbd) as SB. unfold apart in SB.
    apply AG; [lia| lia|]. split; [lia|]. split; [lia|]. intros A2 HW2 EW. destruct (SA A2 HW2 EW) as (_ & Q & _). unfold apart in Q. lia.
  Qed.

  Lemma isd_newblk : forall (p : bptr) A st' m2,
    rblock_range A 32768 -> RHEAP st' ((p, A, 32768) :: OW ++ LB) m2 ->
    blk_ok A 32768 /\ A + 32768 <= lo /\ apart As 7176 A 32768 /\ (forall b, In b LB -> apart A 32768 (blk_addr b) (blk_size b)).
  Proof using ENV canary errv B st m tp sp HBD HND.
    intros p A st' m2 (R1 & R2 & R3 & R4 & R5) HP2.
    pose proof ENV as E0. unfold lx_env in E0. destruct E0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & LOC & _).
    pose proof alloc_ceiling_range as CR.
    assert (INS : In (sp_, As, 7176) (OW ++ LB)) by (apply in_or_app; left; unfold iblk_list; apply in_or_app; right; left; reflexivity).
    assert (SEPA : forall b, In b (OW ++ LB) -> apart A 32768 (blk_addr b) (blk_size b)).
    { intros b Hb. pose proof (heap_sep st' [(p, A, 32768)] (OW ++ LB) m2 (p, A, 32768) b HND HBD HP2 (or_introl eq_refl) Hb) as X.
      cbn [blk_addr blk_size fst snd] in X. unfold apart. exact X. }
    split; [unfold blk_ok; repeat split; try assumption; lia|]. split; [lia|]. split.
    - pose proof (SEPA _ INS) as X. cbn [blk_addr blk_size fst snd] in X. unfold apart in *. lia.
    - intros b Hb. apply SEPA. apply in_or_app. right. exact Hb.
  Qed.

  Lemma isd_IST : forall (m' : mem) (L' : ilay) (s'' : inflate_state),
    il_S L' = S -> il_As L' = As ->
    isT m' L s_a -> ilens m' L s_a -> iwork m' L s_a -> icodes m' L s_a -> isA m' L' s'' -> iwin m' L' s'' ->
    is_sane s'' = is_sane s_a -> is_back s'' = is_back s_a -> is_was s'' = is_was s_a ->
    is_lens s'' = is_lens s_a -> is_work s'' = is_work s_a -> is_codes s'' = is_codes s_a ->
    (is_window_blk s'' <> None -> arr_len (is_window s'') = 32768 /\ blk_ok (il_Aw L') 32768 /\ apart As 7176 (il_Aw L') 32768) ->
    IST m' L' s''.
  Proof using HIST HWb HWA ENV canary errv B lo sp_ Aw w LB st m tp sp HBD HND HBR RN__ CE__.
    intros m' L' s'' ES EAs GT Gl Gw Gc GA GW E1 E2 E3 E4 E5 E6 HWIN.
    destruct isd_blocks as (BS & _). pose proof (ist_arrs _ _ _ HIST) as (AR1 & AR2 & AR3 & _).
    destruct L' as [S' As' Aw' NI' NO']. cbn [il_S il_As il_Aw] in *. subst S' As'.
    constructor; cbn [il_S il_As il_Aw].
    - exact GA.
    - destruct GT as (pad & GT). exists pad. unfold isT_cells in *. rewrite E1, E2, E3. exact GT.
    - unfold ilens in *. cbn [il_As] in Gl. rewrite E4. exact Gl.
    - unfold iwork in *. cbn [il_As] in Gw. rewrite E5. exact Gw.
    - unfold icodes in *. cbn [il_As] in Gc. rewrite E6. exact Gc.
    - exact GW.
    - unfold iarrs. rewrite E4, E5, E6. split; [exact AR1|]. split; [exact AR2|]. split; [exact AR3|]. intros NE. exact (proj1 (HWIN NE)).
    - unfold ilay_ok. cbn [il_As il_Aw]. split; [exact BS|]. intros NE. exact (proj2 (HWIN NE)).
  Qed.

  Lemma isd_PATIq_upd : forall sx, is_wbits sx = 15 -> (is_wsize sx <> 0 -> is_wsize sx = 32768) -> 0 <= uw_wnext0 sx < 32768 -> 0 <= uw_whave0 sx <= 32768 ->
    (forall i, 0 <= i < arr_len (is_window sx) -> 0 <= arr_get (is_window sx) i < 256) ->
    is_mode sx = is_mode s_a -> is_havedict sx = is_havedict s_a -> is_wrap sx = is_wrap s_a -> is_head sx = is_head s_a -> is_flags sx = is_flags s_a ->
    is_last sx = is_last s_a -> is_back sx = is_back s_a ->
    PATIq (iset_havedict (updw_core sx (arr_of_list dict) len len) 1).
  Proof using HPQ HIREL DLEN DRNG x.
    intros sx Hwb Hws Hwn Hwh HW Em Eh Ewr Ehd Efl El Ebk.
    destruct (isd_sprops sx Hwb Hws Hwn Hwh HW Em Eh Ewr Ehd Efl) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9).
    pose proof (updw_core_fields sx (arr_of_list dict) len len) as FF. cbv zeta in FF.
    destruct FF as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EL).
    pose proof (updw_core_frame sx (arr_of_list dict) len len) as FB. cbv zeta in FB. destruct FB as (_ & EB & _).
    destruct HPQ as (Pw & Pwb & Phd & Pfl & Pgz & Plast & Phv & Pwin & Pbk).
    unfold PATIq, bk_ok. ired. rewrite Q3, Q4, Q5, Q6, Q7, EL, El, EB, Ebk.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Pfl|]. split; [exact Pgz|]. split; [exact Plast|]. split; [right; reflexivity|].
    split; [exact Q8| unfold bk_ok in Pbk; exact Pbk].
  Qed.

  Lemma isd_PATIq_mem : is_mode s_a = DICT -> PATIq (iset_mode s_a MEM).
  Proof using HPQ.
    intros ED. destruct HPQ as (Pw & Pwb & Phd & Pfl & Pgz & Plast & Phv & Pwin & Pbk). unfold PATIq. ired.
    split; [exact Pw|]. split; [exact Pwb|]. split; [exact Phd|].
    split. { left. destruct Pfl as [F0|(F1 & [M|M])]; [exact F0| |]; rewrite ED in M; unfold DICT, HEAD, BAD in M; lia. }
    split; [unfold FLAGS, MEM, HCRC; lia|]. split; [exact Plast|]. split; [exact Phv|]. split; [exact Pwin|].
    unfold bk_ok in *. ired. rewrite ED in Pbk. replace (bkmax DICT) with 1050 in Pbk by reflexivity. replace (bkmax MEM) with 1050 by reflexivity. exact Pbk.
  Qed.

  Variable R : zreps.
  Hypothesis ER : zr_i R = zr_i_def.
  Hypothesis FRM0 : frm0 fc.

  Lemma isd_post : forall (ms' : machine_state) (r : option bptr) (st' : PState) (m' : mem) (L' : ilay) (s'' : inflate_state) (a0v errv' : word)
      (w' : option bptr) (gw : Z -> Z) (ok : bool) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0v a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom usegs) ->
    ok = isd_ok x dict w r -> w' = isd_window x dict w r ->
    fst (fst (isd_pure (wans_g gw ok) s_a (iz_z x) dict)) = s'' -> a0v = wint (zr_rc (snd (fst (isd_pure (wans_g gw ok) s_a (iz_z x) dict)))) ->
    lx_env m' st' (iblk_list w' (il_Aw L') sp_ As) LB sp tp B lo errv' canary -> lx_pres LB usp [] m m' -> ps_so st' = ps_so st -> ps_fa st' = ps_fa st ->
    (w <> None -> il_Aw L' = Aw) -> il_S L' = S -> il_As L' = As -> (w' = None <-> is_window_blk s'' = None) ->
    rw_cells usegs m' S (zs_pub ni ai ti no ao to p1 p2) -> izq m' L' (iz_z x) -> IST m' L' s'' -> PATIq s'' ->
    inflateSetDictionary_post R ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st LB S dict x w Aw sp_ As ni ai ti no ao to p1 p2 lo B canary m r st' ms'.
  Proof using FRM0 ER HPQ HATY HIREL.
    intros ms' r st' m' L' s'' a0v errv' w' gw ok t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 -> EOK EW ES'' EA0 ENV' PRES ESO EFA HAW ES EAs HWB PB' ZQ' ST' PQ'.
    destruct (isd_model gw ok) as (M1 & M2 & M3). cbv zeta in M1, M2. rewrite ES'' in M2.
    destruct isd_sfacts as (_ & _ & _ & _ & _ & _ & _ & _ & _ & I1).
    pose proof (isetdict_ATY (wans_g gw ok) s_a (iz_z x) dict I1 HATY) as AT. rewrite isetdict_p_pure, ES'' in AT.
    unfold inflateSetDictionary_post. rewrite <- EOK, <- EW.
    destruct (zi_setdict x dict ok) as [is' rc'] eqn:EZ. cbn [fst snd] in M1, M2, M3.
    exists t0, t1, t2, a0v, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m', (il_Aw L').
    split; [reflexivity|].
    split. { unfold lx_post_env. split; [exists errv'; exact ENV'|]. split; [exact FRM0|]. split; [exact PRES|]. split; assumption. }
    split; [exact HAW|]. split; [rewrite EA0, M1; reflexivity|]. split; [exact PB'|].
    cbv beta iota delta [Spatial.holds Private.direct Private.shadow]. rewrite ER. unfold zr_i_def. exists s'', L', w', sp_.
    split; [exact ES|]. split; [rewrite EAs; reflexivity|]. split; [exact HWB|].
    split; [split; [rewrite M3; exact ZQ'| exact ST']|]. split; [exact M2|]. split; [exact AT| exact PQ'].
  Qed.

  Theorem isd_core : forall (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    implM usegs (if isd_wants x dict w then lib_malloc lops (z_wsize the_zapi) else ret lops None) st
          (inflateSetDictionary_post R ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st LB S dict x w Aw sp_ As ni ai ti no ao to p1 p2 lo B canary m)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (wz D) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz ZD_ISETDICT) fc None m (seg_rom usegs)).
  Proof using FRM0 ER CHKc PUB HPQ HATY HIREL HIST HZQ HWb HWA LOSP SIF D0 DLEN DRNG DBY IND ENV Awl s_a errv UPDW_BLOCK UPDW_HAVE ADLER32 HBD HND HBR HFRAME MALLOC.
    intros. rewrite isd_wants_eq.
    destruct isd_blocks as ((BS1 & BS2 & BS3 & BS4) & BSlo & SEPS & BW & BLB). destruct isd_dfacts as (DLO & DSA & DSW & L0 & D63).
    destruct isd_sfacts as (CK & RM & WR & WB & WS & WN & WH & WL & WBY & I1).
    destruct SIF as (SF1 & SF2 & SF3). unfold ZS_SIZEOF in SF2.
    pose proof ENV as E0. unfold lx_env in E0. destruct E0 as (_ & _ & _ & _ & _ & _ & SPB & B63 & _ & LOC & LOG & _).
    pose proof LOSP as LOSP0. unfold Z_ISETDICT_STACK, RMALLOC_STACK in LOSP. unfold GLOBALS_TOP in LOG.
    assert (E48 : bv_unsigned (wz (usp + -48)) = usp + -48) by (apply unsigned_lit; lia).
    assert (E112 : bv_unsigned (wz (usp + -112)) = usp + -112) by (apply unsigned_lit; lia).
    assert (INS : In (sp_, As, 7176) OW) by (unfold iblk_list; apply in_or_app; right; left; reflexivity).
    pose proof HIST as ST. open_IST ST.
    eapply implM_evt; [exact (isd_pre t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6)|]. intros ms1 H1.
    destruct (isd_reach s_a dict) eqn:ERH.
    - destruct H1 as (u0 & u1 & u2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & m1 & jk & -> & FR1 & STK1 & MU1 & WM1 & MI1).
      assert (EWBc : (exists b, is_window_blk s_a = Some b) \/ is_window_blk s_a = None) by (destruct (is_window_blk s_a) as [b|]; [left; exists b; reflexivity| right; reflexivity]).
      destruct EWBc as [(b & EWB)|EWB]; rewrite EWB; cbn [andb].
      +
        assert (NW : w <> None) by (intros Ew; pose proof (proj1 HWb Ew) as X; rewrite EWB in X; discriminate X).
        destruct (BW NW) as (BWok & BWlo & BWS & BWsep).
        apply implM_ret. eapply evt_mono; [exact (isd_have m1 jk b u0 u1 u2 v3 v4 v5 v6 v7 u3 u4 u5 u6 EWB FR1 STK1 MU1 WM1 MI1)|].
        intros ms' (w0 & w1 & w2 & x1' & x2' & x3' & x4' & x5' & x6' & x7' & w3 & w4 & w5 & w6 & m' & -> & MU' & WM' & MI' & STK' & GA' & GW').
        assert (HW3 : WCLS [(lo, usp); (As, As + 168); (Awl, Awl + 32768)] Awl) by (right; right; split; [reflexivity|]; split; [exact BWok|]; split; [exact BWlo|]; split; [exact BWS| exact BWsep]).
        destruct (isd_grp _ _ m m' HW3 MU' WM' GT Gl Gw Gc HZQ PUB DBY) as (GT' & Gl' & Gw' & Gc' & ZQ' & PB' & DB').
        pose proof (updw_core_frame s_a (arr_of_list dict) len len) as FF. cbv zeta in FF. destruct FF as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
        apply (isd_post _ None st m' L (iset_havedict (updw_core s_a (arr_of_list dict) len len) 1) (wz 0) errv w g0 true
                 w0 w1 w2 x1' x2' x3' x4' x5' x6' x7' w3 w4 w5 w6).
        * reflexivity.
        * unfold isd_ok. rewrite isd_wants_eq, ERH, EWB. reflexivity.
        * unfold isd_window. rewrite isd_wants_eq, ERH, EWB. reflexivity.
        * unfold isd_pure. rewrite ERH. unfold uw_pure. rewrite EWB. reflexivity.
        * unfold isd_pure. rewrite ERH. unfold uw_pure. rewrite EWB. cbn [fst snd zr_rc zret0]. unfold wint, Z_OK. reflexivity.
        * cbn [il_Aw]. apply (isd_env _ Awl m m' sp sp st errv OW INS ENV MU' WM' MI' STK' ltac:(lia) HW3).
          intros A2 n2 E. injection E as E1 E2. subst A2. destruct w as [wp|]; [|exfalso; apply NW; reflexivity].
          exists (wp, Awl, 32768). split; [unfold iblk_list; apply in_or_app; left; left; reflexivity|]. split; reflexivity.
        * exact (isd_pres _ _ _ _ MU' WM' HW3).
        * reflexivity.
        * reflexivity.
        * cbn [il_Aw]. intros NE. exact (HWA NE).
        * reflexivity.
        * reflexivity.
        * ired. pose proof (updw_core_fields s_a (arr_of_list dict) len len) as FF. cbv zeta in FF.
          destruct FF as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB9 & _). rewrite EB9, EWB.
          split; [intros Ew; exfalso; exact (NW Ew)| intros X; discriminate X].
        * exact PB'.
        * exact ZQ'.
        * apply (isd_IST m' L); try reflexivity; try assumption; ired; try assumption.
          intros _. split; [rewrite F8; apply WL; rewrite EWB; discriminate|]. cbn [il_Aw]. split; [exact BWok| exact BWS].
        * apply (isd_PATIq_upd s_a); try reflexivity; assumption.
      +
        assert (Ew : w = None) by (apply (proj2 HWb); exact EWB).
        assert (EDICT : is_mode s_a = DICT).
        { unfold isd_reach in ERH. rewrite CK, WR in ERH. cbn [negb andb Z.eqb] in ERH. destruct (Z.eqb_spec (is_mode s_a) DICT) as [E|NE]; [exact E| cbn [negb andb] in ERH; discriminate ERH]. }
        change (lib_malloc lops (z_wsize the_zapi)) with (raw_malloc 32768).
        eapply implM_evt; [exact (isd_tomalloc m1 jk u0 u1 u2 v3 v4 v5 v6 v7 u3 u4 u5 u6 EWB FR1 STK1 MU1 WM1 MI1)|]. intros ms2 H2.
        destruct H2 as (w0 & w1 & w2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & w3 & w4 & w5 & w6 & m2 & jk2 & fj2 & -> & FR112 & FR48 & STK2 & MU2 & WM2 & MI2).
        assert (HW1 : WCLS [(lo, usp)] Awl) by (left; reflexivity).
        destruct (isd_grp _ _ m m2 HW1 MU2 WM2 GT Gl Gw Gc HZQ PUB DBY) as (GT2 & Gl2 & Gw2 & Gc2 & ZQ2 & PB2 & DB2).
        assert (GA2 : isA m2 L s_a) by (apply (isA_munch m m2 L s_a _ GA MU2 WM2); cbn [il_As disjoint_from]; split; [lia| exact I]).
        assert (ENV2 : lx_env m2 st OW LB (wz (usp + -112)) tp B lo errv canary).
        { apply (isd_env _ Awl m m2 sp (wz (usp + -112)) st errv OW INS ENV MU2 WM2 MI2); [rewrite E112; exact STK2| rewrite E112; lia| exact HW1| intros A2 n2 E; discriminate E]. }
        pose proof ENV2 as E2. unfold lx_env in E2. destruct E2 as (HP2 & _ & _ & _ & _ & AUX2 & SPB2 & _ & ST2 & LOC2 & _ & ERR2 & TP2 & _).
        eapply implM_post_evt''.
        { change (wz PC_MALLOC) with (wz RMALLOC_SYM).
          eapply (MALLOC (wz PC_UW_RET) (wz (usp + -112)) gp tp w0 w1 w2 (wz (D + len)) (wz len) (wz 32768) y1 y2 y3 y4 y5 y6 y7 (wz 1) (wz As) s4 s5 s6 s7 s8 s9 s10 s11 w3 w4 w5 w6 F fc m2 st (OW ++ LB) 32768 lo B errv);
            [exact HP2| exact AUX2| exact SPB2| exact ST2| exact LOC2| rewrite E112; unfold RMALLOC_STACK; lia| exact ERR2| exact MI2| exact TP2| reflexivity| lia]. }
        intros r st' ms3 PO.
        destruct PO as (z0 & z1 & z2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & z3 & z4 & z5 & z6 & m3 & errv3 & -> & MI3 & STK3 & ERR3 & AUX3 & HPR & EFA & ESO & HR).
        rewrite E112 in STK3, HPR.
        replace (ret_pc (wz PC_UW_RET)) with (wz PC_UW_RET) by (symmetry; apply ret_pc_even; [unfold PC_UW_RET; lia| reflexivity]).

        assert (AGs : forall A n, usp + -112 <= A -> A + n <= 2^64 -> agree_on A (A + n) m2 m3).
        { intros A n H1 H2. apply (agree_iv _ _ m2 m3 A (A + n) HPR); [lia| exact H2|]. intros a Ha. left. lia. }
        assert (AGb : forall A n, As <= A -> A + n <= As + 7176 -> agree_on A (A + n) m2 m3).
        { intros A n H1 H2. apply (agree_iv _ _ m2 m3 A (A + n) HPR); [lia| lia|]. intros a Ha. right; right. apply (in_block_iv _ (sp_, As, 7176)); [apply in_or_app; left; exact INS| cbn [blk_addr blk_size fst snd]; lia]. }
        destruct IND as (bd & Hbd & Ebd1 & Ebd2). pose proof (BLB _ Hbd) as RBD.
        assert (DB3 : bytes_at usegs m3 D (to_bytes dict)).
        { eapply bytes_at_agree; [exact DB2|]. rewrite (to_bytes_length dict). apply (agree_iv _ _ m2 m3 _ _ HPR); [lia| lia|]. intros a Ha. right; right. apply (in_block_iv _ bd); [apply in_or_app; right; exact Hbd| lia]. }
        assert (FR112' : rw_cells usegs m3 (usp + -112) [CB 8 fj2; C8 s5; C8 s4; C8 (wz S); C8 (wz As); C8 (wz len); C8 (wz D); C8 (wz ZD_ISD_RA_UPDW)]) by (eapply U.Z_dview.rw_cells_agree; [exact FR112| cbn [cells_size csize Nat.add]; apply AGs; lia]).
        assert (FR48' : rw_cells usegs m3 (usp + -48) [CB 8 jk2; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]) by (eapply U.Z_dview.rw_cells_agree; [exact FR48| cbn [cells_size csize Nat.add]; apply AGs; lia]).
        assert (PB3 : rw_cells usegs m3 S (zs_pub ni ai ti no ao to p1 p2)) by (eapply U.Z_dview.rw_cells_agree; [exact PB2| cbn [cells_size csize zs_pub Nat.add]; apply AGs; lia]).
        assert (ZQ3 : izq m3 L (iz_z x)) by (eapply izq_agree; [exact ZQ2| cbn [il_S]; apply (AGs (S + 48) 64); lia]).
        assert (GA3 : isA m3 L s_a) by (eapply isA_agree; [exact GA2| cbn [il_As]; apply AGb; lia]).
        assert (GT3 : isT m3 L s_a) by (eapply isT_agree; [exact GT2| cbn [il_As]; apply (AGb (As + 7160) 16); lia]).
        assert (Gl3 : ilens m3 L s_a) by (eapply ilens_agree; [exact Gl2| cbn [il_As]; apply (AGb (As + 168) 640); lia]).
        assert (Gw3 : iwork m3 L s_a) by (eapply iwork_agree; [exact Gw2| cbn [il_As]; apply (AGb (As + 808) 576); lia]).
        assert (Gc3 : icodes m3 L s_a) by (eapply icodes_agree; [exact Gc2| cbn [il_As]; apply (AGb (As + 1384) 5776); lia]).
        assert (PRES3 : lx_pres LB usp [] m m3).
        { eapply lx_pres_trans; [exact (isd_pres _ _ _ _ MU2 WM2 HW1)|]. apply lx_pres_of_heap_pres. eapply rheap_pres_weaken; [exact HPR| lia| intros bb Hbb; apply in_or_app; right; exact Hbb]. }
        assert (HPRc : rheap_pres LB (bv_unsigned (wz (usp + -112))) m2 m3).
        { rewrite E112. eapply rheap_pres_weaken; [exact HPR| lia| intros bb Hbb; apply in_or_app; right; exact Hbb]. }
        replace (wz (usp + -112)) with (wz (bv_unsigned (wz (usp + -48)) + -64)) by (rewrite E48; f_equal; lia).
        destruct r as [p|].
        *
          destruct HR as (A & junk & -> & RBR & HP3 & WJ & _).
          destruct (isd_newblk p A st' m3 RBR HP3) as (BOK & BAlo & SEPA & SEPB). pose proof BOK as (BA1 & BA2 & BA3 & BA4).
          pose proof (SEPB _ Hbd) as SEPBd. unfold apart in SEPBd, SEPA.
          assert (ENV3 : lx_env m3 st' ((p, A, 32768) :: OW) LB (wz (usp + -112)) tp B lo errv3 canary).
          { apply (lx_env_heap m2 m3 st st' OW ((p, A, 32768) :: OW) LB (wz (usp + -112)) tp B lo errv errv3 canary ENV2 HPRc HP3 MI3); [rewrite E112; exact STK3| exact ERR3| exact AUX3]. }
          assert (LJ : Z.of_nat (length junk) = 32768) by (destruct WJ as [[[LL _] _] _]; cbn [cells_wf cell_wf] in LL; lia).
          assert (SRC : bytes_at usegs m3 (D + len - len) (map (Z_to_bv 8) (arr_slice (arr_of_list dict) (len - len) len))).
          { replace (D + len - len) with D by lia. replace (len - len) with 0 by lia. rewrite arr_slice_of_list_all. exact DB3. }
          eapply evt_cut.
          { eapply (UPDW_BLOCK fj2 L s_a (arr_of_list dict) len len (D + len) lo A 6%N junk (wz ZD_ISD_RA_UPDW) (wz (usp + -48)) gp tp z0 z1 z2 (wz D) (wz len) (wz As) (wz S) s4 s5 s6 s7 s8 s9 s10 s11);
              rewrite ?E48; cbn [il_S il_As il_Aw]; replace (usp + -48 + -64) with (usp + -112) by lia;
              [ exact FR112' | exact STK3 | exact GA3 | exact EWB | exact WJ | exact SRC | exact WB | lia | exact WS | exact WN | exact WH
              | lia | lia | lia | lia | lia | lia | lia | unfold apart; lia | lia | lia | lia | unfold apart in DSA; lia | exact MI3 ]. }
          intros ms4 (c0 & c1 & c2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & c3 & c4 & c5 & c6 & m4 & -> & MU4 & WM4 & MI4 & STK4 & GA4 & GW4).
          rewrite E48 in MU4, STK4. cbn [il_setw il_S il_As il_Aw] in MU4, GA4, GW4 |- *.
          replace (ret_pc (wz ZD_ISD_RA_UPDW)) with (wz ZD_ISD_RA_UPDW) by (symmetry; apply ret_pc_even; [unfold ZD_ISD_RA_UPDW; lia| reflexivity]).
          assert (FR48'' : rw_cells usegs m4 (usp + -48) [CB 8 jk2; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
          { eapply U.Z_dview.rw_cells_agree; [exact FR48'|]. cbn [cells_size csize Nat.add]. apply (agree_on_of_munch _ _ _ _ _ MU4 WM4); [lia| lia|]. cbn [disjoint_from]. repeat split; lia. }
          assert (JB : forall i, 0 <= i < arr_len (is_window (s_fresh s_a 6%N junk)) -> 0 <= arr_get (is_window (s_fresh s_a 6%N junk)) i < 256).
          { unfold s_fresh. cbn [is_window iset_window iset_window_blk]. intros i Hi. unfold iarr_u8_of. rewrite arr_get_init. apply junk_bytes. }
          pose proof (updw_core_frame (s_fresh s_a 6%N junk) (arr_of_list dict) len len) as FF. cbv zeta in FF. destruct FF as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
          unfold s_fresh in F1, F2, F3, F4, F5, F6, F7, F8. cbn [is_sane is_back is_was is_work is_lens is_codes is_self_blk is_window iset_window iset_window_blk] in F1, F2, F3, F4, F5, F6, F7, F8.
          fold (s_fresh s_a 6%N junk) in F1, F2, F3, F4, F5, F6, F7, F8.
          assert (WL' : arr_len (is_window (updw_core (s_fresh s_a 6%N junk) (arr_of_list dict) len len)) = 32768) by (rewrite F8; unfold iarr_u8_of; apply arr_len_init).
          destruct (isd_sprops (s_fresh s_a 6%N junk) WB WS WN WH JB eq_refl eq_refl eq_refl eq_refl eq_refl) as (Q1 & Q2 & _).
          eapply evt_mono.
          { eapply (isd_tail (il_setw L A) _ 0 m4); [left; reflexivity| reflexivity| exact FR48''| exact STK4| exact GA4| exact MI4| exact Q1| exact Q2| exact GW4|].
            intros _. cbn [il_Aw il_setw]. split; [exact WL'|]. split; [lia|]. split; [lia|]. unfold apart; lia. }
          intros ms' (e0 & e1 & e2 & f1 & f2 & f3 & f4 & f5 & f6 & f7 & e3 & e4 & e5 & e6 & m5 & -> & MU5 & WM5 & MI5 & STK5 & GA5 & GW5).
          cbn [il_setw il_S il_As il_Aw] in GA5, GW5.
          assert (HW3 : WCLS [(lo, usp); (As, As + 168); (A, A + 32768)] A).
          { right; right. split; [reflexivity|]. split; [exact BOK|]. split; [exact BAlo|]. split; [unfold apart; lia| exact SEPB]. }
          assert (MU35 : munch [(lo, usp); (As, As + 168); (A, A + 32768)] m3 m5).
          { eapply munch_trans; [| eapply munch_weaken; [| exact MU5]]; [eapply munch_weaken; [| exact MU4]|];
              intros xx Hx; clear -Hx LOSP; cbn [outside] in *; repeat split; try lia; tauto. }
          assert (WM35 : wmono usegs m3 m5) by (eapply wmono_trans; [exact WM4| exact WM5]).
          destruct (isd_grp _ _ m3 m5 HW3 MU35 WM35 GT3 Gl3 Gw3 Gc3 ZQ3 PB3 DB3) as (GT5 & Gl5 & Gw5 & Gc5 & ZQ5 & PB5 & DB5).
          apply (isd_post _ (Some p) st' m5 (il_setw L A) (iset_havedict (updw_core (s_fresh s_a 6%N junk) (arr_of_list dict) len len) 1) (wz 0) errv3 (Some p) (gwb junk) true
                   e0 e1 e2 f1 f2 f3 f4 f5 f6 f7 e3 e4 e5 e6).
          -- reflexivity.
          -- unfold isd_ok. rewrite isd_wants_eq, ERH, EWB. reflexivity.
          -- unfold isd_window. rewrite isd_wants_eq, ERH, EWB. reflexivity.
          -- unfold isd_pure. rewrite ERH. unfold uw_pure. rewrite EWB. cbn [wans_g fst]. unfold s_fresh. rewrite WB. change (shl32 1 15) with 32768. reflexivity.
          -- unfold isd_pure. rewrite ERH. unfold uw_pure. rewrite EWB. cbn [wans_g fst snd zr_rc zret0]. unfold wint, Z_OK. reflexivity.
          -- cbn [il_Aw il_setw]. replace (iblk_list (Some p) A sp_ As) with ((p, A, 32768) :: OW) by (rewrite Ew; reflexivity).
             apply (isd_env _ A m3 m5 (wz (usp + -112)) sp st' errv3 ((p, A, 32768) :: OW) ltac:(right; exact INS) ENV3 MU35 WM35 MI5 STK5 ltac:(lia) HW3).
             intros A2 n2 E. injection E as E1 E2. subst A2. exists (p, A, 32768). split; [left; reflexivity|]. split; reflexivity.
          -- eapply lx_pres_trans; [exact PRES3| exact (isd_pres _ _ _ _ MU35 WM35 HW3)].
          -- exact ESO.
          -- exact EFA.
          -- intros NE. exfalso. exact (NE Ew).
          -- reflexivity.
          -- reflexivity.
          -- ired. rewrite F7 || idtac. pose proof (updw_core_fields (s_fresh s_a 6%N junk) (arr_of_list dict) len len) as FF. cbv zeta in FF.
             destruct FF as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB9 & _). rewrite EB9. unfold s_fresh. ired.
             split; intros X; discriminate X.
          -- exact PB5.
          -- cbn [il_setw il_S il_As il_Aw]. exact ZQ5.
          -- apply (isd_IST m5 (il_setw L A)); cbn [il_setw il_S il_As il_Aw]; try reflexivity; try assumption; ired; try assumption.
             intros _. split; [exact WL'|]. split; [exact BOK| unfold apart; lia].
          -- apply (isd_PATIq_upd (s_fresh s_a 6%N junk)); try reflexivity; assumption.
        *
          destruct HR as (-> & HP3).
          assert (ENV3 : lx_env m3 st' OW LB (wz (usp + -112)) tp B lo errv3 canary).
          { apply (lx_env_heap m2 m3 st st' OW OW LB (wz (usp + -112)) tp B lo errv errv3 canary ENV2 HPRc HP3 MI3); [rewrite E112; exact STK3| exact ERR3| exact AUX3]. }
          eapply evt_cut.
          { eapply (updwin_ret_null fj2 L s_a len (D + len) lo (wz ZD_ISD_RA_UPDW) (wz (usp + -48)) gp tp z0 z1 z2 (wz D) (wz len) (wz As) (wz S) s4 s5 s6 s7 s8 s9 s10 s11);
              rewrite ?E48; cbn [il_S il_As il_Aw]; replace (usp + -48 + -64) with (usp + -112) by lia;
              [ exact FR112' | exact STK3 | exact GA3 | exact EWB | lia | lia | lia | lia | lia | exact MI3 ]. }
          intros ms4 (c0 & c1 & c2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & c3 & c4 & c5 & c6 & m4 & -> & MU4 & WM4 & MI4 & STK4 & GA4 & GW4).
          rewrite E48 in MU4, STK4. cbn [il_S il_As il_Aw] in MU4, GA4, GW4 |- *.
          replace (ret_pc (wz ZD_ISD_RA_UPDW)) with (wz ZD_ISD_RA_UPDW) by (symmetry; apply ret_pc_even; [unfold ZD_ISD_RA_UPDW; lia| reflexivity]).
          assert (FR48'' : rw_cells usegs m4 (usp + -48) [CB 8 jk2; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
          { eapply U.Z_dview.rw_cells_agree; [exact FR48'|]. cbn [cells_size csize Nat.add]. apply (agree_on_of_munch _ _ _ _ _ MU4 WM4); [lia| lia|]. cbn [disjoint_from]. repeat split; lia. }
          destruct HPQ as (_ & _ & _ & _ & _ & _ & Phv & _).
          eapply evt_mono.
          { eapply (isd_tail L s_a 1 m4); [right; reflexivity| reflexivity| exact FR48''| exact STK4| exact GA4| exact MI4| exact RM| exact Phv| exact GW4|].
            rewrite EWB. intros X. exfalso. apply X. reflexivity. }
          intros ms' (e0 & e1 & e2 & f1 & f2 & f3 & f4 & f5 & f6 & f7 & e3 & e4 & e5 & e6 & m5 & -> & MU5 & WM5 & MI5 & STK5 & GA5 & GW5).
          assert (HW2 : WCLS [(lo, usp); (As, As + 168)] Awl) by (right; left; reflexivity).
          assert (MU35 : munch [(lo, usp); (As, As + 168)] m3 m5).
          { eapply munch_trans; [| exact MU5]. eapply munch_weaken; [| exact MU4]. intros xx Hx; clear -Hx LOSP; cbn [outside] in *; repeat split; try lia; tauto. }
          assert (WM35 : wmono usegs m3 m5) by (eapply wmono_trans; [exact WM4| exact WM5]).
          destruct (isd_grp _ _ m3 m5 HW2 MU35 WM35 GT3 Gl3 Gw3 Gc3 ZQ3 PB3 DB3) as (GT5 & Gl5 & Gw5 & Gc5 & ZQ5 & PB5 & DB5).
          apply (isd_post _ None st' m5 L (iset_mode s_a MEM) (wz (-4)) errv3 None g0 false e0 e1 e2 f1 f2 f3 f4 f5 f6 f7 e3 e4 e5 e6).
          -- reflexivity.
          -- unfold isd_ok. rewrite isd_wants_eq, ERH, EWB. reflexivity.
          -- unfold isd_window. rewrite isd_wants_eq, ERH, EWB. reflexivity.
          -- unfold isd_pure. rewrite ERH. unfold uw_pure. rewrite EWB. reflexivity.
          -- unfold isd_pure. rewrite ERH. unfold uw_pure. rewrite EWB. cbn [wans_g fst snd zr_rc zret0]. unfold wint, Z_MEM_ERROR. apply Z_to_bv_eqm. rewrite Z.mod_mod by lia. reflexivity.
          -- cbn [il_Aw]. replace (iblk_list None Awl sp_ As) with OW by (rewrite Ew; reflexivity).
             apply (isd_env _ Awl m3 m5 (wz (usp + -112)) sp st' errv3 OW INS ENV3 MU35 WM35 MI5 STK5 ltac:(lia) HW2). intros A2 n2 E. discriminate E.
          -- eapply lx_pres_trans; [exact PRES3| exact (isd_pres _ _ _ _ MU35 WM35 HW2)].
          -- exact ESO.
          -- exact EFA.
          -- intros NE. exfalso. exact (NE Ew).
          -- reflexivity.
          -- reflexivity.
          -- ired. rewrite EWB. split; intros; reflexivity.
          -- exact PB5.
          -- exact ZQ5.
          -- apply (isd_IST m5 L); try reflexivity; try assumption; ired; try assumption. rewrite EWB. intros X. exfalso. apply X. reflexivity.
          -- apply isd_PATIq_mem. exact EDICT.
    -
      cbn [andb]. apply implM_ret. apply evt_done.
      destruct H1 as (u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & m' & -> & MU' & WM' & MI' & STK').
      assert (HW1 : WCLS [(lo, usp)] Awl) by (left; reflexivity).
      destruct (isd_grp _ _ m m' HW1 MU' WM' GT Gl Gw Gc HZQ PUB DBY) as (GT' & Gl' & Gw' & Gc' & ZQ' & PB' & DB').
      assert (GA' : isA m' L s_a) by (apply (isA_munch m m' L s_a _ GA MU' WM'); cbn [il_As disjoint_from]; split; [lia| exact I]).
      assert (GW' : iwin m' L s_a).
      { apply (iwin_munch m m' L s_a _ Gwin MU' WM'). intros NE. assert (NW : w <> None) by (intros Ew; apply NE; apply (proj1 HWb); exact Ew).
        destruct (BW NW) as (_ & Q2 & _). cbn [il_Aw disjoint_from]. split; [lia| exact I]. }
      eapply (isd_post _ None st m' L s_a isd_erc errv w g0 true); try reflexivity.
      * unfold isd_ok. rewrite isd_wants_eq, ERH. reflexivity.
      * unfold isd_window. rewrite isd_wants_eq, ERH. reflexivity.
      * unfold isd_pure. rewrite ERH. reflexivity.
      * unfold isd_pure. rewrite ERH. cbn [fst snd zr_rc zret0]. unfold isd_early_rc, isd_erc. rewrite CK, WR. cbn [negb andb Z.eqb].
        unfold wint, Z_STREAM_ERROR, Z_DATA_ERROR, DICT. destruct (is_mode s_a =? 16190); cbn [negb]; apply Z_to_bv_eqm; rewrite Z.mod_mod by lia; reflexivity.
      * cbn [il_Aw]. apply (isd_env _ Awl m m' sp sp st errv OW INS ENV MU' WM' MI' STK' ltac:(lia) HW1). intros A2 n2 E. discriminate E.
      * exact (isd_pres _ _ _ _ MU' WM' HW1).
      * cbn [il_Aw]. intros NE. exact (HWA NE).
      * exact HWb.
      * exact PB'.
      * exact ZQ'.
      * apply (isd_IST m' L); try reflexivity; try assumption. intros NE. split; [exact (WL NE)|]. cbn [il_Aw].
        assert (NW : w <> None) by (intros Ew; apply NE; apply (proj1 HWb); exact Ew). destruct (BW NW) as (Q1 & _ & Q3 & _). split; [exact Q1| exact Q3].
      * exact HPQ.
  Qed.
End ISD.

Section OK.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis HFRAME : RHEAP_frame_stmt.
  Hypothesis HBR : RHEAP_block_range_stmt.
  Hypothesis HND : RHEAP_blocks_nodup_stmt.
  Hypothesis HBD : RHEAP_blocks_disjoint_stmt.
  Hypothesis ADLER32 : adler32_stmt.
  Hypothesis UPDW_HAVE : updwin_have_stmt.
  Hypothesis UPDW_BLOCK : updwin_ret_block_stmt.
  Variable R : zreps.
  Hypothesis ER : zr_i R = zr_i_def.

  Lemma iblocks_inv' : forall (w w' : option bptr) Aw Aw' (sp_ sp' : bptr) As As',
    U.Zlib_iface.iblocks w Aw sp_ As = iblk_list w' Aw' sp' As' -> w' = w /\ sp' = sp_ /\ As' = As /\ (w <> None -> Aw' = Aw).
  Proof using.
    intros w w' Aw Aw' sp_ sp' As As'. unfold U.Zlib_iface.iblocks, iblk_list, the_zapi. cbn [z_wsize z_isize zinst].
    destruct w as [wp|]; destruct w' as [wp'|]; cbn [app]; intros E; try discriminate E.
    - injection E as E1 E2 E3 E4. subst. repeat split; reflexivity.
    - injection E as E1 E2. subst. repeat split; try reflexivity. intros NE. exfalso. apply NE. reflexivity.
  Qed.

  Theorem inflateSetDictionary_ok : inflateSetDictionary_stmt R.
  Proof using ER UPDW_BLOCK UPDW_HAVE ADLER32 HBD HND HBR HFRAME MALLOC.
    unfold inflateSetDictionary_stmt. intros until canary. intros ENV PUB ZR CHK DBY DRNG DLEN D0 IND SIF LOSP SP16 FRM0 -> -> ->.
    rewrite ER in ZR. destruct ZR as (s_a & L0 & w' & sp' & ES & EL & HW & HR & HI & HA & HP).
    destruct (iblocks_inv' _ _ _ _ _ _ _ _ EL) as (-> & -> & EAs & EAw).
    rewrite EL in ENV. rewrite EAs in *.
    apply (IREPq_relay m L0 s_a _ ni no) in HR. rewrite ES, EAs in HR. destruct HR as [HZQ HIST].
    change (U.Zlib_iface.iblocks w Aw sp_ As) with (iblk_list w Aw sp_ As) in EL.
    eapply (isd_core MALLOC HFRAME HBR HND HBD ADLER32 UPDW_HAVE UPDW_BLOCK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m s LB S D dict is w Aw sp_ As ni ai ti no ao to p1 p2 lo B errv canary s_a (il_Aw L0));
      try eassumption.
  Qed.
End OK.
End WithCeiling0.
