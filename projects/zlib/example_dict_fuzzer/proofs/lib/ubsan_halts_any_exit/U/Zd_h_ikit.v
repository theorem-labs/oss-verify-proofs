(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

(* Modified by Theorem Labs, 2026-12. Use the common stream state and cursor contracts. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit and ubsan_halts_any_exit; a comment that says nothing about the proof is taken out. *)
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.Contracts.Stream Require Private Dictionary.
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
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU Require Import RMallocRep RMallocTree RMalloc_iface RCalloc_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim STree Malloc.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.Monad
  asan_agrees_alloc_forced_only.Spec.Stdio.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApi ZHarness.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZInst.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZTarget.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.Target
  asan_agrees_alloc_forced_only.Spec.Driver asan_agrees_alloc_forced_only.Spec.Prog.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApiD ZHarnessD ZTargetD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZInstD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Layout Exit Printf_lib F_vsnprintf Printf_pieces F_fprintf Printf_stdio_iface Zlib_iface Driver_iface Drv_kit F_memcmp Zh_kit Zg_zlib_iface Zg_zlib_ifaceN Zd_iface_infl Z_irep Zd_stderr Zd_h_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import Inflate HarnessSmall
  ZApiInst ZApiInstD ZInflDict ZInflCheck InflateCallsD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Rnd.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.StoreFast.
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

Lemma to_bytes_injD : forall a b : list Z, Forall (fun c => 0 <= c < 256) a -> Forall (fun c => 0 <= c < 256) b -> to_bytes a = to_bytes b -> a = b.
Proof.
  induction a as [|x a IH]; intros [|y b] Ha Hb E; try reflexivity; try discriminate.
  inversion Ha; subst. inversion Hb; subst. unfold to_bytes in *. cbn [map] in E.
  pose proof (f_equal (fun l => hd (Z_to_bv 8 0) l) E) as E1. pose proof (f_equal (@tl _) E) as E2. cbn [hd tl] in E1, E2.
  f_equal; [| apply IH; assumption].
  apply (f_equal bv_unsigned) in E1. rewrite !Z_to_bv_unsigned in E1. unfold bv_wrap in E1. change (bv_modulus 8) with 256 in E1.
  rewrite !Z.mod_small in E1 by lia. exact E1.
Qed.

Lemma u8arr_suffix : forall m A (l : list Z) (j : Z), u8arr usegs m A (to_bytes l) -> 0 <= j <= zlength l ->
  u8arr usegs m (A + j) (to_bytes (ZIface.zskipn j l)).
Proof.
  intros m A l j [HB HW] Hj. unfold ZIface.zskipn. unfold to_bytes in *. rewrite <- skipn_map.
  rewrite <- (firstn_skipn (Z.to_nat j) (map (Z_to_bv 8) l)) in HB.
  apply (proj1 (bytes_at_app usegs m A _ _)) in HB. destruct HB as [_ HB].
  rewrite length_firstn, length_map in HB. unfold zlength in Hj.
  replace (Z.of_nat (Init.Nat.min (Z.to_nat j) (length l))) with j in HB by lia.
  split; [exact HB|].
  destruct HW as (W0 & W1 & W2). rewrite length_map in W1, W2. rewrite length_skipn, length_map.
  split; [lia|]. split; [lia|]. intros i Hi. replace (A + j + i) with (A + (j + i)) by lia. apply W2. lia.
Qed.

Lemma bytes_at_prefix : forall m A (l : list Z) (j : Z), bytes_at usegs m A (to_bytes l) -> 0 <= j <= zlength l ->
  bytes_at usegs m A (to_bytes (Prelim.ztake j l)).
Proof.
  intros m A l j HB Hj. unfold Prelim.ztake. unfold to_bytes in *. rewrite <- firstn_map.
  rewrite <- (firstn_skipn (Z.to_nat j) (map (Z_to_bv 8) l)) in HB.
  apply (proj1 (bytes_at_app usegs m A _ _)) in HB. exact (proj1 HB).
Qed.

Lemma Forall_firstn : forall {A} (P : A -> Prop) (k : nat) (l : list A), Forall P l -> Forall P (firstn k l).
Proof. intros A P k l H. revert k. induction H as [|a l Ha Hl IH]; intros [|k]; cbn; constructor; [exact Ha| apply IH]. Qed.

Lemma pbyte_range : forall l, Forall (fun c => 0 <= c < 256) l -> 0 <= pbyte l < 256.
Proof. intros [|p t] H; cbn [pbyte]; [lia|]. inversion H; subst. lia. Qed.

Lemma wint_cases : forall rc, - 2^31 <= rc < 2^31 -> (0 <= rc /\ bv_unsigned (wint rc) = rc) \/ (rc < 0 /\ bv_unsigned (wint rc) = rc + 2^64).
Proof.
  intros rc Hrc. unfold wint, wz. rewrite unsigned_lit by (apply Z.mod_pos_bound; lia).
  destruct (Z.lt_ge_cases rc 0) as [N|N]; [right| left]; (split; [lia|]).
  - symmetry. apply (Z.mod_unique_pos _ _ (-1)); lia.
  - apply Z.mod_small. lia.
Qed.

Lemma wint_mod32 : forall rc, - 2^31 <= rc < 2^31 -> bv_unsigned (wint rc) mod 2^32 = rc mod 2^32.
Proof.
  intros rc Hrc. unfold wint, wz. rewrite unsigned_lit by (apply Z.mod_pos_bound; lia).
  change (2^64) with (2^32 * 2^32). rewrite Z.rem_mul_r by lia. rewrite Z.mul_comm, Z.mod_add by lia. apply Z.mod_mod. lia.
Qed.

Lemma wint_small : forall rc, 0 <= rc < 2^64 -> wint rc = wz rc.
Proof. intros rc H. unfold wint. rewrite Z.mod_small by lia. reflexivity. Qed.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Notation za := the_zapi.
Notation zd := the_zapiD.
#[local] Transparent the_zapi the_zapiD.

Record ticx : Type := mkTicx {
  ti_ra : word; ti_sp : word; ti_gp : word; ti_tp : word;
  ti_S0 : word; ti_S1 : word; ti_S2 : word; ti_S3 : word; ti_S4 : word; ti_S5 : word; ti_S6 : word; ti_S7 : word;
  ti_S8 : word; ti_S9 : word; ti_S10 : word; ti_S11 : word;
  ti_LB : list block; ti_D : Z; ti_C : Z; ti_cl : Z; ti_d : list Z; ti_cc : list Z; ti_cp : bptr; ti_dictId : Z;
  ti_lo : Z; ti_B : Z; ti_canary : word }.

Record tiv : Type := mkTiv { iv_m0 : mem; iv_s0 : PState; iv_pst : bptr; iv_As : Z; iv_up : bptr; iv_U : Z }.

Record tihyp (X : ticx) : Prop := mkTihyp {
  th_INC : In (ti_cp X, ti_C X, ti_cl X) (ti_LB X);
  th_DLEN : 1 <= zlength (ti_d X) <= ZDH_MAX;
  th_DR : Forall (fun c => 0 <= c < 256) (ti_d X);
  th_CCR : Forall (fun c => 0 <= c < 256) (ti_cc X);
  th_CCL : zlength (ti_cc X) = ti_cl X;
  th_CL31 : ti_cl X < 2^31;
  th_DID : 0 <= ti_dictId X < 2^64;
  th_SPB : bv_unsigned (ti_sp X) <= ti_B X;
  th_B63 : ti_B X < 2^63;
  th_LOC : alloc_ceiling <= ti_lo X;
  th_LOG : GLOBALS_TOP <= ti_lo X;
  th_LOSP : ti_lo X <= bv_unsigned (ti_sp X) - ZDH_TEST_STACK;
  th_TP : ti_tp X = wz RATP;
  th_SP16 : bv_unsigned (ti_sp X) mod 16 = 0;
  th_D0 : 0 < ti_D X;
  th_D63 : ti_D X + zlength (ti_d X) < 2^63;
  th_CR : rblock_range (ti_C X) (ti_cl X);
  th_DC : ti_D X + zlength (ti_d X) <= ti_C X \/ ti_C X + ti_cl X <= ti_D X;
  th_DBLK : exists bd, In bd (ti_LB X) /\ blk_addr bd <= ti_D X /\ ti_D X + zlength (ti_d X) <= blk_addr bd + blk_size bd;
  th_LBR : forall b, In b (ti_LB X) -> rblock_range (blk_addr b) (blk_size b) }.

Record tilib (R : zreps) : Prop := mkTilib {
  tl_ER : zr_i R = zr_i_def;
  tl_IINIT : inflateInit_stmt R;
  tl_INFL : inflate_stmtGN R;
  tl_ISETD : inflateSetDictionary_stmt R;
  tl_IEND : inflateEnd_stmt R;
  tl_RCALLOC : rcalloc_stmt;
  tl_RFREE : rfree_stmt;
  tl_CHK : @check_err_stmtD PState;
  tl_FWR : @fwrite_diag_stmt PState;
  tl_HFRAME : RHEAP_frame_stmt;
  tl_HBR : RHEAP_block_range_stmt;
  tl_HND : RHEAP_blocks_nodup_stmt;
  tl_HBD : RHEAP_blocks_disjoint_stmt }.

Section TI.
  Variable R : zreps.
  Hypothesis TL : tilib R.
  Variable X : ticx.
  Hypothesis HX : tihyp X.
  Variable V : tiv.

  Local Notation ra := (ti_ra X). Local Notation sp := (ti_sp X). Local Notation gp := (ti_gp X). Local Notation tp := (ti_tp X).
  Local Notation S0 := (ti_S0 X). Local Notation S1 := (ti_S1 X). Local Notation S2 := (ti_S2 X). Local Notation S3 := (ti_S3 X).
  Local Notation S4 := (ti_S4 X). Local Notation S5 := (ti_S5 X). Local Notation S6 := (ti_S6 X). Local Notation S7 := (ti_S7 X).
  Local Notation S8 := (ti_S8 X). Local Notation S9 := (ti_S9 X). Local Notation S10 := (ti_S10 X). Local Notation S11 := (ti_S11 X).
  Local Notation LB := (ti_LB X). Local Notation D := (ti_D X). Local Notation C := (ti_C X). Local Notation cl := (ti_cl X).
  Local Notation d := (ti_d X). Local Notation cc := (ti_cc X). Local Notation cp := (ti_cp X). Local Notation dictId := (ti_dictId X).
  Local Notation lo := (ti_lo X). Local Notation B := (ti_B X). Local Notation canary := (ti_canary X).
  Local Notation m0 := (iv_m0 V). Local Notation s0 := (iv_s0 V). Local Notation pst := (iv_pst V). Local Notation As := (iv_As V).
  Local Notation up := (iv_up V). Local Notation U := (iv_U V).
  Notation usp := (bv_unsigned sp).
  Notation SS := (usp + -152).
  Notation n := (zlength d).
  Notation dict := (dictD d).

  Local Ltac tictx :=
    pose proof (tl_ER R TL) as ER; pose proof (tl_IINIT R TL) as IINIT; pose proof (tl_INFL R TL) as INFL; pose proof (tl_ISETD R TL) as ISETD;
    pose proof (tl_IEND R TL) as IEND; pose proof (tl_RCALLOC R TL) as RCALLOC; pose proof (tl_RFREE R TL) as RFREE; pose proof (tl_CHK R TL) as CHK;
    pose proof (tl_FWR R TL) as FWR; pose proof (tl_HFRAME R TL) as HFRAME; pose proof (tl_HBR R TL) as HBR; pose proof (tl_HND R TL) as HND;
    pose proof (tl_HBD R TL) as HBD;
    pose proof (th_INC X HX) as INC; pose proof (th_DLEN X HX) as DLEN; pose proof (th_DR X HX) as DR; pose proof (th_CCR X HX) as CCR;
    pose proof (th_CCL X HX) as CCL; pose proof (th_CL31 X HX) as CL31; pose proof (th_DID X HX) as DID; pose proof (th_SPB X HX) as SPB;
    pose proof (th_B63 X HX) as B63; pose proof (th_LOC X HX) as LOC; pose proof (th_LOG X HX) as LOG; pose proof (th_LOSP X HX) as LOSP;
    pose proof (th_TP X HX) as TP; pose proof (th_SP16 X HX) as SP16; pose proof (th_D0 X HX) as D0; pose proof (th_D63 X HX) as D63;
    pose proof (th_CR X HX) as CR; pose proof (th_DC X HX) as DC; pose proof (th_DBLK X HX) as DBLK; pose proof (th_LBR X HX) as LBR.

  Lemma norm8_d : norm8 d = d. Proof using TL HX. tictx. apply norm8_id. exact DR. Qed.

  Lemma dict_len : 0 <= zlength dict <= 255 /\ zlength dict <= n.
  Proof using TL HX.
      tictx.
    pose proof (pbyte_range d DR) as HP.
    unfold dictD, dictlen. generalize HP. generalize (pbyte d). intros p Hp.
    unfold Prelim.ztake, Prelim.zlength, ZIface.zlength in *. rewrite length_firstn.
    destruct (Z.ltb_spec (Z.of_nat (length d)) p); lia.
  Qed.
  Lemma dict_bytes : Forall (fun c => 0 <= c < 256) dict.
  Proof using TL HX. tictx. unfold dictD, Prelim.ztake. apply Forall_firstn. exact DR. Qed.

  Notation XX := [LXW_STDERR].

  Definition FRLO (mm : mem) : Prop := exists j0 : list byte, rw_cells usegs mm (usp + -160) [CB 8 j0].
  Definition FRHI (mm : mem) : Prop := rw_cells usegs mm (usp + -40) [C8 S3; C8 S2; C8 S1; C8 S0; C8 ra].

  Lemma client_inner0 : forall a, lx_client LB usp XX a -> lx_client LB (usp + -160) [(SS, SS + ZS_SIZEOF)] a.
  Proof using TL HX.
      tictx.
    intros a [HXc Hc]. split.
    - cbn [rin_ivs fst snd]. intros [Hi|[]]. unfold ZS_SIZEOF in Hi. destruct Hc as [Hc|[(b & Hb & Hr)|[Hc _]]]; [lia| |].
      + destruct (LBR b Hb) as (_ & _ & _ & BC & _). unfold ZDH_TEST_STACK, ZH_TEST_STACK, LX_PRINTF_STACK in *. lia.
      + unfold ZDH_TEST_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in *. lia.
    - destruct Hc as [Hc|[Hc|Hc]]; [left; lia| right; left; exact Hc| right; right; exact Hc].
  Qed.

  Lemma client_innerU : forall (U0 u k : Z) a, rblock_range U0 n ->
    (forall b, In b LB -> blk_addr b + blk_size b <= U0 \/ U0 + n <= blk_addr b) -> 0 <= u -> 0 <= k -> u + k <= n ->
    lx_client LB usp XX a -> lx_client LB (usp + -160) [(SS, SS + ZS_SIZEOF); (U0 + u, U0 + u + k)] a.
  Proof using TL HX.
      tictx.
    intros U0 u k a UR SEPU Hu Hk Huk [HXc Hc]. pose proof UR as (_ & _ & _ & UC & UI). split.
    - cbn [rin_ivs fst snd]. intros [Hi|[Hi|[]]].
      + unfold ZS_SIZEOF in Hi. destruct Hc as [Hc|[(b & Hb & Hr)|[Hc _]]]; [lia| |].
        * destruct (LBR b Hb) as (_ & _ & _ & BC & _). unfold ZDH_TEST_STACK, ZH_TEST_STACK, LX_PRINTF_STACK in *. lia.
        * unfold ZDH_TEST_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in *. lia.
      + destruct Hc as [Hc|[(b & Hb & Hr)|[Hc _]]]; [unfold ZDH_TEST_STACK, ZH_TEST_STACK, LX_PRINTF_STACK in *; lia| |].
        * pose proof (SEPU b Hb). lia.
        * lia.
    - destruct Hc as [Hc|[Hc|Hc]]; [left; lia| right; left; exact Hc| right; right; exact Hc].
  Qed.

  Lemma pres_munch : forall W m m', munch W m m' -> wmono usegs m m' ->
    (forall a, usp <= a \/ (0x2c000 <= a < 0x5f000 /\ ~ stderr_addr a)
               \/ (a < lo /\ (a < 0x10000 \/ 0x5f000 <= a)) -> outside W a) ->
    lx_pres LB usp XX m m'.
  Proof using TL HX.
      tictx.
    intros W m m' MU WM HW. eapply lx_pres_of_munch; [exact MU| exact WM|]. intros a [HXc [Ha|[(b & Hb & Hr)|[Ha _]]]]; apply HW.
    - left. exact Ha.
    - right; right. destruct (LBR b Hb) as (_ & _ & _ & BC & BI). split; [lia|]. lia.
    - right; left. split; [exact Ha|]. intros Hs. apply HXc. cbn [rin_ivs]. left. unfold LXW_STDERR, LX_STDERR_FILE, stderr_addr in *. cbn [fst snd]. lia.
  Qed.

    Definition EINV (m : mem) (s : PState) (fc : bv 32) (OW : list block) : Prop :=
      (exists errv, lx_env m s OW ((up, U, n) :: LB) (Z_to_bv 64 (usp + -160)) tp B lo errv canary)
      /\ FRLO m /\ FRHI m /\ zd_statics m D d dictId /\ bytes_at usegs m D (to_bytes d) /\ u8arr usegs m C (to_bytes cc)
      /\ lx_pres LB usp XX m0 m /\ ps_so s = ps_so s0 /\ ps_fa s = ps_fa s0 /\ frm0 fc
      /\ rblock_range U n /\ (forall b, In b LB -> blk_addr b + blk_size b <= U \/ U + n <= blk_addr b).

    Definition IINV (m : mem) (s : PState) (fc : bv 32) (x : idst zd) (w : option bptr) (Aw : Z) : Prop :=
      EINV m s fc (iblocks w Aw pst As)
      /\ (exists (p1 p2 : list byte) (k : Z),
            0 <= zs_total_in (iz_z (ids_is x)) <= k /\ k <= cl
            /\ rw_cells usegs m SS (zs_pub (C + k) (cl - k) (zs_total_in (iz_z (ids_is x))) (U + zlength (ids_out x)) (ids_ao x)
                                        (zs_total_out (iz_z (ids_is x))) p1 p2)
            /\ ids_inp x = ZIface.zskipn k cc)
      /\ zlength (ids_out x) + ids_ao x = n /\ 0 <= ids_ao x
      /\ zs_total_out (iz_z (ids_is x)) = zlength (ids_out x)
      /\ zr_i R m SS (iblocks w Aw pst As) (ids_is x)
      /\ u8arr usegs m U (to_bytes (uncomprD zd n x))
      /\ JX (ids_is x).

    Definition IEXIT (m : mem) (s : PState) (fc : bv 32) (x : idst zd) (w : option bptr) (Aw : Z) : Prop :=
      EINV m s fc (iblocks w Aw pst As)
      /\ (exists ni ai ti no ao to p1 p2, rw_cells usegs m SS (zs_pub ni ai ti no ao to p1 p2))
      /\ zr_i R m SS (iblocks w Aw pst As) (ids_is x)
      /\ u8arr usegs m U (to_bytes (uncomprD zd n x))
      /\ zlength (ids_out x) <= n
      /\ JX (ids_is x).

    Lemma cells_lx : forall XX0 m m' (A : Z) cs LB', lx_pres LB' (usp + -160) XX0 m m' -> rw_cells usegs m A cs ->
      (forall a, A <= a < A + Z.of_nat (cells_size cs) -> lx_client LB' (usp + -160) XX0 a) -> rw_cells usegs m' A cs.
    Proof using TL HX. tictx. intros XX0 m m' A cs LB' LXP H HC. eapply rw_cells_agree; [exact (agree_of_lx_pres _ _ _ _ _ LXP)| exact H| exact HC]. Qed.

    Ltac stackc := apply stack_client; [lia| cbn [rin_ivs fst snd]; unfold ZS_SIZEOF; lia].

    Lemma einv_step : forall m m' s s' fc fc' OW OW' u k,
      EINV m s fc OW -> 0 <= u -> 0 <= k -> u + k <= n ->
      lx_post_env m m' s s' OW' ((up, U, n) :: LB) (Z_to_bv 64 (usp + -160)) tp B lo canary [(SS, SS + ZS_SIZEOF); (U + u, U + u + k)] fc' ->
      EINV m' s' fc' OW'.
    Proof using TL HX V.
      tictx.
      intros m m' s s' fc fc' OW OW' u k ((errv & ENV) & (j0 & FRL) & FRH & ZST & DBY & CARR & PRES & ESO & EFA & FRM & UR & SEPU) Hu Hk Huk (ENV' & FRM' & LXP & ESO' & EFA').
      pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
      unfold ZDH_TEST_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
      rewrite unsigned_lit in LXP by lia.
      pose proof CR as (C0 & _ & _ & CC & CI). pose proof UR as (U0 & _ & _ & UC & UI). destruct DBLK as (bd & INBD & BD1 & BD2).
      pose proof (LBR bd INBD) as (_ & _ & _ & BDC & _). pose proof (SEPU bd INBD) as BDU.
      unfold EINV. split; [exact ENV'|].
      split. { exists j0. eapply cells_lx; [exact LXP| exact FRL|]. intros a Ha. cbn in Ha. stackc. }
      split. { unfold FRHI in *. eapply cells_lx; [exact LXP| exact FRH|]. intros a Ha. cbn in Ha. stackc. }
      split. { unfold zd_statics in *. eapply cells_lx; [exact LXP| exact ZST|]. intros a Ha. cbn in Ha. split.
               - cbn [rin_ivs fst snd]. unfold ZS_SIZEOF, ZDH_STATICS in *. lia.
               - right; right. unfold ZDH_STATICS, ralloc_static, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RLIBC, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RCTX, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RERRNO, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RSSP_GUARD, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RGOT_SSP in *. lia. }
      split. { eapply bytes_at_agree; [exact (agree_of_lx_pres _ _ _ _ _ LXP)| exact DBY|]. intros a Ha. rewrite to_bytes_len in Ha.
               eapply block_client; [right; exact INBD| unfold zlength in *; lia| cbn [rin_ivs fst snd]; unfold ZS_SIZEOF, zlength in *; lia]. }
      split. { eapply u8arr_agree; [exact (agree_of_lx_pres _ _ _ _ _ LXP)| exact CARR|]. intros a Ha. rewrite to_bytes_len in Ha.
               pose proof (SEPU _ INC) as SC. cbn [blk_addr blk_size fst snd] in SC.
               eapply block_client; [right; exact INC| cbn [blk_addr blk_size fst snd]; unfold zlength in *; lia| cbn [rin_ivs fst snd]; unfold ZS_SIZEOF, zlength in *; lia]. }
      split. { eapply lx_pres_trans; [exact PRES|]. eapply lx_pres_sub; [exact LXP|]. intros a Ha.
               destruct (client_innerU U u k a UR SEPU Hu Hk Huk Ha) as [HXc Hc]. split; [exact HXc|].
               destruct Hc as [Hc|[(b & Hb & Hr)|Hc]]; [left; exact Hc| right; left; exists b; split; [right; exact Hb| exact Hr]| right; right; exact Hc]. }
      split; [rewrite ESO'; exact ESO|]. split; [rewrite EFA'; exact EFA|]. split; [exact FRM'|]. split; [exact UR| exact SEPU].
    Qed.

    Lemma zri_pub : forall m m' LBz is, (forall b, In b LBz -> rblock_range (blk_addr b) (blk_size b)) ->
      zr_i R m SS LBz is -> munch [(SS, SS + 48)] m m' -> wmono usegs m m' -> zr_i R m' SS LBz is.
    Proof using TL HX.
      tictx.
      intros m m' LBz is LBZR ZR MU WM. refine (Private.keep SS (in_block LBz)
      (Private.direct in_block (zr_i R) usegs (zr_i_frame R) SS LBz is) m m' (fun _ H => H) ZR _).
    intros a Ha Hin. refine (proj1 (agree_on_of_munch _ _ _ MU WM a Ha _)). cbn [outside]. split; [| exact I].
      destruct Hin as [Hin|(b & Hb & Hr)]; [unfold ZS_PUB, ZS_SIZEOF in *; lia|].
      destruct (LBZR b Hb) as (_ & _ & _ & BC & _). unfold ZDH_TEST_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, ZS_PUB in *. lia.
    Qed.

    Lemma zri_adler : forall m LBz is, zr_i R m SS LBz is ->
      exists (c0 c1 c2 c3 : word) (dt : word) (p3 : list byte) (resv : word),
        rw_cells usegs m (SS + 48) [C8 c0; C8 c1; C8 c2; C8 c3; C8 (Z_to_bv 64 0); C4 dt; CB 4 p3; C8 (Z_to_bv 64 (zs_adler (iz_z is))); C8 resv].
    Proof using TL HX.
      tictx.
      intros m LBz is ZR. rewrite ER in ZR. destruct ZR as (s_a & L & w & sp_ & ES & _ & _ & [(dt & p3 & resv & HZ) _] & _).
      rewrite ES in HZ. unfold izs_priv_cells in HZ.
      do 7 eexists. exact HZ.
    Qed.

    Lemma einv_print : forall m m' s fc fc' OW,
      EINV m s fc OW -> munch [(lo, usp + -160); (RSTDERR, RSTDERR + 232)] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
      stk usegs m' lo (usp + -160) -> stderr_wfile0 m' -> frm0 fc' -> EINV m' s fc' OW.
    Proof using TL HX V.
      tictx.
      intros m m' s fc fc' OW ((errv & ENV) & (j0 & FRL) & FRH & ZST & DBY & CARR & PRES & ESO & EFA & FRM & UR & SEPU) MU WM MI' ST' SEW' FRM'.
      pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
      unfold ZDH_TEST_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
      assert (E160 : bv_unsigned (Z_to_bv 64 (usp + -160)) = usp + -160) by (apply unsigned_lit; lia).
      pose proof CR as (C0 & _ & _ & CC & CI). destruct DBLK as (bd & INBD & BD1 & BD2).
      pose proof (LBR bd INBD) as (_ & _ & _ & BDC & BDI).
      pose proof (agree_on_of_munch _ _ _ MU WM) as AG.
      unfold EINV. split.
      { exists errv. eapply (lx_env_munch_se _ m m'); [exact HFRAME| exact ENV| exact MU| exact WM| exact MI'| rewrite E160; exact ST'| rewrite E160; lia| | | exact SEW'].
        - constructor; [left; cbn [fst]; lia|]. constructor; [| constructor]. right; left. cbn [fst snd].
          unfold OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RLIBC, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RCTX, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RSSP_GUARD, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RGOT_SSP. lia.
        - intros a Ha. cbn [outside]. unfold stderr_addr in Ha. lia. }
      split. { exists j0. eapply rw_cells_agree; [exact AG| exact FRL|]. intros a Ha. cbn in Ha. cbn [outside]. lia. }
      split. { unfold FRHI in *. eapply rw_cells_agree; [exact AG| exact FRH|]. intros a Ha. cbn in Ha. cbn [outside]. lia. }
      split. { unfold zd_statics, ZDH_STATICS in *. eapply rw_cells_agree; [exact AG| exact ZST|]. intros a Ha. cbn in Ha. cbn [outside]. lia. }
      split. { eapply bytes_at_agree; [exact AG| exact DBY|]. intros a Ha. rewrite to_bytes_len in Ha. cbn [outside]. unfold zlength in *. lia. }
      split. { eapply u8arr_agree; [exact AG| exact CARR|]. intros a Ha. rewrite to_bytes_len in Ha. cbn [outside]. unfold zlength in *. lia. }
      split. { eapply lx_pres_trans; [exact PRES|]. eapply pres_munch; [exact MU| exact WM|]. intros a Ha. cbn [outside]. unfold stderr_addr in Ha. lia. }
      split; [exact ESO|]. split; [exact EFA|]. split; [exact FRM'|]. split; [exact UR| exact SEPU].
    Qed.

    Notation POST := (rtest_dict_inflate_post ra sp gp tp S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 s0 LB lo B canary m0).

    Lemma ti_tail_core : forall s LK (x1 t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v t3 t4 t5 t6 : word) F fc m (scs : list cell) errv,
      FRLO m -> FRHI m -> lx_pres LB usp XX m0 m -> ps_so s = ps_so s0 -> ps_fa s = ps_fa s0 -> frm0 fc ->
      lx_env m s LK LB (Z_to_bv 64 (usp + -160)) tp B lo errv canary ->
      rw_cells usegs m SS scs -> cells_size scs = 112%nat -> (length LK <= 3)%nat ->
      evt usegs (POST tt s)
        (MS (mkR x1 (wz (usp + -160)) gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
            F (wz 0x163cc) fc None m (seg_rom usegs)).
    Proof using TL HX V.
      tictx.
      intros until errv. intros (j0 & FRL) FRH PRES ESO EFA FRM ENV STR SZ LKL.
      pose proof ENV as (_ & _ & _ & _ & _ & _ & _ & _ & ST & _ & _ & _ & _ & MI).
      pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
      unfold ZDH_TEST_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
      assert (E160 : bv_unsigned (Z_to_bv 64 (usp + -160)) = usp + -160) by (apply unsigned_lit; lia). rewrite E160 in ST.
      unfold FRHI in FRH. cbv beta delta [MallocRep.wz].
      do 7 zstep.
      assert (FALL : rw_cells usegs m (usp + -160) ([CB 8 j0] ++ scs ++ [C8 S3; C8 S2; C8 S1; C8 S0; C8 ra])).
      { apply (proj2 (rw_cells_app usegs _ _ _ _)). split; [exact FRL|]. apply (proj2 (rw_cells_app usegs _ _ _ _)).
        cbn [cells_size csize Nat.add]. rewrite SZ. split; [eapply rw_cells_addr_eq; [exact STR| lia]| eapply rw_cells_addr_eq; [exact FRH| lia]]. }
      eapply stk_release in FALL; [| exact ST| lia]. rewrite !cells_size_app, SZ in FALL. cbn [cells_size csize Nat.add] in FALL.
      replace (usp + -160 + Z.of_nat (8 + (112 + 40))) with usp in FALL by lia.
      zstep.
      apply evt_done. unfold rtest_dict_inflate_post.
      do 15 eexists. exists F, fc, m, LK. split; [reflexivity|]. split; [| exact LKL].
      unfold lx_post_env. split; [exists errv; eapply lx_env_sp; [exact ENV| exact FALL| exact SPB]|].
      split; [exact FRM|]. split; [exact PRES|]. split; [exact ESO| exact EFA].
    Qed.

    Lemma ti_tail : forall s LK OW (x1 t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v t3 t4 t5 t6 : word) F fc m (scs : list cell) errv,
      EINV m s fc OW ->
      lx_env m s LK LB (Z_to_bv 64 (usp + -160)) tp B lo errv canary ->
      rw_cells usegs m SS scs -> cells_size scs = 112%nat -> (length LK <= 3)%nat ->
      evt usegs (POST tt s)
        (MS (mkR x1 (wz (usp + -160)) gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
            F (wz 0x163cc) fc None m (seg_rom usegs)).
    Proof using TL HX V.
      tictx.
      intros until errv. intros (_ & FRL & FRH & _ & _ & _ & PRES & ESO & EFA & FRM & _) ENV STR SZ LKL.
      eapply ti_tail_core; eassumption.
    Qed.

    Lemma stream_cells : forall m LBz is, zr_i R m SS LBz is ->
      (exists ni ai ti no ao to p1 p2, rw_cells usegs m SS (zs_pub ni ai ti no ao to p1 p2)) ->
      exists scs, rw_cells usegs m SS scs /\ cells_size scs = 112%nat.
    Proof using TL HX.
      tictx.
      intros m LBz is ZR (ni & ai & ti & no & ao & to & p1 & p2 & PUB). destruct (zr_i_stream R _ _ _ _ ZR) as [j PRIV].
      exists (zs_pub ni ai ti no ao to p1 p2 ++ [CB 64 j]). split; [| reflexivity].
      apply (proj2 (rw_cells_app usegs _ _ _ _)). split; [exact PUB|]. eapply rw_cells_addr_eq; [exact PRIV|]. unfold ZS_PUB. cbn. lia.
    Qed.

    Lemma env_leak : forall m s OW errv, lx_env m s OW ((up, U, n) :: LB) (Z_to_bv 64 (usp + -160)) tp B lo errv canary ->
      lx_env m s (OW ++ [(up, U, n)]) LB (Z_to_bv 64 (usp + -160)) tp B lo errv canary.
    Proof using TL HX V. tictx. intros m s OW errv (HP & REST). split; [rewrite <- app_assoc; exact HP| exact REST]. Qed.

    Lemma iblocks_len : forall w Aw, (length (iblocks w Aw pst As ++ [(up, U, n)]) <= 3)%nat.
    Proof using TL HX V. tictx. intros [q|] Aw; cbn; lia. Qed.

    Lemma ti_check : forall (rc : Z) s OW (x1 t0 t1 t2 s0v s1v a0 a1 a2 a4 a5 a6 a7 s2v s3v t3 t4 t5 t6 : word) F fc m (scs : list cell),
      - 2^31 <= rc < 2^31 ->
      EINV m s fc OW -> rw_cells usegs m SS scs -> cells_size scs = 112%nat -> (length (OW ++ [(up, U, n)]) <= 3)%nat ->
      implM usegs (stderr_fprintf [msg_err N_inflate_dict rc]) s POST
        (MS (mkR x1 (wz (usp + -160)) gp tp t0 t1 t2 s0v s1v a0 a1 a2 (wint rc) a4 a5 a6 a7 s2v s3v S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
            F (wz 0x162f8) fc None m (seg_rom usegs)).
    Proof using TL HX V.
      tictx.
      intros until scs. intros RCR EI STR SZ LKL.
      pose proof EI as ((errv & ENV) & _ & _ & _ & _ & _ & _ & _ & _ & FRM & _).
      pose proof ENV as (_ & (GS1 & GS2) & _ & SEW & SSP & _ & _ & _ & ST & _ & _ & _ & _ & MI).
      pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
      unfold ZDH_TEST_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
      assert (E160 : bv_unsigned (Z_to_bv 64 (usp + -160)) = usp + -160) by (apply unsigned_lit; lia).
      unfold LX_GOT_STDERR, LX_STDERR_PTR, LX_STDERR_FILE in GS1, GS2. cbv beta delta [MallocRep.wz] in GS1, GS2 |- *.
      unfold implM. iprefix.
      do 8 zstep. zstep. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm s POST msx) end.
      eapply (Printf_pieces.implM_post_evt usegs).
      { eapply (CHK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m s lo canary 0x103f9 N_inflate_dict rc);
          [ exact SEW | reflexivity | reflexivity | reflexivity
          | exists [105; 110; 102; 0; 98]; unfold harness_namesD; cbn [In]; do 4 right; left; reflexivity
          | exact RCR | apply wint_mod32; exact RCR
          | first [exact ST | pose proof ST as ST'; rewrite E160 in ST'; exact ST'] | rewrite ?E160; unfold FPRINTF_DEPTH; lia | unfold GLOBALS_TOP; lia | rewrite ?E160; lia
          | exact SSP | exact MI | exact FRM ]. }
      cbv beta. intros [] s3 ms3 PO3.
      destruct PO3 as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F3 & fc3 & m3 & -> & MU3 & WM3 & MI3 & FRM3 & FREG3 & ST3 & SEW3 & SSP3 & ->).
      rewrite E160 in MU3, ST3.
      replace (ret_pc (Z_to_bv 64 0x163a8)) with (Z_to_bv 64 0x163a8) by (symmetry; rpc).
      pose proof (einv_print _ _ _ _ fc3 _ EI MU3 WM3 MI3 ST3 SEW3 FRM3) as EI3.
      assert (STR3 : rw_cells usegs m3 SS scs).
      { eapply rw_cells_agree; [exact (agree_on_of_munch _ _ _ MU3 WM3)| exact STR|]. intros a Ha. rewrite SZ in Ha. cbn [outside]. lia. }
      pose proof EI3 as ((errv3 & ENV3) & _).
      zstep.
      eapply (ti_tail _ (OW ++ [(up, U, n)]) OW); [exact EI3| apply env_leak; exact ENV3| exact STR3| exact SZ| exact LKL].
    Qed.

    Lemma ti_fwrite : forall (An : Z) (msg : list Z) (pc : Z) s OW (x1 t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v t3 t4 t5 t6 : word) F fc m (scs : list cell),
      ro_bytes_b usegs An (zb msg) = true -> Forall (fun c => 0 <= c < 256) msg -> 0 < zlength msg < 64 -> 0x10000 <= An -> An + zlength msg <= 0x2c000 ->
      EINV m s fc OW -> rw_cells usegs m SS scs -> cells_size scs = 112%nat -> (length (OW ++ [(up, U, n)]) <= 3)%nat ->

      (forall (Q : machine_state -> Prop) (mm : mem), lx_statics mm -> mem_inv usegs mm ->
         evt usegs Q (MS (mkR x1 (wz (usp + -160)) gp tp t0 t1 t2 s0v s1v (wz An) (wz (zlength msg)) a2 (wz RSTDERR) a4 a5 a6 a7 s2v s3v S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
                         F (wz 0x163c4) fc None mm (seg_rom usegs)) ->
         evt usegs Q (MS (mkR x1 (wz (usp + -160)) gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
                         F (wz pc) fc None mm (seg_rom usegs))) ->
      implM usegs (stderr_fwrite msg) s POST
        (MS (mkR x1 (wz (usp + -160)) gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
            F (wz pc) fc None m (seg_rom usegs)).
    Proof using TL HX V.
      tictx.
      intros until scs. intros ROB MR ML ALO AHI EI STR SZ LKL LOAD.
      pose proof EI as ((errv & ENV) & _ & _ & _ & _ & _ & _ & _ & _ & FRM & _).
      pose proof ENV as (_ & LXS & _ & SEW & SSP & _ & _ & _ & ST & _ & _ & _ & _ & MI).
      pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
      unfold ZDH_TEST_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
      assert (E160 : bv_unsigned (Z_to_bv 64 (usp + -160)) = usp + -160) by (apply unsigned_lit; lia).
      assert (MLn : 0 < Z.of_nat (length msg) < 64) by exact ML.
      unfold implM. iprefix. eapply LOAD; [exact LXS| exact MI|]. cbv beta delta [MallocRep.wz].
      zstep. zstep. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm s POST msx) end.
      eapply (Printf_pieces.implM_post_evt usegs).
      { eapply (FWR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m s lo canary msg);
          rewrite ?unsigned_lit by lia;
          [ exact SEW
          | apply (fmt_bytes_at m An msg MI ROB); cbv beta delta [ZIface.zlength Prelim.zlength]; lia
          | exact MR | cbv beta delta [ZIface.zlength Prelim.zlength]; lia
          | reflexivity | reflexivity | reflexivity
          | first [exact ST | pose proof ST as ST'; rewrite E160 in ST'; exact ST'] | rewrite ?E160; unfold FWRITE_DEPTH; lia | unfold GLOBALS_TOP; lia
          | left; rewrite ?E160; cbv beta delta [ZIface.zlength Prelim.zlength]; lia | left; cbv beta delta [ZIface.zlength Prelim.zlength]; lia
          | exact SSP | exact MI ]. }
      cbv beta. intros [] s8 ms8 PO8.
      destruct PO8 as (g0 & g1 & g2 & h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & g3 & g4 & g5 & g6 & m8 & -> & MU8 & WM8 & MI8 & ST8 & SEW8 & SSP8 & ->).
      rewrite ?E160 in MU8, ST8.
      replace (ret_pc (Z_to_bv 64 0x163cc)) with (Z_to_bv 64 0x163cc) by (symmetry; rpc).
      pose proof (einv_print _ _ _ _ fc _ EI MU8 WM8 MI8 ST8 SEW8 FRM) as EI8.
      assert (STR8 : rw_cells usegs m8 SS scs).
      { eapply rw_cells_agree; [exact (agree_on_of_munch _ _ _ MU8 WM8)| exact STR|]. intros a Ha. rewrite SZ in Ha. cbn [outside]. lia. }
      pose proof EI8 as ((errv8 & ENV8) & _).
      eapply (ti_tail _ (OW ++ [(up, U, n)]) OW); [exact EI8| apply env_leak; exact ENV8| exact STR8| exact SZ| exact LKL].
    Qed.
End TI.
End WithCeiling0.
