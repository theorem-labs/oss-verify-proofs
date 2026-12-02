(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP MonadX.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.MallocP Require Import RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim STree Malloc Monad Stdio ZApi ZHarness ZTarget ZApiC ZApiF ZHarnessF ZInstF ZApiOkF ZTargetF Target Driver Prog.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Layout Exit Startup_glue Printf_lib Printf_stdio_iface Stdio_iface F_fprintf F_vsnprintf Zlib_iface Driver_iface Drv_kit Zh_kit Zf_stderr Zc_iface.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require ZIface InflateState Inflate HarnessSmall ZApiInst ZInflF ZSyncInst ZApiInstF RefZApi RefInflateSafeD InflateCall ZApiOk ZSyncPreF.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Zf_h_smodel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation psegs := Image.psegs.
Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.
(* the API instance stays folded: its model functions must not be unfolded on symbolic input by cbn / the unifier *)
(* ---- the model facts of the walk, in the API's vocabulary.  the_zapiF is transparent in this part only. ---- *)

(* what the walk needs to know of a state the relation R holds for *)
Definition zf_inv (x : ISF the_zapiF) : Prop :=
  RefInflateSafeD.INV (ZApiInst.iz_s x)
  /\ InflateState.is_wbits (ZApiInst.iz_s x) = InflateState.is_reqbits (ZApiInst.iz_s x)
  /\ InflateState.is_wbits (ZApiInst.iz_s x) <> 0
  /\ InflateState.is_reqwrap (ZApiInst.iz_s x) = 5.

(* what inflateSync's statement asks of the state it is called on (P/Zc_iface inflateSync_stmtF), apart from zf_inv *)
Definition zf_sync_ready (x : ISF the_zapiF) : Prop :=
  InflateState.is_flags (ZApiInst.iz_s x) = 0 /\ InflateState.is_mode (ZApiInst.iz_s x) <> InflateState.DICT
  /\ InflateState.is_mode (ZApiInst.iz_s x) <> InflateState.MEM /\ InflateState.is_bits (ZApiInst.iz_s x) < 40
  /\ InflateState.is_reqwrap (ZApiInst.iz_s x) = 5.

(* the instance's inflate and init are the model's.  Stated on VARIABLES and used by rewriting, so that no proof term
   asks the kernel to convert a call on the concrete init state (that conversion runs the model: the Qed of edition
   25 did not end) *)
Lemma zfe_inflate : forall c (x : ISF the_zapiF) ain aout ok fl,
  if_inflate the_zapiF c x ain aout ok fl = ZInflF.zi_inflateF c x ain aout ok fl.
Proof. intros. unfold the_zapiF, ZApiInstF.zinstF. cbn [if_inflate]. reflexivity. Qed.

Lemma zfe_init : if_init the_zapiF = ZApiInst.zi_init.
Proof. unfold the_zapiF, ZApiInstF.zinstF. cbn [if_init]. reflexivity. Qed.

Lemma zfm_sync_pre : forall (c : list Z) (ulen : Z) (x' : ISF the_zapiF) (ai' ao' : Z) (bs : list Z),
  if_inflate the_zapiF c (if_init the_zapiF) 2 ulen true Z_NO_FLUSH = (x', ai', ao', bs, Z_OK) ->
  2 <= zlength c -> 0 <= ulen < 2^32 -> zf_sync_ready x'.
Proof.
  intros c ulen x' ai' ao' bs E CL UL.
  rewrite zfe_inflate, zfe_init in E.
  exact (ZSyncPreF.zi_first_call_pre c ulen true x' ai' ao' bs E CL UL).
Qed.

Section RInv. Context {CE__ : Ceiling} {RN__ : RunRnd}.
(* the fact about the relation: a represented inflate state satisfies zf_inv *)
Definition zf_rinv (R : zreps) : Prop :=
  forall (m : mem) (S : Z) (LBz : list block) (is : ISF the_zapiF), zr_i R m S LBz is -> zf_inv is.
End RInv.

Lemma zfm_init_tot : if_total_in the_zapiF (if_init the_zapiF) = 0 /\ if_total_out the_zapiF (if_init the_zapiF) = 0.
Proof. split; vm_compute; reflexivity. Qed.

Lemma zfm_init_inv : RefInflateSafeD.INV (ZApiInst.iz_s (if_init the_zapiF)).
Proof.
  unfold the_zapiF, ZApiInstF.zinstF. cbn [if_init]. unfold ZApiInst.zi_init. cbn [ZApiInst.iz_s]. exact ZApiOk.INV_is0.
Qed.

(* the rc of inflate fits an int, whatever the state and the window answer (Z/InflateCall inflate_p_rc_range) *)
Lemma zfm_infl_rc : forall c (x : ISF the_zapiF) ain aout ok fl x' ai' ao' bs rc,
  if_inflate the_zapiF c x ain aout ok fl = (x', ai', ao', bs, rc) -> - 2^31 <= rc < 2^31.
Proof.
  intros c x ain aout ok fl x' ai' ao' bs rc E.
  unfold the_zapiF, ZApiInstF.zinstF in E. cbn [if_inflate] in E. unfold ZInflF.zi_inflateF in E. cbv zeta in E.
  pose proof (InflateCall.inflate_p_rc_range (ZApiInst.wans ok) (ZApiInst.iz_s x) (ZApiInst.zi_zcall c x ain aout) fl) as H.
  destruct (HarnessSmall.inflate_p (ZApiInst.wans ok) (ZApiInst.iz_s x) (ZApiInst.zi_zcall c x ain aout) fl) as [[s' zr] asked].
  cbn [fst snd] in H. cbv beta iota in E. apply (f_equal snd) in E. cbn [snd] in E. rewrite <- E. exact H.
Qed.

(* a Z_OK of inflate was not a call whose wanted window was refused (Z/InflateCall inflate_p_refused: that call
   returns Z_MEM_ERROR), so it is the call with the answer `true` *)
Lemma zfm_ok_true : forall c (x : ISF the_zapiF) ain aout (given : bool) fl x' ai' ao' bs,
  if_inflate the_zapiF c x ain aout (if if_wants_window the_zapiF c x ain aout fl then given else true) fl
    = (x', ai', ao', bs, Z_OK) ->
  if_inflate the_zapiF c x ain aout true fl = (x', ai', ao', bs, Z_OK).
Proof.
  intros c x ain aout given fl x' ai' ao' bs E.
  destruct (if_wants_window the_zapiF c x ain aout fl) eqn:W; [| exact E].
  destruct given; [exact E|]. exfalso.
  unfold the_zapiF, ZApiInstF.zinstF in E, W. cbn [if_inflate if_wants_window] in E, W.
  unfold ZInflF.zi_wantsF, ZApiInst.wans in W. cbv beta iota in W.
  unfold ZInflF.zi_inflateF, ZApiInst.wans in E. cbv beta iota zeta in E.
  pose proof (InflateCall.inflate_p_refused _ _ _ _ _ W) as H.
  destruct (HarnessSmall.inflate_p None (ZApiInst.iz_s x) (ZApiInst.zi_zcall c x ain aout) fl) as [[s' zr] asked].
  cbn [fst snd] in H. cbv beta iota in E. apply (f_equal snd) in E. cbn [snd] in E.
  rewrite H in E. vm_compute in E. discriminate E.
Qed.

Lemma zfm_infl_acct : forall c (x : ISF the_zapiF) ain aout fl x' ai' ao' bs,
  if_inflate the_zapiF c x ain aout true fl = (x', ai', ao', bs, Z_OK) ->
  RefInflateSafeD.INV (ZApiInst.iz_s x) -> Forall (fun b => 0 <= b < 256) c ->
  0 <= if_total_in the_zapiF x -> 0 <= ain -> if_total_in the_zapiF x + ain <= zlength c -> ain < 2^32 ->
  0 <= aout < 2^32 -> 0 <= if_total_out the_zapiF x -> if_total_out the_zapiF x + aout < 2^64 ->
  if_total_in the_zapiF x + ain < 2^64 ->
  ao' = aout - zlength bs /\ 0 <= zlength bs <= aout
  /\ if_total_in the_zapiF x' + ai' = if_total_in the_zapiF x + ain /\ 0 <= ai' <= ain
  /\ if_total_out the_zapiF x' = if_total_out the_zapiF x + zlength bs.
Proof.
  intros c x ain aout fl x' ai' ao' bs E HI Hb T0 A0 TA AH O0 TO0 TOH TIH.
  unfold the_zapiF, ZApiInstF.zinstF in *. cbn [if_inflate if_total_in if_total_out] in *.
  destruct (Zf_h_smodel.ts_infl_acct c x ain aout fl x' ai' ao' bs Z_OK E HI Hb T0 A0 TA AH O0 TO0 TOH TIH) as (P1 & P2 & _ & P4).
  destruct (P4 eq_refl) as (Q1 & Q2 & Q3).
  split; [exact P1|]. split; [exact P2|]. split; [exact Q1|]. split; [exact Q2| exact Q3].
Qed.

Lemma zfm_sync_acct : forall c (x : ISF the_zapiF) ain x' ai' rc,
  if_sync the_zapiF c x ain = (x', ai', rc) -> zf_inv x ->
  0 <= if_total_in the_zapiF x -> 0 <= ain -> if_total_in the_zapiF x + ain <= zlength c ->
  if_total_in the_zapiF x + ain < 2^64 ->
  - 2^31 <= rc < 2^31
  /\ (rc = Z_OK -> if_total_in the_zapiF x' + ai' = if_total_in the_zapiF x + ain /\ 0 <= ai' <= ain
                  /\ if_total_out the_zapiF x' = if_total_out the_zapiF x).
Proof.
  intros c x ain x' ai' rc E (HI & W1 & W2 & _) T0 A0 TA TH.
  unfold the_zapiF, ZApiInstF.zinstF in *. cbn [if_sync if_total_in if_total_out] in *.
  exact (Zf_h_smodel.ts_sync_acct c x ain x' ai' rc E HI W1 W2 T0 A0 TA TH).
Qed.

(* the rc of inflateEnd fits an int: iend_rc is Z_STREAM_ERROR or Z_OK *)
Lemma zfm_end_rc : forall x : ISF the_zapiF, - 2^31 <= if_end the_zapiF x < 2^31.
Proof.
  intros x. unfold the_zapiF, ZApiInstF.zinstF. cbn [if_end]. unfold HarnessSmall.iend_rc.
  destruct (Inflate.inflateStateCheck (ZApiInst.iz_s x)); vm_compute; split; congruence.
Qed.

(* ---- from here on the instance is opaque: the walk never computes with the model ---- *)
#[local] Opaque the_zapiF.
Ltac rpc := apply ret_pc_even; [lia| reflexivity].
Ltac nm n t := first [t | fail 100 "premise" n].
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_lia__].

Lemma msgf_should_range : Forall (fun c => 0 <= c < 256) MSGF_SHOULD.
Proof.
  apply Forall_forall. intros c Hc.
  assert (H : forallb (fun c => (0 <=? c) && (c <? 256)) MSGF_SHOULD = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. specialize (H c Hc). apply andb_prop in H. destruct H as [H1 H2].
  apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
Qed.

Lemma implM_if_ret : forall {A} (b : bool) (m : M PState (option A)) s (Q : option A -> PState -> machine_state -> Prop) ms,
  implM psegs (if b then m else mret None) s Q ms ->
  implM psegs (if b then m else mret None) s (fun r s' ms' => (b = false -> r = None) /\ Q r s' ms') ms.
Proof.
  intros A b m s Q ms H. destruct b.
  - eapply implM_mono; [exact H|]. intros a s' ms' HQ. split; [discriminate| exact HQ].
  - unfold implM, mret in *. cbn in *. eapply evt_mono; [exact H|]. intros ms' HQ. split; [reflexivity| exact HQ].
Qed.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Notation zf := the_zapiF.

Section TS.
  Variable R : zreps.
  Hypothesis ZOK : zlib_okC R.
  Hypothesis CHK : @check_err_stmt PState.
  Hypothesis FWD : @fwrite_diag_stmt PState.
  Hypothesis HFRAME : RHEAP_frame_stmt.
  Hypothesis HBR : RHEAP_block_range_stmt.
  Hypothesis HND : RHEAP_blocks_nodup_stmt.
  Hypothesis HBD : RHEAP_blocks_disjoint_stmt.
  (* the one fact the walk takes from elsewhere: what R gives of the model state *)
  Hypothesis RINV : zf_rinv R.

  Variables (ra sp gp tp : word) (S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 : word).
  Variables (LB : list block) (C cl clen U n : Z) (comp : list Z) (cp up : bptr) (lo B : Z) (canary : word).
  Notation usp := (bv_unsigned sp).
  Notation SS := (usp + -144).
  Hypothesis INC : In (cp, C, cl) LB.
  Hypothesis INU : In (up, U, n) LB.
  Hypothesis NEQ : up <> cp.
  Hypothesis CLB : 2 <= cl < 2^31.
  Hypothesis NB : 1 <= n < 2^31.
  Hypothesis CLEN : 2 <= clen <= cl.
  Hypothesis CCL : zlength comp = cl.
  Hypothesis CCR : Forall (fun c => 0 <= c < 256) comp.
  Hypothesis SPB : usp <= B.
  Hypothesis B63 : B < 2^63.
  Hypothesis LOC : alloc_ceiling <= lo.
  Hypothesis LOG : GLOBALS_TOP <= lo.
  Hypothesis LOSP : lo <= usp - ZF_SYNC_STACK.
  Hypothesis TP : tp = wz RATP.
  Hypothesis SP16 : usp mod 16 = 0.
  Hypothesis CR : rblock_range C cl.
  Hypothesis UR : rblock_range U n.
  Hypothesis CU : U + n <= C \/ C + cl <= U.
  Hypothesis LBR : forall b, In b LB -> rblock_range (blk_addr b) (blk_size b).

  Notation XX := [(U, U + n); LXW_STDERR].

  (* the frame: 144 bytes; the z_stream is its low 112 bytes (SS = sp); s2, s1, s0, ra above it *)
  Definition FRHI (mm : mem) : Prop := rw_cells psegs mm (usp + -32) [C8 S2; C8 S1; C8 S0; C8 ra].

  Lemma client_inner : forall a, lx_client LB usp XX a -> lx_client LB (usp + -144) [(SS, SS + ZS_SIZEOF); (U, U + n)] a.
  Proof.
    intros a [HX Hc]. split.
    - cbn [rin_ivs fst snd]. intros [Hi|[Hi|[]]].
      + unfold ZS_SIZEOF in Hi. destruct Hc as [Hc|[(b & Hb & Hr)|[Hc _]]]; [lia| |].
        * destruct (LBR b Hb) as (_ & _ & _ & BC & _). unfold ZF_SYNC_STACK, ZH_TEST_STACK, LX_PRINTF_STACK in *. lia.
        * unfold ZF_SYNC_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in *. lia.
      + apply HX. cbn [rin_ivs fst snd]. left. lia.
    - destruct Hc as [Hc|[Hc|Hc]]; [left; lia| right; left; exact Hc| right; right; exact Hc].
  Qed.
  Lemma client_inner0 : forall a, lx_client LB usp XX a -> lx_client LB (usp + -144) [(SS, SS + ZS_SIZEOF)] a.
  Proof.
    intros a [HX Hc]. split.
    - cbn [rin_ivs fst snd]. intros [Hi|[]]. unfold ZS_SIZEOF in Hi. destruct Hc as [Hc|[(b & Hb & Hr)|[Hc _]]]; [lia| |].
      + destruct (LBR b Hb) as (_ & _ & _ & BC & _). unfold ZF_SYNC_STACK, ZH_TEST_STACK, LX_PRINTF_STACK in *. lia.
      + unfold ZF_SYNC_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in *. lia.
    - destruct Hc as [Hc|[Hc|Hc]]; [left; lia| right; left; exact Hc| right; right; exact Hc].
  Qed.

  Lemma pres_munch : forall W m m', munch W m m' -> wmono psegs m m' ->
    (forall a, usp <= a \/ (0x29000 <= a < 0x5c000 /\ ~ stderr_addr a)
               \/ (a < lo /\ (a < 0x10000 \/ 0x5c000 <= a) /\ ~ (U <= a < U + n)) -> outside W a) ->
    lx_pres LB usp XX m m'.
  Proof.
    intros W m m' MU WM HW. eapply lx_pres_of_munch; [exact MU| exact WM|]. intros a [HX [Ha|[(b & Hb & Hr)|[Ha _]]]]; apply HW.
    - left. exact Ha.
    - right; right. destruct (LBR b Hb) as (_ & _ & _ & BC & BI). split; [lia|]. split; [lia|].
      intros Hc. apply HX. cbn [rin_ivs fst snd]. left. exact Hc.
    - right; left. split; [exact Ha|]. intros Hs. apply HX. cbn [rin_ivs]. right; left. unfold LXW_STDERR, LX_STDERR_FILE, stderr_addr in *. cbn [fst snd]. lia.
  Qed.

  Section Inv.
    Variables (m0 : mem) (s0 : PState).

    (* what every call of the body keeps: the environment at the lowered sp, the saved registers, the compr block,
       and what changed since entry *)
    Definition EINV (m : mem) (s : PState) (fc : bv 32) (OW : list block) : Prop :=
      (exists errv, lx_env m s OW LB (Z_to_bv 64 (usp + -144)) tp B lo errv canary)
      /\ FRHI m /\ u8arr psegs m C (to_bytes comp)
      /\ lx_pres LB usp XX m0 m /\ ps_so s = ps_so s0 /\ ps_fa s = ps_fa s0 /\ frm0 fc.

    Lemma wint_cases : forall rc, - 2^31 <= rc < 2^31 -> (0 <= rc /\ bv_unsigned (wint rc) = rc) \/ (rc < 0 /\ bv_unsigned (wint rc) = rc + 2^64).
    Proof.
      intros rc Hrc. unfold wint, wz. rewrite unsigned_lit by (apply Z.mod_pos_bound; lia).
      destruct (Z.lt_ge_cases rc 0) as [Ng|Ng]; [right| left]; (split; [lia|]).
      - symmetry. apply (Z.mod_unique_pos _ _ (-1)); lia.
      - apply Z.mod_small. lia.
    Qed.

    Lemma wint_mod32 : forall rc, - 2^31 <= rc < 2^31 -> bv_unsigned (wint rc) mod 2^32 = rc mod 2^32.
    Proof.
      intros rc Hrc. unfold wint, wz. rewrite unsigned_lit by (apply Z.mod_pos_bound; lia).
      change (2^64) with (2^32 * 2^32). rewrite Z.rem_mul_r by lia. rewrite Z.mul_comm, Z.mod_add by lia. apply Z.mod_mod. lia.
    Qed.

    Lemma cells_lx : forall X m m' (A : Z) cs, lx_pres LB (usp + -144) X m m' -> rw_cells psegs m A cs ->
      (forall a, A <= a < A + Z.of_nat (cells_size cs) -> lx_client LB (usp + -144) X a) -> rw_cells psegs m' A cs.
    Proof. intros X m m' A cs LXP H HC. eapply rw_cells_agree; [exact (agree_of_lx_pres _ _ _ _ _ LXP)| exact H| exact HC]. Qed.

    (* across a zlib call that may write the stream (and, for inflate, the uncompr block) *)
    Lemma einv_step : forall m m' s s' fc fc' OW OW' X,
      EINV m s fc OW -> (X = [(SS, SS + ZS_SIZEOF); (U, U + n)] \/ X = [(SS, SS + ZS_SIZEOF)]) ->
      lx_post_env m m' s s' OW' LB (Z_to_bv 64 (usp + -144)) tp B lo canary X fc' ->
      EINV m' s' fc' OW'.
    Proof.
      intros m m' s s' fc fc' OW OW' X ((errv & ENV) & FRH & CARR & PRES & ESO & EFA & FRM) HX (ENV' & FRM' & LXP & ESO' & EFA').
      pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
      unfold ZF_SYNC_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
      rewrite unsigned_lit in LXP by lia.
      pose proof CR as (C0 & _ & _ & CC & CI). pose proof UR as (U0 & _ & _ & UC & UI).
      assert (NX : forall a, ~ rin_ivs [(SS, SS + ZS_SIZEOF); (U, U + n)] a -> ~ rin_ivs X a).
      { intros a Ha. destruct HX as [-> | ->]; [exact Ha|]. cbn [rin_ivs fst snd] in *. tauto. }
      unfold EINV. split; [exact ENV'|].
      split. { unfold FRHI in *. eapply cells_lx; [exact LXP| exact FRH|]. intros a Ha. cbn in Ha. apply stack_client; [lia| apply NX; cbn [rin_ivs fst snd]; unfold ZS_SIZEOF; lia]. }
      split. { eapply u8arr_agree; [exact (agree_of_lx_pres _ _ _ _ _ LXP)| exact CARR|]. intros a Ha. rewrite to_bytes_len in Ha. unfold zlength in CCL.
               eapply block_client; [exact INC| cbn [blk_addr blk_size fst snd]; lia| apply NX; cbn [rin_ivs fst snd]; unfold ZS_SIZEOF; lia]. }
      split. { eapply lx_pres_trans; [exact PRES|]. eapply lx_pres_sub; [exact LXP|]. intros a Ha. destruct HX as [-> | ->]; [apply client_inner| apply client_inner0]; exact Ha. }
      split; [rewrite ESO'; exact ESO|]. split; [rewrite EFA'; exact EFA| exact FRM'].
    Qed.

    (* the same for any footprint inside the stream and the uncompr block *)
    Lemma einv_stepX : forall m m' s s' fc fc' OW OW' X,
      EINV m s fc OW -> (forall a, ~ rin_ivs [(SS, SS + ZS_SIZEOF); (U, U + n)] a -> ~ rin_ivs X a) ->
      lx_post_env m m' s s' OW' LB (Z_to_bv 64 (usp + -144)) tp B lo canary X fc' ->
      EINV m' s' fc' OW'.
    Proof.
      intros m m' s s' fc fc' OW OW' X ((errv & ENV) & FRH & CARR & PRES & ESO & EFA & FRM) NX (ENV' & FRM' & LXP & ESO' & EFA').
      pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
      unfold ZF_SYNC_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
      rewrite unsigned_lit in LXP by lia.
      pose proof CR as (C0 & _ & _ & CC & CI). pose proof UR as (U0 & _ & _ & UC & UI).
      unfold EINV. split; [exact ENV'|].
      split. { unfold FRHI in *. eapply cells_lx; [exact LXP| exact FRH|]. intros a Ha. cbn in Ha. apply stack_client; [lia| apply NX; cbn [rin_ivs fst snd]; unfold ZS_SIZEOF; lia]. }
      split. { eapply u8arr_agree; [exact (agree_of_lx_pres _ _ _ _ _ LXP)| exact CARR|]. intros a Ha. rewrite to_bytes_len in Ha. unfold zlength in CCL.
               eapply block_client; [exact INC| cbn [blk_addr blk_size fst snd]; lia| apply NX; cbn [rin_ivs fst snd]; unfold ZS_SIZEOF; lia]. }
      split. { eapply lx_pres_trans; [exact PRES|]. eapply lx_pres_sub; [exact LXP|]. intros a Ha. destruct (client_inner a Ha) as [H1 H2]. split; [apply NX; exact H1| exact H2]. }
      split; [rewrite ESO'; exact ESO|]. split; [rewrite EFA'; exact EFA| exact FRM'].
    Qed.

    (* across a print to stderr *)
    Lemma einv_print : forall m m' s fc fc' OW,
      EINV m s fc OW -> munch [(lo, usp + -144); (RSTDERR, RSTDERR + 232)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
      stk psegs m' lo (usp + -144) -> stderr_wfile0 m' -> frm0 fc' -> EINV m' s fc' OW.
    Proof.
      intros m m' s fc fc' OW ((errv & ENV) & FRH & CARR & PRES & ESO & EFA & FRM) MU WM MI' ST' SEW' FRM'.
      pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
      unfold ZF_SYNC_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
      assert (E144 : bv_unsigned (Z_to_bv 64 (usp + -144)) = usp + -144) by (apply unsigned_lit; lia).
      pose proof CR as (C0 & _ & _ & CC & CI).
      pose proof (agree_on_of_munch _ _ _ MU WM) as AG.
      unfold EINV. split.
      { exists errv. eapply (lx_env_munch_se _ m m'); [exact HFRAME| exact ENV| exact MU| exact WM| exact MI'| rewrite E144; exact ST'| rewrite E144; lia| | | exact SEW'].
        - constructor; [left; cbn [fst]; lia|]. constructor; [| constructor]. right; left. cbn [fst snd].
          unfold RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP. lia.
        - intros a Ha. cbn [outside]. unfold stderr_addr in Ha. lia. }
      split. { unfold FRHI in *. eapply rw_cells_agree; [exact AG| exact FRH|]. intros a Ha. cbn in Ha. cbn [outside]. lia. }
      split. { eapply u8arr_agree; [exact AG| exact CARR|]. intros a Ha. rewrite to_bytes_len in Ha. cbn [outside]. unfold zlength in *. lia. }
      split. { eapply lx_pres_trans; [exact PRES|]. eapply pres_munch; [exact MU| exact WM|]. intros a Ha. cbn [outside]. unfold stderr_addr in Ha. lia. }
      split; [exact ESO|]. split; [exact EFA| exact FRM'].
    Qed.

    Notation POST := (rtest_sync_post ra sp gp tp S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 s0 LB U n lo B canary m0).

    (* the epilogue at 0x160ec: li a0,0; reload ra, s0, s1, s2; release the frame; ret *)
    Lemma ts_tail : forall s LK (x1 t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v t3 t4 t5 t6 : word) F fc m (scs : list cell),
      EINV m s fc LK -> rw_cells psegs m SS scs -> cells_size scs = 112%nat -> (length LK <= 2)%nat ->
      evt psegs (POST tt s)
        (MS (mkR x1 (wz (usp + -144)) gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v S3 S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
            F (wz 0x160ec) fc None m (seg_rom psegs)).
    Proof.
      intros until scs. intros ((errv & ENV) & FRH & _ & PRES & ESO & EFA & FRM) STR SZc LKL.
      pose proof ENV as (_ & _ & _ & _ & _ & _ & _ & _ & ST & _ & _ & _ & _ & MI).
      pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
      unfold ZF_SYNC_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
      assert (E144 : bv_unsigned (Z_to_bv 64 (usp + -144)) = usp + -144) by (apply unsigned_lit; lia). rewrite E144 in ST.
      unfold FRHI in FRH. cbv beta delta [MallocRep.wz].
      do 6 zstep.
      assert (FALL : rw_cells psegs m (usp + -144) (scs ++ [C8 S2; C8 S1; C8 S0; C8 ra])).
      { apply (proj2 (rw_cells_app psegs _ _ _ _)). rewrite SZc. split; [exact STR| eapply rw_cells_addr_eq; [exact FRH| lia]]. }
      eapply stk_release in FALL; [| exact ST| lia]. rewrite !cells_size_app, SZc in FALL. cbn [cells_size csize Nat.add] in FALL.
      replace (usp + -144 + Z.of_nat (112 + 32)) with usp in FALL by lia.
      zstep.
      apply evt_done. unfold rtest_sync_post.
      do 15 eexists. exists F, fc, m, LK. split; [reflexivity|]. split; [| split; [exact LKL| reflexivity]].
      unfold lx_post_env. split; [exists errv; eapply lx_env_sp; [exact ENV| exact FALL| exact SPB]|].
      split; [exact FRM|]. split; [exact PRES|]. split; [exact ESO| exact EFA].
    Qed.

    Lemma stream_cells : forall m LBz is, zr_i R m SS LBz is ->
      (exists ni ai ti no ao to p1 p2, rw_cells psegs m SS (zs_pub ni ai ti no ao to p1 p2)) ->
      exists scs, rw_cells psegs m SS scs /\ cells_size scs = 112%nat.
    Proof.
      intros m LBz is ZR (ni & ai & ti & no & ao & to & p1 & p2 & PUB). destruct (zr_i_stream R _ _ _ _ ZR) as [j PRIV].
      exists (zs_pub ni ai ti no ao to p1 p2 ++ [CB 64 j]). split; [| reflexivity].
      apply (proj2 (rw_cells_app psegs _ _ _ _)). split; [exact PUB|]. eapply rw_cells_addr_eq; [exact PRIV|]. unfold ZS_PUB. cbn. lia.
    Qed.

    (* a CHECK_ERR arm: [LOAD] is the arm's own code up to fprintf's entry (it sets a0 = stderr, a1 = the format,
       a2 = the name, a3 = rc and reaches the shared `jal fprintf` at 0x160e8); then the print and the epilogue *)
    Lemma ts_check : forall (An : Z) (name : list Z) (rc : Z) (pc : Z) s LK (x1 t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v t3 t4 t5 t6 : word) F fc m (scs : list cell),
      harness_name An name -> - 2^31 <= rc < 2^31 ->
      EINV m s fc LK -> rw_cells psegs m SS scs -> cells_size scs = 112%nat -> (length LK <= 2)%nat ->
      (forall (Q : machine_state -> Prop) (mm : mem), lx_statics mm -> mem_inv psegs mm ->
         evt psegs Q (MS (mkR (wz 0x160ec) (wz (usp + -144)) gp tp t0 t1 t2 s0v s1v (wz RSTDERR) (wz A_FMT_err) (wz An) (wint rc) a4 a5 a6 a7 s2v S3 S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
                         F (wz 0x22750) fc None mm (seg_rom psegs)) ->
         evt psegs Q (MS (mkR x1 (wz (usp + -144)) gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v S3 S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
                         F (wz pc) fc None mm (seg_rom psegs))) ->
      implM psegs (stderr_fprintf [msg_err name rc]) s POST
        (MS (mkR x1 (wz (usp + -144)) gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v S3 S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
            F (wz pc) fc None m (seg_rom psegs)).
    Proof.
      intros until scs. intros HN RCR EI STR SZc LKL LOAD.
      pose proof EI as ((errv & ENV) & _ & _ & _ & _ & _ & FRM).
      pose proof ENV as (_ & LXS & _ & SEW & SSP & _ & _ & _ & ST & _ & _ & _ & _ & MI).
      pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
      unfold ZF_SYNC_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
      assert (E144 : bv_unsigned (Z_to_bv 64 (usp + -144)) = usp + -144) by (apply unsigned_lit; lia).
      unfold implM. iprefix. eapply LOAD; [exact LXS| exact MI|]. cbv beta delta [MallocRep.wz].
      apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s POST msx) end.
      eapply (Printf_pieces.implM_post_evt psegs).
      { eapply (CHK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m s lo canary An name rc);
          rewrite ?E144;
          [ exact SEW | reflexivity | reflexivity | reflexivity | exact HN | exact RCR | apply wint_mod32; exact RCR
          | first [exact ST| rewrite E144 in ST; exact ST] | unfold FPRINTF_DEPTH; lia | unfold GLOBALS_TOP; lia | lia
          | exact SSP | exact MI | exact FRM ]. }
      cbv beta. intros [] s3 ms3 PO3.
      destruct PO3 as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F3 & fc3 & m3 & -> & MU3 & WM3 & MI3 & FRM3 & FREG3 & ST3 & SEW3 & SSP3 & ->).
      rewrite E144 in MU3, ST3.
      replace (ret_pc (Z_to_bv 64 0x160ec)) with (Z_to_bv 64 0x160ec) by (symmetry; rpc).
      pose proof (einv_print _ _ _ _ fc3 _ EI MU3 WM3 MI3 ST3 SEW3 FRM3) as EI3.
      assert (STR3 : rw_cells psegs m3 SS scs).
      { eapply rw_cells_agree; [exact (agree_on_of_munch _ _ _ MU3 WM3)| exact STR|]. intros a Ha. rewrite SZc in Ha. cbn [outside]. lia. }
      eapply ts_tail; eassumption.
    Qed.

    (* the fwrite arm at 0x16108: the 49-byte line, then `j 0x160ec` *)
    Lemma ts_should : forall s LK (x1 t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v t3 t4 t5 t6 : word) F fc m (scs : list cell),
      EINV m s fc LK -> rw_cells psegs m SS scs -> cells_size scs = 112%nat -> (length LK <= 2)%nat ->
      implM psegs (stderr_fwrite MSGF_SHOULD) s POST
        (MS (mkR x1 (wz (usp + -144)) gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v S3 S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
            F (wz 0x16108) fc None m (seg_rom psegs)).
    Proof.
      intros until scs. intros EI STR SZc LKL.
      pose proof EI as ((errv & ENV) & _ & _ & _ & _ & _ & FRM).
      pose proof ENV as (_ & (GS1 & GS2) & _ & SEW & SSP & _ & _ & _ & ST & _ & _ & _ & _ & MI).
      pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
      unfold ZF_SYNC_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
      assert (E144 : bv_unsigned (Z_to_bv 64 (usp + -144)) = usp + -144) by (apply unsigned_lit; lia).
      unfold LX_GOT_STDERR, LX_STDERR_PTR, LX_STDERR_FILE in GS1, GS2. cbv beta delta [MallocRep.wz] in GS1, GS2 |- *.
      pose proof (fmt_bytes_at m A_MSG_SHOULD MSGF_SHOULD MI msg_should_ok ltac:(unfold A_MSG_SHOULD; lia) ltac:(vm_compute; discriminate)) as BY.
      unfold implM. iprefix.
      do 8 zstep.
      apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s POST msx) end.
      eapply (Printf_pieces.implM_post_evt psegs).
      { eapply (FWD _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m s lo canary MSGF_SHOULD);
          rewrite ?E144;
          [ exact SEW
          | rewrite unsigned_lit by (unfold A_MSG_SHOULD; lia); exact BY
          | exact msgf_should_range
          | vm_compute; split; reflexivity
          | reflexivity | reflexivity | reflexivity
          | first [exact ST| rewrite E144 in ST; exact ST] | unfold FWRITE_DEPTH; lia | unfold GLOBALS_TOP; lia
          | rewrite unsigned_lit by (unfold A_MSG_SHOULD; lia); left; unfold A_MSG_SHOULD; vm_compute (zlength MSGF_SHOULD); lia
          | rewrite unsigned_lit by (unfold A_MSG_SHOULD; lia); left; unfold A_MSG_SHOULD; vm_compute (zlength MSGF_SHOULD); lia
          | exact SSP | exact MI ]. }
      cbv beta. intros [] s3 ms3 PO3.
      destruct PO3 as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & m3 & -> & MU3 & WM3 & MI3 & ST3 & SEW3 & SSP3 & ->).
      rewrite E144 in MU3, ST3.
      replace (ret_pc (Z_to_bv 64 0x16128)) with (Z_to_bv 64 0x16128) by (symmetry; rpc).
      pose proof (einv_print _ _ _ _ fc _ EI MU3 WM3 MI3 ST3 SEW3 FRM) as EI3.
      assert (STR3 : rw_cells psegs m3 SS scs).
      { eapply rw_cells_agree; [exact (agree_on_of_munch _ _ _ MU3 WM3)| exact STR|]. intros a Ha. rewrite SZc in Ha. cbn [outside]. lia. }
      zstep.
      eapply ts_tail; eassumption.
    Qed.
  End Inv.

  (* the frame after the prologue's stores: the z_stream's 112 bytes as inflateInit_ wants them, and the four saved registers *)
  Lemma frame_split_s : forall m (p1 jti jno jao p2 jto jm js jr : list byte),
    rw_cells psegs m (usp + -144) [C8 (Z_to_bv 64 C); C4 (Z_to_bv 64 2); CB 4 p1; CB 8 jti; CB 8 jno; CB 4 jao; CB 4 p2; CB 8 jto;
                                   CB 8 jm; CB 8 js; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 jr;
                                   C8 S2; C8 S1; C8 S0; C8 ra] ->
    FRHI m
    /\ exists ti no ao to (jmsg jstate : word),
         rw_cells psegs m SS (zs_pub C 2 ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jr]).
  Proof.
    intros m p1 jti jno jao p2 jto jm js jr FR.
    apply (proj1 (rw_cells_app psegs _ _ [_;_;_;_;_;_;_;_;_;_;_;_;_;_] _)) in FR. destruct FR as [FRS FRH].
    cbn [cells_size csize Nat.add] in FRH.
    replace (usp + -144 + Z.of_nat 112) with (usp + -32) in FRH by lia.
    split; [exact FRH|].
    pose proof FRS as [[WFS _] _]. cbn [cells_wf cell_wf] in WFS.
    destruct WFS as (_ & _ & L1 & L2 & L2b & L3 & L4 & L5 & L6 & L7 & _ & _ & _ & L8 & _).
    destruct (le8_of_bytes _ L2) as (ti & _ & Eti). destruct (le8_of_bytes _ L2b) as (no & _ & Eno). destruct (le4_of_bytes _ L3) as (ao & _ & Eao).
    destruct (le8_of_bytes _ L5) as (to & _ & Eto).
    destruct (le8_of_bytes _ L6) as (zmsg & _ & Emsg). destruct (le8_of_bytes _ L7) as (zst & _ & Est).
    exists ti, no, ao, to, (Z_to_bv 64 zmsg), (Z_to_bv 64 zst).
    eapply rw_cells_recast; [exact FRS| |].
    - unfold zs_pub. cbn [app cells_wf cell_wf]. repeat split; assumption.
    - unfold zs_pub, wz. cbn [app cells_bytes cbytes]. rewrite Eti, Eno, Eao, Eto, Emsg, Est. reflexivity.
  Qed.

  Notation POSTM s0 m0 := (rtest_sync_post ra sp gp tp S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 s0 LB U n lo B canary m0).

  (* test_syncM after its three calls' results are named: the part after the first inflate returned Z_OK ... *)
  Definition ts_rest2 (pst : bptr) (r1 : option bptr) (is2 : ISF zf) (ai2 ao1 : Z) : M PState unit :=
      let wants2 := if_wants_window zf comp is2 ai2 ao1 Z_FINISH && opt_none r1 in
      bind lops (if wants2 then lib_malloc lops (zf_wsize zf) else ret lops None) (fun r2 =>
      let w := if wants2 then r2 else r1 in
      let ok2 := if wants2 then negb (opt_none r2) else true in
      let '(is3, _, _, _, rc3) := if_inflate zf comp is2 ai2 ao1 ok2 Z_FINISH in
      if negb (rc3 =? Z_DATA_ERROR) && negb (rc3 =? Z_STREAM_END) then out_stderr_fw lops MSGF_SHOULD
      else
        bind lops (lib_free lops w) (fun _ => bind lops (lib_free lops (Some pst)) (fun _ =>
        let re := if_end zf is3 in
        if re =? Z_OK then ret lops tt else out_stderr lops (msg_err NF_inflateEnd re)))).

  Arguments ts_rest2 : simpl never.

  Definition ts_rest (pst : bptr) (r1 : option bptr) (is1 : ISF zf) (ao1 : Z) : M PState unit :=
    let '(is2, ai2, rc2) := if_sync zf comp is1 (clen - 2) in
    if negb (rc2 =? Z_OK) then out_stderr lops (msg_err NF_inflateSync rc2)
    else ts_rest2 pst r1 is2 ai2 ao1.

  Arguments ts_rest : simpl never.

  (* ... and the part after inflateInit_ returned a state block *)
  Definition ts_body (pst : bptr) : M PState unit :=
    let is0 := if_init zf in
    let wants1 := if_wants_window zf comp is0 2 n Z_NO_FLUSH in
    bind lops (if wants1 then lib_malloc lops (zf_wsize zf) else ret lops None) (fun r1 =>
    let ok1 := if wants1 then negb (opt_none r1) else true in
    let '(is1, _, ao1, _, rc1) := if_inflate zf comp is0 2 n ok1 Z_NO_FLUSH in
    if negb (rc1 =? Z_OK) then out_stderr lops (msg_err NF_inflate rc1)
    else ts_rest pst r1 is1 ao1).

  Arguments ts_body : simpl never.

  Lemma ts_unfold : test_syncM lops zf comp clen n =
    bind lops (lib_malloc lops (zf_isize zf)) (fun s => match s with
      | None => out_stderr lops (msg_err N_inflateInit Z_MEM_ERROR)
      | Some pst => ts_body pst end).
  Proof. unfold test_syncM, ts_body, ts_rest, ts_rest2. reflexivity. Qed.

  (* the prologue, inflateInit_ and its CHECK_ERR arm; K1 is the body from 0x16008 on *)
  Theorem ts_head0 :
    (forall (m0 : mem) (s0 : PState) (pst : bptr) (As : Z) (no ao : Z) (p1 p2 : list byte) (uc0 : list Z)
            s (x1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc m,
       EINV m0 s0 m s fc (iblocks None 0 pst As) ->
       rw_cells psegs m SS (zs_pub C 2 0 no ao 0 p1 p2) ->
       zr_i R m SS (iblocks None 0 pst As) (if_init zf) ->
       u8arr psegs m U (to_bytes uc0) -> zlength uc0 = n ->
       implM psegs (ts_body pst) s (POSTM s0 m0)
         (MS (mkR x1 (wz (usp + -144)) gp tp t0 t1 t2 (wz clen) (wz n) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz U) S3 S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
             F (wz 0x16008) fc None m (seg_rom psegs))) ->
    forall (t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) (s : PState) (errv : word) (uc0 : list Z),
    lx_env m0 s [] LB sp tp B lo errv canary ->
    u8arr psegs m0 C (to_bytes comp) -> u8arr psegs m0 U (to_bytes uc0) -> zlength uc0 = n -> frm0 fc ->
    implM psegs (test_syncM lops zf comp clen n) s (POSTM s m0)
      (MS (mkR ra sp gp tp t0 t1 t2 S0 S1 (wz C) (wz clen) (wz U) (wz n) a4 a5 a6 a7 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
          F (wz ZF_TEST_SYNC) fc None m0 (seg_rom psegs)).
  Proof.
    intros K1. intros until uc0. intros ENV0 CARR0 UARR0 ULEN0 FRM.
    pose proof ENV0 as (HP0 & _ & _ & _ & _ & _ & _ & _ & ST0 & _ & _ & _ & _ & MI0).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof CR as (C0 & _ & _ & CC & CI). pose proof UR as (U0 & _ & _ & UC & UI).
    unfold ZF_SYNC_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
    destruct ZOK as (_ & _ & _ & IINIT & _).
    rewrite ts_unfold. cbn [bind lops Target.ops].
    unfold ZF_TEST_SYNC. cbv beta delta [MallocRep.wz].
    assert (LCC : Z.of_nat (length (to_bytes comp)) = cl) by (rewrite to_bytes_len; exact CCL).
    assert (LU0 : Z.of_nat (length (to_bytes uc0)) = n) by (rewrite to_bytes_len; exact ULEN0).
    pose proof (munch_refl [(usp + -144, usp)] m0) as MU. pose proof (wmono_refl psegs m0) as WM.
    unfold implM. iprefix.
    zstep. carve_frame 144%nat ST0.
    apply (rw_cells_split_CB psegs _ _ [] 144 junk [] [8; 4; 4; 8; 8; 4; 4; 8; 8; 8; 8; 8; 8; 24; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
    do 4 zstep. do 3 zstep. zs. zstep. zstep. zs. zs. zs. do 5 zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m1 end.
    destruct (frame_split_s m1 _ _ _ _ _ _ _ _ _ FR) as (FRH1 & (ti & no & ao & to & jmsg & jstate & FRS1)). clear FR.
    assert (SPM : (usp + -144) mod 16 = 0) by (clear - SP16 RSP; Z.div_mod_to_equations; lia).
    assert (E144 : bv_unsigned (Z_to_bv 64 (usp + -144)) = usp + -144) by (apply unsigned_lit; lia).
    assert (ENV1 : lx_env m1 s [] LB (Z_to_bv 64 (usp + -144)) tp B lo errv canary).
    { eapply (lx_env_munch [(usp + -144, usp)] m0 m1); [exact HFRAME| exact ENV0| exact MU| exact WM| assumption| rewrite E144; assumption| rewrite E144; lia| |].
      - constructor; [left; cbn [fst]; lia| constructor].
      - intros a Ha. cbn [outside]. lia. }
    pose proof (agree_on_of_munch _ _ _ MU WM) as AG1.
    assert (CARR1 : u8arr psegs m1 C (to_bytes comp)) by (first [exact CARR0| eapply u8arr_agree; [exact AG1| exact CARR0| intros a Ha; rewrite LCC in Ha; cbn [outside]; lia]]).
    assert (UARR1 : u8arr psegs m1 U (to_bytes uc0)) by (first [exact UARR0| eapply u8arr_agree; [exact AG1| exact UARR0| intros a Ha; rewrite LU0 in Ha; cbn [outside]; lia]]).
    assert (PRES1 : lx_pres LB usp XX m0 m1) by (eapply pres_munch; [exact MU| exact WM|]; intros a Ha; cbn [outside]; lia).
    assert (EI1 : EINV m0 s m1 s fc []).
    { unfold EINV. split; [exists errv; exact ENV1|]. split; [exact FRH1|]. split; [exact CARR1|].
      split; [exact PRES1|]. split; [reflexivity|]. split; [reflexivity| exact FRM]. }
    clear CARR0 UARR0 AG1 MU WM.
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s (POSTM s m0) msx) end.
    eapply implM_bind.
    { eapply IINIT with (S := SS) (lo := lo) (B := B) (errv := errv) (canary := canary);
        [ exact ENV1 | exact FRS1
        | unfold strm_in_frame, ZS_SIZEOF; rewrite E144; repeat split; try lia; clear - SP16 RSP; Z.div_mod_to_equations; lia
        | rewrite E144; unfold Z_INFLATEINIT_STACK, RMALLOC_STACK; lia | rewrite E144; exact SPM | exact FRM
        | reflexivity | reflexivity | reflexivity ]. }
    cbv beta. intros r s2 ms2 PO. unfold inflateInit_postF in PO.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 & -> & PO).
    replace (ret_pc (Z_to_bv 64 0x16004)) with (Z_to_bv 64 0x16004) by (symmetry; rpc).
    destruct r as [pst|].
    2:{ destruct PO as (LPE2 & -> & (js & STR2)).
      pose proof (einv_step _ _ _ _ _ _ _ _ _ _ _ EI1 (or_intror eq_refl) LPE2) as EI2.
      change (wint Z_MEM_ERROR) with (Z_to_bv 64 18446744073709551612).
      unfold implM. iprefix. zstep. if_true. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s2 (POSTM s m0) msx) end.
      change (Z_to_bv 64 18446744073709551612) with (wint Z_MEM_ERROR).
      eapply (ts_check m0 s 0x102a2 N_inflateInit Z_MEM_ERROR 0x16080 s2 []);
        [exists [100; 101]; unfold harness_names; cbn [In]; do 4 right; left; reflexivity| unfold Z_MEM_ERROR; lia| exact EI2| exact STR2| reflexivity| cbn; lia|].
      intros Q mm (GS1 & GS2) MIm KK. unfold LX_GOT_STDERR, LX_STDERR_PTR, LX_STDERR_FILE in GS1, GS2. cbv beta delta [MallocRep.wz] in GS1, GS2 |- *.
      do 10 zstep. exact KK. }
    destruct PO as (As & LPE2 & -> & PUB2 & ZR2).
    pose proof (einv_step _ _ _ _ _ _ _ _ _ _ _ EI1 (or_intror eq_refl) LPE2) as EI2.
    pose proof LPE2 as (_ & _ & LXP2 & _ & _). rewrite E144 in LXP2.
    assert (UARR2 : u8arr psegs m2 U (to_bytes uc0)).
    { eapply u8arr_agree; [exact (agree_of_lx_pres _ _ _ _ _ LXP2)| exact UARR1|]. intros a Ha. rewrite LU0 in Ha.
      eapply block_client; [exact INU| cbn [blk_addr blk_size fst snd]; lia| cbn [rin_ivs fst snd]; unfold ZS_SIZEOF; lia]. }
    change (wint Z_OK) with (Z_to_bv 64 0).
    unfold implM. iprefix. zstep. if_false. apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s2 (POSTM s m0) msx) end.
    eapply (K1 m0 s pst As _ _ _ _ uc0); [exact EI2| exact PUB2| exact ZR2| exact UARR2| exact ULEN0].
  Qed.

  Lemma iblocks_len : forall w Aw pst As, (length (iblocks w Aw pst As) <= 2)%nat.
  Proof. intros [q|] Aw pst As; cbn; lia. Qed.

  (* stores into the stream's public part (its first 48 bytes) keep the inflate state's representation *)
  Lemma zri_pub : forall m m' LBz is, (forall b, In b LBz -> rblock_range (blk_addr b) (blk_size b)) ->
    zr_i R m SS LBz is -> munch [(SS, SS + 48)] m m' -> wmono psegs m m' -> zr_i R m' SS LBz is.
  Proof.
    intros m m' LBz is LBZR ZR MU WM. eapply (zr_i_frame R); [exact ZR|]. intros a Ha Hin.
    apply (agree_on_of_munch _ _ _ MU WM a Ha). cbn [outside]. split; [| exact I].
    destruct Hin as [Hin|(b & Hb & Hr)]; [unfold ZS_PUB, ZS_SIZEOF in *; lia|].
    destruct (LBZR b Hb) as (_ & _ & _ & BC & _). unfold ZF_SYNC_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, ZS_PUB in *. lia.
  Qed.

  (* writable cells stay writable cells (of some content) across a step that only promises wmono; above the image *)
  Lemma rw_junk_wmono : forall (m m' : mem) (A : Z) (cs : list cell) (k : nat),
    rw_cells psegs m A cs -> cells_size cs = k -> wmono psegs m m' -> 0x5c000 <= A ->
    exists j : list byte, rw_cells psegs m' A [CB k j].
  Proof.
    intros m m' A cs k RW SZ WM HA. subst k.
    pose proof (stk_of_rw_cells psegs m A cs RW) as (G1 & G2 & G3). set (k := cells_size cs) in *.
    assert (ST' : stk psegs m' A (A + Z.of_nat k)).
    { unfold stk. split; [exact G1|]. split; [exact G2|]. intros a Ha. destruct (G3 a Ha) as [W _].
      pose proof (WM _ W) as W'. split; [exact W'|].
      rewrite RMallocRep.ref_wview_overlay in W' by (unfold wa; rewrite unsigned_lit by lia; lia).
      first [unfold mrd | unfold Mem.mrd].
      destruct (m' (wa a)) as [b|]; [exists b; reflexivity| exfalso; apply W'; reflexivity]. }
    destruct (stk_carve psegs m' A (A + Z.of_nat k) k ST' ltac:(lia)) as [_ (j & RW')].
    exists j. replace (A + Z.of_nat k - Z.of_nat k) with A in RW' by lia. exact RW'.
  Qed.

  (* inflateSync's footprint: the stack below the frame, the stream, the stream's own blocks *)
  Notation WSY LBz := ([(lo, usp + -144); (SS, SS + ZS_SIZEOF)] ++ map (fun b : block => (blk_addr b, blk_addr b + blk_size b)) LBz).

  Lemma outside_blocks : forall (LBz : list block) (a : Z),
    (forall b, In b LBz -> ~ (blk_addr b <= a < blk_addr b + blk_size b)) ->
    outside (map (fun b : block => (blk_addr b, blk_addr b + blk_size b)) LBz) a.
  Proof.
    induction LBz as [|b L IH]; intros a H; cbn [map outside]; [exact I|].
    split; [apply H; left; reflexivity| apply IH; intros b' Hb'; apply H; right; exact Hb'].
  Qed.

  (* the frame's saved registers and everything above, the client blocks and the image's data are outside it *)
  Lemma sync_outside : forall (m : mem) (s : PState) (LBz : list block) (errv : word),
    lx_env m s LBz LB (Z_to_bv 64 (usp + -144)) tp B lo errv canary ->
    forall a, usp + -32 <= a \/ (exists b, In b LB /\ blk_addr b <= a < blk_addr b + blk_size b) \/ 0x29000 <= a < 0x5c000 ->
    outside (WSY LBz) a.
  Proof.
    intros m s LBz errv ENV a Ha. pose proof ENV as (HP & _).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    unfold ZF_SYNC_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
    assert (LBZR : forall b, In b LBz -> rblock_range (blk_addr b) (blk_size b)).
    { intros b Hb. apply (HBR _ _ _ _ HP). apply in_or_app. left. exact Hb. }
    cbn [app outside]. unfold ZS_SIZEOF.
    split; [| split; [| apply outside_blocks; intros b Hb Hr]].
    - destruct Ha as [Ha|[(b' & Hb' & Hr')|Ha]]; [lia| | lia]. destruct (LBR b' Hb') as (_ & _ & _ & BC & _). lia.
    - destruct Ha as [Ha|[(b' & Hb' & Hr')|Ha]]; [lia| | lia]. destruct (LBR b' Hb') as (_ & _ & _ & BC & _). lia.
    - destruct (LBZR b Hb) as (_ & _ & _ & BC & BI).
      destruct Ha as [Ha|[(b' & Hb' & Hr')|Ha]]; [lia| | lia].
      pose proof (heap_sep _ _ _ _ _ _ HND HBD HP Hb Hb') as X. lia.
  Qed.

  (* the invariant across inflateSync (an event-free walk: the post is a footprint, not a client-preservation) *)
  Lemma einv_sync : forall m0 s0 m m' s fc LBz,
    EINV m0 s0 m s fc LBz -> munch (WSY LBz) m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo (usp + -144) ->
    EINV m0 s0 m' s fc LBz.
  Proof.
    intros m0 s0 m m' s fc LBz ((errv & ENV) & FRH & CARR & PRES & ESO & EFA & FRM) MU WM MI' ST'.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    unfold ZF_SYNC_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
    assert (E144 : bv_unsigned (Z_to_bv 64 (usp + -144)) = usp + -144) by (apply unsigned_lit; lia).
    pose proof CR as (C0 & _ & _ & CC & CI).
    pose proof (sync_outside _ _ _ _ ENV) as OUT.
    pose proof (agree_on_of_munch _ _ _ MU WM) as AG.
    unfold EINV. split.
    { exists errv. eapply (lx_env_munch (WSY LBz) m m'); [exact HFRAME| exact ENV| exact MU| exact WM| exact MI'| rewrite E144; exact ST'| rewrite E144; lia| |].
      - cbn [app]. constructor; [left; cbn [fst]; lia|]. constructor; [left; cbn [fst]; lia|].
        apply Forall_forall. intros iv Hiv. apply in_map_iff in Hiv. destruct Hiv as (b & <- & Hb).
        right; right. exists b. split; [apply in_or_app; left; exact Hb|]. cbn [fst snd]. lia.
      - intros a Ha. apply OUT. destruct Ha as [Ha|Ha]; [left; lia| right; right; exact Ha]. }
    split. { unfold FRHI in *. eapply rw_cells_agree; [exact AG| exact FRH|]. intros a Ha. cbn in Ha. apply OUT. left. lia. }
    split. { eapply u8arr_agree; [exact AG| exact CARR|]. intros a Ha. rewrite to_bytes_len in Ha. unfold zlength in CCL.
             apply OUT. right; left. exists (cp, C, cl). split; [exact INC|]. cbn [blk_addr blk_size fst snd]. lia. }
    split. { eapply lx_pres_trans; [exact PRES|]. eapply lx_pres_of_munch; [exact MU| exact WM|].
             intros a [HX [Ha|[(b & Hb & Hr)|[Ha _]]]]; apply OUT; [left; lia| right; left; exists b; split; assumption| right; right; exact Ha]. }
    split; [exact ESO|]. split; [exact EFA| exact FRM].
  Qed.

  (* from 0x16008: next_out := U, avail_out := n, inflate (strm, Z_NO_FLUSH), `bnez a0` to the CHECK_ERR arm at 0x160a4;
     K2 is the body from 0x16020 on (the first inflate returned Z_OK) *)
  Theorem ts_stage1 :
    (forall (m0 : mem) (s0 : PState) (pst : bptr) (As : Z) (r1 : option bptr) (Aw : Z) (is1 : ISF zf) (ai1 ao1 : Z) (bs1 : list Z) (uc0 : list Z) (p1 p2 : list byte)
            s (x1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc m,
       EINV m0 s0 m s fc (iblocks r1 Aw pst As) ->
       rw_cells psegs m SS (zs_pub (C + if_total_in zf is1) ai1 (if_total_in zf is1) (U + zlength bs1) ao1 (if_total_out zf is1) p1 p2) ->
       zr_i R m SS (iblocks r1 Aw pst As) is1 ->
       u8arr psegs m U (to_bytes (zstore uc0 0 bs1)) -> zlength uc0 = n ->
       if_inflate zf comp (if_init zf) 2 n (if if_wants_window zf comp (if_init zf) 2 n Z_NO_FLUSH then negb (opt_none r1) else true) Z_NO_FLUSH = (is1, ai1, ao1, bs1, Z_OK) ->
       implM psegs (ts_rest pst r1 is1 ao1) s (POSTM s0 m0)
         (MS (mkR x1 (wz (usp + -144)) gp tp t0 t1 t2 (wz clen) (wz n) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz U) S3 S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
             F (wz 0x16020) fc None m (seg_rom psegs))) ->
    forall (m0 : mem) (s0 : PState) (pst : bptr) (As : Z) (no ao : Z) (p1 p2 : list byte) (uc0 : list Z)
           s (x1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc m,
    EINV m0 s0 m s fc (iblocks None 0 pst As) ->
    rw_cells psegs m SS (zs_pub C 2 0 no ao 0 p1 p2) ->
    zr_i R m SS (iblocks None 0 pst As) (if_init zf) ->
    u8arr psegs m U (to_bytes uc0) -> zlength uc0 = n ->
    implM psegs (ts_body pst) s (POSTM s0 m0)
      (MS (mkR x1 (wz (usp + -144)) gp tp t0 t1 t2 (wz clen) (wz n) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz U) S3 S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
          F (wz 0x16008) fc None m (seg_rom psegs)).
  Proof.
    intros K2. intros until m. intros EI PUB ZR UARR ULEN.
    destruct ZOK as (_ & _ & _ & _ & INFL & _).
    destruct zfm_init_tot as (TI0 & TO0).
    pose proof EI as ((errv & ENV) & FRH & CARR & PRES & ESO & EFA & FRM).
    pose proof ENV as (HP & _ & _ & _ & _ & _ & _ & _ & ST & _ & _ & _ & _ & MI).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof CR as (C0 & _ & _ & CC & CI). pose proof UR as (U0 & _ & _ & UC & UI).
    unfold ZF_SYNC_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
    assert (E144 : bv_unsigned (Z_to_bv 64 (usp + -144)) = usp + -144) by (apply unsigned_lit; lia). rewrite E144 in ST.
    unfold zs_pub in PUB. cbn [app] in PUB. cbv beta delta [MallocRep.wz] in PUB |- *.
    assert (LCC : Z.of_nat (length (to_bytes comp)) = cl) by (rewrite to_bytes_len; exact CCL).
    assert (LUC : Z.of_nat (length (to_bytes uc0)) = n) by (rewrite to_bytes_len; exact ULEN).
    pose proof (munch_refl [(SS, SS + 48)] m) as MUz. pose proof (wmono_refl psegs m) as WMz.
    unfold FRHI in *.
    unfold ts_body. cbv zeta.
    remember (if_wants_window zf comp (if_init zf) 2 n Z_NO_FLUSH) as wants1 eqn:EW.
    unfold implM. iprefix.
    zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m2 end.
    assert (LBZR : forall b, In b (iblocks None 0 pst As) -> rblock_range (blk_addr b) (blk_size b)).
    { intros b Hb. apply (HBR _ _ _ _ HP). apply in_or_app. left. exact Hb. }
    assert (ZR2 : zr_i R m2 SS (iblocks None 0 pst As) (if_init zf)) by (eapply zri_pub; [exact LBZR| exact ZR| exact MUz| exact WMz]).
    assert (ENV2 : lx_env m2 s (iblocks None 0 pst As) LB (Z_to_bv 64 (usp + -144)) tp B lo errv canary).
    { eapply (lx_env_munch [(SS, SS + 48)] m m2); [exact HFRAME| exact ENV| exact MUz| exact WMz| exact MI| rewrite E144; exact ST| rewrite E144; lia| |].
      - constructor; [left; cbn [fst]; lia| constructor].
      - intros a Ha. cbn [outside]. lia. }
    assert (EI2 : EINV m0 s0 m2 s fc (iblocks None 0 pst As)).
    { unfold EINV, FRHI. split; [exists errv; exact ENV2|]. split; [exact FRH|]. split; [exact CARR|].
      split. { eapply lx_pres_trans; [exact PRES|]. eapply pres_munch; [exact MUz| exact WMz|]. intros a Ha. cbn [outside]. lia. }
      split; [exact ESO|]. split; [exact EFA| exact FRM]. }
    assert (SPM : (usp + -144) mod 16 = 0) by (clear - SP16 RSP; Z.div_mod_to_equations; lia).
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s (POSTM s0 m0) msx) end.
    cbn [bind lops Target.ops].
    eapply implM_bind.
    { apply implM_if_ret.
      eapply INFL with (S := SS) (C := C) (U := U) (cl := cl) (size := n) (comprc := comp) (uc := uc0) (is := if_init zf)
                       (ain := 2) (no := 0) (aout := n) (flush := Z_NO_FLUSH) (wants := wants1) (w := None) (Aw := 0) (sp_ := pst) (As := As)
                       (p1 := p1) (p2 := p2) (lo := lo) (B := B) (errv := errv) (canary := canary);
        unfold strm_in_frame, Z_INFLATE_STACK, RMALLOC_STACK, ZS_SIZEOF; rewrite ?E144;
        [ nm 1 ltac:(exact ENV2)
        | nm 2 ltac:(rewrite TI0, TO0; replace (C + 0) with C by lia; replace (U + 0) with U by lia; unfold zs_pub; cbn [app]; cbv beta delta [MallocRep.wz]; exact PUB)
        | nm 3 ltac:(exact ZR2)
        | nm 4 ltac:(exists (cp, C, cl); split; [exact INC| split; reflexivity])
        | nm 5 ltac:(exact CARR) | nm 6 ltac:(exact CCL) | nm 7 ltac:(exact CCR)
        | nm 8 ltac:(exists (up, U, n); split; [exact INU| split; reflexivity])
        | nm 9 ltac:(exact UARR) | nm 10 ltac:(exact ULEN)
        | nm 11 ltac:(rewrite TI0; lia) | nm 12 ltac:(lia) | nm 13 ltac:(rewrite TI0; lia) | nm 14 ltac:(lia)
        | nm 15 ltac:(lia) | nm 16 ltac:(lia) | nm 17 ltac:(lia) | nm 18 ltac:(lia)
        | nm 19 ltac:(rewrite TO0; lia) | nm 20 ltac:(rewrite TO0; lia)
        | nm 21 ltac:(exact CU) | nm 22 ltac:(left; reflexivity)
        | nm 23 ltac:(rewrite <- EW; unfold opt_none; rewrite andb_true_r; reflexivity)
        | nm 24 ltac:(repeat split; try lia; clear - SP16 RSP; Z.div_mod_to_equations; lia)
        | nm 25 ltac:(lia) | nm 26 ltac:(exact SPM) | nm 27 ltac:(exact FRM) | nm 28 ltac:(reflexivity) | nm 29 ltac:(reflexivity) ]. }
    cbv beta. intros r1 s' ms' (HR & PO). unfold inflate_postF in PO.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & m' & p1' & p2' & Aw' & ni' & PO).
    cbv zeta in PO.
    assert (W' : (if wants1 then r1 else None) = r1) by (destruct wants1; [reflexivity| rewrite (HR eq_refl); reflexivity]).
    rewrite W' in PO.
    revert PO.
    destruct (if_inflate zf comp (if_init zf) 2 n (if wants1 then negb (opt_none r1) else true) Z_NO_FLUSH) as [[[[is1 ai1] ao1] bs1] rc1] eqn:EINF.
    intros (-> & LPE & AWE & -> & PUB' & NIE & ZR' & UARR').
    pose proof (zfm_infl_rc _ _ _ _ _ _ _ _ _ _ _ EINF) as RCR.
    replace (ret_pc (Z_to_bv 64 0x1601c)) with (Z_to_bv 64 0x1601c) by (symmetry; rpc).
    replace (U + 0) with U in LPE, PUB' by lia.
    pose proof (einv_step _ _ _ _ _ _ _ _ _ _ _ EI2 (or_introl eq_refl) LPE) as EI'.
    cbv beta iota.
    destruct (Z.eq_dec rc1 Z_OK) as [RC2|RC2].
    - subst rc1. replace (Z_OK =? Z_OK) with true by reflexivity. cbn [negb].
      change (wint Z_OK) with (Z_to_bv 64 0).
      unfold implM. iprefix. zstep. if_false. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s' (POSTM s0 m0) msx) end.
      eapply (K2 m0 s0 pst As r1 Aw' is1 ai1 ao1 bs1 uc0 p1' p2');
        [exact EI'| rewrite <- (NIE eq_refl); exact PUB'| exact ZR'| exact UARR'| exact ULEN| first [exact EINF | (rewrite <- EW; exact EINF) | (subst wants1; exact EINF)]].
    - replace (rc1 =? Z_OK) with false by (symmetry; apply Z.eqb_neq; exact RC2). cbn [negb].
      destruct (stream_cells _ _ _ ZR' ltac:(do 8 eexists; exact PUB')) as (scs & STR & SZc).
      unfold implM. iprefix. cbv beta delta [MallocRep.wz].
      destruct (wint_cases rc1 RCR) as [[RC0 ERC]|[RC0 ERC]];
        (zstep; if_cases KB; zify_cond KB; try (exfalso; rewrite ?ERC in KB; unfold Z_OK in *; lia);
         apply evt_done;
         lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s' (POSTM s0 m0) msx) end;
         eapply (ts_check m0 s0 0x10570 NF_inflate rc1 0x160a4 s' (iblocks r1 Aw' pst As));
           [exists []; unfold harness_names; cbn [In]; do 5 right; left; reflexivity| exact RCR| exact EI'| exact STR| exact SZc| apply iblocks_len|];
         intros Q mm (GS1 & GS2) MIm KK; unfold LX_GOT_STDERR, LX_STDERR_PTR, LX_STDERR_FILE in GS1, GS2; cbv beta delta [MallocRep.wz] in GS1, GS2 |- *;
         do 10 zstep; exact KK).
  Qed.

  (* from 0x16034 (inflateSync returned Z_OK): inflate (strm, Z_FINISH), the test of its rc against Z_DATA_ERROR and
     Z_STREAM_END, then inflateEnd and its CHECK_ERR arm, or the fwrite arm; to the epilogue.  No hypothesis is left. *)
  Theorem ts_stage4 :
    forall (m0 : mem) (s0 : PState) (pst : bptr) (As : Z) (r1 : option bptr) (Aw : Z) (is2 : ISF zf) (ai2 ao1 no1 : Z) (uc1 : list Z) (p1 p2 : list byte)
           s (x1 t0 t1 t2 s0v a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc m,
    EINV m0 s0 m s fc (iblocks r1 Aw pst As) ->
    rw_cells psegs m SS (zs_pub (C + if_total_in zf is2) ai2 (if_total_in zf is2) (U + no1) ao1 (if_total_out zf is2) p1 p2) ->
    zr_i R m SS (iblocks r1 Aw pst As) is2 ->
    u8arr psegs m U (to_bytes uc1) -> zlength uc1 = n ->
    0 <= if_total_in zf is2 -> 0 <= ai2 -> if_total_in zf is2 + ai2 <= cl ->
    0 <= no1 -> 0 <= ao1 -> no1 + ao1 <= n -> 0 <= if_total_out zf is2 <= n ->
    implM psegs (ts_rest2 pst r1 is2 ai2 ao1) s (POSTM s0 m0)
      (MS (mkR x1 (wz (usp + -144)) gp tp t0 t1 t2 s0v (wz n) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz U) S3 S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
          F (wz 0x16034) fc None m (seg_rom psegs)).
  Proof.
    intros until m. intros EI PUB ZR UARR ULEN TI2 AI2 TIA NO1 AO1 NOA TO2.
    destruct ZOK as (_ & _ & _ & _ & INFL & _ & IEND).
    pose proof EI as ((errv & ENV) & FRH & CARR & PRES & ESO & EFA & FRM).
    pose proof ENV as (HP & _ & _ & _ & _ & _ & _ & _ & ST & _ & _ & _ & _ & MI).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof CR as (C0 & _ & _ & CC & CI). pose proof UR as (U0 & _ & _ & UC & UI).
    unfold ZF_SYNC_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
    assert (E144 : bv_unsigned (Z_to_bv 64 (usp + -144)) = usp + -144) by (apply unsigned_lit; lia). rewrite E144 in ST.
    assert (SPM : (usp + -144) mod 16 = 0) by (clear - SP16 RSP; Z.div_mod_to_equations; lia).
    unfold ts_rest2. cbv zeta.
    remember (if_wants_window zf comp is2 ai2 ao1 Z_FINISH && opt_none r1) as wants2 eqn:EW.
    unfold implM. iprefix. cbv beta delta [MallocRep.wz].
    zstep. zstep. zstep.
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s (POSTM s0 m0) msx) end.
    cbn [bind lops Target.ops].
    eapply implM_bind.
    { eapply INFL with (S := SS) (C := C) (U := U) (cl := cl) (size := n) (comprc := comp) (uc := uc1) (is := is2)
                       (ain := ai2) (no := no1) (aout := ao1) (flush := Z_FINISH) (wants := wants2) (w := r1) (Aw := Aw) (sp_ := pst) (As := As)
                       (p1 := p1) (p2 := p2) (lo := lo) (B := B) (errv := errv) (canary := canary);
        unfold strm_in_frame, Z_INFLATE_STACK, RMALLOC_STACK, ZS_SIZEOF; rewrite ?E144;
        [ nm 1 ltac:(exact ENV) | nm 2 ltac:(exact PUB) | nm 3 ltac:(exact ZR)
        | nm 4 ltac:(exists (cp, C, cl); split; [exact INC| split; reflexivity])
        | nm 5 ltac:(exact CARR) | nm 6 ltac:(exact CCL) | nm 7 ltac:(exact CCR)
        | nm 8 ltac:(exists (up, U, n); split; [exact INU| split; reflexivity])
        | nm 9 ltac:(exact UARR) | nm 10 ltac:(exact ULEN)
        | nm 11 ltac:(lia) | nm 12 ltac:(lia) | nm 13 ltac:(lia) | nm 14 ltac:(lia)
        | nm 15 ltac:(lia) | nm 16 ltac:(lia) | nm 17 ltac:(lia) | nm 18 ltac:(lia)
        | nm 19 ltac:(lia) | nm 20 ltac:(lia)
        | nm 21 ltac:(exact CU) | nm 22 ltac:(right; reflexivity)
        | nm 23 ltac:(first [exact EW | (subst wants2; reflexivity)])
        | nm 24 ltac:(repeat split; try lia; clear - SP16 RSP; Z.div_mod_to_equations; lia)
        | nm 25 ltac:(lia) | nm 26 ltac:(exact SPM) | nm 27 ltac:(exact FRM) | nm 28 ltac:(reflexivity) | nm 29 ltac:(reflexivity) ]. }
    cbv beta. intros r2 s' ms' PO. unfold inflate_postF in PO.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & m' & p1' & p2' & Aw' & ni' & PO).
    cbv zeta in PO.
    revert PO.
    destruct (if_inflate zf comp is2 ai2 ao1 (if wants2 then negb (opt_none r2) else true) Z_FINISH) as [[[[is3 ai3] ao3] bs3] rc3] eqn:EINF.
    intros (-> & LPE & AWE & -> & PUB' & NIE & ZR' & UARR').
    pose proof (zfm_infl_rc _ _ _ _ _ _ _ _ _ _ _ EINF) as RCR.
    replace (ret_pc (Z_to_bv 64 0x16040)) with (Z_to_bv 64 0x16040) by (symmetry; rpc).
    set (w3 := if wants2 then r2 else r1) in *.
    assert (NX : forall a, ~ rin_ivs [(SS, SS + ZS_SIZEOF); (U, U + n)] a -> ~ rin_ivs [(SS, SS + ZS_SIZEOF); (U + no1, U + no1 + ao1)] a).
    { intros a Ha Hx. apply Ha. cbn [rin_ivs fst snd] in Hx |- *. destruct Hx as [Hx|[Hx|[]]]; [left; exact Hx| right; left; lia]. }
    pose proof (einv_stepX _ _ _ _ _ _ _ _ _ _ _ EI NX LPE) as EI'.
    pose proof EI' as ((errv' & ENV') & _ & _ & _ & _ & _ & FRM2).
    cbv beta iota.
    (* the tail from 0x16050: inflateEnd, `beqz a0` to the epilogue, else its CHECK_ERR arm *)
    assert (TAILE : forall (y1 y5 y6 y7 ys0 q0 q1 q2 q3 q4 q5 q6 q7 y28 y29 y30 y31 : word),
      implM psegs (bind lops (lib_free lops w3) (fun _ => bind lops (lib_free lops (Some pst)) (fun _ =>
                     if if_end zf is3 =? Z_OK then ret lops tt else out_stderr lops (msg_err NF_inflateEnd (if_end zf is3))))) s' (POSTM s0 m0)
        (MS (mkR y1 (Z_to_bv 64 (usp + -144)) gp tp y5 y6 y7 ys0 (Z_to_bv 64 n) q0 q1 q2 q3 q4 q5 q6 q7 (Z_to_bv 64 U) S3 S4 S5 S6 S7 S8 S9 S10 S11 y28 y29 y30 y31)
            F' (Z_to_bv 64 0x16050) fc' None m' (seg_rom psegs))).
    { intros. cbn [bind lops Target.ops].
      unfold implM. iprefix.
      zstep. zstep. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s' (POSTM s0 m0) msx) end.
      eapply implM_bind2.
      { eapply IEND with (S := SS) (is := is3) (w := w3) (Aw := Aw') (sp_ := pst) (As := As) (lo := lo) (B := B) (errv := errv') (canary := canary);
          unfold strm_in_frame, Z_INFLATEEND_STACK, RFREE_STACK, ZS_SIZEOF; rewrite ?E144;
          [ exact ENV' | exact PUB' | exact ZR'
          | repeat split; try lia; clear - SP16 RSP; Z.div_mod_to_equations; lia
          | lia | exact SPM | exact FRM2 | reflexivity ]. }
      cbv beta. intros [] s6 ms6 PO6. unfold inflateEnd_postF in PO6.
      destruct PO6 as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F6 & fc6 & m6 & -> & LPE6 & -> & (js & STR6)).
      replace (ret_pc (Z_to_bv 64 0x16058)) with (Z_to_bv 64 0x16058) by (symmetry; rpc).
      pose proof (einv_step _ _ _ _ _ _ _ _ _ _ _ EI' (or_intror eq_refl) LPE6) as EI6.
      pose proof (zfm_end_rc is3) as RCRE.
      destruct (Z.eq_dec (if_end zf is3) Z_OK) as [EOK|ENZ].
      - rewrite EOK. replace (Z_OK =? Z_OK) with true by reflexivity. change (wint Z_OK) with (Z_to_bv 64 0).
        unfold implM. iprefix. zstep. if_true. apply evt_done.
        lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s6 (POSTM s0 m0) msx) end.
        apply implM_ret. eapply (ts_tail m0 s0 s6 []); [exact EI6| exact STR6| reflexivity| cbn; lia].
      - replace (if_end zf is3 =? Z_OK) with false by (symmetry; apply Z.eqb_neq; exact ENZ).
        destruct (wint_cases _ RCRE) as [[RC0 ERC]|[RC0 ERC]];
          (unfold implM; iprefix; cbv beta delta [MallocRep.wz];
           zstep; if_cases KB; zify_cond KB; try (exfalso; rewrite ?ERC in KB; unfold Z_OK in *; lia);
           apply evt_done;
           lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s6 (POSTM s0 m0) msx) end;
           eapply (ts_check m0 s0 0x10346 NF_inflateEnd (if_end zf is3) 0x1605c s6 []);
             [exists [105; 110; 118; 97; 108; 105; 100]; unfold harness_names; cbn [In]; do 7 right; left; reflexivity| exact RCRE| exact EI6| exact STR6| reflexivity| cbn; lia|];
           intros Q mm (GS1 & GS2) MIm KK; unfold LX_GOT_STDERR, LX_STDERR_PTR, LX_STDERR_FILE in GS1, GS2; cbv beta delta [MallocRep.wz] in GS1, GS2 |- *;
           do 10 zstep; exact KK). }
    destruct (Z.eq_dec rc3 Z_DATA_ERROR) as [RD|RD].
    - subst rc3. replace (Z_DATA_ERROR =? Z_DATA_ERROR) with true by reflexivity. cbn [negb andb].
      change (wint Z_DATA_ERROR) with (Z_to_bv 64 18446744073709551613).
      unfold implM. iprefix. cbv beta delta [MallocRep.wz]. zstep. zstep. if_true. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s' (POSTM s0 m0) msx) end.
      apply TAILE.
    - destruct (Z.eq_dec rc3 Z_STREAM_END) as [RS|RS].
      + subst rc3. replace (Z_STREAM_END =? Z_DATA_ERROR) with false by reflexivity. replace (Z_STREAM_END =? Z_STREAM_END) with true by reflexivity. cbn [negb andb].
        change (wint Z_STREAM_END) with (Z_to_bv 64 1).
        unfold implM. iprefix. cbv beta delta [MallocRep.wz]. zstep. zstep. if_false. zstep. zstep. if_false. apply evt_done.
        lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s' (POSTM s0 m0) msx) end.
        apply TAILE.
      + replace (rc3 =? Z_DATA_ERROR) with false by (symmetry; apply Z.eqb_neq; exact RD).
        replace (rc3 =? Z_STREAM_END) with false by (symmetry; apply Z.eqb_neq; exact RS). cbn [negb andb].
        destruct (stream_cells _ _ _ ZR' ltac:(do 8 eexists; exact PUB')) as (scs & STR & SZc).
        destruct (wint_cases rc3 RCR) as [[RC0 ERC]|[RC0 ERC]];
          (unfold implM; iprefix; cbv beta delta [MallocRep.wz];
           zstep; zstep; if_cases KB; zify_cond KB; try (exfalso; rewrite ?ERC in KB; unfold Z_DATA_ERROR, Z_STREAM_END in *; lia);
           zstep; zstep; if_cases KC; zify_cond KC; try (exfalso; rewrite ?ERC in KC; unfold Z_DATA_ERROR, Z_STREAM_END in *; lia);
           apply evt_done;
           lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s' (POSTM s0 m0) msx) end;
           eapply (ts_should m0 s0 s' (iblocks w3 Aw' pst As)); [exact EI'| exact STR| exact SZc| apply iblocks_len]).
  Qed.

  (* from 0x16020 (the first inflate returned Z_OK): avail_in := comprLen - 2, inflateSync (strm), `bnez a0` to the
     CHECK_ERR arm at 0x160c8; else on to 0x16034 (ts_stage4).  inflateSync's statement is an event-free walk, so the
     invariant is re-established from its footprint (einv_sync). *)
  Theorem ts_stage3 :
    forall (m0 : mem) (s0 : PState) (pst : bptr) (As : Z) (r1 : option bptr) (Aw : Z) (is1 : ISF zf) (ai1 ao1 : Z) (bs1 : list Z) (uc0 : list Z) (p1 p2 : list byte)
           s (x1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc m,
    EINV m0 s0 m s fc (iblocks r1 Aw pst As) ->
    rw_cells psegs m SS (zs_pub (C + if_total_in zf is1) ai1 (if_total_in zf is1) (U + zlength bs1) ao1 (if_total_out zf is1) p1 p2) ->
    zr_i R m SS (iblocks r1 Aw pst As) is1 ->
    u8arr psegs m U (to_bytes (zstore uc0 0 bs1)) -> zlength uc0 = n ->
    if_inflate zf comp (if_init zf) 2 n (if if_wants_window zf comp (if_init zf) 2 n Z_NO_FLUSH then negb (opt_none r1) else true) Z_NO_FLUSH = (is1, ai1, ao1, bs1, Z_OK) ->
    implM psegs (ts_rest pst r1 is1 ao1) s (POSTM s0 m0)
      (MS (mkR x1 (wz (usp + -144)) gp tp t0 t1 t2 (wz clen) (wz n) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz U) S3 S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
          F (wz 0x16020) fc None m (seg_rom psegs)).
  Proof.
    intros until m. intros EI PUB ZR UARR ULEN EINF.
    destruct ZOK as (_ & _ & _ & _ & _ & ISYNC & _).
    destruct zfm_init_tot as (TI0 & TO0).
    pose proof EI as ((errv & ENV) & FRH & CARR & PRES & ESO & EFA & FRM).
    pose proof ENV as (HP & _ & _ & _ & _ & _ & _ & _ & ST & _ & _ & _ & _ & MI).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof CR as (C0 & _ & _ & CC & CI). pose proof UR as (U0 & _ & _ & UC & UI).
    unfold ZF_SYNC_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
    assert (E144 : bv_unsigned (Z_to_bv 64 (usp + -144)) = usp + -144) by (apply unsigned_lit; lia). rewrite E144 in ST.
    assert (SPM : (usp + -144) mod 16 = 0) by (clear - SP16 RSP; Z.div_mod_to_equations; lia).
    assert (LCC : Z.of_nat (length (to_bytes comp)) = cl) by (rewrite to_bytes_len; exact CCL).
    assert (LUC : Z.of_nat (length (to_bytes (zstore uc0 0 bs1))) = n).
    { rewrite to_bytes_len. pose proof (zstore_length bs1 uc0 0) as ZL. unfold zlength in ZL, ULEN. lia. }
    (* the model facts: the first inflate's accounting, the state's invariant, the call-site fact *)
    pose proof (zfm_ok_true _ _ _ _ _ _ _ _ _ _ EINF) as EINFt.
    assert (ACC : ao1 = n - zlength bs1 /\ 0 <= zlength bs1 <= n
                  /\ if_total_in zf is1 + ai1 = if_total_in zf (if_init zf) + 2 /\ 0 <= ai1 <= 2
                  /\ if_total_out zf is1 = if_total_out zf (if_init zf) + zlength bs1).
    { apply (zfm_infl_acct comp (if_init zf) 2 n Z_NO_FLUSH is1 ai1 ao1 bs1 EINFt zfm_init_inv CCR); rewrite ?TI0, ?TO0, ?CCL; lia. }
    destruct ACC as (AO1 & BSL & TIN1 & AI1 & TOU1). rewrite TI0 in TIN1. rewrite TO0 in TOU1.
    destruct (RINV _ _ _ _ ZR) as (IV1 & WB1 & WB2 & _).
    destruct (zfm_sync_pre _ _ _ _ _ _ EINFt ltac:(rewrite CCL; lia) ltac:(lia)) as (FL1 & MD1 & MM1 & BT1 & RW1).
    assert (LBZR : forall b, In b (iblocks r1 Aw pst As) -> rblock_range (blk_addr b) (blk_size b)).
    { intros b Hb. apply (HBR _ _ _ _ HP). apply in_or_app. left. exact Hb. }
    assert (LBZS : forall b, In b (iblocks r1 Aw pst As) -> blk_addr b + blk_size b <= C \/ C + cl <= blk_addr b).
    { intros b Hb. pose proof (heap_sep _ _ _ _ _ _ HND HBD HP Hb INC) as X. cbn [blk_addr blk_size fst snd] in X. exact X. }
    unfold ts_rest.
    destruct (if_sync zf comp is1 (clen - 2)) as [[is2 ai2] rc2] eqn:ESY.
    assert (ACC2 : - 2^31 <= rc2 < 2^31
                   /\ (rc2 = Z_OK -> if_total_in zf is2 + ai2 = if_total_in zf is1 + (clen - 2) /\ 0 <= ai2 <= clen - 2
                                     /\ if_total_out zf is2 = if_total_out zf is1)).
    { apply (zfm_sync_acct comp is1 (clen - 2) is2 ai2 rc2 ESY (RINV _ _ _ _ ZR)); rewrite ?CCL; lia. }
    destruct ACC2 as (RCR2 & ACC2).
    unfold zs_pub in PUB. cbn [app] in PUB. cbv beta delta [MallocRep.wz] in PUB |- *.
    pose proof (munch_refl [(SS, SS + 48)] m) as MUz. pose proof (wmono_refl psegs m) as WMz.
    unfold FRHI in *.
    unfold implM. iprefix.
    zstep. zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m3 end.
    assert (ZR3 : zr_i R m3 SS (iblocks r1 Aw pst As) is1) by (eapply zri_pub; [exact LBZR| exact ZR| exact MUz| exact WMz]).
    assert (ENV3 : lx_env m3 s (iblocks r1 Aw pst As) LB (Z_to_bv 64 (usp + -144)) tp B lo errv canary).
    { eapply (lx_env_munch [(SS, SS + 48)] m m3); [exact HFRAME| exact ENV| exact MUz| exact WMz| exact MI| rewrite E144; exact ST| rewrite E144; lia| |].
      - constructor; [left; cbn [fst]; lia| constructor].
      - intros a Ha. cbn [outside]. lia. }
    assert (EI3 : EINV m0 s0 m3 s fc (iblocks r1 Aw pst As)).
    { unfold EINV, FRHI. split; [exists errv; exact ENV3|]. split; [exact FRH|]. split; [exact CARR|].
      split. { eapply lx_pres_trans; [exact PRES|]. eapply pres_munch; [exact MUz| exact WMz|]. intros a Ha. cbn [outside]. lia. }
      split; [exact ESO|]. split; [exact EFA| exact FRM]. }
    assert (PUB3 : rw_cells psegs m3 SS (zs_pub (C + if_total_in zf is1) (clen - 2) (if_total_in zf is1) (U + zlength bs1) ao1 (if_total_out zf is1) p1 p2)).
    { unfold zs_pub. cbn [app]. cbv beta delta [MallocRep.wz].
      first [ exact PUB
            | (replace (clen - 2) with (clen + -2) by lia; exact PUB)
            | (match type of PUB with ?T => idtac "PUBFORM" T end; fail 100 "the avail_in cell after the store") ]. }
    pose proof ENV3 as (_ & _ & ZLS3 & _).
    eapply evt_cut.
    { eapply ISYNC with (S := SS) (C := C) (cl := cl) (no := U + zlength bs1) (ao := ao1) (LBz := iblocks r1 Aw pst As) (comprc := comp) (is := is1)
                        (ain := clen - 2) (p1 := p1) (p2 := p2) (lo := lo) (B := B);
        unfold strm_in_frame, Z_INFLATE_STACK, RMALLOC_STACK, ZS_SIZEOF; rewrite ?E144;
        [ nm 1 ltac:(exact PUB3) | nm 2 ltac:(exact ZR3) | nm 3 ltac:(exact CARR) | nm 4 ltac:(exact CCL) | nm 5 ltac:(exact CCR)
        | nm 6 ltac:(lia) | nm 7 ltac:(lia) | nm 8 ltac:(lia) | nm 9 ltac:(lia) | nm 10 ltac:(lia)
        | nm 11 ltac:(exact FL1) | nm 12 ltac:(exact MD1) | nm 13 ltac:(exact MM1) | nm 14 ltac:(exact BT1)
        | nm 15 ltac:(split; [exact WB1| exact WB2]) | nm 16 ltac:(exact RW1)
        | nm 17 ltac:(lia) | nm 18 ltac:(intros b Hb; destruct (LBZR b Hb) as (_ & _ & _ & BC & _); lia)
        | nm 19 ltac:(exact LBZS) | nm 20 ltac:(exact ZLS3)
        | nm 21 ltac:(repeat split; try lia; clear - SP16 RSP; Z.div_mod_to_equations; lia)
        | nm 22 ltac:(exact ST) | nm 23 ltac:(exact LOC) | nm 24 ltac:(unfold GLOBALS_TOP; lia)
        | nm 25 ltac:(lia) | nm 26 ltac:(exact SPM) | nm 27 ltac:(lia) | nm 28 ltac:(exact B63) | nm 29 ltac:(exact MI)
        | nm 30 ltac:(reflexivity) ]. }
    intros ms' PO. unfold inflateSync_postF in PO.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & p1' & p2' & PO).
    rewrite ESY in PO. cbv beta iota in PO.
    destruct PO as (-> & MU & WM & MI' & ST' & -> & PUB' & ZR').
    rewrite E144 in MU, ST'.
    replace (ret_pc (Z_to_bv 64 0x16030)) with (Z_to_bv 64 0x16030) by (symmetry; rpc).
    pose proof (einv_sync _ _ _ _ _ _ _ EI3 MU WM MI' ST') as EI'.
    pose proof (agree_on_of_munch _ _ _ MU WM) as AG.
    pose proof (sync_outside _ _ _ _ ENV3) as OUT.
    assert (UARR' : u8arr psegs m' U (to_bytes (zstore uc0 0 bs1))).
    { eapply u8arr_agree; [exact AG| exact UARR|]. intros a Ha. rewrite to_bytes_len in Ha.
      pose proof (zstore_length bs1 uc0 0) as ZL. unfold zlength in ZL, ULEN.
      apply OUT. right; left. exists (up, U, n). split; [exact INU|]. cbn [blk_addr blk_size fst snd]. lia. }
    (* the stream's 112 bytes in m': the public part from the post, the private part still writable *)
    destruct (zr_i_stream R _ _ _ _ ZR3) as [j PRIV].
    destruct (rw_junk_wmono m3 m' (SS + ZS_PUB) [CB 64 j] 64 PRIV eq_refl WM ltac:(unfold ZS_PUB; lia)) as [j' PRIV'].
    assert (STRM : exists scs, rw_cells psegs m' SS scs /\ cells_size scs = 112%nat).
    { exists (zs_pub (C + if_total_in zf is2) ai2 (if_total_in zf is2) (U + zlength bs1) ao1 (if_total_out zf is2) p1' p2' ++ [CB 64 j']).
      split; [| reflexivity].
      apply (proj2 (rw_cells_app psegs _ _ _ _)). split; [exact PUB'|]. eapply rw_cells_addr_eq; [exact PRIV'|]. unfold ZS_PUB. cbn. lia. }
    destruct STRM as (scs & STR & SZc).
    destruct (Z.eq_dec rc2 Z_OK) as [RC2|RC2].
    - subst rc2. replace (Z_OK =? Z_OK) with true by reflexivity. cbn [negb].
      destruct (ACC2 eq_refl) as (TIN2 & AI2 & TOU2).
      change (wint Z_OK) with (Z_to_bv 64 0).
      zstep. if_false. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s (POSTM s0 m0) msx) end.
      eapply (ts_stage4 m0 s0 pst As r1 Aw is2 ai2 ao1 (zlength bs1) (zstore uc0 0 bs1) p1' p2');
        [ exact EI' | exact PUB' | exact (ZR' eq_refl) | exact UARR' | rewrite zstore_length; exact ULEN
        | lia | lia | lia | lia | lia | lia | lia ].
    - replace (rc2 =? Z_OK) with false by (symmetry; apply Z.eqb_neq; exact RC2). cbn [negb].
      destruct (wint_cases rc2 RCR2) as [[RC0 ERC]|[RC0 ERC]];
        (zstep; if_cases KB; zify_cond KB; try (exfalso; rewrite ?ERC in KB; unfold Z_OK in *; lia);
         apply evt_done;
         lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s (POSTM s0 m0) msx) end;
         eapply (ts_check m0 s0 0x103f9 NF_inflateSync rc2 0x160c8 s (iblocks r1 Aw pst As));
           [exists [105; 110; 102]; unfold harness_names; cbn [In]; do 6 right; left; reflexivity| exact RCR2| exact EI'| exact STR| exact SZc| apply iblocks_len|];
         intros Q mm (GS1 & GS2) MIm KK; unfold LX_GOT_STDERR, LX_STDERR_PTR, LX_STDERR_FILE in GS1, GS2; cbv beta delta [MallocRep.wz] in GS1, GS2 |- *;
         do 9 zstep; exact KK).
  Qed.
End TS.

(* test_sync on flush's plain 1.4 image runs Spec/ZTargetF's test_syncM: P/Zc_iface's rtest_sync_stmt, over the seven
   call statements (zlib_okC R), the two print statements, the four heap statements and the relation fact *)
Theorem rtest_sync_proof : forall R : zreps,
  zlib_okC R -> @check_err_stmt PState -> @fwrite_diag_stmt PState ->
  RHEAP_frame_stmt -> RHEAP_block_range_stmt -> RHEAP_blocks_nodup_stmt -> RHEAP_blocks_disjoint_stmt ->
  zf_rinv R -> rtest_sync_stmt.
Proof.
  intros R ZOK CHK FWD HFRAME HBR HND HBD RINV.
  unfold rtest_sync_stmt. intros until canary.
  intros ENV INC CARR CCL CCR INU UARR ULEN NEQ NR CLE CLEN LOSP SP16 FRM -> -> -> ->.
  pose proof ENV as (HP & _ & _ & _ & _ & _ & SPB & B63 & _ & LOC & LOG & _ & TP & _).
  assert (LBR : forall b, In b LB -> rblock_range (blk_addr b) (blk_size b)) by (intros b Hb; exact (HBR _ _ _ _ HP Hb)).
  pose proof (LBR _ INC) as CR. pose proof (LBR _ INU) as UR. cbn [blk_addr blk_size fst snd] in CR, UR.
  assert (CU : U + n <= C \/ C + cl <= U).
  { pose proof (HBD _ _ _ _ _ HP INU INC ltac:(cbn; exact NEQ)) as X. cbn [blk_addr blk_size fst snd] in X. exact X. }
  pose proof NR as NR'. unfold ZF_MIN, ZF_MAX in NR'.
  assert (NB : 1 <= n < 2^31) by lia.
  assert (CLB : 2 <= cl < 2^31).
  { assert (NM : 1 <= n <= ZF_MAX) by (unfold ZF_MAX; lia).
    pose proof (@zfo_bound _ the_zapiF_ok n NM) as BD. unfold ZBF_MAX, ZF_MAX in BD.
    rewrite CLE. unfold CLENF. lia. }
  eapply (ts_head0 R) with (cp := cp) (up := up) (cl := cl); try eassumption.
  intros. eapply (ts_stage1 R) with (cp := cp) (up := up) (cl := cl); try eassumption.
  intros. eapply (ts_stage3 R) with (cp := cp) (up := up) (cl := cl); try eassumption.
Qed.
End WithCeiling0.
