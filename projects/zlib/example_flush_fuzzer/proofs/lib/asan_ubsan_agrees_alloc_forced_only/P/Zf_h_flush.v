(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP MonadX.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.MallocP Require Import RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim STree Malloc Monad Stdio ZApi ZHarness ZTarget ZApiC ZInstC ZApiF ZHarnessF ZHarnessFok ZInstF ZApiOkF ZTargetF Target Driver Prog.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Layout Exit Startup_glue Printf_lib Printf_stdio_iface Stdio_iface F_fprintf F_vsnprintf Zlib_iface Driver_iface Drv_kit Zh_kit Zf_stderr Zc_iface.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require ZIface HarnessSmall ZApiInst ZApiInstC ZApiInstF ZDeflBridgeF ZDeflateRc ZFlushClenF.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Zf_h_sync.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation psegs := Image.psegs.
Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.

(* ---- the model facts of the walk, in the API's vocabulary.  the_zapiF and the_zapiC are transparent in this part only. ---- *)
#[local] Transparent the_zapiC.

(* the input window of a deflate call of flush's program: ain bytes of d from total_in on *)
Definition zf_inp (d : list Z) (x : DSF the_zapiF) (ain : Z) : list Z :=
  firstn (Z.to_nat ain) (skipn (Z.to_nat (dsf_tin x)) d).

(* flush's deflate (the buffer, avail_in, avail_out) is compress's deflate on the window, re-counted *)
Lemma zfm_defl_eq : forall d (x : DSF the_zapiF) ain aout fl,
  df_deflate the_zapiF d x ain aout fl =
  (let '(x', consumed, bs, rc) := dc_deflate the_zapiC (zf_inp d x ain) x aout fl in
   (x', zlength (zf_inp d x ain) - consumed, aout - zlength bs, bs, rc)).
Proof.
  intros d x ain aout fl.
  unfold the_zapiF, ZApiInstF.zinstF. cbn [df_deflate].
  unfold the_zapiC, ZApiInstC.zinstC. cbn [dc_deflate].
  exact (ZDeflBridgeF.zd_deflate_zdc d x ain aout fl).
Qed.

Lemma zfm_defl_rc : forall inp (x : DSC the_zapiC) ao fl x' consumed bs rc,
  dc_deflate the_zapiC inp x ao fl = (x', consumed, bs, rc) -> - 2^31 <= rc < 2^31.
Proof.
  intros inp x ao fl x' consumed bs rc E. unfold the_zapiC, ZApiInstC.zinstC in E. cbn [dc_deflate] in E.
  pose proof (ZDeflateRc.zdc_deflate_rc inp x ao fl) as H. rewrite E in H. exact (ZDeflateRc.drc4_cint rc H).
Qed.

Lemma zfm_dend_eq : forall x : DSF the_zapiF, df_end the_zapiF x = dc_end the_zapiC x.
Proof. intros x. unfold the_zapiF, ZApiInstF.zinstF, the_zapiC, ZApiInstC.zinstC. cbn [df_end dc_end]. reflexivity. Qed.

Lemma zfm_dend_rc : forall x : DSC the_zapiC, - 2^31 <= dc_end the_zapiC x < 2^31.
Proof.
  intros x. unfold the_zapiC, ZApiInstC.zinstC. cbn [dc_end]. unfold HarnessSmall.dend_rc.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; vm_compute; split; congruence.
Qed.

Lemma zfm_dtout_eq : forall x : DSF the_zapiF, df_total_out the_zapiF x = dsf_tout x.
Proof. intros x. unfold the_zapiF, ZApiInstF.zinstF. cbn [df_total_out]. reflexivity. Qed.

(* ---- from here on the instances are opaque ---- *)
#[local] Opaque the_zapiF the_zapiC.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_lia__].

Lemma zf_inp_len : forall d (x : DSF the_zapiF) ain,
  0 <= dsf_tin x -> 0 <= ain -> dsf_tin x + ain <= zlength d -> zlength (zf_inp d x ain) = ain.
Proof.
  intros d x ain T0 A0 TA. unfold zf_inp, zlength in *. rewrite length_firstn, length_skipn. lia.
Qed.

Lemma zf_inp_range : forall d (x : DSF the_zapiF) ain,
  Forall (fun c => 0 <= c < 256) d -> Forall (fun c => 0 <= c < 256) (zf_inp d x ain).
Proof.
  intros d x ain H. unfold zf_inp.
  rewrite <- (firstn_skipn (Z.to_nat (dsf_tin x)) d) in H. apply Forall_app in H as (_ & H).
  rewrite <- (firstn_skipn (Z.to_nat ain) (skipn (Z.to_nat (dsf_tin x)) d)) in H. apply Forall_app in H as (H & _). exact H.
Qed.

Lemma zupd_nat_app : forall (pre post : list Z) x b, upd_nat (pre ++ x :: post) (length pre) b = pre ++ b :: post.
Proof. induction pre as [|a pre IH]; intros post x b; cbn; [reflexivity| rewrite IH; reflexivity]. Qed.

Lemma zstore_split : forall (bs pre post : list Z), (length bs <= length post)%nat ->
  zstore (pre ++ post) (Z.of_nat (length pre)) bs = pre ++ bs ++ skipn (length bs) post.
Proof.
  induction bs as [|b bs IH]; intros pre post HL; cbn; [reflexivity|].
  destruct post as [|x post]; [cbn in HL; lia|]. cbn in HL.
  unfold zupd. replace (Z.of_nat (length pre) <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
  rewrite Nat2Z.id, zupd_nat_app.
  replace (pre ++ b :: post) with ((pre ++ [b]) ++ post) by (rewrite <- app_assoc; reflexivity).
  replace (Z.of_nat (length pre) + 1) with (Z.of_nat (length (pre ++ [b]))) by (rewrite length_app; cbn; lia).
  rewrite IH by lia. rewrite <- app_assoc. reflexivity.
Qed.

(* storing at offset k is storing at offset 0 of the part from k on *)
Lemma zstore_mid : forall (buf bs : list Z) (k : nat), (k + length bs <= length buf)%nat ->
  zstore buf (Z.of_nat k) bs = firstn k buf ++ zstore (skipn k buf) 0 bs.
Proof.
  intros buf bs k KL.
  pose proof (zstore_split bs (firstn k buf) (skipn k buf) ltac:(rewrite length_skipn; lia)) as E.
  rewrite firstn_skipn, length_firstn, Nat.min_l in E by lia. rewrite E. f_equal.
  pose proof (zstore_split bs [] (skipn k buf) ltac:(rewrite length_skipn; lia)) as E0. cbn [app length Z.of_nat] in E0.
  rewrite E0. reflexivity.
Qed.

(* an int rc as a register value (as in P/Zf_h_sync.v; restated here outside any section) *)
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

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Notation zf := the_zapiF.
Notation zc := the_zapiC.

(* writable cells stay writable cells (of some content) across a step that only promises wmono; above the image
   (as in P/Zf_h_sync.v; restated here outside the walk's section) *)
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

(* r10's rtest_flush_post says nothing of the result r beyond what is in memory; test_sync's statement needs three
   facts of it (the comprLen range, the buffer's length, its byte range).  The walk proves this stronger post. *)
Definition rtest_flush_post2 (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (C cl PL : Z) (lo B : Z) (canary : word) (m : mem)
    (r : Z * list Z) (s' : PState) : machine_state -> Prop :=
  fun ms' => rtest_flush_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB C cl PL lo B canary m r s' ms'
             /\ 2 <= fst r <= cl /\ zlength (snd r) = cl /\ Forall (fun c => 0 <= c < 256) (snd r).

Definition rtest_flush_stmt2 : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (cp : bptr) (C cl PL D n : Z) (d : list Z) (lo B : Z) (errv canary : word),
  lx_env m s [] LB sp tp B lo errv canary ->
  In (cp, C, cl) LB -> u8arr psegs m C (to_bytes (zrepeat 0 cl)) ->
  PL = bv_unsigned sp + 8 -> rw_cells psegs m PL [C8 (wz cl)] -> PL + 8 <= B ->
  zhc_statics m D n -> bytes_at psegs m D (to_bytes d) -> Forall (fun c => 0 <= c < 256) d -> zlength d = n ->
  (exists b, In b LB /\ blk_addr b <= D /\ D + n <= blk_addr b + blk_size b) ->
  (D + n <= C \/ C + cl <= D) ->
  ZF_MIN <= n <= ZF_MAX -> cl = CLENF zf n ->
  lo <= bv_unsigned sp - ZF_FLUSH_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz C -> a1 = wz PL ->
  implM psegs (test_flushM lops zf d cl) s
        (rtest_flush_post2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB C cl PL lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz ZF_TEST_FLUSH) fc None m (seg_rom psegs)).

Section TF.
  Variable R : zreps.
  Hypothesis ZOK : zlib_okC R.
  Hypothesis CHK : @check_err_stmt PState.
  Hypothesis HFRAME : RHEAP_frame_stmt.
  Hypothesis HBR : RHEAP_block_range_stmt.
  Hypothesis HND : RHEAP_blocks_nodup_stmt.
  Hypothesis HBD : RHEAP_blocks_disjoint_stmt.

  Variables (ra sp gp tp : word) (S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 : word).
  Variables (LB : list block) (C cl D n : Z) (d : list Z) (cp : bptr) (lo B : Z) (canary : word).
  Notation usp := (bv_unsigned sp).
  Notation SS := (usp + -152).
  Notation PL := (usp + 8).
  Hypothesis INC : In (cp, C, cl) LB.
  Hypothesis CLB : 108 <= cl < 2^31.
  Hypothesis NB : 4 <= n < 2^31.
  Hypothesis NR : ZF_MIN <= n <= ZF_MAX.
  Hypothesis CLE : cl = CLENF zf n.
  Hypothesis DLEN : zlength d = n.
  Hypothesis DRNG : Forall (fun c => 0 <= c < 256) d.
  Hypothesis DIN : exists b, In b LB /\ blk_addr b <= D /\ D + n <= blk_addr b + blk_size b.
  Hypothesis DC : D + n <= C \/ C + cl <= D.
  Hypothesis PLB : usp + 16 <= B.
  Hypothesis B63 : B < 2^63.
  Hypothesis LOC : alloc_ceiling <= lo.
  Hypothesis LOG : GLOBALS_TOP <= lo.
  Hypothesis LOSP : lo <= usp - ZF_FLUSH_STACK.
  Hypothesis TP : tp = wz RATP.
  Hypothesis SP16 : usp mod 16 = 0.
  Hypothesis CR : rblock_range C cl.
  Hypothesis LBR : forall b, In b LB -> rblock_range (blk_addr b) (blk_size b).

  Notation XX := [(C, C + cl); (PL, PL + 8); LXW_STDERR].

  (* the frame: 160 bytes; 8 bytes of padding, the z_stream (112 bytes, SS = sp + 8), then s3, s2, s1, s0, ra *)
  Definition FRHI (mm : mem) : Prop := rw_cells psegs mm (usp + -40) [C8 S3; C8 S2; C8 S1; C8 S0; C8 ra].
  Definition FRLO (mm : mem) : Prop := exists j : list byte, rw_cells psegs mm (usp + -160) [CB 8 j].

  (* what every call keeps besides the buffer: the saved registers and everything above (with the comprLen cell),
     the padding, the two statics, the data *)
  Definition TFK (a : Z) : Prop :=
    usp + -40 <= a \/ (usp + -160 <= a < usp + -152) \/ (ZH_STATICS <= a < ZH_STATICS + 16) \/ (D <= a < D + n).

  Lemma client_inner : forall a, lx_client LB usp XX a -> lx_client LB (usp + -160) [(SS, SS + ZS_SIZEOF)] a.
  Proof.
    intros a [HX Hc]. split.
    - cbn [rin_ivs fst snd]. intros [Hi|[]]. unfold ZS_SIZEOF in Hi. destruct Hc as [Hc|[(b & Hb & Hr)|[Hc _]]]; [lia| |].
      + destruct (LBR b Hb) as (_ & _ & _ & BC & _). unfold ZF_FLUSH_STACK, ZH_TEST_STACK, LX_PRINTF_STACK in *. lia.
      + unfold ZF_FLUSH_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in *. lia.
    - destruct Hc as [Hc|[Hc|Hc]]; [left; lia| right; left; exact Hc| right; right; exact Hc].
  Qed.

  (* the kept addresses are clients of a call made with the stream as its footprint *)
  Lemma tfk_client : forall a, TFK a -> lx_client LB (usp + -160) [(SS, SS + ZS_SIZEOF)] a.
  Proof.
    intros a Ha. pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    unfold ZF_FLUSH_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
    destruct Ha as [Ha|[Ha|[Ha|Ha]]].
    - apply stack_client; [lia| cbn [rin_ivs fst snd]; unfold ZS_SIZEOF; lia].
    - apply stack_client; [lia| cbn [rin_ivs fst snd]; unfold ZS_SIZEOF; lia].
    - unfold ZH_STATICS in Ha. split; [cbn [rin_ivs fst snd]; unfold ZS_SIZEOF; lia|]. right; right. split; [lia|].
      unfold ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP. lia.
    - destruct DIN as (b & Hb & B1 & B2). destruct (LBR b Hb) as (_ & _ & _ & BC & _).
      eapply block_client; [exact Hb| lia| cbn [rin_ivs fst snd]; unfold ZS_SIZEOF; lia].
  Qed.

  Lemma pres_munch : forall W m m', munch W m m' -> wmono psegs m m' ->
    (forall a, usp <= a \/ (0x29000 <= a < 0x5c000 /\ ~ stderr_addr a)
               \/ (a < lo /\ (a < 0x10000 \/ 0x5c000 <= a) /\ ~ (C <= a < C + cl)) -> outside W a) ->
    lx_pres LB usp XX m m'.
  Proof.
    intros W m m' MU WM HW. eapply lx_pres_of_munch; [exact MU| exact WM|]. intros a [HX [Ha|[(b & Hb & Hr)|[Ha _]]]]; apply HW.
    - left. exact Ha.
    - right; right. destruct (LBR b Hb) as (_ & _ & _ & BC & BI). split; [lia|]. split; [lia|].
      intros Hc. apply HX. cbn [rin_ivs fst snd]. left. exact Hc.
    - right; left. split; [exact Ha|]. intros Hs. apply HX. cbn [rin_ivs]. right; right; left. unfold LXW_STDERR, LX_STDERR_FILE, stderr_addr in *. cbn [fst snd]. lia.
  Qed.

  Section Inv.
    Variables (m0 : mem) (s0 : PState).

    (* what every call of the body keeps; buf is the compr buffer now, clv the comprLen cell's value *)
    Definition EINV (m : mem) (s : PState) (fc : bv 32) (OW : list block) (buf : list Z) (clv : Z) : Prop :=
      (exists errv, lx_env m s OW LB (Z_to_bv 64 (usp + -160)) tp B lo errv canary)
      /\ FRHI m /\ FRLO m /\ u8arr psegs m C (to_bytes buf) /\ zlength buf = cl
      /\ rw_cells psegs m PL [C8 (wz clv)]
      /\ zhc_statics m D n /\ bytes_at psegs m D (to_bytes d)
      /\ lx_pres LB usp XX m0 m /\ ps_so s = ps_so s0 /\ ps_fa s = ps_fa s0 /\ frm0 fc.

    (* the invariant in a new memory that agrees on the kept addresses *)
    Lemma einv_keep : forall m m' s s' fc fc' OW OW' buf buf' clv errv',
      EINV m s fc OW buf clv -> agree_on TFK m m' ->
      lx_env m' s' OW' LB (Z_to_bv 64 (usp + -160)) tp B lo errv' canary ->
      u8arr psegs m' C (to_bytes buf') -> zlength buf' = cl ->
      lx_pres LB usp XX m m' -> ps_so s' = ps_so s -> ps_fa s' = ps_fa s -> frm0 fc' ->
      EINV m' s' fc' OW' buf' clv.
    Proof.
      intros m m' s s' fc fc' OW OW' buf buf' clv errv' (_ & FRH & (j & FRL) & _ & _ & PLC & ZST & DBY & PRES & ESO & EFA & _) AG ENV' CARR' BL' PR' ESO' EFA' FRM'.
      unfold EINV. split; [exists errv'; exact ENV'|].
      split. { unfold FRHI in *. eapply rw_cells_agree; [exact AG| exact FRH|]. intros a Ha. cbn in Ha. left. lia. }
      split. { exists j. eapply rw_cells_agree; [exact AG| exact FRL|]. intros a Ha. cbn in Ha. right; left. lia. }
      split; [exact CARR'|]. split; [exact BL'|].
      split. { eapply rw_cells_agree; [exact AG| exact PLC|]. intros a Ha. cbn in Ha. left. lia. }
      split. { unfold zhc_statics in *. eapply rw_cells_agree; [exact AG| exact ZST|]. intros a Ha. cbn in Ha. right; right; left. unfold ZH_STATICS in *. lia. }
      split. { eapply bytes_at_agree; [exact AG| exact DBY|]. intros a Ha. rewrite to_bytes_len in Ha. right; right; right. unfold zlength in *. lia. }
      split; [eapply lx_pres_trans; [exact PRES| exact PR']|].
      split; [rewrite ESO'; exact ESO|]. split; [rewrite EFA'; exact EFA| exact FRM'].
    Qed.

    (* across a zlib call whose footprint is the stream (deflateInit_, deflateEnd) *)
    Lemma einv_step : forall m m' s s' fc fc' OW OW' buf clv,
      EINV m s fc OW buf clv ->
      lx_post_env m m' s s' OW' LB (Z_to_bv 64 (usp + -160)) tp B lo canary [(SS, SS + ZS_SIZEOF)] fc' ->
      EINV m' s' fc' OW' buf clv.
    Proof.
      intros m m' s s' fc fc' OW OW' buf clv EI ((errv' & ENV') & FRM' & LXP & ESO' & EFA').
      pose proof EI as (_ & _ & _ & CARR & BL & _).
      pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
      unfold ZF_FLUSH_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
      rewrite unsigned_lit in LXP by lia.
      pose proof CR as (C0 & _ & _ & CC & CI).
      pose proof (agree_of_lx_pres _ _ _ _ _ LXP) as AGC.
      eapply (einv_keep m m' s s' fc fc' OW OW' buf buf clv errv' EI);
        [ eapply agree_on_mono; [exact AGC| exact tfk_client]
        | exact ENV'
        | eapply u8arr_agree; [exact AGC| exact CARR|]; intros a Ha; rewrite to_bytes_len in Ha; unfold zlength in *;
          eapply block_client; [exact INC| cbn [blk_addr blk_size fst snd]; lia| cbn [rin_ivs fst snd]; unfold ZS_SIZEOF; lia]
        | exact BL
        | eapply lx_pres_sub; [exact LXP| exact client_inner]
        | exact ESO' | exact EFA' | exact FRM' ].
    Qed.

    (* across a print to stderr *)
    Lemma einv_print : forall m m' s fc fc' OW buf clv,
      EINV m s fc OW buf clv -> munch [(lo, usp + -160); (RSTDERR, RSTDERR + 232)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
      stk psegs m' lo (usp + -160) -> stderr_wfile0 m' -> frm0 fc' -> EINV m' s fc' OW buf clv.
    Proof.
      intros m m' s fc fc' OW buf clv EI MU WM MI' ST' SEW' FRM'.
      pose proof EI as ((errv & ENV) & _ & _ & CARR & BL & _).
      pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
      unfold ZF_FLUSH_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
      assert (E160 : bv_unsigned (Z_to_bv 64 (usp + -160)) = usp + -160) by (apply unsigned_lit; lia).
      pose proof CR as (C0 & _ & _ & CC & CI).
      pose proof (agree_on_of_munch _ _ _ MU WM) as AG.
      eapply (einv_keep m m' s s fc fc' OW OW buf buf clv errv EI);
        [ eapply agree_on_mono; [exact AG|]; intros a Ha; cbn [outside]; destruct Ha as [Ha|[Ha|[Ha|Ha]]];
          [ lia | lia | unfold ZH_STATICS in Ha; lia
          | destruct DIN as (b & Hb & B1 & B2); destruct (LBR b Hb) as (_ & _ & _ & BC & BI); lia ]
        | eapply (lx_env_munch_se _ m m'); [exact HFRAME| exact ENV| exact MU| exact WM| exact MI'| rewrite E160; exact ST'| rewrite E160; lia| | | exact SEW'];
          [ constructor; [left; cbn [fst]; lia|]; constructor; [| constructor]; right; left; cbn [fst snd];
            unfold RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP; lia
          | intros a Ha; cbn [outside]; unfold stderr_addr in Ha; lia ]
        | eapply u8arr_agree; [exact AG| exact CARR|]; intros a Ha; rewrite to_bytes_len in Ha; cbn [outside]; unfold zlength in *; lia
        | exact BL
        | eapply pres_munch; [exact MU| exact WM|]; intros a Ha; cbn [outside]; unfold stderr_addr in Ha; lia
        | reflexivity | reflexivity | exact FRM' ].
    Qed.

    Notation POST := (rtest_flush_post2 ra sp gp tp S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 s0 LB C cl PL lo B canary m0).

    (* the epilogue at 0x15f98: li a0,0; reload ra, s0, s1, s2, s3; release the frame; ret *)
    Lemma tf_tail : forall s LK buf clv (x1 t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v t3 t4 t5 t6 : word) F fc m (scs : list cell),
      EINV m s fc LK buf clv -> rw_cells psegs m SS scs -> cells_size scs = 112%nat -> (length LK <= 5)%nat ->
      Forall (fun c => 0 <= c < 256) buf -> 2 <= clv <= cl ->
      evt psegs (POST (clv, buf) s)
        (MS (mkR x1 (wz (usp + -160)) gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
            F (wz 0x15f98) fc None m (seg_rom psegs)).
    Proof.
      intros until scs. intros ((errv & ENV) & FRH & (j & FRL) & CARR & BL & PLC & _ & _ & PRES & ESO & EFA & FRM) STR SZc LKL BYT CLV.
      pose proof ENV as (_ & _ & _ & _ & _ & _ & _ & _ & ST & _ & _ & _ & _ & MI).
      pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
      unfold ZF_FLUSH_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
      assert (E160 : bv_unsigned (Z_to_bv 64 (usp + -160)) = usp + -160) by (apply unsigned_lit; lia). rewrite E160 in ST.
      unfold FRHI in FRH. cbv beta delta [MallocRep.wz].
      do 7 zstep.
      assert (FALL : rw_cells psegs m (usp + -160) ([CB 8 j] ++ scs ++ [C8 S3; C8 S2; C8 S1; C8 S0; C8 ra])).
      { apply (proj2 (rw_cells_app psegs _ _ _ _)). split; [exact FRL|].
        apply (proj2 (rw_cells_app psegs _ _ _ _)). split; [eapply rw_cells_addr_eq; [exact STR| cbn; lia]|].
        rewrite SZc. eapply rw_cells_addr_eq; [exact FRH| cbn; lia]. }
      eapply stk_release in FALL; [| exact ST| lia]. rewrite !cells_size_app, SZc in FALL. cbn [cells_size csize Nat.add] in FALL.
      match type of FALL with stk _ _ _ ?hi => replace hi with usp in FALL by (cbn; lia) end.
      zstep.
      apply evt_done. unfold rtest_flush_post2, rtest_flush_post.
      split; [| split; [exact CLV| split; [exact BL| exact BYT]]].
      do 15 eexists. exists F, fc, m, LK. split; [reflexivity|].
      split. { unfold lx_post_env. split; [exists errv; eapply lx_env_sp; [exact ENV| exact FALL| lia]|].
               split; [exact FRM|]. split; [exact PRES|]. split; [exact ESO| exact EFA]. }
      split; [exact LKL|]. split; [reflexivity|]. split; [exact CARR| exact PLC].
    Qed.

    (* a CHECK_ERR arm: [LOAD] is the arm's own code up to fprintf's entry (a0 = stderr, a1 = the format, a2 = the
       name, a3 = rc, through the shared `jal fprintf` at 0x15f94); then the print and the epilogue *)
    Lemma tf_check : forall (An : Z) (name : list Z) (rc : Z) (pc : Z) s LK buf clv (x1 t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v t3 t4 t5 t6 : word) F fc m (scs : list cell),
      harness_name An name -> - 2^31 <= rc < 2^31 ->
      EINV m s fc LK buf clv -> rw_cells psegs m SS scs -> cells_size scs = 112%nat -> (length LK <= 5)%nat ->
      Forall (fun c => 0 <= c < 256) buf -> 2 <= clv <= cl ->
      (forall (Q : machine_state -> Prop) (mm : mem), lx_statics mm -> mem_inv psegs mm ->
         evt psegs Q (MS (mkR (wz 0x15f98) (wz (usp + -160)) gp tp t0 t1 t2 s0v s1v (wz RSTDERR) (wz A_FMT_err) (wz An) (wint rc) a4 a5 a6 a7 s2v s3v S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
                         F (wz 0x22750) fc None mm (seg_rom psegs)) ->
         evt psegs Q (MS (mkR x1 (wz (usp + -160)) gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
                         F (wz pc) fc None mm (seg_rom psegs))) ->
      implM psegs (bind lops (out_stderr lops (msg_err name rc)) (fun _ : unit => ret lops (clv, buf))) s POST
        (MS (mkR x1 (wz (usp + -160)) gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
            F (wz pc) fc None m (seg_rom psegs)).
    Proof.
      intros until scs. intros HN RCR EI STR SZc LKL BYT CLV LOAD.
      pose proof EI as ((errv & ENV) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FRM).
      pose proof ENV as (_ & LXS & _ & SEW & SSP & _ & _ & _ & ST & _ & _ & _ & _ & MI).
      pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
      unfold ZF_FLUSH_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
      assert (E160 : bv_unsigned (Z_to_bv 64 (usp + -160)) = usp + -160) by (apply unsigned_lit; lia).
      unfold implM. iprefix. eapply LOAD; [exact LXS| exact MI|]. cbv beta delta [MallocRep.wz].
      apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s POST msx) end.
      cbn [bind lops Target.ops].
      eapply implM_bind.
      { eapply (CHK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m s lo canary An name rc);
          rewrite ?E160;
          [ exact SEW | reflexivity | reflexivity | reflexivity | exact HN | exact RCR | apply wint_mod32; exact RCR
          | first [exact ST| rewrite E160 in ST; exact ST] | unfold FPRINTF_DEPTH; lia | unfold GLOBALS_TOP; lia | lia
          | exact SSP | exact MI | exact FRM ]. }
      cbv beta. intros [] s3 ms3 PO3.
      destruct PO3 as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F3 & fc3 & m3 & -> & MU3 & WM3 & MI3 & FRM3 & FREG3 & ST3 & SEW3 & SSP3 & ->).
      rewrite E160 in MU3, ST3.
      replace (ret_pc (Z_to_bv 64 0x15f98)) with (Z_to_bv 64 0x15f98) by (symmetry; rpc).
      pose proof (einv_print _ _ _ _ fc3 _ _ _ EI MU3 WM3 MI3 ST3 SEW3 FRM3) as EI3.
      assert (STR3 : rw_cells psegs m3 SS scs).
      { eapply rw_cells_agree; [exact (agree_on_of_munch _ _ _ MU3 WM3)| exact STR|]. intros a Ha. rewrite SZc in Ha. cbn [outside]. lia. }
      apply implM_ret. eapply tf_tail; eassumption.
    Qed.
  End Inv.

  (* the frame after the prologue's stores: the padding, the z_stream's 112 bytes as deflateInit_ wants them, the
     five saved registers *)
  Lemma frame_split_f : forall m (j0 jni jai p1 jti jno jao p2 jto jm js jr : list byte),
    rw_cells psegs m (usp + -160) [CB 8 j0; CB 8 jni; CB 4 jai; CB 4 p1; CB 8 jti; CB 8 jno; CB 4 jao; CB 4 p2; CB 8 jto;
                                   CB 8 jm; CB 8 js; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 jr;
                                   C8 S3; C8 S2; C8 S1; C8 S0; C8 ra] ->
    FRLO m /\ FRHI m
    /\ exists ni ai ti no ao to (jmsg jstate : word),
         rw_cells psegs m SS (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jr]).
  Proof.
    intros m j0 jni jai p1 jti jno jao p2 jto jm js jr FR.
    apply (proj1 (rw_cells_app psegs _ _ [_] _)) in FR. destruct FR as [FR0 FR].
    cbn [cells_size csize Nat.add] in FR. replace (usp + -160 + Z.of_nat 8) with (usp + -152) in FR by lia.
    apply (proj1 (rw_cells_app psegs _ _ [_;_;_;_;_;_;_;_;_;_;_;_;_;_] _)) in FR. destruct FR as [FRS FRH].
    cbn [cells_size csize Nat.add] in FRH. replace (usp + -152 + Z.of_nat 112) with (usp + -40) in FRH by lia.
    split; [exists j0; exact FR0|]. split; [exact FRH|].
    pose proof FRS as [[WFS _] _]. cbn [cells_wf cell_wf] in WFS.
    destruct WFS as (L0 & L1 & Lp1 & L2 & L2b & L3 & Lp2 & L5 & L6 & L7 & _ & _ & _ & L8 & _).
    destruct (le8_of_bytes _ L0) as (ni & _ & Eni). destruct (le4_of_bytes _ L1) as (ai & _ & Eai).
    destruct (le8_of_bytes _ L2) as (ti & _ & Eti). destruct (le8_of_bytes _ L2b) as (no & _ & Eno). destruct (le4_of_bytes _ L3) as (ao & _ & Eao).
    destruct (le8_of_bytes _ L5) as (to & _ & Eto).
    destruct (le8_of_bytes _ L6) as (zmsg & _ & Emsg). destruct (le8_of_bytes _ L7) as (zst & _ & Est).
    exists ni, ai, ti, no, ao, to, (Z_to_bv 64 zmsg), (Z_to_bv 64 zst).
    eapply rw_cells_recast; [exact FRS| |].
    - unfold zs_pub. cbn [app cells_wf cell_wf]. repeat split; assumption.
    - unfold zs_pub, wz. cbn [app cells_bytes cbytes]. rewrite Eni, Eai, Eti, Eno, Eao, Eto, Emsg, Est. reflexivity.
  Qed.

  Notation POSTM s0 m0 := (rtest_flush_post2 ra sp gp tp S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 s0 LB C cl PL lo B canary m0).
  Notation BLK := (bptr * bptr * bptr * bptr * bptr)%type.

  (* test_flushM after its calls' results are named: after the second deflate ... *)
  Definition tf_rest2 (blk : BLK) (ds2 : DSF zf) (buf2 : list Z) : M PState (Z * list Z) :=
    bind lops (deflate_endF lops blk) (fun _ =>
      let re := df_end zf ds2 in
      if negb (re =? Z_OK) then bind lops (out_stderr lops (msg_err NF_deflateEnd re)) (fun _ => ret lops (cl, buf2))
      else ret lops (df_total_out zf ds2, buf2)).

  Arguments tf_rest2 : simpl never.

  (* ... after the first deflate returned Z_OK ... *)
  Definition tf_rest (blk : BLK) (ds1 : DSF zf) (ao1 : Z) (buf1 : list Z) : M PState (Z * list Z) :=
    let buf1' := zstore buf1 3 [(znth buf1 3 + 1) mod 256] in
    let '(ds2, _, _, bs2, rc2) := df_deflate zf d ds1 (zlength d - 3) ao1 Z_FINISH in
    let buf2 := zstore buf1' (df_total_out zf ds1) bs2 in
    if negb (rc2 =? Z_STREAM_END) && negb (rc2 =? Z_OK) then bind lops (out_stderr lops (msg_err NF_deflate2 rc2)) (fun _ => ret lops (cl, buf2))
    else tf_rest2 blk ds2 buf2.

  Arguments tf_rest : simpl never.

  (* ... and after deflateInit_ returned the five blocks *)
  Definition tf_body (blk : BLK) : M PState (Z * list Z) :=
    let '(ds1, _, ao1, bs1, rc1) := df_deflate zf d (df_init zf) 3 cl Z_FULL_FLUSH in
    let buf1 := zstore (zrepeat 0 cl) (df_total_out zf (df_init zf)) bs1 in
    if negb (rc1 =? Z_OK) then bind lops (out_stderr lops (msg_err NF_deflate1 rc1)) (fun _ => ret lops (cl, buf1))
    else tf_rest blk ds1 ao1 buf1.

  Arguments tf_body : simpl never.

  Lemma tf_unfold : test_flushM lops zf d cl =
    bind lops (deflate_initF lops zf) (fun r => match r with
      | None => bind lops (out_stderr lops (msg_err N_deflateInit Z_MEM_ERROR)) (fun _ => ret lops (cl, zrepeat 0 cl))
      | Some blk => tf_body blk end).
  Proof. unfold test_flushM, tf_body, tf_rest, tf_rest2. reflexivity. Qed.

  Lemma zrepeat0_len : zlength (zrepeat 0 cl) = cl.
  Proof. unfold zrepeat, zlength. rewrite repeat_length. lia. Qed.

  (* the prologue, deflateInit_ and its CHECK_ERR arm; K1 is the body from 0x15e9c on *)
  Theorem tf_head0 :
    (forall (m0 : mem) (s0 : PState) (blk : BLK) (As Aw Ap Ah Ab : Z) (ni ai no ao : Z) (p1 p2 : list byte)
            s (x1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc m,
       EINV m0 s0 m s fc (blk5_blocks blk As Aw Ap Ah Ab) (zrepeat 0 cl) cl ->
       rw_cells psegs m SS (zs_pub ni ai 0 no ao 0 p1 p2) ->
       zr_d R m SS (blk5_blocks blk As Aw Ap Ah Ab) (df_init zf) ->
       dsf_tin (df_init zf) = 0 -> dsf_tout (df_init zf) = 0 ->
       implM psegs (tf_body blk) s (POSTM s0 m0)
         (MS (mkR x1 (wz (usp + -160)) gp tp t0 t1 t2 (wz PL) (wz C) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz n) (wz ZH_STATICS) S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
             F (wz 0x15e9c) fc None m (seg_rom psegs))) ->
    forall (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) (s : PState) (errv : word),
    lx_env m0 s [] LB sp tp B lo errv canary ->
    u8arr psegs m0 C (to_bytes (zrepeat 0 cl)) -> rw_cells psegs m0 PL [C8 (wz cl)] ->
    zhc_statics m0 D n -> bytes_at psegs m0 D (to_bytes d) -> frm0 fc ->
    implM psegs (test_flushM lops zf d cl) s (POSTM s m0)
      (MS (mkR ra sp gp tp t0 t1 t2 S0 S1 (wz C) (wz PL) a2 a3 a4 a5 a6 a7 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
          F (wz ZF_TEST_FLUSH) fc None m0 (seg_rom psegs)).
  Proof.
    intros K1. intros until errv. intros ENV0 CARR0 PLC0 ZST0 DBY0 FRM.
    pose proof ENV0 as (HP0 & _ & _ & _ & _ & _ & _ & _ & ST0 & _ & _ & _ & _ & MI0).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof CR as (C0 & _ & _ & CC & CI).
    destruct DIN as (bD & HbD & BD1 & BD2). destruct (LBR bD HbD) as (_ & _ & _ & BDC & BDI).
    unfold ZF_FLUSH_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
    destruct ZOK as (DINIT & _).
    rewrite tf_unfold. cbn [bind lops Target.ops].
    unfold ZF_TEST_FLUSH. cbv beta delta [MallocRep.wz].
    pose proof zrepeat0_len as BL0.
    assert (LCC : Z.of_nat (length (to_bytes (zrepeat 0 cl))) = cl) by (rewrite to_bytes_len; exact BL0).
    assert (LDD : Z.of_nat (length (to_bytes d)) = n) by (rewrite to_bytes_len; exact DLEN).
    unfold zhc_statics, ZH_STATICS in ZST0. cbv beta delta [MallocRep.wz] in ZST0, PLC0.
    pose proof (munch_refl [(usp + -160, usp)] m0) as MU. pose proof (wmono_refl psegs m0) as WM.
    unfold implM. iprefix.
    zstep. carve_frame 160%nat ST0.
    apply (rw_cells_split_CB psegs _ _ [] 160 junk [] [8; 8; 4; 4; 8; 8; 4; 4; 8; 8; 8; 8; 8; 8; 24; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
    do 5 zstep. zstep. zstep. zstep. zstep. zstep. zs. zs. zs. do 6 zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m1 end.
    destruct (frame_split_f m1 _ _ _ _ _ _ _ _ _ _ _ _ FR) as (FRL1 & FRH1 & (ni & ai & ti & no & ao & to & jmsg & jstate & FRS1)). clear FR.
    assert (SPM : (usp + -160) mod 16 = 0) by (clear - SP16 RSP; Z.div_mod_to_equations; lia).
    assert (E160 : bv_unsigned (Z_to_bv 64 (usp + -160)) = usp + -160) by (apply unsigned_lit; lia).
    assert (ENV1 : lx_env m1 s [] LB (Z_to_bv 64 (usp + -160)) tp B lo errv canary).
    { eapply (lx_env_munch [(usp + -160, usp)] m0 m1); [exact HFRAME| exact ENV0| exact MU| exact WM| assumption| rewrite E160; assumption| rewrite E160; lia| |].
      - constructor; [left; cbn [fst]; lia| constructor].
      - intros a Ha. cbn [outside]. lia. }
    pose proof (agree_on_of_munch _ _ _ MU WM) as AG1.
    assert (CARR1 : u8arr psegs m1 C (to_bytes (zrepeat 0 cl))) by (first [exact CARR0| eapply u8arr_agree; [exact AG1| exact CARR0| intros a Ha; rewrite LCC in Ha; cbn [outside]; lia]]).
    assert (PLC1 : rw_cells psegs m1 PL [C8 (Z_to_bv 64 cl)]) by (first [exact PLC0| eapply rw_cells_agree; [exact AG1| exact PLC0| intros a Ha; cbn in Ha; cbn [outside]; lia]]).
    assert (ZST1 : rw_cells psegs m1 239232 [C8 (Z_to_bv 64 n); C8 (Z_to_bv 64 D)]) by (first [exact ZST0| eapply rw_cells_agree; [exact AG1| exact ZST0| intros a Ha; cbn in Ha; cbn [outside]; lia]]).
    assert (DBY1 : bytes_at psegs m1 D (to_bytes d)) by (first [exact DBY0| eapply bytes_at_agree; [exact AG1| exact DBY0| intros a Ha; rewrite LDD in Ha; cbn [outside]; lia]]).
    assert (PRES1 : lx_pres LB usp XX m0 m1) by (eapply pres_munch; [exact MU| exact WM|]; intros a Ha; cbn [outside]; lia).
    assert (EI1 : EINV m0 s m1 s fc [] (zrepeat 0 cl) cl).
    { unfold EINV. split; [exists errv; exact ENV1|]. split; [exact FRH1|]. split; [exact FRL1|]. split; [exact CARR1|]. split; [exact BL0|].
      split; [exact PLC1|]. split; [unfold zhc_statics, ZH_STATICS; exact ZST1|]. split; [exact DBY1|].
      split; [exact PRES1|]. split; [reflexivity|]. split; [reflexivity| exact FRM]. }
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s (POSTM s m0) msx) end.
    eapply implM_bind.
    { eapply DINIT with (S := SS) (lo := lo) (B := B) (errv := errv) (canary := canary);
        [ exact ENV1 | exact FRS1
        | unfold strm_in_frame, ZS_SIZEOF; rewrite E160; repeat split; try lia; clear - SP16 RSP; Z.div_mod_to_equations; lia
        | rewrite E160; unfold Z_DEFLATEINIT_STACK, RMALLOC_STACK; lia | rewrite E160; exact SPM | exact FRM
        | reflexivity | first [reflexivity | (apply bv_eq; reflexivity) | (apply bv_eq; vm_compute; reflexivity)] | reflexivity | reflexivity ]. }
    cbv beta. intros r s2 ms2 PO. unfold deflateInit_postF in PO.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 & -> & PO).
    replace (ret_pc (Z_to_bv 64 0x15e98)) with (Z_to_bv 64 0x15e98) by (symmetry; rpc).
    destruct r as [blk|].
    2:{ destruct PO as (LPE2 & -> & (js & STR2)).
      pose proof (einv_step _ _ _ _ _ _ _ _ _ _ _ _ EI1 LPE2) as EI2.
      change (wint Z_MEM_ERROR) with (Z_to_bv 64 18446744073709551612).
      unfold implM. iprefix. zstep. if_true. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s2 (POSTM s m0) msx) end.
      change (Z_to_bv 64 18446744073709551612) with (wint Z_MEM_ERROR).
      eapply (tf_check m0 s 0x102ae N_deflateInit Z_MEM_ERROR 0x15f08 s2 [] (zrepeat 0 cl) cl);
        [exists [105; 110; 118; 97; 108; 105]; unfold harness_names; cbn [In]; left; reflexivity| unfold Z_MEM_ERROR; lia| exact EI2| exact STR2| reflexivity| cbn; lia| exact (ZFlushClenF.zfc_zrepeat_bytes cl)| lia|].
      intros Q mm (GS1 & GS2) MIm KK. unfold LX_GOT_STDERR, LX_STDERR_PTR, LX_STDERR_FILE in GS1, GS2. cbv beta delta [MallocRep.wz] in GS1, GS2 |- *.
      do 10 zstep. exact KK. }
    destruct PO as (As & Aw & Ap & Ah & Ab & LPE2 & -> & PUB2 & TI0 & TO0 & ZR2).
    pose proof (einv_step _ _ _ _ _ _ _ _ _ _ _ _ EI1 LPE2) as EI2.
    change (wint Z_OK) with (Z_to_bv 64 0).
    unfold implM. iprefix. zstep. if_false. apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s2 (POSTM s m0) msx) end.
    eapply (K1 m0 s blk As Aw Ap Ah Ab _ _ _ _ _ _); [exact EI2| exact PUB2| exact ZR2| exact TI0| exact TO0].
  Qed.

  (* stores into the stream's public part (its first 48 bytes) keep the deflate state's representation *)
  Lemma zrd_pub : forall m m' LBz ds, (forall b, In b LBz -> rblock_range (blk_addr b) (blk_size b)) ->
    zr_d R m SS LBz ds -> munch [(SS, SS + 48)] m m' -> wmono psegs m m' -> zr_d R m' SS LBz ds.
  Proof.
    intros m m' LBz ds LBZR ZR MU WM. eapply (zr_d_frame R); [exact ZR|]. intros a Ha Hin.
    apply (agree_on_of_munch _ _ _ MU WM a Ha). cbn [outside]. split; [| exact I].
    destruct Hin as [Hin|(b & Hb & Hr)]; [unfold ZS_PUB, ZS_SIZEOF in *; lia|].
    destruct (LBZR b Hb) as (_ & _ & _ & BC & _). unfold ZF_FLUSH_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, ZS_PUB in *. lia.
  Qed.

  Lemma blk5_len : forall b As Aw Ap Ah Ab, (length (blk5_blocks b As Aw Ap Ah Ab) <= 5)%nat.
  Proof. intros [[[[b1 b2] b3] b4] b5] As Aw Ap Ah Ab. cbn. lia. Qed.

  Lemma stream_cells_d : forall m LBz ds, zr_d R m SS LBz ds ->
    (exists ni ai ti no ao to p1 p2, rw_cells psegs m SS (zs_pub ni ai ti no ao to p1 p2)) ->
    exists scs, rw_cells psegs m SS scs /\ cells_size scs = 112%nat.
  Proof.
    intros m LBz ds ZR (ni & ai & ti & no & ao & to & p1 & p2 & PUB). destruct (zr_d_stream R _ _ _ _ ZR) as [j PRIV].
    exists (zs_pub ni ai ti no ao to p1 p2 ++ [CB 64 j]). split; [| reflexivity].
    apply (proj2 (rw_cells_app psegs _ _ _ _)). split; [exact PUB|]. eapply rw_cells_addr_eq; [exact PRIV|]. unfold ZS_PUB. cbn. lia.
  Qed.

  (* the bytes of a deflate call's input window, inside the data *)
  Lemma zf_inp_bytes : forall (m : mem) (A : Z) (x : DSF zf) (ain : Z),
    bytes_at psegs m A (to_bytes d) -> 0 <= dsf_tin x -> 0 <= ain -> dsf_tin x + ain <= zlength d ->
    bytes_at psegs m (A + dsf_tin x) (to_bytes (zf_inp d x ain)).
  Proof.
    intros m A x ain H T0 A0 TA. unfold zf_inp. unfold zlength in TA.
    rewrite <- (firstn_skipn (Z.to_nat (dsf_tin x)) d) in H. unfold to_bytes in H. rewrite map_app in H. apply bytes_at_app in H as (_ & H).
    rewrite length_map, length_firstn, Nat.min_l, Z2Nat.id in H by lia.
    rewrite <- (firstn_skipn (Z.to_nat ain) (skipn (Z.to_nat (dsf_tin x)) d)) in H. rewrite map_app in H. apply bytes_at_app in H as (H & _). exact H.
  Qed.

  (* deflate's footprint: the stack below the frame, the stream, the output written, the stream's own blocks *)
  Notation WDF LBz NO len := ([(lo, usp + -160); (SS, SS + ZS_SIZEOF); (NO, NO + len)] ++ map (fun b : block => (blk_addr b, blk_addr b + blk_size b)) LBz).

  Lemma defl_outside : forall (m : mem) (s : PState) (LBz : list block) (errv : word) (NO len : Z),
    lx_env m s LBz LB (Z_to_bv 64 (usp + -160)) tp B lo errv canary -> C <= NO -> NO + len <= C + cl ->
    forall a, usp + -40 <= a \/ (usp + -160 <= a < usp + -152)
              \/ (exists b, In b LB /\ blk_addr b <= a < blk_addr b + blk_size b /\ ~ (NO <= a < NO + len))
              \/ 0x29000 <= a < 0x5c000 ->
    outside (WDF LBz NO len) a.
  Proof.
    intros m s LBz errv NO len ENV N0 N1 a Ha. pose proof ENV as (HP & _).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    unfold ZF_FLUSH_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
    pose proof CR as (C0 & _ & _ & CC & CI).
    assert (LBZR : forall b, In b LBz -> rblock_range (blk_addr b) (blk_size b)).
    { intros b Hb. apply (HBR _ _ _ _ HP). apply in_or_app. left. exact Hb. }
    cbn [app outside]. unfold ZS_SIZEOF.
    split; [| split; [| split; [| apply outside_blocks; intros b Hb Hr]]].
    - destruct Ha as [Ha|[Ha|[(b' & Hb' & Hr' & _)|Ha]]]; [lia| lia| | lia]. destruct (LBR b' Hb') as (_ & _ & _ & BC & _). lia.
    - destruct Ha as [Ha|[Ha|[(b' & Hb' & Hr' & _)|Ha]]]; [lia| lia| | lia]. destruct (LBR b' Hb') as (_ & _ & _ & BC & _). lia.
    - destruct Ha as [Ha|[Ha|[(b' & Hb' & Hr' & Hn)|Ha]]]; [lia| lia| exact Hn| lia].
    - destruct (LBZR b Hb) as (_ & _ & _ & BC & BI).
      destruct Ha as [Ha|[Ha|[(b' & Hb' & Hr' & _)|Ha]]]; [lia| lia| | lia].
      pose proof (heap_sep _ _ _ _ _ _ HND HBD HP Hb Hb') as X. lia.
  Qed.

  (* the invariant across a deflate call (an event-free walk: the post is a footprint); the buffer is given anew *)
  Lemma einv_defl : forall m0 s0 m m' s fc LBz buf buf' clv NO len,
    EINV m0 s0 m s fc LBz buf clv -> C <= NO -> 0 <= len -> NO + len <= C + cl ->
    munch (WDF LBz NO len) m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo (usp + -160) ->
    u8arr psegs m' C (to_bytes buf') -> zlength buf' = cl ->
    EINV m0 s0 m' s fc LBz buf' clv.
  Proof.
    intros m0 s0 m m' s fc LBz buf buf' clv NO len EI N0 L0 N1 MU WM MI' ST' CARR' BL'.
    pose proof EI as ((errv & ENV) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FRM).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    unfold ZF_FLUSH_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
    assert (E160 : bv_unsigned (Z_to_bv 64 (usp + -160)) = usp + -160) by (apply unsigned_lit; lia).
    pose proof CR as (C0 & _ & _ & CC & CI).
    pose proof (defl_outside _ _ _ _ NO len ENV N0 N1) as OUT.
    pose proof (agree_on_of_munch _ _ _ MU WM) as AG.
    eapply (einv_keep m0 s0 m m' s s fc fc LBz LBz buf buf' clv errv EI);
      [ eapply agree_on_mono; [exact AG|]; intros a Ha; apply OUT; destruct Ha as [Ha|[Ha|[Ha|Ha]]];
        [ left; exact Ha | right; left; exact Ha | right; right; right; unfold ZH_STATICS in Ha; lia
        | right; right; left; destruct DIN as (bD & HbD & BD1 & BD2); exists bD; split; [exact HbD|]; split; [lia|]; lia ]
      | eapply (lx_env_munch (WDF LBz NO len) m m'); [exact HFRAME| exact ENV| exact MU| exact WM| exact MI'| rewrite E160; exact ST'| rewrite E160; lia| |];
        [ cbn [app]; constructor; [left; cbn [fst]; lia|]; constructor; [left; cbn [fst]; lia|];
          constructor; [right; right; exists (cp, C, cl); split; [apply in_or_app; right; exact INC|]; cbn [blk_addr blk_size fst snd]; lia|];
          apply Forall_forall; intros iv Hiv; apply in_map_iff in Hiv; destruct Hiv as (b & <- & Hb);
          right; right; exists b; split; [apply in_or_app; left; exact Hb|]; cbn [fst snd]; lia
        | intros a Ha; apply OUT; destruct Ha as [Ha|Ha]; [left; lia| right; right; right; exact Ha] ]
      | exact CARR' | exact BL'
      | eapply lx_pres_of_munch; [exact MU| exact WM|];
        intros a [HX [Ha|[(b & Hb & Hr)|[Ha _]]]]; apply OUT;
        [ left; lia
        | right; right; left; exists b; split; [exact Hb|]; split; [exact Hr|]; intros Hn; apply HX; cbn [rin_ivs fst snd]; left; lia
        | right; right; right; exact Ha ]
      | reflexivity | reflexivity | exact FRM ].
  Qed.

  (* from 0x15e9c: next_in := data, avail_in := 3, next_out := compr, avail_out := *comprLen, deflate (strm,
     Z_FULL_FLUSH), `bnez a0` to the CHECK_ERR arm at 0x15f2c; K2 is the body from 0x15ec8 on *)
  Theorem tf_stage1 :
    (forall (m0 : mem) (s0 : PState) (blk : BLK) (As Aw Ap Ah Ab : Z) (ds1 : DSF zf) (cn1 : Z) (bs1 : list Z) (p1 p2 : list byte)
            s (x1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc m,
       EINV m0 s0 m s fc (blk5_blocks blk As Aw Ap Ah Ab) (zstore (zrepeat 0 cl) 0 bs1) cl ->
       rw_cells psegs m SS (zs_pub (D + cn1) (3 - cn1) (dsf_tin ds1) (C + zlength bs1) (cl - zlength bs1) (dsf_tout ds1) p1 p2) ->
       zr_d R m SS (blk5_blocks blk As Aw Ap Ah Ab) ds1 ->
       dc_deflate zc (zf_inp d (df_init zf) 3) (df_init zf) cl Z_FULL_FLUSH = (ds1, cn1, bs1, Z_OK) ->
       zlength (zf_inp d (df_init zf) 3) = 3 -> dsf_tout (df_init zf) = 0 -> dsf_tin ds1 = cn1 -> dsf_tout ds1 = zlength bs1 ->
       0 <= cn1 <= 3 -> zlength bs1 <= cl -> Forall (fun c => 0 <= c < 256) bs1 ->
       implM psegs (tf_rest blk ds1 (cl - zlength bs1) (zstore (zrepeat 0 cl) 0 bs1)) s (POSTM s0 m0)
         (MS (mkR x1 (wz (usp + -160)) gp tp t0 t1 t2 (wz PL) (wz C) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz n) (wz ZH_STATICS) S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
             F (wz 0x15ec8) fc None m (seg_rom psegs))) ->
    forall (m0 : mem) (s0 : PState) (blk : BLK) (As Aw Ap Ah Ab : Z) (ni ai no ao : Z) (p1 p2 : list byte)
           s (x1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc m,
    EINV m0 s0 m s fc (blk5_blocks blk As Aw Ap Ah Ab) (zrepeat 0 cl) cl ->
    rw_cells psegs m SS (zs_pub ni ai 0 no ao 0 p1 p2) ->
    zr_d R m SS (blk5_blocks blk As Aw Ap Ah Ab) (df_init zf) ->
    dsf_tin (df_init zf) = 0 -> dsf_tout (df_init zf) = 0 ->
    implM psegs (tf_body blk) s (POSTM s0 m0)
      (MS (mkR x1 (wz (usp + -160)) gp tp t0 t1 t2 (wz PL) (wz C) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz n) (wz ZH_STATICS) S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
          F (wz 0x15e9c) fc None m (seg_rom psegs)).
  Proof.
    intros K2. intros until m. intros EI PUB ZR TI0 TO0.
    destruct ZOK as (_ & DEFL & _).
    pose proof EI as ((errv & ENV) & _ & _ & CARR & BL & PLC & ZST & DBY & _ & _ & _ & FRM).
    pose proof ENV as (HP & _ & _ & _ & _ & _ & _ & _ & ST & _ & _ & _ & _ & MI).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof CR as (C0 & _ & _ & CC & CI).
    destruct DIN as (bD & HbD & BD1 & BD2). destruct (LBR bD HbD) as (BD0 & _ & _ & BDC & BDI).
    unfold ZF_FLUSH_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
    assert (E160 : bv_unsigned (Z_to_bv 64 (usp + -160)) = usp + -160) by (apply unsigned_lit; lia). rewrite E160 in ST.
    assert (SPM : (usp + -160) mod 16 = 0) by (clear - SP16 RSP; Z.div_mod_to_equations; lia).
    assert (LCC : Z.of_nat (length (to_bytes (zrepeat 0 cl))) = cl) by (rewrite to_bytes_len; exact BL).
    assert (LDD : Z.of_nat (length (to_bytes d)) = n) by (rewrite to_bytes_len; exact DLEN).
    assert (LBZR : forall b, In b (blk5_blocks blk As Aw Ap Ah Ab) -> rblock_range (blk_addr b) (blk_size b)).
    { intros b Hb. apply (HBR _ _ _ _ HP). apply in_or_app. left. exact Hb. }
    (* the program's first deflate, as the call on its input window *)
    assert (IL1 : zlength (zf_inp d (df_init zf) 3) = 3) by (apply zf_inp_len; rewrite ?TI0, ?DLEN; lia).
    unfold tf_body. rewrite zfm_defl_eq, zfm_dtout_eq, TO0, IL1.
    destruct (dc_deflate zc (zf_inp d (df_init zf) 3) (df_init zf) cl Z_FULL_FLUSH) as [[[ds1 cn1] bs1] rc1] eqn:ED1.
    cbv beta iota zeta.
    unfold zs_pub in PUB. cbn [app] in PUB. unfold zhc_statics, ZH_STATICS in ZST. unfold ZH_STATICS.
    cbv beta delta [MallocRep.wz] in PUB, ZST, PLC |- *.
    pose proof (munch_refl [(SS, SS + 48)] m) as MUz. pose proof (wmono_refl psegs m) as WMz.
    unfold implM. iprefix.
    zstep. zstep. zstep. zstep. first [zs | zstep]. zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m2 end.
    assert (ZR2 : zr_d R m2 SS (blk5_blocks blk As Aw Ap Ah Ab) (df_init zf)) by (eapply zrd_pub; [exact LBZR| exact ZR| exact MUz| exact WMz]).
    assert (ENV2 : lx_env m2 s (blk5_blocks blk As Aw Ap Ah Ab) LB (Z_to_bv 64 (usp + -160)) tp B lo errv canary).
    { eapply (lx_env_munch [(SS, SS + 48)] m m2); [exact HFRAME| exact ENV| exact MUz| exact WMz| exact MI| rewrite E160; exact ST| rewrite E160; lia| |].
      - constructor; [left; cbn [fst]; lia| constructor].
      - intros a Ha. cbn [outside]. lia. }
    pose proof (agree_on_of_munch _ _ _ MUz WMz) as AGz.
    assert (EI2 : EINV m0 s0 m2 s fc (blk5_blocks blk As Aw Ap Ah Ab) (zrepeat 0 cl) cl).
    { eapply (einv_keep m0 s0 m m2 s s fc fc _ _ (zrepeat 0 cl) (zrepeat 0 cl) cl errv EI);
        [ eapply agree_on_mono; [exact AGz|]; intros a Ha; cbn [outside]; destruct Ha as [Ha|[Ha|[Ha|Ha]]]; [lia| lia| unfold ZH_STATICS in Ha; lia| lia]
        | exact ENV2 | exact CARR | exact BL
        | eapply pres_munch; [exact MUz| exact WMz|]; intros a Ha; cbn [outside]; lia
        | reflexivity | reflexivity | exact FRM ]. }
    assert (PUB2 : rw_cells psegs m2 SS (zs_pub D 3 0 C cl 0 p1 p2)).
    { unfold zs_pub. cbn [app]. cbv beta delta [MallocRep.wz].
      first [ exact PUB | (match type of PUB with ?T => idtac "PUBFORM1" T end; fail 100 "the stream cells after the stores") ]. }
    pose proof (zf_inp_bytes m2 D (df_init zf) 3 DBY ltac:(rewrite TI0; lia) ltac:(lia) ltac:(rewrite TI0, DLEN; lia)) as IB1.
    rewrite TI0 in IB1. replace (D + 0) with D in IB1 by lia.
    pose proof ENV2 as (_ & _ & ZLS2 & _).
    eapply evt_cut.
    { eapply DEFL with (S := SS) (NI := D) (NO := C) (LBz := blk5_blocks blk As Aw Ap Ah Ab) (inp := zf_inp d (df_init zf) 3) (oldc := zrepeat 0 cl)
                       (ds := df_init zf) (ao := cl) (flush := Z_FULL_FLUSH) (p1 := p1) (p2 := p2) (lo := lo) (B := B);
        rewrite ?IL1, ?TI0, ?TO0; unfold strm_in_frame, Z_DEFLATE_STACK, ZS_SIZEOF; rewrite ?E160;
        [ nm 1 ltac:(exact PUB2) | nm 2 ltac:(exact ZR2) | nm 3 ltac:(exact IB1) | nm 4 ltac:(exact (zf_inp_range d (df_init zf) 3 DRNG))
        | nm 5 ltac:(lia) | nm 6 ltac:(lia) | nm 7 ltac:(exact CARR) | nm 8 ltac:(exact BL) | nm 9 ltac:(lia) | nm 10 ltac:(lia)
        | nm 11 ltac:(lia) | nm 12 ltac:(lia) | nm 13 ltac:(lia) | nm 14 ltac:(lia) | nm 15 ltac:(lia) | nm 16 ltac:(lia)
        | nm 17 ltac:(right; right; reflexivity)
        | nm 18 ltac:(lia) | nm 19 ltac:(lia) | nm 20 ltac:(first [exact CI | lia])
        | nm 21 ltac:(intros b Hb; pose proof (heap_sep _ _ _ _ _ _ HND HBD HP Hb INC) as X; cbn [blk_addr blk_size fst snd] in X; exact X)
        | nm 22 ltac:(intros b Hb; pose proof (heap_sep _ _ _ _ _ _ HND HBD HP Hb HbD) as X; lia)
        | nm 23 ltac:(lia) | nm 24 ltac:(exact ZLS2)
        | nm 25 ltac:(repeat split; try lia; clear - SP16 RSP; Z.div_mod_to_equations; lia)
        | nm 26 ltac:(exact ST) | nm 27 ltac:(exact LOC) | nm 28 ltac:(unfold GLOBALS_TOP; lia)
        | nm 29 ltac:(lia) | nm 30 ltac:(exact SPM) | nm 31 ltac:(lia) | nm 32 ltac:(exact B63) | nm 33 ltac:(exact MI)
        | nm 34 ltac:(first [reflexivity | (unfold MallocRep.wz; f_equal; lia)]) | nm 35 ltac:(reflexivity) ]. }
    intros ms' PO. unfold deflate_postF in PO.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & p1' & p2' & PO).
    rewrite ED1 in PO. cbv beta iota in PO.
    destruct PO as (-> & MU & WM & MI' & ST' & -> & CN1 & BSL1 & BSR1 & TIN1 & TOU1 & ACI1 & ACO1 & PUB' & ZR' & CARR').
    rewrite E160 in MU, ST'. rewrite IL1 in CN1, TIN1, PUB'. rewrite TI0 in TIN1. rewrite TO0 in TOU1.
    replace (ret_pc (Z_to_bv 64 0x15ec4)) with (Z_to_bv 64 0x15ec4) by (symmetry; rpc).
    assert (BL1 : zlength (zstore (zrepeat 0 cl) 0 bs1) = cl) by (rewrite zstore_length; exact BL).
    assert (BS0 : 0 <= zlength bs1) by (unfold zlength; lia).
    assert (BYT1 : Forall (fun c => 0 <= c < 256) (zstore (zrepeat 0 cl) 0 bs1)) by (apply ZFlushClenF.zfc_zstore_bytes; [apply ZFlushClenF.zfc_zrepeat_bytes| exact BSR1]).
    pose proof (einv_defl _ _ _ _ _ _ _ _ _ _ C (zlength bs1) EI2 ltac:(lia) BS0 ltac:(lia) MU WM MI' ST' CARR' BL1) as EI'.
    destruct (Z.eq_dec rc1 Z_OK) as [RC1|RC1].
    - subst rc1. replace (Z_OK =? Z_OK) with true by reflexivity. cbn [negb].
      change (wint Z_OK) with (Z_to_bv 64 0).
      zstep. if_false. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s (POSTM s0 m0) msx) end.
      eapply (K2 m0 s0 blk As Aw Ap Ah Ab ds1 cn1 bs1 p1' p2'); [exact EI'| exact PUB'| exact ZR'| first [exact ED1 | reflexivity]| exact IL1| exact TO0| lia| lia| exact CN1| exact BSL1| exact BSR1].
    - replace (rc1 =? Z_OK) with false by (symmetry; apply Z.eqb_neq; exact RC1). cbn [negb].
      pose proof (zfm_defl_rc _ _ _ _ _ _ _ _ ED1) as RCR.
      destruct (stream_cells_d _ _ _ ZR' ltac:(do 8 eexists; exact PUB')) as (scs & STR & SZc).
      destruct (wint_cases rc1 RCR) as [[RC0 ERC]|[RC0 ERC]];
        (zstep; if_cases KB; zify_cond KB; try (exfalso; rewrite ?ERC in KB; unfold Z_OK in *; lia);
         apply evt_done;
         lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s (POSTM s0 m0) msx) end;
         eapply (tf_check m0 s0 0x10560 NF_deflate1 rc1 0x15f2c s (blk5_blocks blk As Aw Ap Ah Ab) (zstore (zrepeat 0 cl) 0 bs1) cl);
           [exists []; unfold harness_names; cbn [In]; right; left; reflexivity| exact RCR| exact EI'| exact STR| exact SZc| apply blk5_len| exact BYT1| lia|];
         intros Q mm (GS1 & GS2) MIm KK; unfold LX_GOT_STDERR, LX_STDERR_PTR, LX_STDERR_FILE in GS1, GS2; cbv beta delta [MallocRep.wz] in GS1, GS2 |- *;
         do 10 zstep; exact KK).
  Qed.

  (* the byte that compr[3]++ stores: the low byte of (the zero-extended byte) + 1 *)
  Lemma bump_le1 : forall y : Z, le1 (Z_to_bv 64 (bv_unsigned (Z_to_bv 8 y) + 1)) = [Z_to_bv 8 ((y + 1) mod 256)].
  Proof.
    intros y. unfold le1. cbn [Z_to_le_bytes]. f_equal. apply Z_to_bv8_mod.
    rewrite !Z_to_bv_unsigned. change (bv_wrap 8 ?a) with (a mod 2^8). change (bv_wrap 64 ?a) with (a mod 2^64).
    change (2^8) with 256. change (2^64) with 18446744073709551616.
    Z.div_mod_to_equations. lia.
  Qed.

  (* a byte array splits at k and joins again *)
  Lemma u8arr_split : forall (m : mem) (A : Z) (l : list Z) (k : nat), u8arr psegs m A (to_bytes l) -> (k <= length l)%nat ->
    u8arr psegs m A (to_bytes (firstn k l)) /\ u8arr psegs m (A + Z.of_nat k) (to_bytes (skipn k l)).
  Proof.
    intros m A l k H Hk. apply (rw_cells_of_u8arr psegs) in H.
    assert (R2 : rw_cells psegs m A ([CB k (to_bytes (firstn k l))] ++ [CB (length l - k) (to_bytes (skipn k l))])).
    { eapply rw_cells_recast; [exact H| |].
      - cbn [app cells_wf cell_wf]. rewrite !to_bytes_length, length_firstn, length_skipn. repeat split; lia.
      - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. unfold to_bytes. rewrite <- map_app, firstn_skipn. reflexivity. }
    apply (proj1 (rw_cells_app psegs _ _ _ _)) in R2. destruct R2 as [R1 R2].
    split; [exact (u8arr_of_rw_cells psegs m _ _ _ R1)|].
    apply (u8arr_of_rw_cells psegs m _ (length l - k)). eapply rw_cells_addr_eq; [exact R2|]. cbn [cells_size csize]. lia.
  Qed.

  Lemma u8arr_join : forall (m : mem) (A : Z) (l1 l2 : list Z),
    u8arr psegs m A (to_bytes l1) -> u8arr psegs m (A + Z.of_nat (length l1)) (to_bytes l2) ->
    u8arr psegs m A (to_bytes (l1 ++ l2)).
  Proof.
    intros m A l1 l2 H1 H2. apply (rw_cells_of_u8arr psegs) in H1. apply (rw_cells_of_u8arr psegs) in H2.
    assert (R2 : rw_cells psegs m A ([CB (length (to_bytes l1)) (to_bytes l1)] ++ [CB (length (to_bytes l2)) (to_bytes l2)])).
    { apply (proj2 (rw_cells_app psegs _ _ _ _)). split; [exact H1|]. eapply rw_cells_addr_eq; [exact H2|]. cbn [cells_size csize]. rewrite to_bytes_length. lia. }
    apply (u8arr_of_rw_cells psegs m A (length (to_bytes (l1 ++ l2)))).
    eapply rw_cells_recast; [exact R2| |].
    - cbn [cells_wf cell_wf]. split; [reflexivity| exact I].
    - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. unfold to_bytes. rewrite map_app. reflexivity.
  Qed.

  (* the deflate state's representation across writes outside the stream's private part and its blocks *)
  Lemma zrd_keep : forall m m' LBz ds W, zr_d R m SS LBz ds -> munch W m m' -> wmono psegs m m' ->
    (forall a, (SS + ZS_PUB <= a < SS + ZS_SIZEOF \/ in_block LBz a) -> outside W a) -> zr_d R m' SS LBz ds.
  Proof.
    intros m m' LBz ds W ZR MU WM HO. eapply (zr_d_frame R); [exact ZR|]. intros a Ha Hin.
    apply (agree_on_of_munch _ _ _ MU WM a Ha). apply HO. exact Hin.
  Qed.

  (* the program's pure twin (Spec/ZHarnessF test_flush_pure) in terms of the walk's two deflate results; with
     Z/ZFlushClenF zf_clen_ok_inst it bounds the comprLen that the successful path returns *)
  Lemma tf_pure_eq : forall ds1 cn1 bs1 rc1 ds2 cn2 bs2 rc2,
    dsf_tout (df_init zf) = 0 ->
    dc_deflate zc (zf_inp d (df_init zf) 3) (df_init zf) cl Z_FULL_FLUSH = (ds1, cn1, bs1, rc1) ->
    dc_deflate zc (zf_inp d ds1 (n - 3)) ds1 (cl - zlength bs1) Z_FINISH = (ds2, cn2, bs2, rc2) ->
    test_flush_pure zf d cl =
      (if negb (rc1 =? Z_OK) then (msg_err NF_deflate1 rc1, cl, zstore (zrepeat 0 cl) 0 bs1)
       else let buf1' := zstore (zstore (zrepeat 0 cl) 0 bs1) 3 [(znth (zstore (zrepeat 0 cl) 0 bs1) 3 + 1) mod 256] in
            let buf2 := zstore buf1' (dsf_tout ds1) bs2 in
            if negb (rc2 =? Z_STREAM_END) && negb (rc2 =? Z_OK) then (msg_err NF_deflate2 rc2, cl, buf2)
            else if negb (dc_end zc ds2 =? Z_OK) then (msg_err NF_deflateEnd (dc_end zc ds2), cl, buf2)
                 else ([], dsf_tout ds2, buf2)).
  Proof.
    intros ds1 cn1 bs1 rc1 ds2 cn2 bs2 rc2 TO0 ED1 ED2.
    unfold test_flush_pure. rewrite DLEN. rewrite zfm_defl_eq, ED1. cbv beta iota zeta.
    rewrite !zfm_dtout_eq, TO0.
    destruct (negb (rc1 =? Z_OK)); [reflexivity|].
    rewrite zfm_defl_eq, ED2. cbv beta iota zeta. rewrite ?zfm_dtout_eq, zfm_dend_eq. reflexivity.
  Qed.

  Lemma tf_clen_fin : forall ds1 cn1 bs1 ds2 cn2 bs2 rc2,
    dsf_tout (df_init zf) = 0 ->
    dc_deflate zc (zf_inp d (df_init zf) 3) (df_init zf) cl Z_FULL_FLUSH = (ds1, cn1, bs1, Z_OK) ->
    dc_deflate zc (zf_inp d ds1 (n - 3)) ds1 (cl - zlength bs1) Z_FINISH = (ds2, cn2, bs2, rc2) ->
    rc2 = Z_OK \/ rc2 = Z_STREAM_END -> dc_end zc ds2 = Z_OK -> 2 <= dsf_tout ds2 <= cl.
  Proof.
    intros ds1 cn1 bs1 ds2 cn2 bs2 rc2 TO0 ED1 ED2 R2 EOK.
    pose proof (ZFlushClenF.zf_clen_ok_inst d ltac:(rewrite DLEN; exact NR) DRNG) as H.
    cbv zeta in H. rewrite DLEN in H. rewrite <- CLE in H.
    rewrite (tf_pure_eq _ _ _ _ _ _ _ _ TO0 ED1 ED2), EOK in H.
    replace (Z_OK =? Z_OK) with true in H by reflexivity.
    destruct R2 as [-> | ->].
    - replace (Z_OK =? Z_OK) with true in H by reflexivity. replace (Z_OK =? Z_STREAM_END) with false in H by reflexivity.
      cbn [negb andb] in H. destruct H as (H & _). exact H.
    - replace (Z_STREAM_END =? Z_STREAM_END) with true in H by reflexivity.
      cbn [negb andb] in H. destruct H as (H & _). exact H.
  Qed.

  (* from 0x15ec8 (the first deflate returned Z_OK): compr[3]++, avail_in := dataLen - 3, deflate (strm, Z_FINISH),
     `li a1,2; bgeu a0,a1` to the CHECK_ERR arm at 0x15f50 unless the rc is Z_OK or Z_STREAM_END; K3 is the body
     from 0x15ef0 on.  The first call's accounting (deflate_postF's two equalities) places the second call's input
     window and output. *)
  Theorem tf_stage2 :
    (forall (m0 : mem) (s0 : PState) (blk : BLK) (As Aw Ap Ah Ab : Z) (ds2 : DSF zf) (buf2 : list Z) (ni ai no ao : Z) (p1 p2 : list byte)
            s (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v t3 t4 t5 t6 : word) F fc m,
       EINV m0 s0 m s fc (blk5_blocks blk As Aw Ap Ah Ab) buf2 cl ->
       rw_cells psegs m SS (zs_pub ni ai (dsf_tin ds2) no ao (dsf_tout ds2) p1 p2) ->
       zr_d R m SS (blk5_blocks blk As Aw Ap Ah Ab) ds2 ->
       Forall (fun c => 0 <= c < 256) buf2 -> (dc_end zc ds2 = Z_OK -> 2 <= dsf_tout ds2 <= cl) ->
       implM psegs (tf_rest2 blk ds2 buf2) s (POSTM s0 m0)
         (MS (mkR x1 (wz (usp + -160)) gp tp t0 t1 t2 (wz PL) (wz C) a0 a1 a2 a3 a4 a5 a6 a7 s2v (wz ZH_STATICS) S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
             F (wz 0x15ef0) fc None m (seg_rom psegs))) ->
    forall (m0 : mem) (s0 : PState) (blk : BLK) (As Aw Ap Ah Ab : Z) (ds1 : DSF zf) (cn1 : Z) (bs1 : list Z) (p1 p2 : list byte)
           s (x1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc m,
    EINV m0 s0 m s fc (blk5_blocks blk As Aw Ap Ah Ab) (zstore (zrepeat 0 cl) 0 bs1) cl ->
    rw_cells psegs m SS (zs_pub (D + cn1) (3 - cn1) (dsf_tin ds1) (C + zlength bs1) (cl - zlength bs1) (dsf_tout ds1) p1 p2) ->
    zr_d R m SS (blk5_blocks blk As Aw Ap Ah Ab) ds1 ->
    dc_deflate zc (zf_inp d (df_init zf) 3) (df_init zf) cl Z_FULL_FLUSH = (ds1, cn1, bs1, Z_OK) ->
    zlength (zf_inp d (df_init zf) 3) = 3 -> dsf_tout (df_init zf) = 0 -> dsf_tin ds1 = cn1 -> dsf_tout ds1 = zlength bs1 ->
    0 <= cn1 <= 3 -> zlength bs1 <= cl -> Forall (fun c => 0 <= c < 256) bs1 ->
    implM psegs (tf_rest blk ds1 (cl - zlength bs1) (zstore (zrepeat 0 cl) 0 bs1)) s (POSTM s0 m0)
      (MS (mkR x1 (wz (usp + -160)) gp tp t0 t1 t2 (wz PL) (wz C) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz n) (wz ZH_STATICS) S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
          F (wz 0x15ec8) fc None m (seg_rom psegs)).
  Proof.
    intros K3. intros until m. intros EI PUB ZR ED1 IL1 TO0 TIN1 TOU1 CN1 BSL1 BSR1.
    destruct ZOK as (_ & DEFL & _).
    assert (BS0 : 0 <= zlength bs1) by (unfold zlength; lia).
    assert (BYT1 : Forall (fun c => 0 <= c < 256) (zstore (zrepeat 0 cl) 0 bs1)) by (apply ZFlushClenF.zfc_zstore_bytes; [apply ZFlushClenF.zfc_zrepeat_bytes| exact BSR1]).
    (* the first call's accounting (deflate_postF, r15): total_in is what it consumed, total_out is what it wrote *)
    subst cn1.
    remember (zstore (zrepeat 0 cl) 0 bs1) as buf1 eqn:EBUF1.
    pose proof EI as ((errv & ENV) & _ & _ & CARR & BL & _ & _ & DBY & _ & _ & _ & FRM).
    pose proof ENV as (HP & _ & _ & _ & _ & _ & _ & _ & ST & _ & _ & _ & _ & MI).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof CR as (C0 & _ & _ & CC & CI).
    destruct DIN as (bD & HbD & BD1 & BD2). destruct (LBR bD HbD) as (BD0 & _ & _ & BDC & BDI).
    unfold ZF_FLUSH_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
    assert (E160 : bv_unsigned (Z_to_bv 64 (usp + -160)) = usp + -160) by (apply unsigned_lit; lia). rewrite E160 in ST.
    assert (SPM : (usp + -160) mod 16 = 0) by (clear - SP16 RSP; Z.div_mod_to_equations; lia).
    assert (LDD : Z.of_nat (length (to_bytes d)) = n) by (rewrite to_bytes_len; exact DLEN).
    assert (LBZR : forall b, In b (blk5_blocks blk As Aw Ap Ah Ab) -> rblock_range (blk_addr b) (blk_size b)).
    { intros b Hb. apply (HBR _ _ _ _ HP). apply in_or_app. left. exact Hb. }
    assert (LBZC : forall b, In b (blk5_blocks blk As Aw Ap Ah Ab) -> blk_addr b + blk_size b <= C \/ C + cl <= blk_addr b).
    { intros b Hb. pose proof (heap_sep _ _ _ _ _ _ HND HBD HP Hb INC) as X. cbn [blk_addr blk_size fst snd] in X. exact X. }
    (* the buffer's first four bytes as cells, for compr[3]++; the rest stays an array *)
    assert (EB : exists y0 y1 y2 y3 rest, buf1 = y0 :: y1 :: y2 :: y3 :: rest).
    { unfold zlength in BL. destruct buf1 as [|y0 [|y1 [|y2 [|y3 rest]]]]; cbn [length] in BL; try lia. do 5 eexists. reflexivity. }
    destruct EB as (y0 & y1 & y2 & y3 & rest & EB). clear EBUF1. subst buf1.
    destruct (u8arr_split m C (y0 :: y1 :: y2 :: y3 :: rest) 4 CARR ltac:(cbn [length]; lia)) as (CHD & CTL).
    cbn [firstn skipn] in CHD, CTL. change (Z.of_nat 4) with 4 in CTL.
    assert (LREST : Z.of_nat (length (to_bytes rest)) = cl - 4).
    { rewrite to_bytes_length. unfold zlength in BL. cbn [length] in BL. lia. }
    assert (CELLS : rw_cells psegs m C [CB 3 [Z_to_bv 8 y0; Z_to_bv 8 y1; Z_to_bv 8 y2]; C1 (Z_to_bv 8 y3)]).
    { eapply rw_cells_recast; [exact (rw_cells_of_u8arr psegs m C _ CHD)| cbn [cells_wf cell_wf]; repeat split; reflexivity| reflexivity]. }
    clear CARR CHD.
    (* the tail of the buffer is kept away from the store tactic (it drops an array on the stored byte's base); it is
       carried across the stores by the footprint below *)
    pose proof (conj I CTL) as CTLk. clear CTL.
    (* the program's second deflate, as the call on its input window *)
    unfold tf_rest. rewrite DLEN. cbv zeta.
    set (buf1' := zstore (y0 :: y1 :: y2 :: y3 :: rest) 3 [(znth (y0 :: y1 :: y2 :: y3 :: rest) 3 + 1) mod 256]) in *.
    assert (IL2 : zlength (zf_inp d ds1 (n - 3)) = n - 3) by (apply zf_inp_len; rewrite ?DLEN; lia).
    rewrite zfm_defl_eq, zfm_dtout_eq, TOU1, IL2.
    destruct (dc_deflate zc (zf_inp d ds1 (n - 3)) ds1 (cl - zlength bs1) Z_FINISH) as [[[ds2 cn2] bs2] rc2] eqn:ED2.
    cbv beta iota zeta.
    unfold zs_pub in PUB. cbn [app] in PUB.
    cbv beta delta [MallocRep.wz] in PUB |- *.
    pose proof (munch_refl [(SS, SS + 48); (C + 3, C + 4)] m) as MUz. pose proof (wmono_refl psegs m) as WMz.
    unfold implM. iprefix.
    zstep. zstep. zstep.
    (* sb a0,3(s1): the step tactic finishes a byte store only for a zero-extended byte; put the stored value in that form *)
    zstep. rewrite bump_le1. mem_after_store.
    zstep. zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m2 end.
    assert (CARR2 : u8arr psegs m2 C (to_bytes buf1')).
    { assert (CHD2 : u8arr psegs m2 C (to_bytes [y0; y1; y2; (y3 + 1) mod 256])).
      { apply (u8arr_of_rw_cells psegs m2 C 4).
        first [ (eapply rw_cells_recast; [exact CELLS| cbn [cells_wf cell_wf]; split; [reflexivity| exact I]| reflexivity])
              | (match type of CELLS with ?T => idtac "CELLFORM" T end; fail 100 "the bumped byte") ]. }
      destruct CTLk as [_ CTL].
      assert (CTL2 : u8arr psegs m2 (C + 4) (to_bytes rest)).
      { eapply u8arr_agree; [exact (agree_on_of_munch _ _ _ MUz WMz)| exact CTL|]. intros a Ha. rewrite LREST in Ha. cbn [outside]. lia. }
      pose proof (u8arr_join m2 C [y0; y1; y2; (y3 + 1) mod 256] rest CHD2 CTL2) as J.
      subst buf1'. exact J. }
    assert (BL2 : zlength buf1' = cl) by (subst buf1'; rewrite zstore_length; exact BL).
    pose proof BL2 as BL2n. unfold zlength in BL2n.
    assert (ZR2 : zr_d R m2 SS (blk5_blocks blk As Aw Ap Ah Ab) ds1).
    { eapply zrd_keep; [exact ZR| exact MUz| exact WMz|]. intros a [Ha|(b & Hb & Hr)]; cbn [outside]; (split; [| split; [| exact I]]).
      - unfold ZS_PUB in Ha. lia.
      - unfold ZS_PUB in Ha. lia.
      - destruct (LBZR b Hb) as (_ & _ & _ & BC & _). lia.
      - pose proof (LBZC b Hb). lia. }
    assert (ENV2 : lx_env m2 s (blk5_blocks blk As Aw Ap Ah Ab) LB (Z_to_bv 64 (usp + -160)) tp B lo errv canary).
    { eapply (lx_env_munch [(SS, SS + 48); (C + 3, C + 4)] m m2); [exact HFRAME| exact ENV| exact MUz| exact WMz| exact MI| rewrite E160; exact ST| rewrite E160; lia| |].
      - constructor; [left; cbn [fst]; lia|]. constructor; [| constructor].
        right; right. exists (cp, C, cl). split; [apply in_or_app; right; exact INC|]. cbn [blk_addr blk_size fst snd]. lia.
      - intros a Ha. cbn [outside]. lia. }
    pose proof (agree_on_of_munch _ _ _ MUz WMz) as AGz.
    assert (EI2 : EINV m0 s0 m2 s fc (blk5_blocks blk As Aw Ap Ah Ab) buf1' cl).
    { eapply (einv_keep m0 s0 m m2 s s fc fc _ _ _ buf1' cl errv EI);
        [ eapply agree_on_mono; [exact AGz|]; intros a Ha; cbn [outside]; destruct Ha as [Ha|[Ha|[Ha|Ha]]]; [lia| lia| unfold ZH_STATICS in Ha; lia| lia]
        | exact ENV2 | exact CARR2 | exact BL2
        | eapply pres_munch; [exact MUz| exact WMz|]; intros a Ha; cbn [outside]; lia
        | reflexivity | reflexivity | exact FRM ]. }
    assert (PUB2 : rw_cells psegs m2 SS (zs_pub (D + dsf_tin ds1) (n - 3) (dsf_tin ds1) (C + zlength bs1) (cl - zlength bs1) (dsf_tout ds1) p1 p2)).
    { unfold zs_pub. cbn [app]. cbv beta delta [MallocRep.wz].
      first [ exact PUB | (replace (n - 3) with (n + -3) by lia; exact PUB)
            | (match type of PUB with ?T => idtac "PUBFORM2" T end; fail 100 "the stream cells after the stores") ]. }
    pose proof (zf_inp_bytes m2 D ds1 (n - 3) DBY ltac:(lia) ltac:(lia) ltac:(rewrite DLEN; lia)) as IB2.
    (* the output buffer of the second call: the part of compr from next_out on *)
    assert (KL : (length bs1 <= length buf1')%nat) by (unfold zlength in BSL1; lia).
    destruct (u8arr_split m2 C buf1' (length bs1) CARR2 KL) as (CPRE & CSUF).
    change (Z.of_nat (length bs1)) with (zlength bs1) in CSUF.
    assert (OL : zlength (skipn (length bs1) buf1') = cl - zlength bs1) by (unfold zlength; rewrite length_skipn; lia).
    pose proof ENV2 as (_ & _ & ZLS2 & _).
    eapply evt_cut.
    { eapply DEFL with (S := SS) (NI := D + dsf_tin ds1) (NO := C + zlength bs1) (LBz := blk5_blocks blk As Aw Ap Ah Ab) (inp := zf_inp d ds1 (n - 3))
                       (oldc := skipn (length bs1) buf1') (ds := ds1) (ao := cl - zlength bs1) (flush := Z_FINISH) (p1 := p1) (p2 := p2) (lo := lo) (B := B);
        rewrite ?IL2; unfold strm_in_frame, Z_DEFLATE_STACK, ZS_SIZEOF; rewrite ?E160;
        [ nm 1 ltac:(exact PUB2) | nm 2 ltac:(exact ZR2) | nm 3 ltac:(exact IB2) | nm 4 ltac:(exact (zf_inp_range d ds1 (n - 3) DRNG))
        | nm 5 ltac:(lia) | nm 6 ltac:(lia) | nm 7 ltac:(exact CSUF) | nm 8 ltac:(exact OL) | nm 9 ltac:(lia) | nm 10 ltac:(lia)
        | nm 11 ltac:(lia) | nm 12 ltac:(lia) | nm 13 ltac:(lia) | nm 14 ltac:(lia) | nm 15 ltac:(lia) | nm 16 ltac:(lia)
        | nm 17 ltac:(right; left; reflexivity)
        | nm 18 ltac:(lia) | nm 19 ltac:(lia) | nm 20 ltac:(lia)
        | nm 21 ltac:(intros b Hb; pose proof (LBZC b Hb); lia)
        | nm 22 ltac:(intros b Hb; pose proof (heap_sep _ _ _ _ _ _ HND HBD HP Hb HbD) as X; lia)
        | nm 23 ltac:(lia) | nm 24 ltac:(exact ZLS2)
        | nm 25 ltac:(repeat split; try lia; clear - SP16 RSP; Z.div_mod_to_equations; lia)
        | nm 26 ltac:(exact ST) | nm 27 ltac:(exact LOC) | nm 28 ltac:(unfold GLOBALS_TOP; lia)
        | nm 29 ltac:(lia) | nm 30 ltac:(exact SPM) | nm 31 ltac:(lia) | nm 32 ltac:(exact B63) | nm 33 ltac:(exact MI)
        | nm 34 ltac:(first [reflexivity | (unfold MallocRep.wz; f_equal; lia)]) | nm 35 ltac:(reflexivity) ]. }
    intros ms' PO. unfold deflate_postF in PO.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & p1' & p2' & PO).
    rewrite ED2 in PO. cbv beta iota in PO.
    destruct PO as (-> & MU & WM & MI' & ST' & -> & CN2 & BSL2 & BSR2 & TIN2 & TOU2 & ACI2 & ACO2 & PUB' & ZR' & CSUF').
    rewrite E160 in MU, ST'.
    replace (ret_pc (Z_to_bv 64 0x15ee8)) with (Z_to_bv 64 0x15ee8) by (symmetry; rpc).
    (* the buffer after the call: the kept prefix and the part written from next_out on *)
    assert (BS2 : 0 <= zlength bs2) by (unfold zlength; lia).
    pose proof (defl_outside _ _ _ _ (C + zlength bs1) (zlength bs2) ENV2 ltac:(lia) ltac:(lia)) as OUT.
    pose proof (agree_on_of_munch _ _ _ MU WM) as AG.
    assert (CPRE' : u8arr psegs m' C (to_bytes (firstn (length bs1) buf1'))).
    { eapply u8arr_agree; [exact AG| exact CPRE|]. intros a Ha. rewrite to_bytes_length, length_firstn in Ha.
      apply OUT. right; right; left. exists (cp, C, cl). split; [exact INC|]. cbn [blk_addr blk_size fst snd]. unfold zlength in *. lia. }
    assert (CARR' : u8arr psegs m' C (to_bytes (zstore buf1' (zlength bs1) bs2))).
    { pose proof (u8arr_join m' C (firstn (length bs1) buf1') (zstore (skipn (length bs1) buf1') 0 bs2) CPRE') as J.
      rewrite length_firstn, Nat.min_l in J by exact KL.
      specialize (J CSUF').
      unfold zlength at 1. rewrite (zstore_mid buf1' bs2 (length bs1)); [exact J|].
      unfold zlength in BSL2. lia. }
    assert (BL' : zlength (zstore buf1' (zlength bs1) bs2) = cl) by (rewrite zstore_length; exact BL2).
    pose proof (einv_defl _ _ _ _ _ _ _ _ _ _ (C + zlength bs1) (zlength bs2) EI2 ltac:(lia) BS2 ltac:(lia) MU WM MI' ST' CARR' BL') as EI'.
    assert (BYT2 : Forall (fun c => 0 <= c < 256) (zstore buf1' (zlength bs1) bs2)).
    { apply ZFlushClenF.zfc_zstore_bytes; [| exact BSR2]. subst buf1'.
      apply ZFlushClenF.zfc_zstore_bytes; [exact BYT1| constructor; [apply Z.mod_pos_bound; lia| constructor]]. }
    set (BUF2 := zstore buf1' (zlength bs1) bs2) in *.
    destruct (Z.eq_dec rc2 Z_OK) as [RO|RO].
    - subst rc2. replace (Z_OK =? Z_STREAM_END) with false by reflexivity. replace (Z_OK =? Z_OK) with true by reflexivity. cbn [negb andb].
      change (wint Z_OK) with (Z_to_bv 64 0).
      zstep. zstep. if_false. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s (POSTM s0 m0) msx) end.
      eapply (K3 m0 s0 blk As Aw Ap Ah Ab ds2 BUF2 _ _ _ _ p1' p2');
          [exact EI'| exact PUB'| exact ZR'| exact BYT2
          | intros EOK; apply (tf_clen_fin _ _ _ _ _ _ _ TO0 ED1 ED2); [first [left; reflexivity | right; reflexivity]| exact EOK]].
    - destruct (Z.eq_dec rc2 Z_STREAM_END) as [RS|RS].
      + subst rc2. replace (Z_STREAM_END =? Z_STREAM_END) with true by reflexivity. cbn [negb andb].
        change (wint Z_STREAM_END) with (Z_to_bv 64 1).
        zstep. zstep. if_false. apply evt_done.
        lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s (POSTM s0 m0) msx) end.
        eapply (K3 m0 s0 blk As Aw Ap Ah Ab ds2 BUF2 _ _ _ _ p1' p2');
          [exact EI'| exact PUB'| exact ZR'| exact BYT2
          | intros EOK; apply (tf_clen_fin _ _ _ _ _ _ _ TO0 ED1 ED2); [first [left; reflexivity | right; reflexivity]| exact EOK]].
      + replace (rc2 =? Z_STREAM_END) with false by (symmetry; apply Z.eqb_neq; exact RS).
        replace (rc2 =? Z_OK) with false by (symmetry; apply Z.eqb_neq; exact RO). cbn [negb andb].
        pose proof (zfm_defl_rc _ _ _ _ _ _ _ _ ED2) as RCR.
        destruct (stream_cells_d _ _ _ ZR' ltac:(do 8 eexists; exact PUB')) as (scs & STR & SZc).
        destruct (wint_cases rc2 RCR) as [[RC0 ERC]|[RC0 ERC]];
          (zstep; zstep; if_cases KB; zify_cond KB; try (exfalso; rewrite ?ERC in KB; unfold Z_OK, Z_STREAM_END in *; lia);
           apply evt_done;
           lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s (POSTM s0 m0) msx) end;
           eapply (tf_check m0 s0 0x1043d NF_deflate2 rc2 0x15f50 s (blk5_blocks blk As Aw Ap Ah Ab) BUF2 cl);
             [exists [73; 78; 70]; unfold harness_names; cbn [In]; do 2 right; left; reflexivity| exact RCR| exact EI'| exact STR| exact SZc| apply blk5_len| exact BYT2| lia|];
           intros Q mm (GS1 & GS2) MIm KK; unfold LX_GOT_STDERR, LX_STDERR_PTR, LX_STDERR_FILE in GS1, GS2; cbv beta delta [MallocRep.wz] in GS1, GS2 |- *;
           do 10 zstep; exact KK).
  Qed.

  (* from 0x15ef0 (the second deflate returned Z_OK or Z_STREAM_END): deflateEnd (strm), `bnez a0` to the CHECK_ERR
     arm at 0x15f74, else *comprLen := total_out and the epilogue.  No continuation is left. *)
  Theorem tf_stage3 :
    forall (m0 : mem) (s0 : PState) (blk : BLK) (As Aw Ap Ah Ab : Z) (ds2 : DSF zf) (buf2 : list Z) (ni ai no ao : Z) (p1 p2 : list byte)
           s (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v t3 t4 t5 t6 : word) F fc m,
    EINV m0 s0 m s fc (blk5_blocks blk As Aw Ap Ah Ab) buf2 cl ->
    rw_cells psegs m SS (zs_pub ni ai (dsf_tin ds2) no ao (dsf_tout ds2) p1 p2) ->
    zr_d R m SS (blk5_blocks blk As Aw Ap Ah Ab) ds2 ->
    Forall (fun c => 0 <= c < 256) buf2 -> (dc_end zc ds2 = Z_OK -> 2 <= dsf_tout ds2 <= cl) ->
    implM psegs (tf_rest2 blk ds2 buf2) s (POSTM s0 m0)
      (MS (mkR x1 (wz (usp + -160)) gp tp t0 t1 t2 (wz PL) (wz C) a0 a1 a2 a3 a4 a5 a6 a7 s2v (wz ZH_STATICS) S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
          F (wz 0x15ef0) fc None m (seg_rom psegs)).
  Proof.
    intros until m. intros EI PUB ZR BYT FIN.
    destruct ZOK as (_ & _ & DEND & _).
    pose proof EI as ((errv & ENV) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FRM).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    unfold ZF_FLUSH_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
    assert (E160 : bv_unsigned (Z_to_bv 64 (usp + -160)) = usp + -160) by (apply unsigned_lit; lia).
    assert (SPM : (usp + -160) mod 16 = 0) by (clear - SP16 RSP; Z.div_mod_to_equations; lia).
    unfold tf_rest2. cbn [bind lops Target.ops].
    unfold implM. iprefix. cbv beta delta [MallocRep.wz].
    zstep. zstep. apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s (POSTM s0 m0) msx) end.
    eapply implM_bind.
    { eapply DEND with (S := SS) (b := blk) (As := As) (Aw := Aw) (Ap := Ap) (Ah := Ah) (Ab := Ab) (ds := ds2) (lo := lo) (B := B) (errv := errv) (canary := canary);
        unfold strm_in_frame, Z_DEFLATEEND_STACK, RFREE_STACK, ZS_SIZEOF; rewrite ?E160;
        [ exact ENV | exact PUB | exact ZR
        | repeat split; try lia; clear - SP16 RSP; Z.div_mod_to_equations; lia
        | lia | exact SPM | exact FRM | first [reflexivity | (unfold MallocRep.wz; f_equal; lia)] ]. }
    cbv beta zeta. intros [] s6 ms6 PO6. unfold deflateEnd_postF in PO6.
    destruct PO6 as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F6 & fc6 & m6 & -> & LPE6 & -> & (j1 & j2 & STR6)).
    replace (ret_pc (Z_to_bv 64 0x15ef8)) with (Z_to_bv 64 0x15ef8) by (symmetry; rpc).
    pose proof (einv_step _ _ _ _ _ _ _ _ _ _ _ _ EI LPE6) as EI6.
    pose proof (zfm_dend_rc ds2) as RCRE.
    rewrite zfm_dend_eq, zfm_dtout_eq.
    destruct (Z.eq_dec (dc_end zc ds2) Z_OK) as [EOK|ENZ].
    - rewrite EOK. replace (Z_OK =? Z_OK) with true by reflexivity. cbn [negb]. change (wint Z_OK) with (Z_to_bv 64 0).
      (* `bnez a0` not taken; a0 := total_out; *comprLen := a0; j to the epilogue *)
      pose proof EI6 as ((errv6 & ENV6) & FRH6 & (j0 & FRL6) & CARR6 & BL6 & PLC6 & ZST6 & DBY6 & PRES6 & ESO6 & EFA6 & FRM6).
      pose proof ENV6 as (HP6 & _ & _ & _ & _ & _ & _ & _ & ST6 & _ & _ & _ & _ & MI6).
      rewrite E160 in ST6.
      assert (LCC : Z.of_nat (length (to_bytes buf2)) = cl) by (rewrite to_bytes_len; exact BL6).
      assert (LDD : Z.of_nat (length (to_bytes d)) = n) by (rewrite to_bytes_len; exact DLEN).
      pose proof CR as (C0 & _ & _ & CC & CI).
      destruct DIN as (bD & HbD & BD1 & BD2). destruct (LBR bD HbD) as (BD0 & _ & _ & BDC & BDI).
      unfold FRHI in FRH6. unfold zhc_statics, ZH_STATICS in ZST6. cbv beta delta [MallocRep.wz] in STR6, PLC6, ZST6 |- *.
      pose proof (munch_refl [(PL, PL + 8)] m6) as MU. pose proof (wmono_refl psegs m6) as WM.
      unfold implM. iprefix.
      zstep. if_false. zstep. zstep. zstep.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m7 end.
      apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s6 (POSTM s0 m0) msx) end.
      apply implM_ret.
      eapply (tf_tail m0 s0 s6 [] buf2 (dsf_tout ds2)); [ | exact STR6 | reflexivity | cbn; lia | exact BYT | exact (FIN EOK) ].
      assert (ENV7 : lx_env m7 s6 [] LB (Z_to_bv 64 (usp + -160)) tp B lo errv6 canary).
      { eapply (lx_env_munch [(PL, PL + 8)] m6 m7); [exact HFRAME| exact ENV6| exact MU| exact WM| exact MI6| rewrite E160; exact ST6| rewrite E160; lia| |].
        - constructor; [left; cbn [fst]; lia| constructor].
        - intros a Ha. cbn [outside]. lia. }
      unfold EINV. split; [exists errv6; exact ENV7|]. split; [unfold FRHI; exact FRH6|]. split; [exists j0; exact FRL6|].
      split; [exact CARR6|]. split; [exact BL6|]. split; [exact PLC6|]. split; [unfold zhc_statics, ZH_STATICS; exact ZST6|]. split; [exact DBY6|].
      split. { eapply lx_pres_trans; [exact PRES6|]. eapply lx_pres_of_munch; [exact MU| exact WM|].
               intros a [HX _]. cbn [outside]. split; [| exact I]. intros Hin. apply HX. cbn [rin_ivs fst snd]. right; left. exact Hin. }
      split; [exact ESO6|]. split; [exact EFA6| exact FRM6].
    - replace (dc_end zc ds2 =? Z_OK) with false by (symmetry; apply Z.eqb_neq; exact ENZ). cbn [negb].
      destruct (wint_cases _ RCRE) as [[RC0 ERC]|[RC0 ERC]];
        (unfold implM; iprefix; cbv beta delta [MallocRep.wz];
         zstep; if_cases KB; zify_cond KB; try (exfalso; rewrite ?ERC in KB; unfold Z_OK in *; lia);
         apply evt_done;
         lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s6 (POSTM s0 m0) msx) end;
         eapply (tf_check m0 s0 0x1030b NF_deflateEnd (dc_end zc ds2) 0x15f74 s6 [] buf2 cl);
           [exists [105; 110]; unfold harness_names; cbn [In]; do 3 right; left; reflexivity| exact RCRE| exact EI6| exact STR6| reflexivity| cbn; lia| exact BYT| lia|];
         intros Q mm (GS1 & GS2) MIm KK; unfold LX_GOT_STDERR, LX_STDERR_PTR, LX_STDERR_FILE in GS1, GS2; cbv beta delta [MallocRep.wz] in GS1, GS2 |- *;
         do 9 zstep; exact KK).
  Qed.

End TF.

(* test_flush on flush's plain 1.4 image runs Spec/ZTargetF's test_flushM: P/Zc_iface's rtest_flush_stmt, over the seven
   call statements (zlib_okC R), the fprintf statement and the four heap statements *)
Theorem rtest_flush_proof2 : forall R : zreps,
  zlib_okC R -> @check_err_stmt PState ->
  RHEAP_frame_stmt -> RHEAP_block_range_stmt -> RHEAP_blocks_nodup_stmt -> RHEAP_blocks_disjoint_stmt ->
  rtest_flush_stmt2.
Proof.
  intros R ZOK CHK HFRAME HBR HND HBD.
  unfold rtest_flush_stmt2. intros until canary.
  intros ENV INC CARR PLE PLC PLB ZST DBY DRNG DLEN DIN DC NR CLE LOSP SP16 FRM -> ->.
  subst PL.
  pose proof ENV as (HP & _ & _ & _ & _ & _ & SPB & B63 & _ & LOC & LOG & _ & TP & _).
  assert (LBR : forall b, In b LB -> rblock_range (blk_addr b) (blk_size b)) by (intros b Hb; exact (HBR _ _ _ _ HP Hb)).
  pose proof (LBR _ INC) as CR. cbn [blk_addr blk_size fst snd] in CR.
  pose proof NR as NR'. unfold ZF_MIN, ZF_MAX in NR'.
  assert (NB : 4 <= n < 2^31) by lia.
  assert (CLB : 108 <= cl < 2^31).
  { assert (NM : 1 <= n <= ZF_MAX) by (unfold ZF_MAX; lia).
    pose proof (@zfo_bound _ the_zapiF_ok n NM) as BD. unfold ZBF_MAX, ZF_MAX in BD.
    rewrite CLE. unfold CLENF. lia. }
  assert (PLB' : bv_unsigned sp + 16 <= B) by lia.
  eapply (tf_head0 R) with (cp := cp); try eassumption.
  intros. eapply (tf_stage1 R) with (cp := cp); try eassumption.
  intros. eapply (tf_stage2 R) with (cp := cp); try eassumption.
  intros. eapply (tf_stage3 R) with (cp := cp); try eassumption.
Qed.

(* r10's statement (P/Zc_iface rtest_flush_stmt), by weakening the post *)
Theorem rtest_flush_proof : forall R : zreps,
  zlib_okC R -> @check_err_stmt PState ->
  RHEAP_frame_stmt -> RHEAP_block_range_stmt -> RHEAP_blocks_nodup_stmt -> RHEAP_blocks_disjoint_stmt ->
  rtest_flush_stmt.
Proof.
  intros R ZOK CHK HFRAME HBR HND HBD.
  pose proof (rtest_flush_proof2 R ZOK CHK HFRAME HBR HND HBD) as H. unfold rtest_flush_stmt2 in H.
  unfold rtest_flush_stmt. intros.
  eapply implM_mono; [eapply H; eassumption|]. intros r s' ms' (P & _). exact P.
Qed.
End WithCeiling0.
