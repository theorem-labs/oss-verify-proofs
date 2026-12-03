(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP MonadX.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.MallocP Require Import RMallocRep RMallocTree RMalloc_iface RCalloc_iface.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim STree Malloc Monad Stdio ZApi ZHarness ZInst ZTarget ZApiC ZInstC ZApiF ZHarnessF ZInstF ZApiOkF ZTargetF Target Driver Prog.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Layout Exit Startup_glue Printf_lib Printf_stdio_iface Zlib_iface Driver_iface Drv_kit Zh_kit Zc_iface Zf_h_flush.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require ZApiInst ZApiInstF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation psegs := Image.psegs.
Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.
Ltac rpc := apply ret_pc_even; [lia| reflexivity].

(* the model fact of the entry: compressBound is one function in the two instances *)
#[local] Transparent the_zapi.
Lemma zfm_bound_eq : forall n, z_bound the_zapi n = zf_bound the_zapiF n.
Proof. intros n. unfold the_zapi, ZApiInst.zinst, the_zapiF, ZApiInstF.zinstF. cbn [z_bound zf_bound]. reflexivity. Qed.
#[local] Opaque the_zapi the_zapiF.

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_lia__].

(* the size test `size - ZF_MAX - 1 <u -(ZF_MAX - 3)`: taken exactly when size is outside [4, 2^20] *)
Lemma size_testF : forall n, 0 <= n < 2^30 ->
  (Z.land (n + -1048577) 18446744073709551615 < 18446744073708503043 <-> n < 4 \/ 1048576 < n).
Proof.
  intros n Hn. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.le_gt_cases 1048577 n) as [G|G].
  - rewrite Z.mod_small by lia. lia.
  - replace ((n + -1048577) mod 2^64) with (n + -1048577 + 2^64) by (apply (Z.mod_unique_pos _ _ (-1)); lia). lia.
Qed.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Notation za := the_zapi.
Notation zf := the_zapiF.

Lemma lx_pres_same : forall LB SP X (m : mem), lx_pres LB SP X m m.
Proof. intros LB SP X m a Ha Hc. split; [reflexivity| intros H; exact H]. Qed.

Lemma payload_ok_more : forall (m : mem) LB LB' D d, payload_ok m LB D d -> (forall b, In b LB -> In b LB') -> payload_ok m LB' D d.
Proof.
  intros m LB LB' D d (P1 & P2 & P3 & P4 & P5 & P6) HL. unfold payload_ok.
  split; [exact P1|]. split; [exact P2|]. split; [exact P3|]. split; [exact P4|]. split; [exact P5|].
  destruct P6 as [E|(b & Hb & B1 & B2)]; [left; exact E| right; exists b; split; [apply HL; exact Hb| split; assumption]].
Qed.

(* the two statics (0x3a680, 16 bytes) and the malloc-replaced flag (0x5ae00) are client addresses of every call *)
Lemma zst_client : forall LB SP X a, (239232 <= a < 239248 \/ 372224 <= a < 372228) -> ~ rin_ivs X a -> lx_client LB SP X a.
Proof.
  intros LB SP X a Ha HX. split; [exact HX|]. right; right. split; [lia|].
  unfold ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP. lia.
Qed.

Section FZ.
  Hypothesis CALLOC : rcalloc_stmt.
  Hypothesis FREE : rfree_stmt.
  Hypothesis CBND : compressBound_stmt.
  Hypothesis TFL : rtest_flush_stmt2.
  Hypothesis TSY : rtest_sync_stmt.
  Hypothesis HFRAME : RHEAP_frame_stmt.
  Hypothesis HBR : RHEAP_block_range_stmt.
  Hypothesis HND : RHEAP_blocks_nodup_stmt.
  Hypothesis HBD : RHEAP_blocks_disjoint_stmt.

  (* the exit at 0x161d4: li a0,0; reload ra, s0, s1, s2; release the 48-byte frame; ret *)
  Lemma fz_ret : forall (ra sp gp tp S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 x1 t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z) (j0 : list byte) (W : word) (Q : machine_state -> Prop),
    rw_cells psegs m (bv_unsigned sp + -48) [CB 8 j0; C8 W; C8 S2; C8 S1; C8 S0; C8 ra] ->
    stk psegs m lo (bv_unsigned sp + -48) -> lo <= bv_unsigned sp + -48 -> mem_inv psegs m -> bv_unsigned sp < 2^63 -> 48 <= bv_unsigned sp ->
    (forall t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6', stk psegs m lo (bv_unsigned sp) ->
       Q (MS (mkR ra sp gp tp t0' t1' t2' S0 S1 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 t3' t4' t5' t6')
             F (ret_pc ra) fc None m (seg_rom psegs))) ->
    evt psegs Q (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v S3 S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
                    F (Z_to_bv 64 0x161d4) fc None m (seg_rom psegs)).
  Proof.
    intros until Q. intros FR ST LO MI SPH SPL KK.
    do 6 zstep. release_frame FR ST (bv_unsigned sp). zstep.
    apply evt_done. apply KK. exact ST.
  Qed.

  Lemma fz_exit : forall (ra sp gp tp S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 x1 t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m0 m : mem) (s0 s : PState) (LB LK : list block) (D : Z) (d : list Z) (lo B : Z) (errv canary : word)
      (j0 : list byte) (W : word),
    lx_env m s LK LB (Z_to_bv 64 (bv_unsigned sp + -48)) tp B lo errv canary ->
    rw_cells psegs m (bv_unsigned sp + -48) [CB 8 j0; C8 W; C8 S2; C8 S1; C8 S0; C8 ra] ->
    lx_pres LB (bv_unsigned sp) [LXW_ZH; LXW_STDERR] m0 m -> ps_so s = ps_so s0 -> ps_fa s = ps_fa s0 -> frm0 fc ->
    (length LK <= 7)%nat -> payload_ok m LB D d ->
    bv_unsigned sp <= B -> lo <= bv_unsigned sp - LX_FUZZ_STACK ->
    evt psegs (rfuzz_one_post ra sp gp tp S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 s0 LB D d lo B canary m0 0 s)
        (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v S3 S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
            F (Z_to_bv 64 0x161d4) fc None m (seg_rom psegs)).
  Proof.
    intros until W. intros ENV FR PRES ESO EFA FRM LKL POK SPB LOSP.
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

  Theorem fz_mainF : rfuzz_oneC_stmt.
  Proof.
    unfold rfuzz_oneC_stmt. intros until canary.
    intros HP0 LXS0 ZLS0 SEW0 SSP0 AUX0 SPB B63 ST0 LOC LOG LOSP ERR0 TP MI0 SP16 POK0 SOF0 ADP0 XCB0 FRM -> ->.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof LOSP as LOSP0. unfold LX_FUZZ_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
    pose proof POK0 as (DBY0 & DR & D0 & D63 & D30 & PIN0).
    assert (DL0 : 0 <= zlength d) by (unfold zlength; lia).
    assert (ENV0 : lx_env m s [] LB sp tp B lo errv canary).
    { unfold lx_env. cbn [app]. unfold GLOBALS_TOP. repeat (split; [eassumption|]). eassumption. }
    (* the payload is below the stack window, outside the image, inside a block of LB *)
    assert (PAYR : forall a, D <= a < D + zlength d -> a < lo /\ (a < 0x10000 \/ 0x5c000 <= a) /\ in_block LB a).
    { intros a Ha. destruct PIN0 as [EP|(bd & Hbd & B1 & B2)]; [rewrite EP in Ha; unfold zlength in Ha; cbn in Ha; lia|].
      pose proof (HBR _ _ _ _ HP0 Hbd) as (_ & _ & _ & BC & BI). split; [lia|]. split; [lia|]. exists bd. split; [exact Hbd| lia]. }
    pose proof ZLS0 as (_ & _ & (v1 & v2 & ZHC) & MRP). unfold ZH_STATICS in ZHC. unfold ZL_MREPL in MRP. cbv beta delta [MallocRep.wz] in MRP.
    unfold fuzz_oneF. rewrite (norm8_id d DR). cbn [bind ret lops Target.ops lib_malloc lib_free].
    unfold LX_FUZZ. cbv beta delta [MallocRep.wz].
    pose proof (munch_refl [(bv_unsigned sp + -48, bv_unsigned sp); (ZH_STATICS, ZH_STATICS + 16)] m) as MU. pose proof (wmono_refl psegs m) as WM. unfold ZH_STATICS in MU.
    assert (LD : Z.of_nat (length (to_bytes d)) = zlength d) by (rewrite to_bytes_len; reflexivity).
    assert (E48 : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply unsigned_lit; lia).
    assert (SPM : (bv_unsigned sp + -48) mod 16 = 0) by (clear - SP16 RSP; Z.div_mod_to_equations; lia).
    (* what the entry's own writes (its frame, the two statics) keep *)
    assert (OWNF : forall mm, munch [(bv_unsigned sp + -48, bv_unsigned sp); (239232, 239232 + 16)] m mm -> wmono psegs m mm -> mem_inv psegs mm ->
                     stk psegs mm lo (bv_unsigned sp + -48) -> (exists w1 w2 : word, rw_cells psegs mm 239232 [C8 w1; C8 w2]) ->
                     lx_env mm s [] LB (Z_to_bv 64 (bv_unsigned sp + -48)) tp B lo errv canary
                     /\ lx_pres LB (bv_unsigned sp) [LXW_ZH; LXW_STDERR] m mm /\ payload_ok mm LB D d
                     /\ rw_cells psegs mm 372224 [C4 (Z_to_bv 64 0)]).
    { intros mm MUm WMm MIm STm ZHm. split; [| split; [| split]].
      - eapply (lx_env_munch_gen _ m mm); [exact HFRAME| exact ENV0| exact MUm| exact WMm| exact MIm| rewrite E48; exact STm| rewrite E48; lia| | | | ].
        + constructor; [left; cbn [fst]; lia|]. constructor; [| constructor]. right; left. cbn [fst snd].
          unfold RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP. lia.
        + intros a Ha. cbn [outside]. unfold ZH_STATICS, stderr_addr in Ha. lia.
        + eapply stderr_wfile0_agree; [exact (agree_on_of_munch _ _ _ MUm WMm)| | exact SEW0]. intros a Ha. cbn [outside]. unfold stderr_addr in Ha. lia.
        + exact ZHm.
      - eapply lx_pres_of_munch; [exact MUm| exact WMm|]. intros a [HX [Ha|[(b & Hb & Hr)|[Ha _]]]]; cbn [outside].
        + lia.
        + pose proof (HBR _ _ _ _ HP0 Hb) as (_ & _ & _ & BC & BI). lia.
        + split; [lia|]. split; [| exact I]. intros Hz. apply HX. cbn [rin_ivs]. left. unfold LXW_ZH, ZH_STATICS. cbn [fst snd]. lia.
      - eapply payload_ok_agree; [exact (agree_on_of_munch _ _ _ MUm WMm)| exact POK0|]. intros a Ha. destruct (PAYR a Ha) as (P1 & P2 & _). cbn [outside]. lia.
      - eapply rw_cells_agree; [exact (agree_on_of_munch _ _ _ MUm WMm)| exact MRP|]. intros a Ha. cbn in Ha. cbn [outside]. lia. }
    set (RP := rfuzz_one_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB D d lo B canary m).
    unfold implM. iprefix.
    (* the prologue and compressBound (size) *)
    zstep. carve_frame 48%nat ST0.
    apply (rw_cells_split_CB psegs _ _ [] 48 junk [] [8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
    do 4 zstep. do 3 zstep. zstep.
    eapply evt_cut.
    { eapply (CBND _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ (zlength d)); [lia| reflexivity| assumption]. }
    intros ms' PO. unfold compressBound_post in PO.
    destruct PO as (x0 & x1 & x2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & x3 & x4 & x5 & x6 & -> & BND).
    replace (ret_pc (Z_to_bv 64 0x16150)) with (Z_to_bv 64 0x16150) by (symmetry; rpc).
    replace e0 with (Z_to_bv 64 (bv_unsigned e0)) by (apply Z_to_bv_bv_unsigned).
    remember (bv_unsigned e0) as bz eqn:EBZ.
    (* comprLen := 2 * bound + 100 into its cell; the size test *)
    do 7 zstep. zstep. if_cases KSZ; zify_cond KSZ.
    { (* size outside [ZF_MIN, ZF_MAX]: return 0 *)
      first [ apply (size_testF (zlength d) ltac:(lia)) in KSZ
            | (match type of KSZ with ?T => idtac "KSZFORM" T end; fail 100 "the size test's form") ].
      replace ((zlength d <? ZF_MIN) || (ZF_MAX <? zlength d)) with true
        by (symmetry; apply orb_true_iff; unfold ZF_MIN, ZF_MAX; destruct KSZ; [left; apply Z.ltb_lt| right; apply Z.ltb_lt]; lia).
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m1 end.
      destruct (OWNF m1 MU WM ltac:(assumption) ltac:(assumption) ltac:(exists v1, v2; exact ZHC)) as (ENV1 & PRES1 & POK1 & _).
      apply evt_done. apply impl_ret_ok.
      eapply fz_exit; [exact ENV1| exact FR| exact PRES1| reflexivity| reflexivity| exact FRM| cbn; lia| exact POK1| exact SPB| exact LOSP0]. }
    assert (SZ : 4 <= zlength d <= 1048576).
    { pose proof (size_testF (zlength d) ltac:(lia)) as [_ STT].
      destruct (Z.lt_ge_cases (zlength d) 4) as [X|X]; [exfalso; pose proof (STT (or_introl X)); lia|].
      destruct (Z.lt_ge_cases 1048576 (zlength d)) as [Y|Y]; [exfalso; pose proof (STT (or_intror Y)); lia| lia]. }
    replace ((zlength d <? ZF_MIN) || (ZF_MAX <? zlength d)) with false
      by (symmetry; apply orb_false_iff; unfold ZF_MIN, ZF_MAX; split; [apply Z.ltb_ge| apply Z.ltb_ge]; lia).
    cbv zeta.
    set (n := zlength d) in *. set (cl := CLENF zf n) in *.
    assert (NM : 1 <= n <= ZF_MAX) by (unfold ZF_MAX; lia).
    pose proof (@zfo_bound _ the_zapiF_ok n NM) as BD. unfold ZBF_MAX, ZF_MAX in BD.
    assert (EBN : bz = zf_bound zf n).
    { rewrite EBZ, (BND ltac:(unfold ZH_MAX; lia)), zfm_bound_eq. unfold MallocRep.wz. apply unsigned_lit. lia. }
    assert (ECL : cl = 100 + 2 * zf_bound zf n) by reflexivity.
    assert (CLR : 108 <= cl < 2^31) by lia.
    (* dataLen := size; data := data; calloc (1, comprLen) *)
    do 4 zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m1 end.
    destruct (OWNF m1 MU WM ltac:(assumption) ltac:(assumption) ltac:(exists (Z_to_bv 64 n), (Z_to_bv 64 D); exact ZHC)) as (ENV1 & PRES1 & POK1 & MRP1).
    first [ replace (Z.land bz 18446744073709551615 ≪ 1 + 100) with cl in * by (rewrite land_W64_small by lia; rewrite Z.shiftl_mul_pow2 by lia; lia)
          | (match type of FR with ?T => idtac "FRFORM" T end; fail 100 "the comprLen cell's form") ].
    (* the frame in three parts: the padding, the comprLen cell, the saved registers *)
    apply (proj1 (rw_cells_app psegs _ _ [_] _)) in FR. destruct FR as [FR0 FR].
    cbn [cells_size csize Nat.add] in FR. replace (bv_unsigned sp + -48 + Z.of_nat 8) with (bv_unsigned sp + -40) in FR by lia.
    apply (proj1 (rw_cells_app psegs _ _ [_] _)) in FR. destruct FR as [PLC FRS].
    cbn [cells_size csize Nat.add] in FRS. replace (bv_unsigned sp + -40 + Z.of_nat 8) with (bv_unsigned sp + -32) in FRS by lia.
    (* what every later call keeps: the padding, the saved registers, the client view since entry, the payload,
       the malloc-replaced flag, the two statics *)
    set (WLD := fun (mm : mem) (ss : PState) =>
                  (exists j0 : list byte, rw_cells psegs mm (bv_unsigned sp + -48) [CB 8 j0])
                  /\ rw_cells psegs mm (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]
                  /\ lx_pres LB (bv_unsigned sp) [LXW_ZH; LXW_STDERR] m mm /\ ps_so ss = ps_so s /\ ps_fa ss = ps_fa s
                  /\ payload_ok mm LB D d /\ rw_cells psegs mm 372224 [C4 (Z_to_bv 64 0)]
                  /\ rw_cells psegs mm 239232 [C8 (Z_to_bv 64 n); C8 (Z_to_bv 64 D)]).
    assert (WLD1 : WLD m1 s).
    { unfold WLD. split; [eexists; exact FR0|]. split; [exact FRS|]. split; [exact PRES1|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact POK1|]. split; [exact MRP1| exact ZHC]. }
    (* ... across a heap call (calloc, free) *)
    assert (WLD_heap : forall L mm mm' ss ss' (W : word), WLD mm ss -> rw_cells psegs mm (bv_unsigned sp + -40) [C8 W] ->
                         rheap_pres L (bv_unsigned sp + -48) mm mm' -> (forall b, In b LB -> In b L) ->
                         ps_so ss' = ps_so ss -> ps_fa ss' = ps_fa ss -> WLD mm' ss' /\ rw_cells psegs mm' (bv_unsigned sp + -40) [C8 W]).
    { intros L mm mm' ss ss' W ((j0 & FR0m) & FRm & PRm & ESOm & EFAm & POKm & MRPm & ZHm) PLm HPR HL ESO' EFA'.
      pose proof (agree_of_heap_pres _ _ _ _ HPR) as AG.
      assert (ST : forall a, (239232 <= a < 239248 \/ 372224 <= a < 372228) -> rclient_addr L (bv_unsigned sp + -48) a).
      { intros a Ha. right; left. split; [lia|].
        unfold ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP. lia. }
      unfold WLD. split; [| eapply rw_cells_agree; [exact AG| exact PLm|]; intros a Ha; cbn in Ha; left; lia].
      split; [exists j0; eapply rw_cells_agree; [exact AG| exact FR0m| intros a Ha; left; cbn in Ha; lia]|].
      split; [eapply rw_cells_agree; [exact AG| exact FRm| intros a Ha; left; cbn in Ha; lia]|].
      split. { eapply lx_pres_trans; [exact PRm|]. eapply lx_pres_weaken; [apply (lx_pres_of_heap_pres L _ [LXW_ZH; LXW_STDERR]); exact HPR| lia| exact HL| auto]. }
      split; [rewrite ESO'; exact ESOm|]. split; [rewrite EFA'; exact EFAm|].
      split. { eapply payload_ok_agree; [exact AG| exact POKm|]. intros a Ha. destruct (PAYR a Ha) as (_ & _ & (b & Hb & Hr)). right; right. exists b. split; [apply HL; exact Hb| exact Hr]. }
      split; [eapply rw_cells_agree; [exact AG| exact MRPm|]; intros a Ha; cbn in Ha; apply ST; lia|].
      eapply rw_cells_agree; [exact AG| exact ZHm|]. intros a Ha. cbn in Ha. apply ST. lia. }
    (* ... across a test call with footprint X (inside the blocks of LB', the comprLen cell, stderr) *)
    assert (WLD_lx : forall L X mm mm' ss ss', WLD mm ss -> lx_pres L (bv_unsigned sp + -48) X mm mm' -> (forall b, In b LB -> In b L) ->
                       (forall a, bv_unsigned sp + -48 <= a < bv_unsigned sp + -40 \/ bv_unsigned sp + -32 <= a \/ in_block LB a
                                  \/ (0x29000 <= a < 0x5c000 /\ ~ stderr_addr a) -> ~ rin_ivs X a) ->
                       ps_so ss' = ps_so ss -> ps_fa ss' = ps_fa ss -> WLD mm' ss').
    { intros L X mm mm' ss ss' ((j0 & FR0m) & FRm & PRm & ESOm & EFAm & POKm & MRPm & ZHm) LXP HL NX ESO' EFA'.
      pose proof (agree_of_lx_pres _ _ _ _ _ LXP) as AG.
      unfold WLD. split; [exists j0; eapply rw_cells_agree; [exact AG| exact FR0m|]; intros a Ha; cbn in Ha; apply stack_client; [lia| apply NX; lia]|].
      split; [eapply rw_cells_agree; [exact AG| exact FRm|]; intros a Ha; cbn in Ha; apply stack_client; [lia| apply NX; lia]|].
      split. { eapply lx_pres_trans; [exact PRm|]. eapply lx_pres_sub; [exact LXP|]. intros a [HX Hc]. split.
               - apply NX. destruct Hc as [Hc|[Hc|[Hc Hs]]]; [right; left; lia| right; right; left; exact Hc|].
                 right; right; right. split; [exact Hc|]. intros Hs'. apply HX. cbn [rin_ivs]. right; left. unfold LXW_STDERR, LX_STDERR_FILE, stderr_addr in *. cbn [fst snd]. lia.
               - destruct Hc as [Hc|[(b & Hb & Hr)|Hc]]; [left; lia| right; left; exists b; split; [apply HL; exact Hb| exact Hr]| right; right; exact Hc]. }
      split; [rewrite ESO'; exact ESOm|]. split; [rewrite EFA'; exact EFAm|].
      split. { eapply payload_ok_agree; [exact AG| exact POKm|]. intros a Ha. destruct (PAYR a Ha) as (P1 & P2 & (b & Hb & Hr)).
               eapply block_client; [apply HL; exact Hb| exact Hr|]. apply NX. right; right; left. exists b. split; assumption. }
      split; [eapply rw_cells_agree; [exact AG| exact MRPm|]; intros a Ha; cbn in Ha; apply zst_client; [lia| apply NX; right; right; right; unfold stderr_addr; lia]|].
      eapply rw_cells_agree; [exact AG| exact ZHm|]. intros a Ha. cbn in Ha. apply zst_client; [lia| apply NX; right; right; right; unfold stderr_addr; lia]. }
    pose proof ENV1 as (HP1 & _ & _ & _ & _ & AUX1 & _ & _ & ST1 & _ & _ & ERR1 & _ & MI1). cbn [app] in HP1.
    (* every exit *)
    assert (EXIT : forall mm ss LK errvx (W : word) (y1 w0 w1 w2 s0v s1v c0 c1 c2 c3 c4 c5 c6 c7 s2v w3 w4 w5 w6 : word) Fx fcx,
               lx_env mm ss LK LB (Z_to_bv 64 (bv_unsigned sp + -48)) tp B lo errvx canary -> WLD mm ss ->
               rw_cells psegs mm (bv_unsigned sp + -40) [C8 W] -> frm0 fcx -> (length LK <= 7)%nat ->
               evt psegs (RP 0 ss)
                   (MS (mkR y1 (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp w0 w1 w2 s0v s1v c0 c1 c2 c3 c4 c5 c6 c7 s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 w3 w4 w5 w6)
                       Fx (Z_to_bv 64 0x161d4) fcx None mm (seg_rom psegs))).
    { intros until fcx. intros ENVx ((j0x & FR0x) & FRSx & PRx & ESOx & EFAx & POKx & _) PLx FRMx LKL.
      assert (FRx : rw_cells psegs mm (bv_unsigned sp + -48) ([CB 8 j0x] ++ [C8 W] ++ [C8 s2; C8 s1; C8 s0; C8 ra])).
      { apply (proj2 (rw_cells_app psegs _ _ _ _)). split; [exact FR0x|]. apply (proj2 (rw_cells_app psegs _ _ _ _)).
        split; [eapply rw_cells_addr_eq; [exact PLx| cbn; lia]| eapply rw_cells_addr_eq; [exact FRSx| cbn; lia]]. }
      eapply fz_exit; [exact ENVx| exact FRx| exact PRx| exact ESOx| exact EFAx| exact FRMx| exact LKL| exact POKx| exact SPB| exact LOSP0]. }
    assert (NR : 0 < cl < 2^32) by lia.
    do 2 zstep. apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s RP msx) end.
    eapply implM_bind.
    { eapply (CALLOC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m1 s LB cl lo B errv);
        rewrite ?E48; unfold RCALLOC_STACK, RMALLOC_STACK, RMALLOC_REPLACED;
        [ exact HP1 | exact AUX1 | lia | rewrite E48 in ST1; exact ST1 | exact LOC | lia | exact ERR1 | exact MRP1 | exact MI1 | exact TP | reflexivity | reflexivity | exact NR ]. }
    cbv beta. intros r ss2 ms2 PO. unfold rcalloc_post in PO.
    destruct PO as (g0 & g1 & g2 & h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & g3 & g4 & g5 & g6 & m2 & errv2 & -> & MI2 & ST2 & ERR2 & AUX2 & HPR2 & EFA2 & ESO2 & RES).
    replace (ret_pc (Z_to_bv 64 0x16188)) with (Z_to_bv 64 0x16188) by (symmetry; rpc).
    destruct (WLD_heap LB _ _ _ ss2 _ WLD1 PLC ltac:(rewrite E48 in HPR2; exact HPR2) ltac:(auto) ESO2 EFA2) as [WLD2 PLC2].
    destruct r as [cp|].
    2:{ (* #16543: the first calloc failed (s1 = NULL); the second calloc still runs; then both pointers are freed *)
      destruct RES as [-> HP2].
      assert (ENV2 : lx_env m2 ss2 [] LB (Z_to_bv 64 (bv_unsigned sp + -48)) tp B lo errv2 canary) by (eapply lx_env_heap; [exact ENV1| exact HPR2| exact HP2| exact MI2| exact ST2| exact ERR2| exact AUX2]).
      pose proof WLD2 as (_ & _ & _ & _ & _ & _ & MRP2 & _).
      rewrite E48 in ST2.
      unfold implM. iprefix.
      do 4 zstep.
      apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm ss2 RP msx) end.
      eapply implM_bind.
      { eapply (CALLOC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m2 ss2 LB n lo B errv2);
          rewrite ?E48; unfold RCALLOC_STACK, RMALLOC_STACK, RMALLOC_REPLACED;
          [ exact HP2 | exact AUX2 | lia | exact ST2 | exact LOC | lia | exact ERR2 | exact MRP2 | exact MI2 | exact TP | reflexivity | reflexivity | lia ]. }
      cbv beta. intros r ss3 ms3 PO. unfold rcalloc_post in PO.
      destruct PO as (i0 & i1 & i2 & k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & i3 & i4 & i5 & i6 & m3 & errv3 & -> & MI3 & ST3 & ERR3 & AUX3 & HPR3 & EFA3 & ESO3 & RES).
      replace (ret_pc (Z_to_bv 64 0x16198)) with (Z_to_bv 64 0x16198) by (symmetry; rpc).
      rewrite E48 in HPR3.
      destruct (WLD_heap LB m2 m3 ss2 ss3 _ WLD2 PLC2 HPR3 ltac:(auto) ESO3 EFA3) as [WLD3 PLC3].
      destruct r as [up|].
      - (* the second calloc succeeded: mv s2,a0; beqz s1 is taken; free (NULL), then free (uncompr) *)
        destruct RES as (U & -> & UR & HP3 & UZ3).
        assert (ENV3 : lx_env m3 ss3 [(up, U, n)] LB (Z_to_bv 64 (bv_unsigned sp + -48)) tp B lo errv3 canary) by (eapply lx_env_heap; [exact ENV2| rewrite E48; exact HPR3| exact HP3| exact MI3| exact ST3| exact ERR3| exact AUX3]).
        rewrite E48 in ST3.
        apply implM_ret_bind.
        unfold implM. iprefix.
        zstep. zstep. if_true. do 2 zstep.
        eapply evt_cut; [apply rfree_null_spec; reflexivity|]. cbv beta. intros ms4 ->.
        replace (ret_pc (Z_to_bv 64 0x161cc)) with (Z_to_bv 64 0x161cc) by (symmetry; rpc).
        do 2 zstep.
        apply evt_done.
        lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm ss3 RP msx) end.
        eapply implM_bind.
        { eapply (FREE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m3 ss3 _ up U n lo B errv3);
            rewrite ?E48; unfold RFREE_STACK;
            [ exact HP3 | left; reflexivity | exact AUX3 | lia | exact ST3 | exact LOC | lia | exact ERR3 | exact MI3 | exact TP | reflexivity ]. }
        cbv beta. intros [] ss4 ms4 PO.
        destruct PO as (fa0 & fa1 & fa2 & fb0 & fb1 & fb2 & fb3 & fb4 & fb5 & fb6 & fb7 & fa3 & fa4 & fa5 & fa6 & m4 & -> & MI4 & ST4 & ERR4 & AUX4 & HPR4 & EFA4 & ESO4 & HP4).
        replace (ret_pc (Z_to_bv 64 0x161d4)) with (Z_to_bv 64 0x161d4) by (symmetry; rpc).
        rewrite (lb_remove_head up U n _ (HND _ _ _ HP3)) in HPR4, HP4. rewrite E48 in HPR4.
        destruct (WLD_heap LB m3 m4 ss3 ss4 _ WLD3 PLC3 HPR4 ltac:(auto) ESO4 EFA4) as [WLD4 PLC4].
        assert (ENV4 : lx_env m4 ss4 [] LB (Z_to_bv 64 (bv_unsigned sp + -48)) tp B lo errv3 canary).
        { eapply (lx_env_heap m3 m4 ss3 ss4); [exact ENV3| rewrite E48; exact HPR4| exact HP4| exact MI4| exact ST4| exact ERR4| exact AUX4]. }
        apply implM_ret. eapply EXIT; [exact ENV4| exact WLD4| exact PLC4| exact FRM| cbn; lia].
      - (* the second calloc failed too: beqz s1 is taken; free (NULL) twice *)
        destruct RES as [-> HP3].
        assert (ENV3 : lx_env m3 ss3 [] LB (Z_to_bv 64 (bv_unsigned sp + -48)) tp B lo errv3 canary) by (eapply lx_env_heap; [exact ENV2| rewrite E48; exact HPR3| exact HP3| exact MI3| exact ST3| exact ERR3| exact AUX3]).
        apply implM_ret_bind. apply implM_ret_bind. apply implM_ret.
        zstep. zstep. if_true. do 2 zstep.
        eapply evt_cut; [apply rfree_null_spec; reflexivity|]. cbv beta. intros ms4 ->.
        replace (ret_pc (Z_to_bv 64 0x161cc)) with (Z_to_bv 64 0x161cc) by (symmetry; rpc).
        do 2 zstep.
        eapply evt_cut; [apply rfree_null_spec; reflexivity|]. cbv beta. intros ms5 ->.
        replace (ret_pc (Z_to_bv 64 0x161d4)) with (Z_to_bv 64 0x161d4) by (symmetry; rpc).
        eapply EXIT; [exact ENV3| exact WLD3| exact PLC3| exact FRM| cbn; lia]. }
    destruct RES as (C & -> & CR & HP2 & CZ2).
    pose proof CR as (C0 & _ & _ & CC & CI).
    assert (ENV2 : lx_env m2 ss2 [(cp, C, cl)] LB (Z_to_bv 64 (bv_unsigned sp + -48)) tp B lo errv2 canary) by (eapply lx_env_heap; [exact ENV1| exact HPR2| exact HP2| exact MI2| exact ST2| exact ERR2| exact AUX2]).
    pose proof WLD2 as (_ & _ & _ & _ & _ & _ & MRP2 & _).
    rewrite E48 in ST2.
    (* calloc (1, size) *)
    unfold implM. iprefix.
    do 4 zstep.
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm ss2 RP msx) end.
    eapply implM_bind.
    { eapply (CALLOC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m2 ss2 ((cp, C, cl) :: LB) n lo B errv2);
        rewrite ?E48; unfold RCALLOC_STACK, RMALLOC_STACK, RMALLOC_REPLACED;
        [ exact HP2 | exact AUX2 | lia | exact ST2 | exact LOC | lia | exact ERR2 | exact MRP2 | exact MI2 | exact TP | reflexivity | reflexivity | lia ]. }
    cbv beta. intros r ss3 ms3 PO. unfold rcalloc_post in PO.
    destruct PO as (i0 & i1 & i2 & k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & i3 & i4 & i5 & i6 & m3 & errv3 & -> & MI3 & ST3 & ERR3 & AUX3 & HPR3 & EFA3 & ESO3 & RES).
    replace (ret_pc (Z_to_bv 64 0x16198)) with (Z_to_bv 64 0x16198) by (symmetry; rpc).
    rewrite E48 in HPR3.
    destruct (WLD_heap ((cp, C, cl) :: LB) m2 m3 ss2 ss3 _ WLD2 PLC2 HPR3 ltac:(intros b Hb; right; exact Hb) ESO3 EFA3) as [WLD3 PLC3].
    assert (HPR3' : rheap_pres LB (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) m2 m3) by (rewrite E48; eapply rheap_pres_weaken; [exact HPR3| lia| intros b Hb; right; exact Hb]).
    destruct r as [up|].
    2:{ (* #16543: the second calloc failed (s2 = NULL): beqz s1 falls through, beqz s2 is taken; free (compr), then free (NULL) *)
      destruct RES as [-> HP3].
      assert (ENV3 : lx_env m3 ss3 [(cp, C, cl)] LB (Z_to_bv 64 (bv_unsigned sp + -48)) tp B lo errv3 canary) by (eapply lx_env_heap; [exact ENV2| exact HPR3'| exact HP3| exact MI3| exact ST3| exact ERR3| exact AUX3]).
      rewrite E48 in ST3.
      unfold implM. iprefix.
      zstep. zstep. if_cases KC; zify_cond KC; [exfalso; lia|]. zstep. if_true. do 2 zstep.
      apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm ss3 RP msx) end.
      eapply implM_bind.
      { eapply (FREE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m3 ss3 _ cp C cl lo B errv3);
          rewrite ?E48; unfold RFREE_STACK;
          [ exact HP3 | left; reflexivity | exact AUX3 | lia | exact ST3 | exact LOC | lia | exact ERR3 | exact MI3 | exact TP | reflexivity ]. }
      cbv beta. intros [] ss4 ms4 PO.
      destruct PO as (fa0 & fa1 & fa2 & fb0 & fb1 & fb2 & fb3 & fb4 & fb5 & fb6 & fb7 & fa3 & fa4 & fa5 & fa6 & m4 & -> & MI4 & ST4 & ERR4 & AUX4 & HPR4 & EFA4 & ESO4 & HP4).
      replace (ret_pc (Z_to_bv 64 0x161cc)) with (Z_to_bv 64 0x161cc) by (symmetry; rpc).
      rewrite (lb_remove_head cp C cl _ (HND _ _ _ HP3)) in HPR4, HP4. rewrite E48 in HPR4.
      destruct (WLD_heap LB m3 m4 ss3 ss4 _ WLD3 PLC3 HPR4 ltac:(auto) ESO4 EFA4) as [WLD4 PLC4].
      assert (ENV4 : lx_env m4 ss4 [] LB (Z_to_bv 64 (bv_unsigned sp + -48)) tp B lo errv3 canary).
      { eapply (lx_env_heap m3 m4 ss3 ss4); [exact ENV3| rewrite E48; exact HPR4| exact HP4| exact MI4| exact ST4| exact ERR4| exact AUX4]. }
      apply implM_ret_bind. apply implM_ret.
      do 2 zstep.
      eapply evt_cut; [apply rfree_null_spec; reflexivity|]. cbv beta. intros ms5 ->.
      replace (ret_pc (Z_to_bv 64 0x161d4)) with (Z_to_bv 64 0x161d4) by (symmetry; rpc).
      eapply EXIT; [exact ENV4| exact WLD4| exact PLC4| exact FRM| cbn; lia]. }
    destruct RES as (U & -> & UR & HP3 & UZ3).
    pose proof UR as (U0 & _ & _ & UC & UI).
    set (LB' := (up, U, n) :: (cp, C, cl) :: LB) in *.
    assert (ENV3 : lx_env m3 ss3 [] LB' (Z_to_bv 64 (bv_unsigned sp + -48)) tp B lo errv3 canary).
    { eapply lx_env_blocks; [eapply (lx_env_heap m2 m3 ss2 ss3 _ [(up, U, n); (cp, C, cl)] LB); [exact ENV2| exact HPR3'| exact HP3| exact MI3| exact ST3| exact ERR3| exact AUX3]| exact HP3]. }
    rewrite E48 in ST3.
    pose proof WLD3 as (_ & _ & _ & _ & _ & POK3 & _ & ZH3).
    assert (NEQ : up <> cp).
    { pose proof (HND _ _ _ HP3) as ND. cbn [map blk_id fst] in ND. inversion ND as [|? ? NI _]; subst. intros E. apply NI. left. symmetry. exact E. }
    assert (SEPC : forall b, In b LB -> blk_addr b + blk_size b <= C \/ C + cl <= blk_addr b).
    { intros b Hb. pose proof (heap_sep ss2 [(cp, C, cl)] LB m2 (cp, C, cl) b HND HBD HP2 ltac:(left; reflexivity) Hb) as X. cbn [blk_addr blk_size fst snd] in X. lia. }
    assert (SEPU : forall b, In b ((cp, C, cl) :: LB) -> blk_addr b + blk_size b <= U \/ U + n <= blk_addr b).
    { intros b Hb. pose proof (heap_sep ss3 [(up, U, n)] ((cp, C, cl) :: LB) m3 (up, U, n) b HND HBD HP3 ltac:(left; reflexivity) Hb) as X. cbn [blk_addr blk_size fst snd] in X. lia. }
    destruct PIN0 as [EP|(bd & Hbd & BD1 & BD2)]; [exfalso; subst n; rewrite EP in SZ; unfold zlength in SZ; cbn in SZ; lia|].
    fold n in BD2.
    pose proof (HBR _ _ _ _ HP0 Hbd) as (_ & _ & BDS & BDC & _).
    assert (DC : D + n <= C \/ C + cl <= D) by (pose proof (SEPC bd Hbd); lia).
    assert (DU : D + n <= U \/ U + n <= D) by (pose proof (SEPU bd ltac:(right; exact Hbd)); lia).
    assert (CU : U + n <= C \/ C + cl <= U) by (pose proof (SEPU (cp, C, cl) ltac:(left; reflexivity)) as X; cbn [blk_addr blk_size fst snd] in X; lia).
    assert (CZ3 : u8arr psegs m3 C (to_bytes (zrepeat 0 cl))).
    { rewrite to_bytes_zrepeat0. apply (u8arr_of_rw_cells psegs _ _ (Z.to_nat cl)). eapply rw_cells_agree; [exact (agree_of_heap_pres _ _ _ _ HPR3)| exact CZ2|].
      intros a Ha. cbn in Ha. right; right. exists (cp, C, cl). split; [left; reflexivity| cbn [blk_addr blk_size fst snd]; lia]. }
    assert (UZ3' : u8arr psegs m3 U (to_bytes (zrepeat 0 n))) by (rewrite to_bytes_zrepeat0; apply (u8arr_of_rw_cells psegs _ _ (Z.to_nat n)); exact UZ3).
    pose proof POK3 as (DBY3 & _).
    (* test_flush (compr, &comprLen) *)
    unfold implM. iprefix.
    zstep. zstep. if_cases KC; zify_cond KC; [exfalso; lia|]. zstep. if_cases KU; zify_cond KU; [exfalso; lia|]. do 3 zstep.
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm ss3 RP msx) end.
    eapply implM_bind.
    { eapply (TFL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m3 ss3 LB' cp C cl (bv_unsigned sp + -40) D n d lo B errv3 canary);
        rewrite ?E48; unfold ZF_FLUSH_STACK, ZH_TEST_STACK, LX_PRINTF_STACK;
        [ exact ENV3 | right; left; reflexivity | exact CZ3 | lia | exact PLC3 | lia
        | unfold zhc_statics, ZH_STATICS; cbv beta delta [MallocRep.wz]; exact ZH3 | exact DBY3 | exact DR | reflexivity
        | exists bd; split; [right; right; exact Hbd| lia] | exact DC | unfold ZF_MIN, ZF_MAX; lia | reflexivity
        | lia | exact SPM | exact FRM | reflexivity | first [reflexivity | (unfold MallocRep.wz; f_equal; lia)] ]. }
    cbv beta. intros [clen comp] ss4 ms4 PO. unfold rtest_flush_post2, rtest_flush_post in PO. cbn [fst snd] in PO.
    destruct PO as ((z0 & z1 & z2 & o0 & o1 & o2 & o3 & o4 & o5 & o6 & o7 & z3 & z4 & z5 & z6 & F4 & fc4 & m4 & LK4 & -> & ((errv4 & ENV4) & FRM4 & LXP4 & ESO4 & EFA4) & LKL4 & -> & CARR4 & PLC4) & CLN4 & CLL4 & CBY4).
    replace (ret_pc (Z_to_bv 64 0x161b0)) with (Z_to_bv 64 0x161b0) by (symmetry; rpc).
    rewrite E48 in LXP4.
    assert (WLD4 : WLD m4 ss4).
    { eapply (WLD_lx LB' _ m3 m4 ss3 ss4 WLD3 LXP4); [intros b Hb; right; right; exact Hb| | exact ESO4| exact EFA4].
      intros a Ha. cbn [rin_ivs fst snd]. unfold LXW_STDERR, LX_STDERR_FILE, stderr_addr in *. cbn [fst snd].
      destruct Ha as [Ha|[Ha|[(b & Hb & Hr)|Ha]]]; [lia| lia| pose proof (SEPC b Hb); pose proof (HBR _ _ _ _ HP0 Hb) as (_ & _ & _ & BC & BI); lia| lia]. }
    pose proof (agree_of_lx_pres _ _ _ _ _ LXP4) as AG4.
    assert (UZ4 : u8arr psegs m4 U (to_bytes (zrepeat 0 n))).
    { eapply u8arr_agree; [exact AG4| exact UZ3'|]. intros a Ha. rewrite to_bytes_len in Ha. unfold zrepeat in Ha. rewrite repeat_length in Ha.
      eapply block_client; [left; reflexivity| cbn [blk_addr blk_size fst snd]; lia|]. cbn [rin_ivs fst snd]. unfold LXW_STDERR, LX_STDERR_FILE. cbn [fst snd]. lia. }
    pose proof ENV4 as (HP4 & _).
    assert (ENV4' : lx_env m4 ss4 [] (LK4 ++ LB') (Z_to_bv 64 (bv_unsigned sp + -48)) tp B lo errv4 canary) by (eapply lx_env_blocks; [exact ENV4| exact HP4]).
    assert (UL : zlength (zrepeat 0 n) = n) by (unfold zlength, zrepeat; rewrite repeat_length; lia).
    cbv beta delta [MallocRep.wz] in PLC4.
    (* test_sync (compr, comprLen, uncompr, size) *)
    unfold implM. iprefix. do 5 zstep.
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm ss4 RP msx) end.
    eapply implM_bind.
    { eapply (TSY _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F4 fc4 m4 ss4 (LK4 ++ LB') cp up C cl clen U n comp (zrepeat 0 n) lo B errv4 canary);
        rewrite ?E48; unfold ZF_SYNC_STACK, ZH_TEST_STACK, LX_PRINTF_STACK;
        [ exact ENV4' | apply in_or_app; right; right; left; reflexivity | exact CARR4 | exact CLL4 | exact CBY4
        | apply in_or_app; right; left; reflexivity | exact UZ4 | exact UL | exact NEQ | unfold ZF_MIN, ZF_MAX; lia | reflexivity | exact CLN4
        | lia | exact SPM | exact FRM4 | reflexivity | reflexivity | reflexivity | reflexivity ]. }
    cbv beta. intros [] ss5 ms5 PO. unfold rtest_sync_post in PO.
    destruct PO as (q0 & q1 & q2 & p0 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & q3 & q4 & q5 & q6 & F5 & fc5 & m5 & LK5 & -> & ((errv5 & ENV5) & FRM5 & LXP5 & ESO5 & EFA5) & LKL5 & A05).
    replace (ret_pc (Z_to_bv 64 0x161c4)) with (Z_to_bv 64 0x161c4) by (symmetry; rpc).
    rewrite E48 in LXP5.
    assert (WLD5 : WLD m5 ss5).
    { eapply (WLD_lx (LK4 ++ LB') _ m4 m5 ss4 ss5 WLD4 LXP5); [intros b Hb; apply in_or_app; right; right; right; exact Hb| | exact ESO5| exact EFA5].
      intros a Ha. cbn [rin_ivs fst snd]. unfold LXW_STDERR, LX_STDERR_FILE, stderr_addr in *. cbn [fst snd].
      destruct Ha as [Ha|[Ha|[(b & Hb & Hr)|Ha]]]; [lia| lia| pose proof (SEPU b ltac:(right; exact Hb)); pose proof (HBR _ _ _ _ HP0 Hb) as (_ & _ & _ & BC & BI); lia| lia]. }
    assert (PLC5 : rw_cells psegs m5 (bv_unsigned sp + -40) [C8 (Z_to_bv 64 clen)]).
    { eapply rw_cells_agree; [exact (agree_of_lx_pres _ _ _ _ _ LXP5)| exact PLC4|]. intros a Ha. cbn in Ha. apply stack_client; [lia|].
      cbn [rin_ivs fst snd]. unfold LXW_STDERR, LX_STDERR_FILE. cbn [fst snd]. lia. }
    (* free (compr); free (uncompr) *)
    pose proof ENV5 as (HP5 & _ & _ & _ & _ & AUX5 & _ & _ & ST5 & _ & _ & ERR5 & _ & MI5). rewrite E48 in ST5.
    assert (HP5' : RHEAP ss5 ((cp, C, cl) :: (up, U, n) :: (LK5 ++ LK4) ++ LB) m5).
    { eapply RHEAP_perm; [exact HP5|]. unfold LB'. rewrite (app_assoc LK5 LK4).
      eapply Permutation_trans; [apply Permutation_sym; apply Permutation_middle|].
      eapply Permutation_trans; [apply perm_skip; apply Permutation_sym; apply Permutation_middle|]. apply perm_swap. }
    assert (ENV5' : lx_env m5 ss5 ((cp, C, cl) :: (up, U, n) :: (LK5 ++ LK4)) LB (Z_to_bv 64 (bv_unsigned sp + -48)) tp B lo errv5 canary)
      by (eapply lx_env_blocks; [exact ENV5| exact HP5']).
    unfold implM. iprefix. do 2 zstep.
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm ss5 RP msx) end.
    eapply implM_bind.
    { eapply (FREE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F5 fc5 m5 ss5 _ cp C cl lo B errv5);
        rewrite ?E48; unfold RFREE_STACK;
        [ exact HP5' | left; reflexivity | exact AUX5 | lia | exact ST5 | exact LOC | lia | exact ERR5 | exact MI5 | exact TP | reflexivity ]. }
    cbv beta. intros [] ss6 ms6 PO.
    destruct PO as (r0 & r1 & r2 & u0 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & r3 & r4 & r5 & r6 & m6 & -> & MI6 & ST6 & ERR6 & AUX6 & HPR6 & EFA6 & ESO6 & HP6).
    replace (ret_pc (Z_to_bv 64 0x161cc)) with (Z_to_bv 64 0x161cc) by (symmetry; rpc).
    rewrite (lb_remove_head cp C cl _ (HND _ _ _ HP5')) in HPR6, HP6. rewrite E48 in HPR6.
    assert (SUB6 : forall b, In b LB -> In b ((up, U, n) :: (LK5 ++ LK4) ++ LB)) by (intros b Hb; right; apply in_or_app; right; exact Hb).
    destruct (WLD_heap _ m5 m6 ss5 ss6 _ WLD5 PLC5 HPR6 SUB6 ESO6 EFA6) as [WLD6 PLC6].
    assert (ENV6 : lx_env m6 ss6 ((up, U, n) :: (LK5 ++ LK4)) LB (Z_to_bv 64 (bv_unsigned sp + -48)) tp B lo errv5 canary).
    { eapply (lx_env_heap m5 m6 ss5 ss6); [exact ENV5'| rewrite E48; eapply rheap_pres_weaken; [exact HPR6| lia| exact SUB6]| exact HP6| exact MI6| exact ST6| exact ERR6| exact AUX6]. }
    rewrite E48 in ST6.
    unfold implM. iprefix. do 2 zstep.
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm ss6 RP msx) end.
    eapply implM_bind.
    { eapply (FREE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F5 fc5 m6 ss6 _ up U n lo B errv5);
        rewrite ?E48; unfold RFREE_STACK;
        [ exact HP6 | left; reflexivity | exact AUX6 | lia | exact ST6 | exact LOC | lia | exact ERR6 | exact MI6 | exact TP | reflexivity ]. }
    cbv beta. intros [] ss7 ms7 PO.
    destruct PO as (y0 & y1 & y2 & l0 & l1 & l2 & l3 & l4 & l5 & l6 & l7 & y3 & y4 & y5 & y6 & m7 & -> & MI7 & ST7 & ERR7 & AUX7 & HPR7 & EFA7 & ESO7 & HP7).
    replace (ret_pc (Z_to_bv 64 0x161d4)) with (Z_to_bv 64 0x161d4) by (symmetry; rpc).
    rewrite (lb_remove_head up U n _ (HND _ _ _ HP6)) in HPR7, HP7. rewrite E48 in HPR7.
    assert (SUB7 : forall b, In b LB -> In b ((LK5 ++ LK4) ++ LB)) by (intros b Hb; apply in_or_app; right; exact Hb).
    destruct (WLD_heap _ m6 m7 ss6 ss7 _ WLD6 PLC6 HPR7 SUB7 ESO7 EFA7) as [WLD7 PLC7].
    assert (ENV7 : lx_env m7 ss7 (LK5 ++ LK4) LB (Z_to_bv 64 (bv_unsigned sp + -48)) tp B lo errv5 canary).
    { eapply (lx_env_heap m6 m7 ss6 ss7); [exact ENV6| rewrite E48; eapply rheap_pres_weaken; [exact HPR7| lia| exact SUB7]| exact HP7| exact MI7| exact ST7| exact ERR7| exact AUX7]. }
    apply implM_ret.
    eapply EXIT; [exact ENV7| exact WLD7| exact PLC7| exact FRM5| rewrite length_app; lia].
  Qed.
End FZ.
End WithCeiling0.
