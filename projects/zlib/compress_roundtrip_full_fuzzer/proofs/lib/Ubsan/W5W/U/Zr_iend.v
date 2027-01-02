(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-12. Use the common stream state and cursor contracts. *)
(* W5W (pc-inflate           , the UBSan bridge,                s1): the U twin of                 md5                                  by                    (U inflateEnd is at        , U Zlib_iface Z_INFLATEEND; the plain comments below name the plain image), then by hand: U iend_to_free takes il_S L mod 8 = 0 (strm_in_frame) and il_As L mod 16 = 0 (the state block rblock_range). Edits marked [U]. *)
(* W5N (                  , the iinit re-point,           s3): twin of unit-d's                 md5                                 ; copied, then N4's window size by hand; module paths of W5N's files and twins moved W5R / W6 -> W5N (                     ). Edits marked [RG]. *)
(* unit-d            (M0 inflate bridge, the rt_iend arm): inflateEnd at         on a harness stream, whose ZFREE word
   is rt_zfree (       ). The walk pieces are rtw's W5R/P/Z_iend.v (iend_to_free, iend_to_free2, iend_tail); this top
   is W5P/P/Zc_iend.v's (rtw md5 of the W5P copy in its header) with the frees done by Zs_rtz.rtz_free, and the program
   M1's inflateEnd arm verbatim over Zs_rtz's primed frees: free the window (if any), then the state, then answer
   Z_OK (iend_progR). NEW file. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Stream.Private
  Contracts.Stream.Buffers Contracts.Stream.Segment.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.SysStep ubsan_halts.Lib.Arr ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Stdio ubsan_halts.Spec.Prog ubsan_halts.Spec.ZTarget ubsan_halts.Spec.Target ubsan_halts.Spec.ZApi
  ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZInst ubsan_halts.Spec.ZApiC ubsan_halts.Spec.ZHarnessC
  ubsan_halts.Spec.ZInstC ubsan_halts.Spec.ZTargetC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMallocRep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMallocTree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Drv_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.F_fwrite.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_iend.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.U.Zs_rtz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.RefInflateSafeD ubsan_halts.Z.RefInflateSafeTY ubsan_halts.Z.ZApiInst. From
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZG.ZTaintI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5U.U.Z_dview.
Local Notation psegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Transparent the_zapi.
Local Notation MP := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.M PState).

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** M1's inflateEnd arm (RtMSpec: try_free_s (ii_w i) ;;; g_free_s (ii_s i) ;;; ret RZ_OK) over W5R's blocks *)
Definition iend_progR (w : option bptr) (Aw : Z) (sp_ : bptr) (As : Z) : MP Z :=
  Monad.mbind (match w with Some wp => g_free_s' (wp, Aw) | None => Monad.mret tt end)
    (fun _ => Monad.mbind (g_free_s' (sp_, As)) (fun _ => Monad.mret 0)).

Definition inflateEnd_postR (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte) (lo B : Z) (canary : word) (m : mem)
    (r : Z) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ lx_post_env m m' s s' [] LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
    /\ a0 = wint Z_OK /\ r = 0
    /\ Segment.close_input (rw_cells psegs m' S) CB (zs_pub ni ai ti no ao to p1 p2).

(** [RG] W5N's block lists name the window's size (N4): equal lists name the same blocks, and the same window size
    when there is a window *)
Lemma iblk_inv_n : forall (w w' : option bptr) Aw Aw' Wn Wn' (sp_ sp' : bptr) As As',
  iblk_list w Aw Wn sp_ As = iblk_list w' Aw' Wn' sp' As' ->
  w' = w /\ sp' = sp_ /\ As' = As /\ (w <> None -> Aw' = Aw) /\ (w <> None -> Wn' = Wn).
Proof.
  intros w w' Aw Aw' Wn Wn' sp_ sp' As As'. unfold iblk_list.
  destruct w as [wp|]; destruct w' as [wp'|]; cbn [app]; intros E; try discriminate E.
  - injection E as E1 E2 E3 E4 E5. subst. repeat split; intros; reflexivity.
  - injection E as E1 E2. subst. repeat split; try reflexivity; intros NE; exfalso; apply NE; reflexivity.
Qed.

(** inflateEnd(strm) on a harness stream (W5R's representation) *)
(* [RG] at W5N's block list, whose window block is Wn bytes (N4: the stream's 1 << wbits) *)
Definition inflateEnd_stmtR : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S : Z) (is : istream) (w : option bptr) (Aw Wn : Z) (sp_ : bptr) (As : Z)
         (ni ai ti no ao to : Z) (p1 p2 : list byte) (lo B : Z) (errv canary : word),
  lx_env m s (iblk_list w Aw Wn sp_ As) LB sp tp B lo errv canary ->
  rw_cells psegs m S (zs_pub ni ai ti no ao to p1 p2) ->
  zr_i_def m S (iblk_list w Aw Wn sp_ As) is ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_INFLATEEND_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S ->
  implM psegs (iend_progR w Aw sp_ As) s
        (inflateEnd_postR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai ti no ao to p1 p2 lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_INFLATEEND) fc None m (seg_rom psegs)).

Section IENDR.
  Hypothesis FREE : rfree_stmt.
  Hypothesis HFRAME : RHEAP_frame_stmt.
  Hypothesis HBR : RHEAP_block_range_stmt.
  Hypothesis HND : RHEAP_blocks_nodup_stmt.

  Lemma iend_secondR : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m m1 : mem)
      (s st1 : PState) (LB : list block) (L : ilay) (sp_ : bptr) (lo B : Z) (errv1 canary : word)
      (ni ai ti no ao to : Z) (p1 p2 : list byte) (msg adler : Z) (dt : word) (p3 : list byte) (resv : word)
      (t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    lx_env m1 st1 [(sp_, il_As L, 7176)] LB (wz (bv_unsigned sp + -16)) tp B lo errv1 canary ->
    rw_cells psegs m1 (bv_unsigned sp + -16) [C8 s0; C8 ra] ->
    rw_cells psegs m1 (il_S L) (zs_pub ni ai ti no ao to p1 p2) ->
    rw_cells psegs m1 (il_S L + 48) (izs_priv_cells L msg adler dt p3 resv) ->
    lx_pres LB (bv_unsigned sp) [(il_S L, il_S L + ZS_SIZEOF)] m m1 -> ps_so st1 = ps_so s -> ps_fa st1 = ps_fa s ->
    strm_in_frame sp (il_S L) B -> lo <= bv_unsigned sp - Z_INFLATEEND_STACK -> frm0 fc ->
    implM psegs (Monad.mbind (g_free_s' (sp_, il_As L)) (fun _ => Monad.mret 0)) st1
      (inflateEnd_postR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB (il_S L) ni ai ti no ao to p1 p2 lo B canary m)
      (MS (mkR (wz PC_IE_RET2) (wz (bv_unsigned sp + -16)) gp tp t0 t1 t2 (wz (il_S L)) s1 a0 (wz (il_As L)) a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_ZCFREE) fc None m1 (seg_rom psegs)).
  Proof.
    intros until t6. intros ENV1 FR PUB ZQ PRES1 ESO1 EFA1 SIF LOSP FRM0.
    pose proof ENV1 as E1. unfold lx_env in E1. destruct E1 as (HP1 & _ & _ & _ & _ & AUX1 & SPB1 & B63 & ST1 & LOC1 & LOG1 & ERR1 & TP1 & MI1).
    destruct SIF as (SF1 & SF2 & SF3). unfold ZS_SIZEOF in SF2. unfold Z_INFLATEEND_STACK, RFREE_STACK in LOSP. unfold GLOBALS_TOP in LOG1.
    pose proof alloc_ceiling_range as CR.
    assert (E16 : bv_unsigned (wz (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply unsigned_lit; lia).
    eapply (rtz_free FREE HND (fun _ => Monad.mret 0) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              F fc m1 st1 [] LB sp_ (il_As L) 7176 lo B errv1 canary);
      [ exact ENV1 | rewrite E16; unfold RFREE_STACK; lia | reflexivity | ].
    intros st2 m2 errv2 u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 ENV2 HPR2 EFA2 ESO2.
    cbn [app] in HPR2. rewrite E16 in HPR2.
    pose proof ENV2 as E2. unfold lx_env in E2. destruct E2 as (HP2 & _ & _ & _ & _ & _ & _ & _ & ST2 & _ & _ & _ & _ & MI2).
    rewrite E16 in ST2.
    apply implM_ret.
    assert (AGC : forall A0 n, bv_unsigned sp + -16 <= A0 -> 0 <= n -> A0 + n <= 2^64 -> W5U.U.Z_dview.agree_on A0 (A0 + n) m1 m2).
    { intros A0 n H1 H2 H3 a Ha. apply HPR2; [lia|]. left. lia. }
    apply (W5U.U.Z_dview.rw_cells_agree m1 m2) in FR; [|apply AGC; cbn [cells_size csize Nat.add]; lia].
    apply (W5U.U.Z_dview.rw_cells_agree m1 m2) in PUB; [|apply AGC; unfold zs_pub; cbn [cells_size csize Nat.add]; lia].
    apply (W5U.U.Z_dview.rw_cells_agree m1 m2) in ZQ; [|apply AGC; unfold izs_priv_cells; cbn [cells_size csize Nat.add]; lia].
    replace (ret_pc (wz PC_IE_RET2)) with (wz PC_IE_RET2) by (symmetry; apply ret_pc_even; [unfold PC_IE_RET2; lia| reflexivity]).
    eapply evt_mono; [exact (iend_tail L msg adler dt p3 resv lo ra sp gp tp u0 u1 u2 s0 s1 b0 b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F fc m2
                                FR ST2 ltac:(lia) ltac:(lia) ZQ SF1 ltac:(lia) MI2)|].
    intros ms' (v0 & v1 & v2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & m' & -> & MU' & WM' & MI' & STK' & (j & ZQ')).
    assert (BLB : forall b, In b LB -> blk_addr b + blk_size b <= lo /\ 0 < blk_addr b).
    { intros b Hb. pose proof (HBR _ _ _ b HP2 Hb) as (Q1 & Q2 & Q3 & Q4 & Q5). lia. }
    unfold inflateEnd_postR. exists v0, v1, v2, (wz 0), c1, c2, c3, c4, c5, c6, c7, v3, v4, v5, v6, F, fc, m'.
    split; [reflexivity|]. split; [|split; [|split]].
    - unfold lx_post_env. split.
      { exists errv2. eapply (lx_env_munch [(lo, bv_unsigned sp); (il_S L + 48, il_S L + 112)] m2 m' st2 [] LB (wz (bv_unsigned sp + -16)) sp tp B lo errv2 canary HFRAME ENV2 MU' WM' MI' STK'); [lia| |].
        - constructor; [|constructor; [|constructor]]; unfold rclient_write_ok; cbn [fst snd]; left; lia.
        - intros a Ha. cbn [outside]. repeat split; lia. }
      split; [exact FRM0|]. split; [|split; congruence].
      eapply lx_pres_trans; [exact PRES1|]. eapply lx_pres_trans.
      { apply lx_pres_of_heap_pres. eapply rheap_pres_weaken; [exact HPR2| lia| auto]. }
      apply (lx_pres_of_munch LB (bv_unsigned sp) _ _ m2 m' MU' WM').
      intros a (NX & HC). cbn [rin_ivs fst snd] in NX. unfold ZS_SIZEOF in NX. cbn [outside].
      destruct HC as [H|[(b & Hb & Hr)|[H _]]]; [| pose proof (BLB _ Hb)|]; repeat split; lia.
    - unfold wint, Z_OK. reflexivity.
    - reflexivity.
    - apply (rw_cells_transport psegs [(lo, bv_unsigned sp); (il_S L + 48, il_S L + 112)] m2 m') in PUB; [| exact MU'| exact WM'| unfold zs_pub; cbn [cells_size csize Nat.add disjoint_from]; repeat split; lia].
      assert (HJ : rw_cells psegs m' (il_S L) (zs_pub ni ai ti no ao to p1 p2 ++ [CB 64 j])).
      { apply rw_cells_app. split; [exact PUB|]. unfold zs_pub. cbn [cells_size csize Nat.add]. exact ZQ'. }
      exists j. exact HJ.
  Qed.

  Theorem inflateEnd_proofR : inflateEnd_stmtR.
  Proof.
    unfold inflateEnd_stmtR. intros until canary. intros ENV PUB ZR SIF LOSP SP16 FRM0 ->.
    destruct ZR as (s_a & L & w' & sp' & ES & EL & HW & [HZQ HIST] & HI & HA & HPq).
    destruct (iblk_inv_n _ _ _ _ _ _ _ _ _ _ EL) as (-> & -> & EAs & EAw & _). subst S.   (* [RG] *)
    destruct HZQ as (dt & p3 & resv & ZQ). destruct HIST as [GA GT Gl Gw Gc Gwin ARRS LAY].
    pose proof ENV as E0. unfold lx_env in E0. destruct E0 as (HP & LXS & ZLS & SEW & SSP & AUX & SPB & B63 & STK & LOC & LOG & ERR & TP & MI).
    pose proof SIF as (SF1 & SF2 & SF3). unfold ZS_SIZEOF in SF2. pose proof LOSP as LOSP'. unfold Z_INFLATEEND_STACK, RFREE_STACK in LOSP'. unfold GLOBALS_TOP in LOG.
    pose proof alloc_ceiling_range as CR.
    destruct HI as (_ & _ & HINV & _). destruct HINV as (_ & _ & HMF).
    pose proof (RefInflateSafeS2.MF_mode_range _ _ _ _ HMF) as RM. unfold HEAD, MEM, SYNC in RM.
    assert (RB : forall b, In b (iblk_list w Aw Wn sp_ As ++ LB) -> 0 < blk_addr b /\ blk_addr b + blk_size b <= lo).   (* [RG] *)
    { intros b Hb. pose proof (HBR _ _ _ b HP Hb) as (Q1 & Q2 & Q3 & Q4 & Q5). lia. }
    assert (RAs : 0 < il_As L /\ il_As L + 7176 <= lo).
    { rewrite EAs. apply (RB (sp_, As, 7176)). apply in_or_app. left. unfold iblk_list. apply in_or_app. right. left. reflexivity. }   (* [RG] *)
    assert (RW : is_window_blk s_a <> None -> 0 < il_Aw L < 2 ^ 63).
    { intros NE. destruct w as [wp|]; [|exfalso; apply NE; apply HW; reflexivity].
      rewrite (EAw ltac:(discriminate)).   (* [RG] the window block's Wn is the heap's: 0 <= Wn (rblock_range) *)
      pose proof (HBR _ _ _ (wp, Aw, Wn) HP ltac:(apply in_or_app; left; cbn [iblk_list app]; left; reflexivity)) as (Q1 & Q2 & Q3 & Q4 & Q5).
      cbn [blk_addr blk_size fst snd] in Q1, Q2, Q3, Q4, Q5. lia. }
    assert (E16 : bv_unsigned (wz (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply unsigned_lit; lia).
    (* [U] the state block's alignment, from its rblock_range *)
    assert (RA16 : il_As L mod 16 = 0).
    { rewrite EAs. pose proof (HBR _ _ _ (sp_, As, 7176) HP ltac:(apply in_or_app; left; unfold iblk_list; apply in_or_app; right; left; reflexivity))
        as (_ & Q2 & _). exact Q2. }
    eapply implM_evt; [exact (iend_to_free L s_a (zs_msg (iz_z is)) (zs_adler (iz_z is)) dt p3 resv lo ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                               STK ltac:(lia) ltac:(lia) ZQ GA SF1 ltac:(lia) (proj1 RAs) (proj2 RAs) ltac:(lia) RW MI SF3 RA16)|].   (* [U] *)
    intros ms1 (t0' & t1' & t2' & a0' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & -> & FR & STK1 & MU1 & WM1 & MI1).
    assert (ENV1 : lx_env m1 s (iblk_list w Aw Wn sp_ As) LB (wz (bv_unsigned sp + -16)) tp B lo errv canary).   (* [RG] *)
    { eapply (lx_env_munch [(lo, bv_unsigned sp)] m m1 s _ LB sp (wz (bv_unsigned sp + -16)) tp B lo errv canary HFRAME ENV MU1 WM1 MI1);
        [rewrite E16; exact STK1| rewrite E16; lia| |].
      - constructor; [|constructor]. unfold rclient_write_ok; cbn [fst snd]; left; lia.
      - intros a Ha. cbn [outside]. repeat split; lia. }
    apply (rw_cells_transport psegs [(lo, bv_unsigned sp)] m m1) in PUB; [| exact MU1| exact WM1| unfold zs_pub; cbn [cells_size csize Nat.add disjoint_from]; repeat split; lia].
    apply (rw_cells_transport psegs [(lo, bv_unsigned sp)] m m1) in ZQ; [| exact MU1| exact WM1| unfold izs_priv_cells; cbn [cells_size csize Nat.add disjoint_from]; repeat split; lia].
    assert (PRES1 : lx_pres LB (bv_unsigned sp) [(il_S L, il_S L + ZS_SIZEOF)] m m1).
    { apply (lx_pres_of_munch LB (bv_unsigned sp) _ [(lo, bv_unsigned sp)] m m1 MU1 WM1).
      intros a (NX & HC). cbn [outside].
      destruct HC as [H|[(b & Hb & Hr)|[H _]]]; [| pose proof (RB b ltac:(apply in_or_app; right; exact Hb))|]; repeat split; lia. }
    unfold iend_progR.
    destruct w as [wp|].
    -
      destruct (is_window_blk s_a) as [wb|] eqn:EW; [|exfalso; pose proof (proj2 HW eq_refl) as Q; discriminate Q].
      rewrite (EAw ltac:(discriminate)) in *.
      eapply (rtz_free FREE HND (fun _ => Monad.mbind (g_free_s' (sp_, As)) (fun _ => Monad.mret 0)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                F fc m1 s [(sp_, As, 7176)] LB wp Aw Wn lo B errv canary);   (* [RG] the window's Wn bytes *)
        [ exact ENV1 | rewrite E16; unfold RFREE_STACK; lia | reflexivity | ].
      intros st2 m2 errv2 u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 ENV2 HPR2 EFA2 ESO2.
      cbv beta. cbn [app] in HPR2. rewrite E16 in HPR2.
      pose proof ENV2 as E2. unfold lx_env in E2. destruct E2 as (HP2 & _ & _ & _ & _ & _ & _ & _ & ST2 & _ & _ & _ & _ & MI2).
      rewrite E16 in ST2.
      assert (AGC : forall A0 n, bv_unsigned sp + -16 <= A0 -> 0 <= n -> A0 + n <= 2^64 -> W5U.U.Z_dview.agree_on A0 (A0 + n) m1 m2).
      { intros A0 n H1 H2 H3 a Ha. apply HPR2; [lia|]. left. lia. }
      apply (W5U.U.Z_dview.rw_cells_agree m1 m2) in FR; [|apply AGC; cbn [cells_size csize Nat.add]; lia].
      apply (W5U.U.Z_dview.rw_cells_agree m1 m2) in PUB; [|apply AGC; unfold zs_pub; cbn [cells_size csize Nat.add]; lia].
      apply (W5U.U.Z_dview.rw_cells_agree m1 m2) in ZQ; [|apply AGC; unfold izs_priv_cells; cbn [cells_size csize Nat.add]; lia].
      assert (PRES2 : lx_pres LB (bv_unsigned sp) [(il_S L, il_S L + ZS_SIZEOF)] m m2).
      { eapply lx_pres_trans; [exact PRES1|]. apply lx_pres_of_heap_pres. eapply rheap_pres_weaken; [exact HPR2| lia| intros bx Hb; right; exact Hb]. }
      replace (ret_pc (wz PC_IE_RET1)) with (wz PC_IE_RET1) by (symmetry; apply ret_pc_even; [unfold PC_IE_RET1; lia| reflexivity]).
      eapply implM_evt; [exact (iend_to_free2 L (zs_msg (iz_z is)) (zs_adler (iz_z is)) dt p3 resv lo ra sp gp tp u0 u1 u2 s0 s1 b0 b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F fc m2
                                 FR ST2 ltac:(lia) ltac:(lia) ZQ SF1 ltac:(lia) MI2)|].
      intros ms3 (v0 & v1 & v2 & c0 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & ->).
      rewrite <- EAs in ENV2 |- *.
      exact (iend_secondR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m m2 s st2 LB L sp_ lo B errv2 canary ni ai ti no ao to p1 p2
               (zs_msg (iz_z is)) (zs_adler (iz_z is)) dt p3 resv v0 v1 v2 c0 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6
               ENV2 FR PUB ZQ PRES2 ESO2 EFA2 SIF LOSP FRM0).
    -
      destruct (is_window_blk s_a) as [wb|] eqn:EW; [exfalso; pose proof (proj1 HW eq_refl) as Q; discriminate Q|].
      apply implM_ret_bind.
      rewrite <- EAs in ENV1 |- *.
      exact (iend_secondR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m m1 s s LB L sp_ lo B errv canary ni ai ti no ao to p1 p2
               (zs_msg (iz_z is)) (zs_adler (iz_z is)) dt p3 resv t0' t1' t2' a0' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
               ENV1 FR PUB ZQ PRES1 eq_refl eq_refl SIF LOSP FRM0).
  Qed.
End IENDR.
End WithCeiling0.
