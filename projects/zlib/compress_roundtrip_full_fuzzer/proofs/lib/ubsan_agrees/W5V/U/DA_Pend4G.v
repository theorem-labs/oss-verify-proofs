(** * W5V.U.DA_Pend4G - the U twin (UBSan round-trip image RtImageU) of plain live                   (md5 of record in the unit table),
    drafted by                           r2            (          s3   , step 2): imports to the U kits; the
    deflate() register file is the s3-free [deflR3] (W5V/U/Z_defl_kitG3; s2, s5 .. s8 fixed as in W5V);
    image proofs stubbed; addresses and U-only premises by hand from the GzUW donor (w5u/guw1, RT
    addresses).  NEW. *)

(** * ZL2D3.DA_Pend4G — geometry unit (mmap-port's template r2) of live ZL2D3.DA_Pend4 (md5                                 ), drafted by
                       (                       ,           s4); the window / hash / lit_bufsize sizes are
    the section's WS HS LB.  NEW; live DA_Pend4 unchanged.  The hand edits are W5R.P.Zg_defl_pendG's (same walk),
    carried by                         ; [defl_pendg4G] joins [defl_pend123G] with [Zg_defl_pendG.defl_pendgG]. *)
(*              D3 port (                     ) of live GzDA/DA_Pend4.v md5                                  onto rt292 *)
(** * GzDA.DA_Pend4: deflate()'s pending flush and RANK test for any flush 0..5

    [P.Zg_defl_pend.defl_pendg] takes flush 0, 4 or 5.  [defl_pend123G] is its proof for flush 1, 2 and 3: the same
    walk, the RANK(flush) <= RANK(old_flush) test computed for each of the three flushes and each old flush.
    [defl_pendg4G] joins the two. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_slow_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_arms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.F_memcpy.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_pend.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_defl_pend.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_defl_pendG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel RefDeflFast1 RefDeflFastM DeflateSafe.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_defl_arms3G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_kitG3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_armsG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_flushpendG.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).


Ltac pendG_chg_dis H := (let t := type of H in let t2 := eval vm_compute in t in change t2 in H); discriminate H.
Ltac pendG_isleaf pc :=
  lazymatch pc with
  | Z_to_bv _ ?z =>
      let z' := eval vm_compute in z in
      let d := eval vm_compute in Z_DEFL_DISP in
      first [ constr_eq z' d | constr_eq z' (symaddr (Symbols.Ubsan.s_deflate + 0x168)%Z) | constr_eq z' (symaddr (Symbols.Ubsan.s_deflate + 0x528)%Z) ]
  end.
Ltac pendG_step1 :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) =>
      let n := fresh "KRn" in if_cases n; try (exfalso; pendG_chg_dis n); try clear n
  | |- evt _ _ (MS _ _ ?pc _ _ _ _) => tryif pendG_isleaf pc then fail else zs
  end.
Ltac pendG_run leaf := do 40 (try pendG_step1); leaf.

Ltac pendG_trace acc n :=
  lazymatch goal with |- evt _ _ (MS ?R _ ?pc _ _ _ _) =>
    lazymatch n with
    | O => fail 100 "TRACE" acc "AT" pc "REGS" R
    | S ?n' =>
      lazymatch pc with
      | (if ?c then _ else _) => fail 100 "TRACE" acc "COND" c "REGS" R
      | _ => first [ zs | fail 100 "TRACE" acc "STUCK" pc "REGS" R ]; pendG_trace (cons pc acc) n'
      end
    end
  end.
Ltac pendG_isleaf2 pc :=
  lazymatch pc with
  | Z_to_bv _ ?z =>
      let z' := eval vm_compute in z in
      let d := eval vm_compute in Z_DEFL_DISP in
      let e := eval vm_compute in Z_DEFL_LF in
      first [ constr_eq z' d | constr_eq z' e ]
  end.
Ltac pendG_step2 :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) =>
      let n := fresh "KTn" in if_cases n; zify_cond n; rewrite ?unsigned_lit in n by lia; try (exfalso; lia)
  | |- evt _ _ (MS _ _ ?pc _ _ _ _) => tryif pendG_isleaf2 pc then fail else zs
  end.

Section PEND4.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HTFB : tr_flush_bits_stmtG.

Lemma defl_pendAllG : forall (Q : machine_state -> Prop) (d : deflate_state)
    (y1 y5 y6 y7 y12 y15 y16 y17 y19 y28 y29 y30 y31 : word) (m : mem),
  DINVG L WS HS LB rest0 lo r me d m ->
  0 <= flush <= 5 ->
  0 <= cs_avail_out (ds_strm d) < 2^31 -> 0 <= cs_avail_in (ds_strm d) < 2^31 -> - 2 <= ds_last_flush d <= 5 ->
  0 <= ds_pending d <= 4 * LB -> 0 <= ds_status d < 1000 ->
  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d <> 0 -> fp_ok (set_last_flush d flush)) ->
  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d <> 0 -> 0 <= ds_status (flush_pending (set_last_flush d flush)) < 1000) ->
  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d <> 0 -> Box (length (cs_out_rev (ds_strm (flush_pending (set_last_flush d flush)))) <= length rest0)%nat) ->
  (cs_avail_out (ds_strm d) = 0 -> DKEG3 L WS HS LB rest0 lo r F fc me Q (wz (-5)) (fst (err_return d Z_BUF_ERROR))) ->
  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d <> 0 -> cs_avail_out (ds_strm (flush_pending (set_last_flush d flush))) = 0 ->
   DKLG3 L WS HS LB flush rest0 lo r F fc me Q (flush_pending (set_last_flush d flush))) ->
  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d <> 0 -> cs_avail_out (ds_strm (flush_pending (set_last_flush d flush))) <> 0 ->
   DKBG3 L WS HS LB flush rest0 lo r F fc me Q (flush_pending (set_last_flush d flush))) ->
  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d = 0 -> rank_err d flush ->
   DKEG3 L WS HS LB rest0 lo r F fc me Q (wz (-5)) (fst (err_return (set_last_flush d flush) Z_BUF_ERROR))) ->
  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d = 0 -> ~ rank_err d flush -> DKBG3 L WS HS LB flush rest0 lo r F fc me Q (set_last_flush d flush)) ->
  evt usegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) (wz (dl_S L)) (wz (dl_S L)) (wz flush) y12 (wz (ds_status d)) (wz (cs_avail_in (ds_strm d))) y15 y16 y17
                       (r_s2 r) y19 (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31) F (wz (symaddr (Symbols.Ubsan.s_deflate + 0xec)%Z)) fc None m (seg_rom usegs)).
Proof using All.
  intros until m. intros (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI) HFL RAO RAI RLF RP RSTT FPOK RST2 ROOMF KBUF KLF KB1 KRK KB0.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp. apply box in SP16.
  pose proof DR as DR0.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO]. pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  open_zs ZS. open_A GA. lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold defl_frame in FR. unfold defl_WG in MU.
  zs. zstep. if_cases KAO; zify_cond KAO; rewrite ?unsigned_lit in KAO by lia.
  -
    eapply (defl_buferrG3 L WS HS LB flush inp rest0 lo r F fc me CTX Q d (symaddr (Symbols.Ubsan.s_deflate + 0x128)%Z)); [left; reflexivity| |apply KBUF; lia].
    split; [exact DR0|]. split; [exact SZ|]. split; [exact DOUT|]. split; [exact ROOM|]. split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| exact MI].
  - pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUf. pose proof (wmono_refl usegs m) as WMf.
    zs. zs. zs. name_mem mA. zs. zs.
    tr_groupsG MUf WMf.
    remember (set_last_flush d flush) as s1 eqn:Es1.
    assert (ST1 : DSTG mA L s1).
    { rewrite Es1. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS | exact LAY1| exact GEO]. }
    assert (DOUT1 : dout mA L rest0 (ds_strm s1)).
    { rewrite Es1. dsred. apply (dout_munch _ m mA L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia. }
    if_cases KP; zify_cond KP; rewrite ?unsigned_lit in KP by lia.
    +
      assert (P0 : ds_pending d = 0) by lia.
      specialize (KRK ltac:(lia) P0). specialize (KB0 ltac:(lia) P0). clear KLF KB1 KBUF FPOK ROOMF RST2.
      assert (DI1 : DINVG L WS HS LB rest0 lo r me s1 mA).
      { split; [split; [rewrite Es1; dsred; do 4 eexists; exact ZS| exact ST1]|]. split; [rewrite Es1; exact SZ|].
        split; [exact DOUT1|]. split; [rewrite Es1; dsred; exact ROOM|].
        split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
      assert (C_C1C : forall (a12 y14 y15 y16 : word), ~ rank_err d flush ->
        evt usegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) (wz (dl_S L)) (wz (dl_S L)) (wz flush) a12 (wz (ds_status d)) y14 y15 y16 y17
                       (wz flush) y19 (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31) F (wz Z_DEFL_DISP) fc None mA (seg_rom usegs))).
      { intros a12 z14 z15 z16 NR. specialize (KB0 NR). unfold DKBG3, deflR3 in KB0.
        replace (wz (ds_status d)) with (wz (ds_status s1)) by (rewrite Es1; reflexivity).
        eapply KB0. exact DI1. }
      clear KB0.
      zstep. if_cases KI; zify_cond KI; rewrite ?unsigned_lit in KI by lia.
      *
        zs. zs. zstep. if_cases KF4; zify_cond KF4; rewrite ?unsigned_lit in KF4 by lia.
        -- exfalso. assert (HLF : ds_last_flush d = -2 \/ ds_last_flush d = -1 \/ ds_last_flush d = 0 \/ ds_last_flush d = 1 \/ ds_last_flush d = 2
                         \/ ds_last_flush d = 3 \/ ds_last_flush d = 4 \/ ds_last_flush d = 5) by lia.
           destruct HLF as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E in KF4; revert KF4; vm_compute; intro KF4; first [exact (KF4 eq_refl) | exact KF4 | discriminate KF4].
        -- assert (F05 : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia.
           assert (HLF : ds_last_flush d = -2 \/ ds_last_flush d = -1 \/ ds_last_flush d = 0 \/ ds_last_flush d = 1 \/ ds_last_flush d = 2
                         \/ ds_last_flush d = 3 \/ ds_last_flush d = 4 \/ ds_last_flush d = 5) by lia.
           destruct F05 as [F0|[F0|[F0|[F0|[F0|F0]]]]]; rewrite F0 in *;
           destruct HLF as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E; idtac.

           all: pendG_run ltac:(first [ apply C_C1C; unfold rank_err, RANK, Z_FINISH; rewrite E; cbn; lia
                | eapply (defl_buferrG3 L WS HS LB flush inp rest0 lo r F fc me CTX Q s1 (symaddr (Symbols.Ubsan.s_deflate + 0x168)%Z)); [right; left; reflexivity| exact DI1| apply KRK; unfold rank_err, RANK, Z_FINISH; rewrite E; cbn; lia]
                | eapply (defl_buferrG3 L WS HS LB flush inp rest0 lo r F fc me CTX Q s1 (symaddr (Symbols.Ubsan.s_deflate + 0x528)%Z)); [right; right; reflexivity| exact DI1| apply KRK; unfold rank_err, RANK, Z_FINISH; rewrite E; cbn; lia]
                | lazymatch goal with |- ?g => let a := type of E in let b := type of F0 in let c := type of C_C1C in fail 100 "PENDLEAF" b a "GOAL" g "C1C" c end ]).
      * pendG_run ltac:(first [ apply C_C1C; unfold rank_err; lia | lazymatch goal with |- ?g => let c := type of C_C1C in fail 100 "PENDKI" "GOAL" g "C1C" c end ]).
    +
      assert (PN0 : ds_pending d <> 0) by lia.
      specialize (FPOK ltac:(lia) PN0). specialize (ROOMF ltac:(lia) PN0). specialize (RST2 ltac:(lia) PN0).
      specialize (KLF ltac:(lia) PN0). specialize (KB1 ltac:(lia) PN0). clear KRK KB0 KBUF.
      clear GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend MUf WMf.
      assert (RAO1 : 0 <= cs_avail_out (ds_strm s1) < 2^31) by (rewrite Es1; exact RAO).
      pose proof (fp_avail_out s1 ltac:(lia)) as RAOF.
      assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
      assert (DR1 : DREPG mA L s1) by (split; [rewrite Es1; dsred; do 4 eexists; exact ZS| exact ST1]).
      zs. zs.
      pose proof (proj2 (stk_split usegs _ _ (bv_unsigned (r_sp r) + -64) _ STK ltac:(lia))) as STKB. (* mmap-port 1.4: deflate()'s stack ends at sp - 56; the call takes lo .. sp - 64 *)
      call (flush_pending_specG HTFB L WS HS LB s1 rest0 (zlength inp) lo).
      1:{ exact DR1. } 1:{ rewrite Es1; exact SZ. } 1:{ exact DOUT1. } 1:{ eassumption. } 1:{ rewrite ESP. exact (proj1 (stk_split usegs _ _ (bv_unsigned (r_sp r) + -64) _ STK ltac:(lia))). } 1:{ rewrite ESP. lia. }
      1:{ rewrite ESP. unfold dlay_belowG. lia. }
      1:{ exact IO. } 1:{ exact FPOK. }
      1:{ exact RAO1. } 1:{ exact (unbox _ ROOMF). } 1:{ reflexivity. }
      name_mem mD.
      lazymatch goal with H : stk usegs mD lo _ |- _ => rename H into STKF end. rewrite ESP in STKF.
      lazymatch goal with H : DREPG mD L _ |- _ => rename H into DRF end.
      lazymatch goal with H : dszG (flush_pending _) _ _ _ |- _ => rename H into SZF end.
      lazymatch goal with H : dout mD L _ _ |- _ => rename H into DOF end.
      assert (DIF : DINVG L WS HS LB rest0 lo r me (flush_pending s1) mD).
      { split; [exact DRF|]. split; [exact SZF|]. split; [exact DOF|]. split; [exact ROOMF|].
        split; [exact FR|]. split; [first [exact STKF | exact (stk_merge usegs _ lo (bv_unsigned (r_sp r) + -64) (bv_unsigned (r_sp r) + -56) STKF STKB ltac:(lia))]|]. split; [exact MU|]. split; [exact WM| eassumption]. }
      clear DRF SZF DOF STKF.
      try rewrite <- Es1 in RST2.
      revert DIF RAOF ROOMF KLF KB1 RST2. generalize (flush_pending s1). intros s2 DIF RAOF ROOMF KLF KB1 RST2.
      pose proof DIF as DIF0. destruct DIF0 as (DR2 & _ & _ & _ & FR2 & STK2 & _ & _ & MI2).
      destruct DR2 as [ZS2 ST2]. open_zs ZS2. destruct ST2 as [GA2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _]. open_A GA2.
      do 30 (try pendG_step2).
      all: rewrite ?(sx32_wz (ds_status s2)) by lia.
      all: first [ eapply (KLF ltac:(lia)); exact DIF | eapply (KB1 ltac:(lia)); exact DIF
                 | lazymatch goal with |- ?g => fail 100 "PENDTAIL" g end ].
Qed.

Lemma defl_pend123G : forall (Q : machine_state -> Prop) (d : deflate_state)
    (y1 y5 y6 y7 y12 y15 y16 y17 y19 y28 y29 y30 y31 : word) (m : mem),
  DINVG L WS HS LB rest0 lo r me d m ->
  (flush = 1 \/ flush = 2 \/ flush = 3) ->
  0 <= cs_avail_out (ds_strm d) < 2^31 -> 0 <= cs_avail_in (ds_strm d) < 2^31 -> - 2 <= ds_last_flush d <= 5 ->
  0 <= ds_pending d <= 4 * LB -> 0 <= ds_status d < 1000 ->
  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d <> 0 -> fp_ok (set_last_flush d flush)) ->
  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d <> 0 -> 0 <= ds_status (flush_pending (set_last_flush d flush)) < 1000) ->
  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d <> 0 -> Box (length (cs_out_rev (ds_strm (flush_pending (set_last_flush d flush)))) <= length rest0)%nat) ->

  (cs_avail_out (ds_strm d) = 0 -> DKEG3 L WS HS LB rest0 lo r F fc me Q (wz (-5)) (fst (err_return d Z_BUF_ERROR))) ->

  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d <> 0 -> cs_avail_out (ds_strm (flush_pending (set_last_flush d flush))) = 0 ->
   DKLG3 L WS HS LB flush rest0 lo r F fc me Q (flush_pending (set_last_flush d flush))) ->
  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d <> 0 -> cs_avail_out (ds_strm (flush_pending (set_last_flush d flush))) <> 0 ->
   DKBG3 L WS HS LB flush rest0 lo r F fc me Q (flush_pending (set_last_flush d flush))) ->

  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d = 0 -> rank_err d flush ->
   DKEG3 L WS HS LB rest0 lo r F fc me Q (wz (-5)) (fst (err_return (set_last_flush d flush) Z_BUF_ERROR))) ->
  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d = 0 -> ~ rank_err d flush -> DKBG3 L WS HS LB flush rest0 lo r F fc me Q (set_last_flush d flush)) ->
  evt usegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) (wz (dl_S L)) (wz (dl_S L)) (wz flush) y12 (wz (ds_status d)) (wz (cs_avail_in (ds_strm d))) y15 y16 y17
                       (r_s2 r) y19 (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31) F (wz (symaddr (Symbols.Ubsan.s_deflate + 0xec)%Z)) fc None m (seg_rom usegs)).
Proof using All. intros until m. intros DI HFL. intros. eapply defl_pendAllG; try eassumption; lia.
Qed.

(** [P.Zg_defl_pend.defl_pendg] for any flush 0..5 *)
Lemma defl_pendg4G : forall (Q : machine_state -> Prop) (d : deflate_state)
    (y1 y5 y6 y7 y12 y15 y16 y17 y19 y28 y29 y30 y31 : word) (m : mem),
  DINVG L WS HS LB rest0 lo r me d m ->
  0 <= flush <= 5 ->
  0 <= cs_avail_out (ds_strm d) < 2^31 -> 0 <= cs_avail_in (ds_strm d) < 2^31 -> - 2 <= ds_last_flush d <= 5 ->
  0 <= ds_pending d <= 4 * LB -> 0 <= ds_status d < 1000 ->
  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d <> 0 -> fp_ok (set_last_flush d flush)) ->
  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d <> 0 -> 0 <= ds_status (flush_pending (set_last_flush d flush)) < 1000) ->
  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d <> 0 -> Box (length (cs_out_rev (ds_strm (flush_pending (set_last_flush d flush)))) <= length rest0)%nat) ->
  (cs_avail_out (ds_strm d) = 0 -> DKEG3 L WS HS LB rest0 lo r F fc me Q (wz (-5)) (fst (err_return d Z_BUF_ERROR))) ->
  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d <> 0 -> cs_avail_out (ds_strm (flush_pending (set_last_flush d flush))) = 0 ->
   DKLG3 L WS HS LB flush rest0 lo r F fc me Q (flush_pending (set_last_flush d flush))) ->
  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d <> 0 -> cs_avail_out (ds_strm (flush_pending (set_last_flush d flush))) <> 0 ->
   DKBG3 L WS HS LB flush rest0 lo r F fc me Q (flush_pending (set_last_flush d flush))) ->
  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d = 0 -> rank_err d flush ->
   DKEG3 L WS HS LB rest0 lo r F fc me Q (wz (-5)) (fst (err_return (set_last_flush d flush) Z_BUF_ERROR))) ->
  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d = 0 -> ~ rank_err d flush -> DKBG3 L WS HS LB flush rest0 lo r F fc me Q (set_last_flush d flush)) ->
  evt usegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) (wz (dl_S L)) (wz (dl_S L)) (wz flush) y12 (wz (ds_status d)) (wz (cs_avail_in (ds_strm d))) y15 y16 y17
                       (r_s2 r) y19 (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31) F (wz (symaddr (Symbols.Ubsan.s_deflate + 0xec)%Z)) fc None m (seg_rom usegs)).
Proof using All. intros until m. intros DI HFL. intros. eapply defl_pendAllG; eassumption.
Qed.
End PEND4.
