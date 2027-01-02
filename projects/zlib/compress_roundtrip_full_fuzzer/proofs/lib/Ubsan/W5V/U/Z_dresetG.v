(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                     the UBSan 1.4 port (DEV draft;           s2,            split-u-r2         ):        's UBSan
   1.3.1 twin (below) merged with plain's 1.3.1 -> 1.4 delta (                             over           's relocated
   stage copy, then                       ), each 1.4 step read by hand from the UBSan 1.4 deflateResetKeep
   (       , 98 instructions,            v14scope/img-ubsan14.dis). *)
(* zlib 1.4 (unit-d           , Z4 at 1.4 on the G forms): mmap-port's            G text with Z_dreset's 1.4 delta (RK1: block_start, match state and matches reset after _tr_init; s2 save; gzhead) (                      +                 +                        ). *)
(** * W5V.U.Z_dresetG - the U twin (UBSan round-trip image RtImageU) of plain live                   (md5 of record in the unit table),
    drafted by                           r2            (          s3   , step 2): imports to the U kits; the
    deflate() register file is the s3-free [deflR3] (W5V/U/Z_defl_kitG3; s2, s5 .. s8 fixed as in W5V);
    image proofs stubbed; addresses and U-only premises by hand from the GzUW donor (w5u/guw1, RT
    addresses).  NEW. *)

(** * W5V.U.Z_dresetG — deflateResetKeep at every deflateInit2 geometry (mmap-port           ; geometry pin, the
      deflateInit / End family).  Z_dreset's walk with the rep as DSTiG / DSTG plus the sizes [dszG s WS HS LB], over
      the trees' frozen G contract [tr_init_stmtG] (Z_trees_ifaceG); the head-clearing facts of Z_dinit_kit at a
      hash size [HS] in place of 32768 ([head_clearedG], [dhead_LM_clearedG]).  NEW. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.F_memset.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dreset.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate
  ubsan_halts.Z.RefDeflateInitLib ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkMem.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_dkit.k1_zsep_fast |
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_dkitG.k1_zsepG_fast
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I |
                    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_dkit.k1_zsep_fast |
                    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_dkitG.k1_zsepG_fast |
                    lia | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_dkit.zsep |
                    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_dkitG.zsepG ] ]
        | lia ].
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Notation wz := (Z_to_bv 64).
Local Notation b0 := (Z_to_bv 8 0).
Ltac rpc := apply ret_pc_even; [lia| reflexivity].

(** The hash heads after CLEAR_HASH at hash size [HS]: [2 * HS - 2] zero bytes, then the last entry NIL. *)
Lemma head_clearedG : forall m A (a : arr) HS, 1 <= HS ->
  rw_cells usegs m A [CB (Z.to_nat (2 * HS - 2)) (repeat (Z_to_bv 8 (0 mod 256)) (Z.to_nat (2 * HS - 2)))] ->
  rw_cells usegs m (A + (2 * HS - 2)) [C2 (wz 0)] -> arr_len a = HS ->
  u16arr usegs m A (av16 (arr_fill (arr_set a (HS - 1) DeflateState.NIL) 0 (HS - 1) 0) HS).
Proof.
  intros m A a HS HHS H1 H2 LEN. apply u8arr_of_rw_cells in H1. apply c2_u8arr in H2.
  unfold u16arr. rewrite (av16_zero _ HS) by (first [lia | intros i Hi; apply RefDeflSafeI5b.cleared_get; [exact LEN| exact Hi]]).
  replace (repeat b0 (Z.to_nat (2 * HS))) with (repeat (Z_to_bv 8 (0 mod 256)) (Z.to_nat (2 * HS - 2)) ++ le2 (wz 0)).
  - apply u8arr_app. split; [exact H1|]. rewrite repeat_length.
    replace (A + Z.of_nat (Z.to_nat (2 * HS - 2))) with (A + (2 * HS - 2)) by lia. exact H2.
  - change (le2 (wz 0)) with (repeat b0 2). change (Z_to_bv 8 (0 mod 256)) with b0. rewrite <- repeat_app.
    replace (Z.to_nat (2 * HS)) with (Z.to_nat (2 * HS - 2) + 2)%nat by lia. reflexivity.
Qed.

Lemma dhead_LM_clearedG : forall m L X, 1 <= ds_hash_size X -> dlensG X ->
  rw_cells usegs m (dl_Ah L) [CB (Z.to_nat (2 * ds_hash_size X - 2)) (repeat (Z_to_bv 8 (0 mod 256)) (Z.to_nat (2 * ds_hash_size X - 2)))] ->
  rw_cells usegs m (dl_Ah L + (2 * ds_hash_size X - 2)) [C2 (wz 0)] -> dheadG m L (RefDeflateInitLib.LM X).
Proof.
  intros m L X HHS LENS POST H2.
  unfold dheadG, RefDeflateInitLib.LM, DeflateLz.clear_hash. FillWinModel.dsred.
  apply head_clearedG; [exact HHS| exact POST| exact H2| exact (lng_head _ LENS)].
Qed.

(* 1.4: deflateResetKeep also resets part of the match state after _tr_init (block_start := strstart read as an
   unsigned word, match_length := prev_length := 2, match_available := lookahead := 0, matches := 0 when level <> 0)
   and clears gzhead. lm_init (deflateReset) overwrites every one of those fields, so LM (RK1 s) = LM (tr_init (RK0 s)). *)
Definition rk1_fields (x : deflate_state) : deflate_state :=
  set_prev_length (set_lookahead (set_match_available (set_match_length (set_block_start x (ds_strstart x mod 2 ^ 32)) 2) 0) 0) 2.
Definition RK1 (s : deflate_state) : deflate_state := rk1_fields (tr_init (RK0 s)).

Lemma LM_rk1_fields : forall x, LM (rk1_fields x) = LM x.
Proof. intros x. destruct x. reflexivity. Qed.

Lemma LM_RK1 : forall s, LM (RK1 s) = LM (tr_init (RK0 s)).
Proof. intros s. apply LM_rk1_fields. Qed.

Lemma tr_init_matches : forall x, ds_matches (tr_init x) = 0.
Proof. intros x. reflexivity. Qed.

Section RESETKG.
  Hypothesis HTRI : tr_init_stmtG.

  Definition dresetkeep_postG (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (L : dlay) (WS HS LB : Z) (s : deflate_state) (ni ai no ao : Z) (p1 p2 : list byte) (opq : word) (p3 : list byte)
      (resv : word) (lo : Z) (m : mem) : machine_state -> Prop :=
    fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom usegs)
      /\ munch [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 5968)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
      /\ stk usegs m' lo (bv_unsigned sp)
      /\ a0 = wz 0
      /\ rw_cells usegs m' (dl_S L) (zs_raw (dl_As L) ni ai 0 no ao 0 p1 p2 (wz 0) opq (wz 2) p3 (wz 1) resv)
      /\ DSTG m' L (RK1 s) /\ dszG (RK1 s) WS HS LB.

  Lemma deflateResetKeep_specG : forall (L : dlay) (WS HS LB : Z) (s : deflate_state)
         (ni ai ti no ao to : Z) (p1 p2 : list byte) (msg opq dt : word) (p3 : list byte) (adl resv : word) (lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    DSTiG m L s -> dszG s WS HS LB ->
    rw_cells usegs m (dl_S L) (zs_raw (dl_As L) ni ai ti no ao to p1 p2 msg opq dt p3 adl resv) ->
    deflateStateCheck s = false -> 0 <= ds_wrap s <= 1 ->
    ds_matches s = 0 -> ds_gzhead s = 0 ->
    stk usegs m lo (bv_unsigned sp) -> dlay_belowG L WS HS LB lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 160 ->
    mem_inv usegs m ->
    a0 = wz (dl_S L) ->
    evt usegs (dresetkeep_postG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L WS HS LB s ni ai no ao p1 p2 opq p3 resv lo m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_DRESETKEEP) fc None m (seg_rom usegs)).
  Proof using All.
    intros until m. intros ST SZ ZS CHK WR HM0 HGZ STK BEL LOSP MI ->.
    pose proof SZ as (SZw & SZh & SZl).
    open_DSTG ST. pose proof (geoG_ranges _ GEO) as GRNG0. open_A GA. unfold zs_raw, zs_pub in ZS. cbn [app] in ZS.
    lay_openG LAY. below_openG BEL.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia).
    assert (EUs : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
    assert (EUb : bv_unsigned (wz (dl_Ab L)) = dl_Ab L) by (apply unsigned_lit; lia).
    pose proof (munch_refl [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 5968)] m) as MU. pose proof (wmono_refl usegs m) as WM.
    pose proof (munch_refl [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] m) as MUf.
    unfold Z_DRESETKEEP.
    zstep. carve_frame 32%nat STK.
    zstep. zstep. zstep. zstep. zstep. (* 1.4: sd ra / s0 / s1, + sd s2,0(sp), li a1,-2 *)
    zstep. if_false.
    destruct (lgo_S _ _ _ _ LAY) as (_ & S8 & _). pose proof (land7_of_mod8 _ S8) as L7.
    zstep. zstep. rewrite L7. if_false. zstep. zstep. if_false.
    destruct (lgo_s _ _ _ _ LAY) as (_ & As16 & _). destruct (lgo_b _ _ _ _ LAY) as (_ & Ab16 & _).
    pose proof (land7_of_mod8 (dl_As L) ltac:(lia)) as L7s. pose proof (land7_of_mod8 (dl_Ab L) ltac:(lia)) as L7b.
    (* 1.4: the strm check ends in                   (falls through; at 1.3.1 it was beq a2,a0 taken) *)
    do 8 (zstep; try rewrite L7; try rewrite L7s; try rewrite L7b; try if_false).
    do 3 zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      eapply (evt_cut usegs (fun ms' => exists a3' a4' : word,
        ms' = MS (mkR ra (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz (dl_As L)) s1 (wz (dl_S L)) (wz (-2)) (sx32 (wz (ds_status s)))
                      a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_deflateResetKeep + 0x70)%Z)) fc None mm (seg_rom usegs))) end.
    { pose proof (state_check_cases s CHK) as CS. cbv zeta in CS.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        let bs := eval vm_compute in (option.default [] (image_bytes usegs (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x3a0)%Z) 8)) in
        assert (MASK : ro_cells usegs mm (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x3a0)%Z) [CB (length bs) bs])
          by (apply ro_cells_image; [assumption| vm_compute; reflexivity| lia| cbn; lia]) end.
      cbn [length] in MASK.
      destruct CS as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E.
      (* 1.4 tail at        : li 666; beq ->        ; li 42; beq ->         (taken here);           (at 1.3.1:
         bne -> exit, then j) *)
      - zstep. if_true. zstep. zstep. if_false. zstep. zstep. if_true. apply evt_done. do 2 eexists. reflexivity.
      - zstep. if_false. do 5 zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
      - zstep. if_false. do 5 zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
      - zstep. if_false. do 5 zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
      - zstep. if_false. do 5 zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
      - zstep. if_false. do 5 zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
      - zstep. if_false. do 5 zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
      - zstep. if_true. zstep. zstep. if_true. apply evt_done. do 2 eexists. reflexivity. }
    intros ms' (a3' & a4' & ->).
    zs. zs. zs. zs. zs. zs. zs. zs. zs.
    (* [comment removed for export] *)
    zstep. if_cases K; zify_cond K; rewrite ?signed_wz in K by lia; [|exfalso; lia]. clear K.
    zstep. zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; try rewrite Z.add_0_r in K; try (change 18446744073709551615 with (Z.ones 64) in K; rewrite Z.land_ones in K by lia); unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus in K; cbn in K; [exfalso; clear - K WR; Z.div_mod_to_equations; lia|]. clear K.
    zs. zs. zs. zs.
    zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; try rewrite Z.add_0_r in K; try (change 18446744073709551615 with (Z.ones 64) in K; rewrite Z.land_ones in K by lia); unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus in K; cbn in K; [exfalso; clear - K WR; Z.div_mod_to_equations; lia|]. clear K.
    zs. zs. zs.
    assert (ESP32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply unsigned_lit; lia).
    lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
      eapply evt_cut; [eapply adler32_null_spec with (adler := 0) (len := 0); try eassumption;
                       try (rewrite ESP32); try eassumption; try (unfold ADLER32_FRAME; lia); try lia
                      | post_call segs mm] end.
    (* 1.4 (UBSan         ..        , as plain 1.4): j; li s2,0; lw a1,level; sd adler; li a0,-2; sd zero,gzhead;
       sw last_flush; bnez a1; level <> 0: taken, s2 stays 0; level = 0: lui; add; lw s2 = matches (0 here, HM0).
       Both paths meet at mv a0,s0. *)
    zs. zs. zs. zs. zs. zs. zs.
    eapply (evt_cut usegs (fun ms' => ms' = _)).
    { zstep. if_cases K.
      - zs. apply evt_done. reflexivity.
      - tr_groupsG MUf WM. open_D GD. rewrite HM0 in GD.
        zs. zs. zs. zs. apply evt_done. reflexivity. }
    intros ms' ->.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (ST1 : DSTiG mm L (RK0 s)) end.
    { tr_groupsG MUf WM.
      constructor; [ | exact GB | exact GC | exact GD | exact Glt | exact Gdt | exact Gbt | exact Gblc | exact Gheap | exact Gdep
                   | exact Gwin | exact Gprev | exact Ghead | exact Gpend | close_lensG LENS | exact LAY | exact GEO ].
      do 5 eexists. unfold dsA_cells, RK0. dsred.
        replace (ds_wrap s =? 2) with false by (symmetry; apply Z.eqb_neq; lia). unfold INIT_STATE.
        rewrite HGZ.
        close_cells GA. }
    clear GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend MUf.
    zstep.
    call (HTRI L WS HS LB (RK0 s)).
    1:{ exact ST1. } 1:{ exact SZ. } 1:{ eassumption. } 1:{ reflexivity. }
    clear ST1.
    (* 1.4 (UBSan         ..        , as plain 1.4): after _tr_init: matches := s2 (0), block_start := strstart,
       match_length := 2, match_available := 0, lookahead := 0, prev_length := 2 (RK1), then the epilogue with ld s2 *)
    remember (tr_init (RK0 s)) as Y eqn:EY.
    clear LENS LAY GEO. lazymatch goal with H : DSTG _ _ Y |- _ => open_DSTG H end. open_A GA. open_D GD.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] mm) as MUk;
      pose proof (wmono_refl usegs mm) as WMk end.
    zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.
    zs. zs. zs. zs. zs. zs. zs.
    try (rewrite ESP32 in POST). release_frame FR POST (bv_unsigned sp).
    apply evt_done. unfold dresetkeep_postG. do 15 eexists. eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|].
    split; [lazymatch goal with H : mem_inv usegs ?mm |- mem_inv usegs ?mm => exact H end|].
    split; [exact POST|]. split; [reflexivity|].
    split; [unfold zs_raw, zs_pub; cbn [app]; exact ZS|].
    split.
    { lazymatch goal with H : dszG Y _ _ _ |- _ => pose proof H as (SZwY & SZhY & SZlY) end.
      tr_groupsG MUk WMk.
      unfold RK1. rewrite <- EY.
      constructor.
      -
        abstract (do 5 eexists; unfold dsA_cells, rk1_fields; dsred; close_cells GA;
          unfold zx32; f_equal; rewrite unsigned_lit_wrap; apply Z.mod_mod_divide; exists 4294967296; reflexivity).
      - abstract (exact GB).
      - abstract (exact GC).
      -
        abstract (do 5 eexists; unfold dsD_cells, rk1_fields; dsred; close_cells GD; rewrite EY, tr_init_matches; reflexivity).
      - abstract (exact Glt).
      - abstract (exact Gdt).
      - abstract (exact Gbt).
      - abstract (exact Gblc).
      - abstract (exact Gheap).
      - abstract (exact Gdep).
      - abstract (exact Gwin).
      - abstract (exact Gprev).
      - abstract (exact Ghead).
      - abstract (exact Gpend).
      - lazymatch goal with H : dlensG Y |- _ => abstract (close_lensG H) end.
      - abstract (exact LAY).
      - abstract (exact GEO). }
    unfold RK1. rewrite <- EY. lazymatch goal with H : dszG Y _ _ _ |- _ => abstract (exact H) end.
  Qed.

  (* [comment removed for export] *)
  Definition dreset_postG (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (L : dlay) (WS HS LB : Z) (s : deflate_state) (ni ai no ao : Z) (p1 p2 : list byte) (opq : word) (p3 : list byte)
      (resv : word) (lo : Z) (m : mem) : machine_state -> Prop :=
    fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom usegs)
      /\ munch [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 5968); (dl_Ah L, dl_Ah L + 2 * HS)] m m'
      /\ wmono usegs m m' /\ mem_inv usegs m'
      /\ stk usegs m' lo (bv_unsigned sp)
      /\ a0 = wz 0
      /\ rw_cells usegs m' (dl_S L) (zs_raw (dl_As L) ni ai 0 no ao 0 p1 p2 (wz 0) opq (wz 2) p3 (wz 1) resv)
      /\ DSTG m' L (LM (tr_init (RK0 s))) /\ dszG (LM (tr_init (RK0 s))) WS HS LB.

End RESETKG.
