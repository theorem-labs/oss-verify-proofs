(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                     the UBSan 1.4 port (DEV draft;           s2,            split-u-r2         ):        's UBSan
   1.3.1 text (below) merged with plain's 1.3.1 -> 1.4 delta (                             over           's relocated
   stage copy, then                       ), each 1.4 step read by hand from the UBSan 1.4 deflateResetKeep
   (       , 98 instructions; wrap 2: beq a2,a1         ->        , jal crc32         -> j crc32_z        , back at
          ; trap        ;            v14scope/img-ubsan14.dis). *)
(* zlib 1.4 (unit-d           , Z4 at 1.4 on the G forms): mmap-port's            G text with Z_dreset's 1.4 delta at wrap 2 (RK1 resets after _tr_init; s2 save; gzhead; crc32 moved) (                      +                 +                        ). *)
(** * W5V.U.Z_dresetW2G - the U twin (UBSan round-trip image RtImageU) of plain live                     (md5 of record in the unit table),
    drafted by                           r2            (          s3   , step 2): imports to the U kits; the
    deflate() register file is the s3-free [deflR3] (W5V/U/Z_defl_kitG3; s2, s5 .. s8 fixed as in W5V);
    image proofs stubbed; addresses and U-only premises by hand from the GzUW donor (w5u/guw1, RT
    addresses).  NEW. *)

(** * W5V.U.Z_dresetW2G - deflateResetKeep at the GZIP wrap (2) at every deflateInit2 geometry (mmap-port,
                ; geometry pin,        (b); generated from my Z_dresetG by                                  with unit-d's
      Z_dreset -> Z_dresetW2 diff)

    [deflateResetKeep_spec2G]: at ds_wrap s = 2 the walk takes `beq a2,a1` to         (status GZIP_STATE) and walks
    crc32(0, NULL, 0) inline (the stream's adler is 0); [dresetkeep_post2G] / [dreset_post2G] are Z_dresetG's posts with
    that adler.  NEW. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_dresetG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_dresetG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5W.GzUW.UCrc_kit
  ubsan_halts.W5W.GzUW.UCrc_top.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate
  ubsan_halts.Z.RefDeflateInitLib ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkMem.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Notation wz := (Z_to_bv 64).
Local Notation b0 := (Z_to_bv 8 0).

(* 1.4: deflateResetKeep's UBSan trap (unimp) is at         (1.3.1:        ) *)
Definition Z_DRK_TRAP : Z := (symaddr (Symbols.Ubsan.s_deflateResetKeep + 0x184)%Z).

Section RESETKG2.
  Hypothesis HTRI : tr_init_stmtG.

  Definition dresetkeep_post2G (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (L : dlay) (WS HS LB : Z) (s : deflate_state) (ni ai no ao : Z) (p1 p2 : list byte) (opq : word) (p3 : list byte)
      (resv : word) (lo : Z) (m : mem) : machine_state -> Prop :=
    fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom usegs)
      /\ munch [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 5968)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
      /\ stk usegs m' lo (bv_unsigned sp)
      /\ a0 = wz 0
      /\ rw_cells usegs m' (dl_S L) (zs_raw (dl_As L) ni ai 0 no ao 0 p1 p2 (wz 0) opq (wz 2) p3 (wz 0) resv)
      /\ DSTG m' L (RK1 s) /\ dszG (RK1 s) WS HS LB.

  Lemma deflateResetKeep_spec2G_lo144 : forall (L : dlay) (WS HS LB : Z) (s : deflate_state)
         (ni ai ti no ao to : Z) (p1 p2 : list byte) (msg opq dt : word) (p3 : list byte) (adl resv : word) (lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    DSTiG m L s -> dszG s WS HS LB ->
    rw_cells usegs m (dl_S L) (zs_raw (dl_As L) ni ai ti no ao to p1 p2 msg opq dt p3 adl resv) ->
    deflateStateCheck s = false -> ds_wrap s = 2 ->
    ds_matches s = 0 -> ds_gzhead s = 0 ->
    stk usegs m lo (bv_unsigned sp) -> dlay_belowG L WS HS LB lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 144 ->
    mem_inv usegs m ->
    a0 = wz (dl_S L) ->
    evt usegs (dresetkeep_post2G ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L WS HS LB s ni ai no ao p1 p2 opq p3 resv lo m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_DRESETKEEP) fc None m (seg_rom usegs)).
  Proof.
    intros until m. intros ST SZ ZS CHK WR HM0 HGZ STK BEL LOSP MI ->.
    pose proof SZ as (SZw & SZh & SZl).
    open_DSTG ST. pose proof (geoG_ranges _ GEO) as GRNG0. open_A GA. unfold zs_raw, zs_pub in ZS. cbn [app] in ZS.
    pose proof LAY as LAY0. lay_openG LAY. pose proof (lgo_S _ _ _ _ LAY0) as (_ & S8 & _). pose proof (land7_of_mod8 _ S8) as AL7. pose proof (lgo_s _ _ _ _ LAY0) as (_ & M16 & _). assert (AL7s : Z.land (dl_As L) 7 = 0) by (apply land7_of_mod8; Z.div_mod_to_equations; lia). below_openG BEL.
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
    ustep Z_DRK_TRAP; try ckf. ustep Z_DRK_TRAP; try ckf.
    ustep Z_DRK_TRAP; try ckf. zstep. if_false.
    ustep Z_DRK_TRAP; try ckf. zstep. if_false.
    ustep Z_DRK_TRAP; try ckf. zstep. if_false.
    ustep Z_DRK_TRAP; try ckf. ustep Z_DRK_TRAP; try ckf.
    (* 1.4: the strm check ends in                   (falls through; at 1.3.1 it was beq a2,a0 taken) *)
    ustep Z_DRK_TRAP; try ckf. zstep. if_false.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      eapply (evt_cut usegs (fun ms' => exists a3' a4' : word,
        ms' = MS (mkR ra (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz (dl_As L)) s1 (wz (dl_S L)) (wz (-2)) (sx32 (wz (ds_status s)))
                      a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_deflateResetKeep + 0x70)%Z)) fc None mm (seg_rom usegs))) end.
    { pose proof (state_check_cases s CHK) as CS. cbv zeta in CS.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        (* 1.4: the status mask is read at         (ld a4,1836(a4) at        ), as in Z_dresetG; the 1.3.1 text
           named         here, which the code never reads *)
        let bs := eval vm_compute in (option.default [] (image_bytes usegs (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x3a0)%Z) 8)) in
        assert (MASK : ro_cells usegs mm (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x3a0)%Z) [CB (length bs) bs])
          by (apply ro_cells_image; [assumption| vm_compute; reflexivity| lia| cbn; lia]) end.
      cbn [length] in MASK.
      destruct CS as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E in *.
      (* 1.4 tail at        : li 666; beq ->        ; li 42; beq ->         (taken here);           (at 1.3.1:
         bne -> exit, then j) *)
      - zstep. zstep. zstep. zstep. if_true. zstep. zstep. if_false. zstep. zstep. if_true.
        apply evt_done. do 2 eexists. reflexivity.
      - zstep. zstep. zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
      - zstep. zstep. zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
      - zstep. zstep. zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
      - zstep. zstep. zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
      - zstep. zstep. zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
      - zstep. zstep. zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
      - zstep. zstep. zstep. zstep. if_true. zstep. zstep. if_true. apply evt_done. do 2 eexists. reflexivity. }
    intros ms' (a3' & a4' & ->).
    do 9 zs.
    zstep; if_cases K; zify_cond K; rewrite ?signed_wz in K by lia;
      try (change 18446744073709551615 with (Z.ones 64) in K; rewrite Z.land_ones in K by lia);
      [ idtac | exfalso; clear - K WR; Z.div_mod_to_equations; lia ].
    clear K.
    zs; zstep; if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia; [ | exfalso; lia].
    clear K2. zs; zs; zs; zs.
    zstep; if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia; [exfalso; lia| ].
    (* 1.4: li a1,0; li a2,0;             (crc32); sll; srl;           (crc32_z), as at 1.3.1 *)
    clear K3; zs; zs; zs. zs. zs. zs.
    assert (ESP32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply unsigned_lit; lia).
    pose proof UCrc_top.crc32_z_null_specU as HC0. unfold UCrc_kit.Z_CRC32_Z in HC0.
    lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
      eapply evt_cut; [eapply HC0; try eassumption; try (rewrite ESP32); try eassumption;
                       try (unfold UCrc_kit.CRCU_FRAME; lia); try lia | post_call segs mm] end.
    (* 1.4 (UBSan         ..        , as plain 1.4): li s2,0; lw a1,level; sd adler; li a0,-2; sd zero,gzhead;
       sw last_flush; bnez a1; level <> 0: taken, s2 stays 0; level = 0: lui; add; lw s2 = matches (0 here, HM0).
       Both paths meet at mv a0,s0. *)
    zs. zs. zs. zs. zs. zs.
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
        replace (ds_wrap s =? 2) with true by (symmetry; apply Z.eqb_eq; lia). unfold GZIP_STATE.
        rewrite HGZ.
        close_cells GA. }
    clear GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend MUf.
    zstep. call (HTRI L WS HS LB (RK0 s)).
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
    rewrite ?ESP32 in POST. release_frame FR POST (bv_unsigned sp).
    apply evt_done. unfold dresetkeep_post2G. do 15 eexists. eexists.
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

  Lemma deflateResetKeep_spec2G : forall (L : dlay) (WS HS LB : Z) (s : deflate_state)
         (ni ai ti no ao to : Z) (p1 p2 : list byte) (msg opq dt : word) (p3 : list byte) (adl resv : word) (lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    DSTiG m L s -> dszG s WS HS LB ->
    rw_cells usegs m (dl_S L) (zs_raw (dl_As L) ni ai ti no ao to p1 p2 msg opq dt p3 adl resv) ->
    deflateStateCheck s = false -> ds_wrap s = 2 ->
    ds_matches s = 0 -> ds_gzhead s = 0 ->
    stk usegs m lo (bv_unsigned sp) -> dlay_belowG L WS HS LB lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 160 ->
    mem_inv usegs m ->
    a0 = wz (dl_S L) ->
    evt usegs (dresetkeep_post2G ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L WS HS LB s ni ai no ao p1 p2 opq p3 resv lo m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_DRESETKEEP) fc None m (seg_rom usegs)).
Proof using All.
    intros until m. intros ST SZ ZS CHK WR HM0 HGZ STK BEL LOSP MI A0.
    eapply (deflateResetKeep_spec2G_lo144 L WS HS LB s ni ai ti no ao to p1 p2 msg opq dt p3 adl resv lo); try eassumption; lia.
  Qed.
  Definition dreset_post2G (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (L : dlay) (WS HS LB : Z) (s : deflate_state) (ni ai no ao : Z) (p1 p2 : list byte) (opq : word) (p3 : list byte)
      (resv : word) (lo : Z) (m : mem) : machine_state -> Prop :=
    fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom usegs)
      /\ munch [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 5968); (dl_Ah L, dl_Ah L + 2 * HS)] m m'
      /\ wmono usegs m m' /\ mem_inv usegs m'
      /\ stk usegs m' lo (bv_unsigned sp)
      /\ a0 = wz 0
      /\ rw_cells usegs m' (dl_S L) (zs_raw (dl_As L) ni ai 0 no ao 0 p1 p2 (wz 0) opq (wz 2) p3 (wz 0) resv)
      /\ DSTG m' L (LM (tr_init (RK0 s))) /\ dszG (LM (tr_init (RK0 s))) WS HS LB.

End RESETKG2.
