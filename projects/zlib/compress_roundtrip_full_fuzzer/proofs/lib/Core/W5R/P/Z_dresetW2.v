(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* zlib 1.4 (mmap-port           , rt14 round 13's red: Zg_dresetW2 needs this file): live's text with unit-d's 1.4
   G delta (pkg-z4g14-ud-r1 Z_dresetW2G         ) carried over by a three-way merge (base: live's Z_dresetW2G), the
   G-only lines put back in their non-G form as             's 1.4 Z_dreset has them (s2 save, gzhead cleared, crc32
   moved +0xec, the RK1 resets after _tr_init). *)
(* unit-d           , Z4 (deflateInit2_ at gzip 31): deflateResetKeep (       ) and deflateReset (       ) at wrap 2 on
   the round-trip image. W5R's Z_dreset.deflateResetKeep_spec / Zg_dresetG.deflateResetG_spec walk wrap 0..1 (status
   INIT_STATE, adler32(0, NULL, 0) by its contract); at wrap 2 deflateResetKeep takes `beq a2,a1` to        : status
   GZIP_STATE (57), and crc32(0, NULL, 0) walked inline (the thunk at         zero-extends len and jumps to crc32_z at
          , whose `beqz a1` returns 0 at        ), so the stream's adler is 0. The rest (lm_init, _tr_init) is the
   wrap 0..1 walk's, verbatim. NEW file. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.F_memset.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dreset.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_cfgtab.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_dresetG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate
  ubsan_halts.Z.RefDeflateInitLib ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkMem.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Notation wz := (Z_to_bv 64).

Section RESET2.
  Hypothesis HTRI : tr_init_stmt.

  (** Z_dreset.dresetkeep_post with the stream's adler 0 (crc32's) *)
  Definition dresetkeep_post2 (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (L : dlay) (s : deflate_state) (ni ai no ao : Z) (p1 p2 : list byte) (opq : word) (p3 : list byte) (resv : word) (lo : Z) (m : mem)
      : machine_state -> Prop :=
    fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom psegs)
      /\ munch [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 5968)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ stk psegs m' lo (bv_unsigned sp)
      /\ a0 = wz 0
      /\ rw_cells psegs m' (dl_S L) (zs_raw (dl_As L) ni ai 0 no ao 0 p1 p2 (wz 0) opq (wz 2) p3 (wz 0) resv)
      /\ DST m' L (RK1 s).

  Lemma deflateResetKeep_spec2 : forall (L : dlay) (s : deflate_state)
         (ni ai ti no ao to : Z) (p1 p2 : list byte) (msg opq dt : word) (p3 : list byte) (adl resv : word) (lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    DSTi m L s ->
    rw_cells psegs m (dl_S L) (zs_raw (dl_As L) ni ai ti no ao to p1 p2 msg opq dt p3 adl resv) ->
    deflateStateCheck s = false -> ds_wrap s = 2 ->
    ds_matches s = 0 -> ds_gzhead s = 0 ->
    stk psegs m lo (bv_unsigned sp) -> dlay_below L lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 ->
    mem_inv psegs m ->
    a0 = wz (dl_S L) ->
    evt psegs (dresetkeep_post2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L s ni ai no ao p1 p2 opq p3 resv lo m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_DRESETKEEP) fc None m (seg_rom psegs)).
  Proof using HTRI.
    intros until m. intros ST ZS CHK WR HM0 HGZ STK BEL LOSP MI ->.
    open_DST ST. open_A GA. unfold zs_raw, zs_pub in ZS. cbn [app] in ZS.
    lay_open LAY. below_open BEL.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia).
    assert (EUs : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
    assert (EUb : bv_unsigned (wz (dl_Ab L)) = dl_Ab L) by (apply unsigned_lit; lia).
    pose proof (munch_refl [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 5968)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    pose proof (munch_refl [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] m) as MUf.
    unfold Z_DRESETKEEP.
    zstep. zstep. if_false. zstep. zstep. if_false. zstep. zstep. if_false.
    carve_frame 32%nat STK.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. if_false. zstep. zstep. if_false. (* 1.4: + sd s2,0(sp) *)
    zstep. zstep.
    (* [comment removed for export] *)
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      eapply (evt_cut psegs (fun ms' => exists a3' a4' : word,
        ms' = MS (mkR ra (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz (dl_As L)) s1 (wz (dl_S L)) (wz (-2)) (sx32 (wz (ds_status s)))
                      a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Plain.s_deflateResetKeep + 0x60)%Z)) fc None mm (seg_rom psegs))) end.
    { pose proof (state_check_cases s CHK) as CS. cbv zeta in CS.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        let bs := eval vm_compute in (option.default [] (image_bytes psegs (symaddr (Symbols.Plain.Sec.s_rodata + 0x3a0)%Z) 8)) in
        assert (MASK : ro_cells psegs mm (symaddr (Symbols.Plain.Sec.s_rodata + 0x3a0)%Z) [CB (length bs) bs])
          by (apply ro_cells_image; [assumption| vm_compute; reflexivity| lia| cbn; lia]) end.
      cbn [length] in MASK.
      destruct CS as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E.
      - zstep. zstep. if_true. zstep. zstep. if_false. zstep. zstep. if_true. apply evt_done. do 2 eexists. reflexivity.
      - zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
      - zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
      - zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
      - zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
      - zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
      - zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
      - zstep. zstep. if_true. zstep. zstep. if_true. apply evt_done. do 2 eexists. reflexivity. }
    intros ms' (a3' & a4' & ->).
    zs. zs. zs. zs. zs. zs. zs. zs. zs.

    (* wrap >= 0 *)
    zstep. if_cases K; zify_cond K; rewrite ?signed_wz in K by lia; [|exfalso; lia]. clear K.
    (* wrap == 2: taken to         *)
    zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [|exfalso; lia]. clear K.
    zs. zs. zs. zs.
    (* wrap != 2: not taken *)
    zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia|]. clear K.
    zs. zs.
    (* crc32(0, NULL, 0) (1.4: the same code, moved +0xec): jal; sll; srl; j; beqz a1 taken; li a0,0; ret *)
    zs. zs. zs. zs. zstep. if_true. zs. zs.
    (* 1.4: li s2,0; lw a1,level; sd adler; li a0,-2; sd zero,gzhead; sw last_flush; then bnez a1 and mv a0,s0 *)
    zs. zs. zs. zs. zs. zs.
    eapply (evt_cut psegs (fun ms' => ms' = _)).
    { zstep. if_cases K.
      - zs. apply evt_done. reflexivity.
      - tr_groups MUf WM. open_D GD. rewrite HM0 in GD.
        zs. zs. zs. zs. apply evt_done. reflexivity. }
    intros ms' ->.

    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (ST1 : DSTi mm L (RK0 s)) end.
    { tr_groups MUf WM.
      constructor; [ | exact GB | exact GC | exact GD | exact Glt | exact Gdt | exact Gbt | exact Gblc | exact Gheap | exact Gdep
                   | exact Gwin | exact Gprev | exact Ghead | exact Gpend | close_lens LENS | exact LAY ].
      do 5 eexists. unfold dsA_cells, RK0. dsred.
        replace (ds_wrap s =? 2) with true by (symmetry; apply Z.eqb_eq; lia). unfold GZIP_STATE.
        rewrite HGZ.
        close_cells GA. }
    clear GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend MUf.
    zstep.
    call (HTRI L (RK0 s)).
    1:{ exact ST1. } 1:{ eassumption. } 1:{ reflexivity. }
    clear ST1.
    (* 1.4: after _tr_init: matches := s2 (0), block_start := strstart, match_length := 2, match_available := 0,
       lookahead := 0, prev_length := 2 (RK1), then the epilogue with ld s2 *)
    remember (tr_init (RK0 s)) as Y eqn:EY.
    open_DST POST. open_A GA. open_D GD.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] mm) as MUk;
      pose proof (wmono_refl psegs mm) as WMk end.
    zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.
    zs. zs. zs. zs. zs. zs. zs.
    release_frame FR STK (bv_unsigned sp).
    apply evt_done. unfold dresetkeep_post2. do 15 eexists. eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|].
    split; [lazymatch goal with H : mem_inv psegs ?mm |- mem_inv psegs ?mm => exact H end|].
    split; [exact STK|]. split; [reflexivity|].
    split; [unfold zs_raw, zs_pub; cbn [app]; exact ZS|].
    tr_groups MUk WMk.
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
    - lazymatch goal with H : dlens Y |- _ => abstract (close_lens H) end.
    - exact LAY.
  Qed.

End RESET2.
