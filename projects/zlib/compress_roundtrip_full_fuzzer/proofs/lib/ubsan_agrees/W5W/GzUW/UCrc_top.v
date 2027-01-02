(* W5W (                  , the UBSan bridge: the U crc32 contract): live GzUW/UCrc_top.v md5                                  (gzio UBSan) moved to ZL2W/RtImageU by                   (crc32_z code -0x1c8c, tables -0x288, U framework -> its W5V / W5U twins) *)
(** * GzUW.UCrc_top — crc32_z and crc32 on gzio_fuzzer's patched UBSan link: the statements proved (U-B2,
    learnings-courier,           )

    - [crcU_finish]: from         (the CRC so far in a4, the bytes left at a1, their count in a2) the eight-byte loop,
      the tail loop, crc ^ 0xffffffff, the epilogue, the post.  Both the short (< 23) and the braided path end here.
    - [crc32_z_specU]: the prologue, buf = NULL refused, ~crc; len < 23 straight to the finish; else the alignment
      bytes (if any), the braided middle ([crcU_mid]) and the finish.  The result is the braided model's, which
      [CkMathCrc.crc32_z_model_spec] makes [crc32_upd].
    - [crc32_null_specU]: crc32(crc, Z_NULL, len) returns 0.
    - [crc32_specU]: crc32 (       : len zero-extended, a tail jump) is crc32_z.  This discharges UW_readbuf's
      section hypothesis [crc32_stmtU].
    GzCrcA.CrcA_top / CrcA_wrap are the ASan twins. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Crc Require Entry Models.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_adler32_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface ZChecksum DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.GzUW Require Import UCrc_kit UCrc_bytes UCrc_braid UCrc_last UCrc_mid.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** the braided middle's result is a CRC value *)
Lemma braid_mid_range : forall c (e : list byte), 0 <= c < 2^32 -> (20 <= length e)%nat ->
  0 <= CM.braid_last (CM.braid_state [c; 0; 0; 0; 0] (Z.to_nat (Z.of_nat (length e) / 20 - 1)) (map (fun b : byte => bv_unsigned b) e))
                     (CM.block (Z.to_nat (Z.of_nat (length e) / 20 - 1)) (map (fun b : byte => bv_unsigned b) e)) < 2^32.
Proof.
  intros c e Hc Hl.
  assert (Hq : 1 <= Z.of_nat (length e) / 20 /\ 20 * (Z.of_nat (length e) / 20) <= Z.of_nat (length e))
    by (Z.div_mod_to_equations; lia).
  set (bs := map (fun b : byte => bv_unsigned b) e). set (i := Z.to_nat (Z.of_nat (length e) / 20 - 1)).
  assert (Hb : CC.bytes bs) by apply bytes_map.
  assert (HL : (20 * S i <= length bs)%nat) by (unfold bs, i; rewrite length_map; lia).
  rewrite (CC.braid_last_ok _ _ (CM.block i bs) (CC.braid_state_ok i _ _ bs (CC.lanes_ok_init c Hc) Hb ltac:(lia))
             (CC.bytes_firstn _ _ (CC.bytes_skipn _ _ Hb)) (CC.block_length i bs HL)).
  change (2^32) with 4294967296.
  apply CX.crc_fold_range; [apply CX.crc_fold_range; [exact Hc|] |]; apply CC.bytes_In.
  - apply CC.bytes_firstn, Hb.
  - apply CC.bytes_firstn, CC.bytes_skipn, Hb.
Qed.

(** crc ^ 0xffffffff (li; srli 32; xor), the saved registers back, sp, ret; the post *)
Local Ltac crc_epi :=
  zs; zs; zs;
  do 14 zs;
  lazymatch goal with FR : rw_cells _ _ (bv_unsigned ?sp + -112) _, STK : stk _ _ _ (bv_unsigned ?sp + -112) |- _ =>
    release_frame FR STK (bv_unsigned sp) end;
  zs;
  apply evt_done; unfold adler32_postS; do 14 eexists; eexists;
  split; [reflexivity|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption| eassumption].

Lemma crcU_finish : forall (lo cc p : Z) (e : list byte) (m0 m : mem)
    (ra gp tp t0 t1 t2 s0 s1 a3 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (spe ra_ s0_ s1_ s2_ s3_ s4_ s5_ s6_ s7_ s8_ s9_ s10_ s11_ : word) (j : list byte) (F : bvmap 5 word) (fc : bv 32),
  mem_inv usegs m -> munch [(lo, bv_unsigned spe)] m0 m -> wmono usegs m0 m ->
  stk usegs m lo (bv_unsigned spe + -112) -> lo <= bv_unsigned spe - 128 -> bv_unsigned spe < 2^63 ->
  rw_cells usegs m (bv_unsigned spe + -112) (CB 8 j :: crcu_saved ra_ s0_ s1_ s2_ s3_ s4_ s5_ s6_ s7_ s8_ s9_ s10_ s11_) ->
  0 <= cc < 2^32 -> 0 < p -> p + Z.of_nat (length e) < 2^63 -> bytes_at usegs m p e ->
  evt usegs (adler32_postS ra_ spe gp tp s0_ s1_ s2_ s3_ s4_ s5_ s6_ s7_ s8_ s9_ s10_ s11_ F fc
               (Z.lxor (CM.crc_bytes cc (map (fun b : byte => bv_unsigned b) e)) CM.M32) lo m0)
    (MS (mkR ra (wz (bv_unsigned spe + -112)) gp tp t0 t1 t2 s0 s1 (wz CRCU_CTAB) (wz p) (wz (Z.of_nat (length e))) a3
             (wz cc) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz CRCU_LBX) fc None m (seg_rom usegs)).
Proof.
  intros until fc. intros MI MU WM STK LO SP63 FR RC PP PH BY.
  pose proof (proj1 STK) as LO0.
  unfold crcu_saved in FR. unfold CRCU_LBX, CRCU_CTAB.
  zs. zs. br_cases K8.
  - (* fewer than 8: the tail loop only *)
    eapply evt_cut; [eapply (crcU_tail _ MI p cc e); [exact RC| exact PP| exact PH| exact BY] |].
    intros ms1 (a1' & a2' & a3' & a5' & a6' & ->).
    pose proof (crc_bytes_range (map (fun b : byte => bv_unsigned b) e) _ RC) as RF.
    unfold CRCU_TLX. crc_epi.
  - (* 8 or more: the eight-byte loop, then the tail *)
    zs. zs. zs.
    assert (EN : length e = (8 * S (length e / 8 - 1) + length e mod 8)%nat).
    { pose proof (Nat.div_mod_eq (length e) 8) as E. assert (1 <= length e / 8)%nat by (apply Nat.div_le_lower_bound; lia). lia. }
    set (N := (8 * S (length e / 8 - 1))%nat).
    replace (CM.crc_bytes cc (map (fun b : byte => bv_unsigned b) e))
      with (CM.crc_bytes (CM.crc_bytes cc (map (fun b : byte => bv_unsigned b) (firstn N e)))
                         (map (fun b : byte => bv_unsigned b) (skipn N e)))
      by (rewrite <- CM.crc_bytes_app, <- map_app, firstn_skipn; reflexivity).
    eapply evt_cut;
      [ eapply (crcU_loop8 _ MI (length e / 8 - 1) (length e mod 8) p cc e);
        [exact EN| apply Nat.mod_upper_bound; lia| exact RC| exact PP| exact PH| exact BY] |].
    intros ms1 (t0' & t1' & t2' & t3' & a7' & ->). fold N.
    set (c1 := CM.crc_bytes cc (map (fun b : byte => bv_unsigned b) (firstn N e))).
    pose proof (crc_bytes_range (map (fun b : byte => bv_unsigned b) (firstn N e)) _ RC) as RC1. fold c1 in RC1.
    replace (Z.of_nat (length e mod 8)) with (Z.of_nat (length (skipn N e))) by (rewrite length_skipn; lia).
    pose proof (bytes_at_skipn _ p e N ltac:(lia) BY) as BYs.
    eapply evt_cut;
      [ eapply (crcU_tail _ MI (p + Z.of_nat N) c1 (skipn N e)); [exact RC1| lia| rewrite length_skipn; lia| exact BYs] |].
    intros ms2 (a1'' & a2'' & a3'' & a5'' & a6'' & ->).
    pose proof (crc_bytes_range (map (fun b : byte => bv_unsigned b) (skipn N e)) _ RC1) as RF.
    unfold CRCU_TLX. crc_epi.
Qed.

(** after [crcU_mid] from P over e: the bytes past the blocks go to [crcU_finish] *)
Local Ltac mid_tail e :=
  let ms1 := fresh "ms1" in let a2' := fresh "a2'" in let m1 := fresh "m1" in let HM := fresh "HM" in
  intros ms1 (? & ? & ? & ? & ? & ? & a2' & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ?
              & ? & m1 & HM);
  cbv zeta in HM;
  let A2 := fresh "A2" in let MU1 := fresh "MU1" in let WM1 := fresh "WM1" in let MI1 := fresh "MI1" in
  let STK1 := fresh "STK1" in let FR1 := fresh "FR1" in let BY1 := fresh "BY1" in
  destruct HM as (-> & A2 & MU1 & WM1 & MI1 & STK1 & FR1 & BY1);
  let Hq := fresh "Hq" in
  assert (Hq : 1 <= Z.of_nat (length e) / 20 /\ 20 * (Z.of_nat (length e) / 20) <= Z.of_nat (length e))
    by (Z.div_mod_to_equations; lia);
  let Le := fresh "Le" in
  assert (Le : Z.of_nat (length (skipn (Z.to_nat (20 * (Z.of_nat (length e) / 20))) e))
               = Z.of_nat (length e) - 20 * (Z.of_nat (length e) / 20)) by (rewrite length_skipn; lia);
  replace a2' with (wz (Z.of_nat (length (skipn (Z.to_nat (20 * (Z.of_nat (length e) / 20))) e))))
    by (apply bv_eq; rewrite A2, unsigned_lit by lia; exact Le);
  eapply crcU_finish; try eassumption; try lia.

Lemma crc32_z_specU : crc32_z_stmtU.
Proof.
  unfold crc32_z_stmtU. intros until m. intros RC PB BH L32 BY MI STK LO SP63 DJ.
  pose proof (proj1 STK) as LO0.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold Z_CRC32_Z. carve_frame 112%nat STK.
  (* the prologue: sp, ra, s0..s11 saved *)
  do 14 zs.
  (* buf != NULL *)
  zs. br_false.
  (* ~crc, the table, len < 23? *)
  zs. zs. zs. zs. zs. zs.
  rewrite (crc_pre_mach crc RC).
  pose proof (CC.crc_pre_range crc) as Rc0.
  rewrite <- crc32_spec_upd, <- (CC.crc32_z_model_spec B crc (map (fun b : byte => bv_unsigned b) d)) by apply bytes_map.
  unfold CM.crc32_z_model. cbv zeta.
  zs. br_cases K.
  - (* len < 23: the bytewise loops only *)
    replace (CM.Zlen (map (fun b : byte => bv_unsigned b) d) <? 23) with true
      by (symmetry; apply Z.ltb_lt; unfold CM.Zlen; rewrite length_map; lia).
    cbn [fst snd].
    eapply crcU_finish; try eassumption; lia.
  - (* len >= 23: the alignment bytes, the braided blocks, the last block, then the bytewise loops *)
    replace (CM.Zlen (map (fun b : byte => bv_unsigned b) d) <? 23) with false
      by (symmetry; apply Z.ltb_ge; unfold CM.Zlen; rewrite length_map; lia).
    unfold CM.crc_braid_phase. cbv zeta. cbn [fst snd].
    zs. rewrite (land3 B) by lia. zs. br_cases KA.
    + (* B is aligned: mv t0,a1, then the braided middle from B *)
      assert (A0 : CM.align4 B = 0) by (unfold CM.align4; rewrite KA; reflexivity).
      rewrite A0. change (Z.to_nat 0) with O. cbn [firstn skipn]. rewrite CM.crc_bytes_nil.
      rewrite !skipn_map. unfold CM.Zlen. rewrite !length_map.
      pose proof (braid_mid_range (CM.crc_pre crc) d Rc0 ltac:(lia)) as RB.
      zs.
      eapply evt_cut;
        [ eapply (crcU_mid lo B (CM.crc_pre crc) d m); try eassumption; try lia |].
      mid_tail d.
    + (* the alignment loop, then the braided middle from the aligned address *)
      zs. zs. zs. zs. zs.
      assert (NA : 1 <= CM.align4 B <= 3) by (unfold CM.align4; Z.div_mod_to_equations; lia).
      set (j := (Z.to_nat (CM.align4 B) - 1)%nat).
      assert (EJ : Z.of_nat (S j) = CM.align4 B) by (unfold j; lia).
      assert (Ej : Z.to_nat (CM.align4 B) = S j) by (unfold j; lia).
      rewrite Ej. rewrite !skipn_map, !firstn_map. unfold CM.Zlen. rewrite !length_map.
      eapply evt_cut;
        [ eapply (crcU_align_loop _ MI j B (CM.crc_pre crc) (Z.of_nat (length d)) d);
          [rewrite EJ; reflexivity| lia| reflexivity| exact Rc0| exact PB| exact BH| exact BY] |].
      intros ms1 (t1' & ->).
      set (e := skipn (S j) d) in *.
      set (c1 := CM.crc_bytes (CM.crc_pre crc) (map (fun b : byte => bv_unsigned b) (firstn (S j) d))) in *.
      assert (Le : Z.of_nat (length e) = Z.of_nat (length d) - Z.of_nat (S j)) by (unfold e; rewrite length_skipn; lia).
      rewrite <- Le.
      pose proof (crc_bytes_range (map (fun b : byte => bv_unsigned b) (firstn (S j) d)) _ Rc0) as RC1. fold c1 in RC1.
      pose proof (bytes_at_skipn _ B d (S j) ltac:(lia) BY) as BYe. fold e in BYe.
      assert (P4 : (B + Z.of_nat (S j)) mod 4 = 0) by (rewrite EJ; unfold CM.align4; Z.div_mod_to_equations; lia).
      pose proof (braid_mid_range c1 e RC1 ltac:(lia)) as RB.
      eapply evt_cut;
        [ eapply (crcU_mid lo (B + Z.of_nat (S j)) c1 e m); try eassumption; try lia |].
      mid_tail e.
Qed.

(** buf = NULL: the prologue, beqz a1 to li a0,0, the epilogue *)
Lemma crc32_z_null_specU : forall (lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    mem_inv usegs m -> stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - CRCU_FRAME -> bv_unsigned sp < 2^63 ->
    evt usegs (adler32_postS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 0 lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz 0) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_CRC32_Z) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros MI STK LO SP63.
  unfold CRCU_FRAME in LO.
  pose proof (proj1 STK) as LO0.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold Z_CRC32_Z. carve_frame 112%nat STK.
  do 14 zs.
  zs. br_true.
  zs. zs.
  do 14 zs.
  lazymatch goal with FR : rw_cells _ _ (bv_unsigned ?sp + -112) _, STK : stk _ _ _ (bv_unsigned ?sp + -112) |- _ =>
    release_frame FR STK (bv_unsigned sp) end.
  zs.
  apply evt_done; unfold adler32_postS; do 14 eexists; eexists.
  split; [reflexivity|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption| eassumption].
Qed.

Local Lemma crc32_native : crc32_stmtU.
Proof.
  unfold crc32_stmtU. intros until m. intros RC PB BH L32 BY MI STK LO SP63 DJ.
  unfold Z_CRC32. do 3 zstep. rewrite (Z.mod_small (Z.of_nat (length d)) 4294967296) by lia.
  eapply crc32_z_specU; eassumption.
Qed.

Definition crc32_abi : Crc.Entry.abi :=
  ltac:(Checksum.Entry.ordinary_layout usegs 128 Z_CRC32 msteps stk bytes_at mem_inv adler32_postS).

Theorem crc32_verified : Crc.Entry.framed crc32_abi.
Proof. Crc.Entry.ubsan_proof crc32_native Crc.Models.ubsan. Qed.

Lemma crc32_specU : crc32_stmtU.
Proof. Crc.Entry.ubsan_link crc32_abi crc32_verified Crc.Models.ubsan. Qed.

Lemma crc32_null_specU : crc32_null_stmtU.
Proof.
  unfold crc32_null_stmtU. intros until m. intros RC LN MI STK LO SP63.
  unfold Z_CRC32. do 3 zstep.
  eapply crc32_z_null_specU; eassumption.
Qed.
