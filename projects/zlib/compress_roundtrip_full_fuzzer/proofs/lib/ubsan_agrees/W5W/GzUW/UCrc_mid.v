(* W5W (                  , the UBSan bridge: the U crc32 contract): live GzUW/UCrc_mid.v md5                                  (gzio UBSan) moved to ZL2W/RtImageU by                   (crc32_z code -0x1c8c, tables -0x288, U framework -> its W5V / W5U twins) *)
(** * GzUW.UCrc_mid — crc32_z's braided middle on gzio_fuzzer's patched UBSan link (U-B2, learnings-courier,
              )

    From         (the buffer aligned, len >= 20 left) to        : blks = len / 20 (a multiply-high by
    0xcccccccccccccccd), spilled at 0(sp); then either the braided loop (blks >= 2, [crcU_braid_loop]) and its
    exit's alignment check, or straight on (blks = 1) with its own check; then [crcU_last].  The spill slot is a
    junk cell again at the end.  GzCrcA.CrcA_mid is the ASan twin. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.GzUW Require Import UCrc_kit UCrc_bytes UCrc_braid UCrc_last.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition crcu_saved (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Lemma lane_wz : forall c, 0 <= c < 2^32 -> lane (wz c) c.
Proof. intros c Hc. unfold lane. rewrite wz_mod32. apply Z.mod_small. exact Hc. Qed.

(** register a1 (x11) of the bvmap tree *)
Local Ltac get_x11 R := lazymatch R with TNode (TNode (TNode _ (Some _) (TNode _ (Some ?v) _)) (Some _) _) None _ => v end.

Lemma crcU_mid : forall (lo P c1 : Z) (e : list byte) (m0 m : mem)
    (ra gp tp t1 t2 s0 s1 a3 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (spe ra_ s0_ s1_ s2_ s3_ s4_ s5_ s6_ s7_ s8_ s9_ s10_ s11_ : word) (j : list byte) (F : bvmap 5 word) (fc : bv 32),
  mem_inv usegs m -> munch [(lo, bv_unsigned spe)] m0 m -> wmono usegs m0 m ->
  stk usegs m lo (bv_unsigned spe + -112) -> lo <= bv_unsigned spe - 128 -> bv_unsigned spe < 2^63 ->
  rw_cells usegs m (bv_unsigned spe + -112) (CB 8 j :: crcu_saved ra_ s0_ s1_ s2_ s3_ s4_ s5_ s6_ s7_ s8_ s9_ s10_ s11_) ->
  (20 <= length e)%nat -> 0 < P -> P mod 4 = 0 -> P + Z.of_nat (length e) < 2^63 ->
  (P + Z.of_nat (length e) <= lo \/ bv_unsigned spe <= P) -> 0 <= c1 < 2^32 ->
  bytes_at usegs m P e ->
  evt usegs (fun ms' => exists (ra' t0' t1' t2' s0' s1' a2' a3' a5' a6' a7' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
                               t3' t4' t5' t6' : word) (j' : list byte) (m' : mem),
      let blks := Z.of_nat (length e) / 20 in
      let bs1 := map (fun b : byte => bv_unsigned b) e in
      ms' = MS (mkR ra' (wz (bv_unsigned spe + -112)) gp tp t0' t1' t2' s0' s1' (wz CRCU_CTAB) (wz (P + 20 * blks)) a2' a3'
                    (wz (CM.braid_last (CM.braid_state [c1; 0; 0; 0; 0] (Z.to_nat (blks - 1)) bs1)
                                       (CM.block (Z.to_nat (blks - 1)) bs1)))
                    a5' a6' a7' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' t3' t4' t5' t6')
               F (wz CRCU_LBX) fc None m' (seg_rom usegs)
      /\ bv_unsigned a2' = Z.of_nat (length e) - 20 * blks
      /\ munch [(lo, bv_unsigned spe)] m0 m' /\ wmono usegs m0 m' /\ mem_inv usegs m'
      /\ stk usegs m' lo (bv_unsigned spe + -112)
      /\ rw_cells usegs m' (bv_unsigned spe + -112) (CB 8 j' :: crcu_saved ra_ s0_ s1_ s2_ s3_ s4_ s5_ s6_ s7_ s8_ s9_ s10_ s11_)
      /\ bytes_at usegs m' (P + 20 * blks) (skipn (Z.to_nat (20 * blks)) e))
    (MS (mkR ra (wz (bv_unsigned spe + -112)) gp tp (wz P) t1 t2 s0 s1 (wz CRCU_CTAB) (wz P) (wz (Z.of_nat (length e))) a3
             (wz c1) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz CRCU_ALX) fc None m (seg_rom usegs)).
Proof.
  intros until fc. intros MI MU WM STK LO SP63 FR LEN PP P4 PH DJ RC BY.
  pose proof (proj1 STK) as LO0.
  assert (ESP : bv_unsigned (wz (bv_unsigned spe + -112)) = bv_unsigned spe + -112) by (apply unsigned_lit; lia).
  unfold crcu_saved in FR |- *.
  unfold CRCU_ALX, CRCU_LBX, CRCU_CTAB.
  (* blks = len / 20, the count, the spill *)
  zs. zs. zs. zs. zs. zs.
  rewrite (magic20 (Z.of_nat (length e))) by lia.
  remember (Z.of_nat (length e)) as len eqn:Elen.
  remember (len / 20) as blks eqn:Eblks.
  assert (Rb : 1 <= blks /\ 20 * blks <= len < 20 * blks + 20) by (subst blks; Z.div_mod_to_equations; lia).
  zs. zs.
  zs. br_cases KB.
  - (* blks = 1: straight to the last block *)
    assert (B1 : blks = 1) by lia.
    zs. zs. zs. zs.
    ustep CRCU_TRAP. ustep CRCU_TRAP.
    eapply evt_cut.
    { eapply (crcU_last _ MI P len blks (firstn 20 e) (wz c1) (wz 0) (wz 0) (wz 0) (wz 0) c1 0 0 0 0).
      all: try (rewrite ESP).
      all: first [ apply lane_wz; lia | rewrite length_firstn; lia | lia | exact FR | apply bytes_at_firstn; exact BY ]. }
    intros ms1 (t0' & t2' & a2' & a3' & a5' & a6' & t3' & t4' & -> & A2).
    pose proof (rw_cells_merge usegs _ _ [] [C8 (wz blks)] _ FR) as FRm. cbn [app cells_size csize Nat.add] in FRm.
    apply evt_done. cbv zeta.
    replace (Z.to_nat (blks - 1)) with 0%nat by lia.
    cbn [CM.braid_state CM.braid_run CM.blocks_of CM.block Nat.mul skipn]. rewrite <- firstn_map.
    replace (P + 20 * blks) with (P + 20) by lia.
    do 25 eexists. eexists. eexists.
    split; [reflexivity|].
    split; [rewrite A2; rewrite Z.mod_small by lia; lia|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|]. split; [exact FRm|].
    replace (Z.to_nat (20 * blks)) with 20%nat by lia. replace (P + 20) with (P + Z.of_nat 20) by lia.
    apply bytes_at_skipn; [lia| exact BY].
  - (* blks >= 2: the braided loop, its exit's check, the last block *)
    do 18 zs.
    lazymatch goal with |- context [Z.land P 3] => al4 P end.
    set (n := Z.to_nat (blks - 2)).
    replace (blks + -1) with (Z.of_nat (S n)) by lia.
    eapply evt_cut.
    { eapply (crcU_braid_loop n P e (wz c1) (wz 0) (wz 0) (wz 0) (wz 0) c1 0 0 0 0).
      all: first [ apply lane_wz; lia | lia | exact MI | exact BY ]. }
    intros ms1 (L0' & L1' & L2' & L3' & L4' & ra' & t2' & a3' & s6' & s7' & s8' & s9' & s10' & s11' & t4' & t5' & -> & LN).
    cbv zeta in LN.
    destruct (CC.braid_state_ok (S n) [c1; 0; 0; 0; 0] c1 (map (fun b : byte => bv_unsigned b) e) (CC.lanes_ok_init c1 RC)
                (bytes_map e) ltac:(rewrite length_map; lia)) as (l0 & l1 & l2 & l3 & l4 & ECS & Rl0 & Rl1 & Rl2 & Rl3 & Rl4 & _).
    rewrite ECS in LN. cbn [nth] in LN. destruct LN as (HL0 & HL1 & HL2 & HL3 & HL4).
    unfold CRCU_BRX, CRCU_BTAB.
    zs. zs.
    lazymatch goal with |- context [Z.land ?X 3] => al4 X end.
    zs. br_true.
    lazymatch goal with |- evt _ _ (MS ?R _ _ _ _ _ _) =>
      let v := get_x11 R in lazymatch v with Z_to_bv _ ?E => replace E with (P + Z.of_nat (20 * S n)) by lia end end.
    eapply evt_cut.
    { eapply (crcU_last _ MI (P + Z.of_nat (20 * S n)) len blks (firstn 20 (skipn (20 * S n) e)) L0' L1' L2' L3' L4' l0 l1 l2 l3 l4).
      all: try (rewrite ESP).
      all: first [ exact HL0 | exact HL1 | exact HL2 | exact HL3 | exact HL4 | exact FR
                 | rewrite length_firstn, length_skipn; lia | lia
                 | apply bytes_at_firstn; apply bytes_at_skipn; [lia| exact BY] ]. }
    intros ms2 (t0'' & t2'' & a2'' & a3'' & a5'' & a6'' & t3'' & t4'' & -> & A2).
    pose proof (rw_cells_merge usegs _ _ [] [C8 (wz blks)] _ FR) as FRm. cbn [app cells_size csize Nat.add] in FRm.
    apply evt_done. cbv zeta.
    replace (Z.to_nat (blks - 1)) with (S n) by lia.
    rewrite ECS. rewrite <- firstn_map, <- skipn_map.
    replace (P + 20 * blks) with (P + Z.of_nat (20 * S n) + 20) by lia.
    do 25 eexists. eexists. eexists.
    split; [reflexivity|].
    split; [rewrite A2; rewrite Z.mod_small by lia; lia|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|]. split; [exact FRm|].
    replace (Z.to_nat (20 * blks)) with (20 * S n + 20)%nat by lia.
    replace (P + Z.of_nat (20 * S n) + 20) with (P + Z.of_nat (20 * S n + 20)) by lia.
    apply bytes_at_skipn; [lia| exact BY].
Qed.
