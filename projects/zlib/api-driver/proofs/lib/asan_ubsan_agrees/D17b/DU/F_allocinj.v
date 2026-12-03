(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]



















 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
(* tablify: table AddrU.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac ITree Nodes Decode SysStep MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import STRW_tac Startup_kit Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg F_memcpy Startup_B.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation mem := (word -> option byte).

(* ================================================================= *)
(** **               (       ): auipc a1; li a2,1; addi a1 (= PAEF_BLOCK); sb a2,0(a1); sw a0,4(a1); sw zero,8(a1); ret *)
(* ================================================================= *)

Definition aef_arm_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a0 : word) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(PAEF_BLOCK, PAEF_BLOCK + 12)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ rw_cells psegs m' PAEF_BLOCK [C1 (Z_to_bv 8 1)]
    /\ rw_cells psegs m' (PAEF_BLOCK + 4) [C4 a0; C4 z64].

Lemma aef_alloc_arm_spec : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (ob : byte) (pad : list byte) (obits on : word),
  rw_cells psegs m PAEF_BLOCK [C1 ob; CB 3 pad; C4 obits; C4 on] ->
  mem_inv psegs m ->
  evt psegs (aef_arm_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 paef_arm_entry) fc None m (seg_rom psegs)).
Proof.
  intros until on. intros AC MI.
  unfold paef_arm_entry, PAEF_BLOCK in *.
  pose proof (munch_refl [(AddrU.d_aef_armed, AddrU.d_aef_armed + 12)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  lstep. lstep. lstep.
  lstep. lstep. lstep.
  lstep.
  match goal with H : rw_cells _ _ AddrU.d_aef_armed [C1 _; CB 3 _; C4 _; C4 _] |- _ =>
    pose proof (proj1 (rw_cells_app psegs _ AddrU.d_aef_armed [C1 (Z_to_bv 8 1)] [CB 3 pad; C4 a0; C4 z64]) H) as [HA HB];
    pose proof (proj1 (rw_cells_app psegs _ _ [CB 3 pad] [C4 a0; C4 z64]) HB) as [_ HC]; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in HC;
    match type of HC with rw_cells _ _ ?A _ => replace A with (AddrU.d_aef_armed + 4)%Z in HC by reflexivity end
  end.
  unfold aef_arm_post, PAEF_BLOCK. finish2. all: try eassumption.
Qed.

(* ================================================================= *)
(** **                 (       ): auipc a0; lw a0,(PAEF_BLOCK+8); ret *)
(* ================================================================= *)

Lemma aef_alloc_count_spec : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (bits : word) (n : Z),
  rw_cells psegs m (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 n)] ->
  (0 <= n < 2^31)%Z ->
  evt psegs (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 n) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (ret_pc ra) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 paef_count_entry) fc None m (seg_rom psegs)).
Proof.
  intros until n. intros NC Hn.
  unfold paef_count_entry, PAEF_BLOCK in *.
  match type of NC with rw_cells _ _ ?A _ => replace A with AddrU.d_aef_bits32%Z in NC by reflexivity end.
  lstep. lstep.
  replace (sx32 (Z_to_bv 64 n)) with (Z_to_bv 64 n : word)
    by (unfold sx32; f_equal; rewrite unsigned_lit by lia; symmetry; apply swrap32_small; lia).
  lstep. apply evt_done. rewrite (ret_pc_even' ra) || idtac. reflexivity.
Qed.

(* ================================================================= *)
(** **                  (       , 22 insns; frame 16; calls memcpy        ) *)
(* ================================================================= *)
(*                                                                                                                                          
                  ; a0 = PAEF_EXT ; mv a1,a2 ; mv a2,s0 ; jal memcpy ; 2a324: sd s0,(PAEF_BLOCK+16) ; ld ra ; ld s0 ; addi sp,16 ; ret *)

Definition AEF_EXTEND_DEPTH : Z := 16.

Definition aef_extend_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (n' : Z) (ext' : list byte) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(bv_unsigned sp - AEF_EXTEND_DEPTH, bv_unsigned sp); (PAEF_EXT, PAEF_EXT + 4096); (PAEF_BLOCK + 16, PAEF_BLOCK + 24)]%Z m m'
    /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ rw_cells psegs m' (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 n')]
    /\ rw_cells psegs m' PAEF_EXT [CB 4096 ext'].

(** the NULL call of dsl.h target_run (config_len <= 2):                 (NULL, 0) installs the empty extension *)
Lemma aef_alloc_extend_null_spec : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z) (el : word) (ext : list byte),
  stk psegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - AEF_EXTEND_DEPTH)%Z -> (AddrU.img_hi <= lo)%Z ->
  rw_cells psegs m (PAEF_BLOCK + 16) [C8 el] ->
  rw_cells psegs m PAEF_EXT [CB 4096 ext] ->
  mem_inv psegs m ->
  a0 = z64 -> a1 = z64 ->
  evt psegs (aef_extend_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo 0 ext m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 paef_extend_entry) fc None m (seg_rom psegs)).
Proof.
  intros until ext. intros ST LO LOLO EL EXT MI -> ->.
  unfold paef_extend_entry, PAEF_BLOCK, PAEF_EXT, AEF_EXTEND_DEPTH in *.
  match type of EL with rw_cells _ _ ?A _ => replace A with AddrU.d_aef_ext_len%Z in EL by reflexivity end.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (AddrU.d_aef_ext, AddrU.d_aef_ext + 4096); (AddrU.d_aef_armed + 16, AddrU.d_aef_armed + 24)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  lstep. lstep. lstep. lstep. if_true.
  carve_frame 16%nat ST.
  lstep. lstep. lstep. lstep. lstep.
  match goal with |- context [Z_to_bv 64 (Z.land ?x 0)] => replace (Z.land x 0) with 0%Z by (rewrite Z.land_0_r; reflexivity) end.
  lstep. if_true.
  lstep. lstep.
  lstep. lstep. lstep. release_frame FR ST (bv_unsigned sp). lstep.
  unfold aef_extend_post, PAEF_BLOCK, PAEF_EXT, AEF_EXTEND_DEPTH. finish2. all: try eassumption.
Qed.

(** the general call (dsl.h target_run, config_len > 2): p = config + 2 <> NULL, n = config_len - 2 >= 1; n' = min n 4096 bytes are copied *)
Lemma aef_alloc_extend_spec : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z) (el : word) (ext src : list byte) (P n : Z),
  let n' := Z.min n 4096 in
  stk psegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - AEF_EXTEND_DEPTH)%Z -> (AddrU.img_hi <= lo)%Z ->
  rw_cells psegs m (PAEF_BLOCK + 16) [C8 el] ->
  rw_cells psegs m PAEF_EXT [CB 4096 ext] ->
  bytes_at psegs m P src -> length src = Z.to_nat n' ->
  (P + n' <= PAEF_EXT \/ PAEF_EXT + 4096 <= P)%Z ->
  (P + n' <= bv_unsigned sp - AEF_EXTEND_DEPTH \/ bv_unsigned sp <= P)%Z ->
  mem_inv psegs m ->
  a0 = Z_to_bv 64 P -> a1 = Z_to_bv 64 n -> (0 < P)%Z -> (P + n < 2^64)%Z -> (1 <= n)%Z ->
  evt psegs (aef_extend_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo n' (src ++ skipn (Z.to_nat n') ext) m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 paef_extend_entry) fc None m (seg_rom psegs)).
Proof.
  intros until n. cbv zeta. intros ST LO LOLO EL EXT SRC LEN SEP SEPS MI -> -> P0 PN N1.
  unfold paef_extend_entry, PAEF_BLOCK, PAEF_EXT, AEF_EXTEND_DEPTH in *.
  match type of EL with rw_cells _ _ ?A _ => replace A with AddrU.d_aef_ext_len%Z in EL by reflexivity end.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  (*     (             ,            ): the 4096-byte cell's size by change, not cbn (2.0 s u) *)
  pose proof (rw_cells_bound _ _ _ _ EXT) as BX. change (cells_size [CB 4096 ext]) with 4096%nat in BX.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (AddrU.d_aef_ext, AddrU.d_aef_ext + 4096); (AddrU.d_aef_armed + 16, AddrU.d_aef_armed + 24)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (LX : length ext = 4096%nat) by (pose proof (cells_at_wf _ _ _ _ (proj1 EXT)) as W; cbn in W; tauto).
  pose proof (bytes_at_bound _ _ _ _ SRC) as BS.
  lstep. lstep. lstep.
  replace (P <? 1) with false by (symmetry; apply Z.ltb_ge; lia). cbn [Z.b2z].
  lstep.
  if_cases K; zify_cond K.
  - (* n < 4096: n' = n; split the destination chunk: the first n bytes are memcpy's, the rest stays *)
    replace (Z.min n 4096) with n in * by lia.
    (*     (             ,            ): the side goals by hnf / change to their exact shape (a plain cbn walks the
       unary 4096: 2.1 s u for the three); the original tactics stay as the fallback *)
    apply (rw_cells_recast psegs _ _ _ [CB (Z.to_nat n) (firstn (Z.to_nat n) ext); CB (4096 - Z.to_nat n) (skipn (Z.to_nat n) ext)]) in EXT;
      [| first [ split; [hnf; rewrite firstn_length_le by lia; reflexivity
                        | split; [hnf; rewrite length_skipn, LX; reflexivity| exact I]]
               | cbn; rewrite firstn_length_le, length_skipn by lia; repeat split; lia ]
       | first [ change (firstn (Z.to_nat n) ext ++ (skipn (Z.to_nat n) ext ++ []) = ext ++ []);
                 rewrite !app_nil_r, firstn_skipn; reflexivity
               | cbn; rewrite !app_nil_r, firstn_skipn; reflexivity ]
       | first [ change (Z.to_nat n + (4096 - Z.to_nat n + 0) = 4096 + 0)%nat; lia | cbn; lia ] ].
    apply (proj1 (rw_cells_app psegs _ _ [_] [_])) in EXT. destruct EXT as [EXA EXB]. cbn [cells_size csize Nat.add] in EXB.
    replace (AddrU.d_aef_ext + Z.of_nat (Z.to_nat n + 0))%Z with (AddrU.d_aef_ext + n)%Z in EXB by lia.
    carve_frame 16%nat ST. lstep. lstep. lstep. lstep. lstep.
    match goal with |- context [Z_to_bv 64 (Z.land ?x n)] => replace (Z.land x n) with n by (change x with (Z.ones 64); rewrite Z.land_comm, Z.land_ones by lia; rewrite Z.mod_small by lia; reflexivity) end.
    lstep. if_cases K0; zify_cond K0; [exfalso; rewrite ?unsigned_lit in K0 by lia; lia|].
    lstep. lstep. lstep. lstep. lstep.
    call (rmemcpy_specZ AddrU.d_aef_ext P n); [exact SRC | exact LEN | exact EXA | lia | exact MI | reflexivity | reflexivity | reflexivity | lia | lia | lia |].
    (*             = n; epilogue *)
    lstep. lstep. lstep. lstep. lstep. release_frame FR ST (bv_unsigned sp). lstep.
    (* re-join the extension chunk *)
    match goal with HA : rw_cells _ ?mm AddrU.d_aef_ext [CB _ src], HB : rw_cells _ _ (AddrU.d_aef_ext + n)%Z [CB _ _] |- _ =>
      replace (AddrU.d_aef_ext + n)%Z with (AddrU.d_aef_ext + Z.of_nat (cells_size [CB (Z.to_nat n) src]))%Z in HB by (cbn; lia);
      pose proof (proj2 (rw_cells_app psegs _ _ [_] [_]) (conj HA HB)) as EXT'; cbn [app] in EXT';
      apply (rw_cells_recast psegs _ _ _ [CB 4096 (src ++ skipn (Z.to_nat n) ext)]) in EXT';
        [| first [ split; [hnf; rewrite length_app, length_skipn; lia| exact I] | cbn; rewrite app_length, length_skipn; lia ]
         | first [ change ((src ++ skipn (Z.to_nat n) ext) ++ [] = src ++ (skipn (Z.to_nat n) ext ++ []));
                   rewrite !app_nil_r; reflexivity
                 | cbn; rewrite !app_nil_r; reflexivity ]
         | first [ change (4096 + 0 = Z.to_nat n + (4096 - Z.to_nat n + 0))%nat; lia | cbn; lia ] ]   (*      as above *)
    end.
    unfold aef_extend_post, PAEF_BLOCK, PAEF_EXT, AEF_EXTEND_DEPTH. finish2. all: try eassumption.
  - (* n >= 4096: n' = 4096, the whole extension array is memcpy's destination *)
    replace (Z.min n 4096) with 4096%Z in * by lia. change (Z.to_nat 4096) with 4096%nat in *.
    lstep.
    carve_frame 16%nat ST. lstep. lstep. lstep. lstep. lstep.
    lstep. if_cases K0; zify_cond K0; [exfalso; rewrite ?unsigned_lit in K0 by lia; lia|].
    lstep. lstep. lstep. lstep. lstep.
    (*     (             ,            ): the destination cell (4096 bytes, memcpy's premise) hidden from the call's
       transport (as True /\ _, in Prop: no new universe), which tried it and dropped it after a size cbn over the
       unary 4096 (the call was 2.9 s u) *)
    pose proof (conj I EXT) as EXTh. clear EXT.
    call (rmemcpy_specZ AddrU.d_aef_ext P 4096); [exact SRC | exact LEN | exact (proj2 EXTh) | lia | exact MI | reflexivity | reflexivity | reflexivity | lia | lia | lia |].
    lstep. lstep. lstep. lstep. lstep. release_frame FR ST (bv_unsigned sp). lstep.
    match goal with HA : rw_cells _ ?mm AddrU.d_aef_ext [CB _ src] |- _ =>
      apply (rw_cells_recast psegs _ _ _ [CB 4096 (src ++ skipn 4096 ext)]) in HA;
        [| first [ split; [hnf; rewrite length_app, length_skipn, LEN, LX; reflexivity| exact I]
                 | cbn; rewrite app_length, length_skipn; lia ]
         | first [ change ((src ++ skipn 4096 ext) ++ [] = src ++ []);
                   rewrite (skipn_all2 ext) by (rewrite LX; apply Nat.le_refl); rewrite !app_nil_r; reflexivity
                 | cbn; rewrite skipn_all2 by lia; rewrite !app_nil_r; reflexivity ]
         | first [ reflexivity | cbn; lia ] ]   (*      as above *)
    end.
    unfold aef_extend_post, PAEF_BLOCK, PAEF_EXT, AEF_EXTEND_DEPTH. finish2. all: try eassumption.
Qed.
