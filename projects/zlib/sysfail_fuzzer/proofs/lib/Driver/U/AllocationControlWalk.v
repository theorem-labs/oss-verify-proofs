(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocate AllocationControlWalk to the zlib scripted driver library. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
 
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac ITree Nodes Decode SysStep MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg F_memcpy Startup_B.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation mem := (word -> option byte).

 
 
 

Definition aef_arm_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a0 : word) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsUS)
    /\ munch [(PAEF_BLOCK, PAEF_BLOCK + 12)]%Z m m' /\ wmono psegsUS m m' /\ mem_inv psegsUS m'
    /\ rw_cells psegsUS m' PAEF_BLOCK [C1 (Z_to_bv 8 1)]
    /\ rw_cells psegsUS m' (PAEF_BLOCK + 4) [C4 a0; C4 z64].

Lemma aef_alloc_arm_spec : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (ob : byte) (pad : list byte) (obits on : word),
  rw_cells psegsUS m PAEF_BLOCK [C1 ob; CB 3 pad; C4 obits; C4 on] ->
  mem_inv psegsUS m ->
  evt psegsUS (aef_arm_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 paef_arm_entry) fc None m (seg_rom psegsUS)).
Proof.
  intros until on. intros AC MI.
  unfold paef_arm_entry, PAEF_BLOCK in *.
  pose proof (munch_refl [(AddrUS.d_aef_armed, AddrUS.d_aef_armed + 12)]%Z m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  lstep. lstep. lstep.
  lstep. lstep. lstep.
  lstep.
  match goal with H : rw_cells _ _ AddrUS.d_aef_armed [C1 _; CB 3 _; C4 _; C4 _] |- _ =>
    pose proof (proj1 (rw_cells_app psegsUS _ AddrUS.d_aef_armed [C1 (Z_to_bv 8 1)] [CB 3 pad; C4 a0; C4 z64]) H) as [HA HB];
    pose proof (proj1 (rw_cells_app psegsUS _ _ [CB 3 pad] [C4 a0; C4 z64]) HB) as [_ HC]; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in HC;
    match type of HC with rw_cells _ _ ?A _ => replace A with (AddrUS.d_aef_armed + 4)%Z in HC by reflexivity end
  end.
  unfold aef_arm_post, PAEF_BLOCK. finish2. all: try eassumption.
Qed.

 
 
 

Lemma aef_alloc_count_spec : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (bits : word) (n : Z),
  rw_cells psegsUS m (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 n)] ->
  (0 <= n < 2^31)%Z ->
  evt psegsUS (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 n) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (ret_pc ra) fc None m (seg_rom psegsUS))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 paef_count_entry) fc None m (seg_rom psegsUS)).
Proof.
  intros until n. intros NC Hn.
  unfold paef_count_entry, PAEF_BLOCK in *.
  match type of NC with rw_cells _ _ ?A _ => replace A with AddrUS.d_aef_bits32%Z in NC by reflexivity end.
  lstep. lstep.
  replace (sx32 (Z_to_bv 64 n)) with (Z_to_bv 64 n : word)
    by (unfold sx32; f_equal; rewrite unsigned_lit by lia; symmetry; apply swrap32_small; lia).
  lstep. apply evt_done. rewrite (ret_pc_even' ra) || idtac. reflexivity.
Qed.

 
 
 



Definition AEF_EXTEND_DEPTH : Z := 16.

Definition aef_extend_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (n' : Z) (ext' : list byte) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsUS)
    /\ munch [(bv_unsigned sp - AEF_EXTEND_DEPTH, bv_unsigned sp); (PAEF_EXT, PAEF_EXT + 4096); (PAEF_BLOCK + 16, PAEF_BLOCK + 24)]%Z m m'
    /\ wmono psegsUS m m' /\ mem_inv psegsUS m'
    /\ stk psegsUS m' lo (bv_unsigned sp)
    /\ rw_cells psegsUS m' (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 n')]
    /\ rw_cells psegsUS m' PAEF_EXT [CB 4096 ext'].

 
Lemma aef_alloc_extend_null_spec : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z) (el : word) (ext : list byte),
  stk psegsUS m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - AEF_EXTEND_DEPTH)%Z -> (AddrUS.img_hi <= lo)%Z ->
  rw_cells psegsUS m (PAEF_BLOCK + 16) [C8 el] ->
  rw_cells psegsUS m PAEF_EXT [CB 4096 ext] ->
  mem_inv psegsUS m ->
  a0 = z64 -> a1 = z64 ->
  evt psegsUS (aef_extend_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo 0 ext m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 paef_extend_entry) fc None m (seg_rom psegsUS)).
Proof.
  intros until ext. intros ST LO LOLO EL EXT MI -> ->.
  unfold paef_extend_entry, PAEF_BLOCK, PAEF_EXT, AEF_EXTEND_DEPTH in *.
  match type of EL with rw_cells _ _ ?A _ => replace A with AddrUS.d_aef_ext_len%Z in EL by reflexivity end.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (AddrUS.d_aef_ext, AddrUS.d_aef_ext + 4096); (AddrUS.d_aef_armed + 16, AddrUS.d_aef_armed + 24)]%Z m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  lstep. lstep. lstep. lstep. if_true.
  carve_frame 16%nat ST.
  lstep. lstep. lstep. lstep. lstep.
  match goal with |- context [Z_to_bv 64 (Z.land ?x 0)] => replace (Z.land x 0) with 0%Z by (rewrite Z.land_0_r; reflexivity) end.
  lstep. if_true.
  lstep. lstep.
  lstep. lstep. lstep. release_frame FR ST (bv_unsigned sp). lstep.
  unfold aef_extend_post, PAEF_BLOCK, PAEF_EXT, AEF_EXTEND_DEPTH. finish2. all: try eassumption.
Qed.

 
Lemma aef_alloc_extend_spec : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z) (el : word) (ext src : list byte) (P n : Z),
  let n' := Z.min n 4096 in
  stk psegsUS m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - AEF_EXTEND_DEPTH)%Z -> (AddrUS.img_hi <= lo)%Z ->
  rw_cells psegsUS m (PAEF_BLOCK + 16) [C8 el] ->
  rw_cells psegsUS m PAEF_EXT [CB 4096 ext] ->
  bytes_at psegsUS m P src -> length src = Z.to_nat n' ->
  (P + n' <= PAEF_EXT \/ PAEF_EXT + 4096 <= P)%Z ->
  (P + n' <= bv_unsigned sp - AEF_EXTEND_DEPTH \/ bv_unsigned sp <= P)%Z ->
  mem_inv psegsUS m ->
  a0 = Z_to_bv 64 P -> a1 = Z_to_bv 64 n -> (0 < P)%Z -> (P + n < 2^64)%Z -> (1 <= n)%Z ->
  evt psegsUS (aef_extend_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo n' (src ++ skipn (Z.to_nat n') ext) m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 paef_extend_entry) fc None m (seg_rom psegsUS)).
Proof.
  intros until n. cbv zeta. intros ST LO LOLO EL EXT SRC LEN SEP SEPS MI -> -> P0 PN N1.
  unfold paef_extend_entry, PAEF_BLOCK, PAEF_EXT, AEF_EXTEND_DEPTH in *.
  match type of EL with rw_cells _ _ ?A _ => replace A with AddrUS.d_aef_ext_len%Z in EL by reflexivity end.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
   
  pose proof (rw_cells_bound _ _ _ _ EXT) as BX. change (cells_size [CB 4096 ext]) with 4096%nat in BX.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (AddrUS.d_aef_ext, AddrUS.d_aef_ext + 4096); (AddrUS.d_aef_armed + 16, AddrUS.d_aef_armed + 24)]%Z m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  assert (LX : length ext = 4096%nat) by (pose proof (cells_at_wf _ _ _ _ (proj1 EXT)) as W; cbn in W; tauto).
  pose proof (bytes_at_bound _ _ _ _ SRC) as BS.
  lstep. lstep. lstep.
  replace (P <? 1) with false by (symmetry; apply Z.ltb_ge; lia). cbn [Z.b2z].
  lstep.
  if_cases K; zify_cond K.
  -  
    replace (Z.min n 4096) with n in * by lia.
    

    apply (rw_cells_recast psegsUS _ _ _ [CB (Z.to_nat n) (firstn (Z.to_nat n) ext); CB (4096 - Z.to_nat n) (skipn (Z.to_nat n) ext)]) in EXT;
      [| first [ split; [hnf; rewrite firstn_length_le by lia; reflexivity
                        | split; [hnf; rewrite length_skipn, LX; reflexivity| exact I]]
               | cbn; rewrite firstn_length_le, length_skipn by lia; repeat split; lia ]
       | first [ change (firstn (Z.to_nat n) ext ++ (skipn (Z.to_nat n) ext ++ []) = ext ++ []);
                 rewrite !app_nil_r, firstn_skipn; reflexivity
               | cbn; rewrite !app_nil_r, firstn_skipn; reflexivity ]
       | first [ change (Z.to_nat n + (4096 - Z.to_nat n + 0) = 4096 + 0)%nat; lia | cbn; lia ] ].
    apply (proj1 (rw_cells_app psegsUS _ _ [_] [_])) in EXT. destruct EXT as [EXA EXB]. cbn [cells_size csize Nat.add] in EXB.
    replace (AddrUS.d_aef_ext + Z.of_nat (Z.to_nat n + 0))%Z with (AddrUS.d_aef_ext + n)%Z in EXB by lia.
    carve_frame 16%nat ST. lstep. lstep. lstep. lstep. lstep.
    match goal with |- context [Z_to_bv 64 (Z.land ?x n)] => replace (Z.land x n) with n by (change x with (Z.ones 64); rewrite Z.land_comm, Z.land_ones by lia; rewrite Z.mod_small by lia; reflexivity) end.
    lstep. if_cases K0; zify_cond K0; [exfalso; rewrite ?unsigned_lit in K0 by lia; lia|].
    lstep. lstep. lstep. lstep. lstep.
    call (rmemcpy_specZ AddrUS.d_aef_ext P n); [exact SRC | exact LEN | exact EXA | lia | exact MI | reflexivity | reflexivity | reflexivity | lia | lia | lia |].
     
    lstep. lstep. lstep. lstep. lstep. release_frame FR ST (bv_unsigned sp). lstep.
     
    match goal with HA : rw_cells _ ?mm AddrUS.d_aef_ext [CB _ src], HB : rw_cells _ _ (AddrUS.d_aef_ext + n)%Z [CB _ _] |- _ =>
      replace (AddrUS.d_aef_ext + n)%Z with (AddrUS.d_aef_ext + Z.of_nat (cells_size [CB (Z.to_nat n) src]))%Z in HB by (cbn; lia);
      pose proof (proj2 (rw_cells_app psegsUS _ _ [_] [_]) (conj HA HB)) as EXT'; cbn [app] in EXT';
      apply (rw_cells_recast psegsUS _ _ _ [CB 4096 (src ++ skipn (Z.to_nat n) ext)]) in EXT';
        [| first [ split; [hnf; rewrite length_app, length_skipn; lia| exact I] | cbn; rewrite app_length, length_skipn; lia ]
         | first [ change ((src ++ skipn (Z.to_nat n) ext) ++ [] = src ++ (skipn (Z.to_nat n) ext ++ []));
                   rewrite !app_nil_r; reflexivity
                 | cbn; rewrite !app_nil_r; reflexivity ]
         | first [ change (4096 + 0 = Z.to_nat n + (4096 - Z.to_nat n + 0))%nat; lia | cbn; lia ] ]    
    end.
    unfold aef_extend_post, PAEF_BLOCK, PAEF_EXT, AEF_EXTEND_DEPTH. finish2. all: try eassumption.
  -  
    replace (Z.min n 4096) with 4096%Z in * by lia. change (Z.to_nat 4096) with 4096%nat in *.
    lstep.
    carve_frame 16%nat ST. lstep. lstep. lstep. lstep. lstep.
    lstep. if_cases K0; zify_cond K0; [exfalso; rewrite ?unsigned_lit in K0 by lia; lia|].
    lstep. lstep. lstep. lstep. lstep.
    

    pose proof (conj I EXT) as EXTh. clear EXT.
    call (rmemcpy_specZ AddrUS.d_aef_ext P 4096); [exact SRC | exact LEN | exact (proj2 EXTh) | lia | exact MI | reflexivity | reflexivity | reflexivity | lia | lia | lia |].
    lstep. lstep. lstep. lstep. lstep. release_frame FR ST (bv_unsigned sp). lstep.
    match goal with HA : rw_cells _ ?mm AddrUS.d_aef_ext [CB _ src] |- _ =>
      apply (rw_cells_recast psegsUS _ _ _ [CB 4096 (src ++ skipn 4096 ext)]) in HA;
        [| first [ split; [hnf; rewrite length_app, length_skipn, LEN, LX; reflexivity| exact I]
                 | cbn; rewrite app_length, length_skipn; lia ]
         | first [ change ((src ++ skipn 4096 ext) ++ [] = src ++ []);
                   rewrite (skipn_all2 ext) by (rewrite LX; apply Nat.le_refl); rewrite !app_nil_r; reflexivity
                 | cbn; rewrite skipn_all2 by lia; rewrite !app_nil_r; reflexivity ]
         | first [ reflexivity | cbn; lia ] ]    
    end.
    unfold aef_extend_post, PAEF_BLOCK, PAEF_EXT, AEF_EXTEND_DEPTH. finish2. all: try eassumption.
Qed.
