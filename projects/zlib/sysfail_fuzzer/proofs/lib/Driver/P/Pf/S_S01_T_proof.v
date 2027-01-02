(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface AllocationControlWalk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ExitKitP RMallocE SysZeroP RMalloc_ifaceP RDriver_ctx TrampSysStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DriverD DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame ArmStmtS SSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_tr_T P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_S01_T.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Local Ltac dj := cbn; unfold PAEF_BLOCK, PAEF_EXT, PDSL_STATICS, RERRNO; lia.

 
 
 
Fixpoint wr_rng_b (A : Z) (n : nat) : bool :=
  match n with
  | O => true
  | S n' => match seg_rom psegsS (wa A), wview psegsS (fun _ => None) (wa A) with
            | Some _, Some _ => wr_rng_b (A + 1) n'
            | _, _ => false
            end
  end.

Lemma wr_rng_b_bytes : forall n A, wr_rng_b A n = true ->
  forall i, (i < n)%nat -> seg_rom psegsS (wa (A + Z.of_nat i)) <> None /\ wview psegsS (fun _ => None) (wa (A + Z.of_nat i)) <> None.
Proof.
  induction n as [|n IH]; intros A H i Hi; [lia|].
  cbn [wr_rng_b] in H.
  destruct (seg_rom psegsS (wa A)) as [r|] eqn:Er; [|discriminate].
  destruct (wview psegsS (fun _ => None) (wa A)) as [w|] eqn:Ew; [|discriminate].
  destruct i as [|i].
  - rewrite Z.add_0_r, Er, Ew. split; discriminate.
  - replace (A + Z.of_nat (S i)) with ((A + 1) + Z.of_nat i) by lia. apply IH; [exact H| lia].
Qed.

Lemma wview_any : forall m a, wview psegsS (fun _ => None) a <> None -> wview psegsS m a <> None.
Proof. intros m a H. unfold wview in *. destruct (m a); [discriminate| exact H]. Qed.

Lemma mrd_any : forall m a, seg_rom psegsS a <> None -> mrd psegsS m a <> None.
Proof. intros m a H. unfold mrd. destruct (m a); [discriminate| exact H]. Qed.

Lemma wr_rng_b_cells : forall n A m, wr_rng_b A n = true -> 0 <= A -> A + Z.of_nat n <= 2^64 ->
  exists bs, rw_cells psegsS m A [CB n bs].
Proof.
  intros n A m H HA HB. pose proof (wr_rng_b_bytes n A H) as G.
  set (bs := map (fun i : nat => match mrd psegsS m (wa (A + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end) (seq 0 n)).
  assert (LB : length bs = n) by (unfold bs; rewrite length_map, length_seq; reflexivity).
  exists bs. split; [split|].
  - cbn. split; [exact LB| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. split; [lia|]. split; [rewrite LB; lia|].
    intros i Hi. rewrite LB in Hi. unfold bs. rewrite nth_error_map, nth_error_seq.
    replace (i <? n)%nat with true by (symmetry; apply Nat.ltb_lt; lia). cbn [option_map]. replace (0 + i)%nat with i by lia.
    destruct (mrd psegsS m (wa (A + Z.of_nat i))) eqn:E; [reflexivity|].
    exfalso. exact (mrd_any m _ (proj1 (G i Hi)) E).
  - cbn [cells_size csize]. rewrite Nat.add_0_r. split; [lia|]. split; [lia|].
    intros i Hi. replace i with (Z.of_nat (Z.to_nat i)) by lia.
    apply wview_any. apply (proj2 (G (Z.to_nat i) ltac:(lia))).
Qed.

Lemma wr_rng_b_app : forall n1 n2 A, wr_rng_b A (n1 + n2) = (wr_rng_b A n1 && wr_rng_b (A + Z.of_nat n1) n2)%bool.
Proof.
  induction n1 as [|n1 IH]; intros n2 A.
  - cbn [Nat.add wr_rng_b andb]. rewrite Z.add_0_r. reflexivity.
  - cbn [Nat.add wr_rng_b].
    destruct (seg_rom psegsS (wa A)); destruct (wview psegsS (fun _ => None) (wa A)); try reflexivity.
    rewrite IH. replace (A + 1 + Z.of_nat n1) with (A + Z.of_nat (S n1)) by lia. reflexivity.
Qed.

Lemma wr_io_0 : wr_rng_b (S_SC_IO) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wr_io_1 : wr_rng_b (S_SC_IO + Z.of_nat 8192) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wr_io_2 : wr_rng_b (S_SC_IO + Z.of_nat 8192 + Z.of_nat 8192) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wr_io_3 : wr_rng_b (S_SC_IO + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wr_io_4 : wr_rng_b (S_SC_IO + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192) 1 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wr_io : wr_rng_b S_SC_IO (8192 + (8192 + (8192 + (8192 + 1))))%nat = true.
Proof. rewrite !wr_rng_b_app. rewrite wr_io_0, wr_io_1, wr_io_2, wr_io_3, wr_io_4. reflexivity. Qed.
Lemma wr_file_0 : wr_rng_b (S_SC_FILE) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wr_file_1 : wr_rng_b (S_SC_FILE + Z.of_nat 8192) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wr_file_2 : wr_rng_b (S_SC_FILE + Z.of_nat 8192 + Z.of_nat 8192) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wr_file_3 : wr_rng_b (S_SC_FILE + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wr_file_4 : wr_rng_b (S_SC_FILE + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wr_file_5 : wr_rng_b (S_SC_FILE + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wr_file_6 : wr_rng_b (S_SC_FILE + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wr_file_7 : wr_rng_b (S_SC_FILE + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wr_file : wr_rng_b S_SC_FILE (8192 + (8192 + (8192 + (8192 + (8192 + (8192 + (8192 + 8192)))))))%nat = true.
Proof. rewrite !wr_rng_b_app. rewrite wr_file_0, wr_file_1, wr_file_2, wr_file_3, wr_file_4, wr_file_5, wr_file_6, wr_file_7. reflexivity. Qed.
Lemma wr_astr_0 : wr_rng_b (S_SC_ASTR) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wr_astr_1 : wr_rng_b (S_SC_ASTR + Z.of_nat 8192) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wr_astr_2 : wr_rng_b (S_SC_ASTR + Z.of_nat 8192 + Z.of_nat 8192) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wr_astr_3 : wr_rng_b (S_SC_ASTR + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wr_astr_4 : wr_rng_b (S_SC_ASTR + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192) 7233 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wr_astr : wr_rng_b S_SC_ASTR (8192 + (8192 + (8192 + (8192 + 7233))))%nat = true.
Proof. rewrite !wr_rng_b_app. rewrite wr_astr_0, wr_astr_1, wr_astr_2, wr_astr_3, wr_astr_4. reflexivity. Qed.
Lemma wr_win_0 : wr_rng_b (S_SER_WIN) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wr_win_1 : wr_rng_b (S_SER_WIN + Z.of_nat 8192) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wr_win_2 : wr_rng_b (S_SER_WIN + Z.of_nat 8192 + Z.of_nat 8192) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wr_win_3 : wr_rng_b (S_SER_WIN + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wr_win : wr_rng_b S_SER_WIN (8192 + (8192 + (8192 + 8192)))%nat = true.
Proof. rewrite !wr_rng_b_app. rewrite wr_win_0, wr_win_1, wr_win_2, wr_win_3. reflexivity. Qed.

Lemma sbufs_cellsS_any : forall m, sbufs_cellsS m.
Proof.
  intros m. unfold sbufs_cellsS.
  split; [|split; [|split]].
  - apply (wr_rng_b_cells 32769 S_SC_IO m wr_io); unfold S_SC_IO; vm_compute; discriminate.
  - apply (wr_rng_b_cells 65536 S_SC_FILE m wr_file); unfold S_SC_FILE; vm_compute; discriminate.
  - apply (wr_rng_b_cells 40001 S_SC_ASTR m wr_astr); unfold S_SC_ASTR; vm_compute; discriminate.
  - apply (wr_rng_b_cells 32768 S_SER_WIN m wr_win); unfold S_SER_WIN; vm_compute; discriminate.
Qed.

 
 
 
Lemma land3_mod4S : forall c0, 0 <= c0 < 256 -> Z.land c0 3 = c0 mod 4.
Proof.
  intros c0 H. pose proof (byte_cases (fun c => Z.land c 3 =? c mod 4)%bool ltac:(vm_compute; reflexivity) c0 H) as E.
  apply Z.eqb_eq in E. exact E.
Qed.
Lemma cfg_terse_testbitS : forall c0, 0 <= c0 < 256 -> cfg_terse c0 = zb (Z.testbit c0 2).
Proof.
  intros c0 H. pose proof (byte_cases (fun c => cfg_terse c =? zb (Z.testbit c 2))%bool ltac:(vm_compute; reflexivity) c0 H) as E.
  apply Z.eqb_eq in E. exact E.
Qed.
Lemma cfg_step_max_shiftlS : forall c0, 0 <= c0 < 256 -> cfg_step_max c0 = Z.shiftl 1024 (2 * ((c0 / 8) mod 4)).
Proof.
  intros c0 H. pose proof (byte_cases (fun c => cfg_step_max c =? Z.shiftl 1024 (2 * ((c / 8) mod 4)))%bool ltac:(vm_compute; reflexivity) c0 H) as E.
  apply Z.eqb_eq in E. exact E.
Qed.

Lemma bytes_at_skipnS : forall m A bs k, bytes_at psegsS m A bs -> (k <= length bs)%nat -> bytes_at psegsS m (A + Z.of_nat k) (skipn k bs).
Proof.
  intros m A bs k H Hk. rewrite <- (firstn_skipn k bs) in H. apply (proj1 (bytes_at_app psegsS m A _ _)) in H. destruct H as [_ H].
  rewrite length_firstn, Nat.min_l in H by exact Hk. exact H.
Qed.
Lemma bytes_at_firstnS : forall m A bs n, bytes_at psegsS m A bs -> bytes_at psegsS m A (firstn n bs).
Proof.
  intros m A bs n H. rewrite <- (firstn_skipn n bs) in H. apply (proj1 (bytes_at_app psegsS m A _ _)) in H. destruct H as [H _]. exact H.
Qed.

Lemma to_bytes_firstnS : forall n l, to_bytes (firstn n l) = firstn n (to_bytes l).
Proof. intros. unfold to_bytes. rewrite firstn_map. reflexivity. Qed.
Lemma to_bytes_skipnS : forall n l, to_bytes (skipn n l) = skipn n (to_bytes l).
Proof. intros. unfold to_bytes. rewrite skipn_map. reflexivity. Qed.
Lemma zbytes_to_bytesS : forall l, DrvAgree.zbytes l = to_bytes l.
Proof. reflexivity. Qed.

Lemma sched_ext_firstn_skipnS : forall cfg : list Z, (2 <= length cfg)%nat -> sched_ext cfg = firstn 4096 (skipn 2 cfg).
Proof.
  intros cfg H. destruct cfg as [|a [|b e]]; cbn in H; try lia. unfold sched_ext. rewrite ltakeN_firstn. reflexivity.
Qed.
Lemma sched_ext_shortS : forall cfg : list Z, (length cfg <= 2)%nat -> sched_ext cfg = [].
Proof.
  intros cfg H. destruct cfg as [|a [|b [|c e]]]; cbn in H; try lia; try reflexivity.
Qed.

Lemma firstn_min_lenS : forall {A} (n : nat) (l : list A), firstn n l = firstn (Nat.min n (length l)) l.
Proof.
  intros A n l. destruct (Nat.le_gt_cases n (length l)) as [LE|GT].
  - rewrite Nat.min_l by exact LE. reflexivity.
  - rewrite Nat.min_r by lia. rewrite firstn_all, firstn_all2 by lia; reflexivity.
Qed.



Lemma frag_T_extS_lo : forall (gp t0 t1 t2 s1 a4 a5 a6 a7 s3 s5 s6 s7 s8 s10 s11 t3 t4 t5 t6 y12 : word) (FR : bvmap 5 word) (fc : bv 32)
    (A L PLz lo usp : Z) (config : list Z) (el : word) (ext : list byte) (m1 : word -> option byte),
  L < 3 ->
  0 < A -> A + 2 + L < 2^64 -> 0 <= L -> AddrPS.img_hi <= lo -> lo + 16 <= usp - 1232 -> 0 <= usp - 1232 -> usp < 2^64 ->
  (A + 2 + L <= PAEF_EXT \/ PAEF_EXT + 4096 <= A + 2) -> A + 2 + L <= usp - 1232 - 16 ->
  length config = Z.to_nat L -> length ext = 4096%nat ->
  stk psegsS m1 lo (usp - 1232) -> u8ro psegsS m1 (A + 2) (to_bytes config) -> mem_inv psegsS m1 ->
  rw_cells psegsS m1 (PAEF_BLOCK + 16) [C8 el] -> rw_cells psegsS m1 PAEF_EXT [CB 4096 ext] ->
  evt psegsS (fun ms2 => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m2 : word -> option byte),
      ms2 = MS (mkR (Z_to_bv 64 S_T1_ENTRY) (Z_to_bv 64 (usp - 1232)) gp (Z_to_bv 64 RATP) t0' t1' t2'
                     (Z_to_bv 64 (t0_c0S L (to_bytes config))) s1 a0' a1' a2' a3' a4' a5' a6' a7'
                     (Z_to_bv 64 (Z.shiftr (t0_c0S L (to_bytes config)) 2)) s3 (Z_to_bv 64 L) s5 s6 s7 s8 (Z_to_bv 64 (A + 2)) s10 s11
                     t3' t4' t5' t6')
               FR (Z_to_bv 64 S_T1_ENTRY) fc None m2 (seg_rom psegsS)
      /\ munch [(usp - 1232 - AEF_EXTEND_DEPTH, usp - 1232); (PAEF_EXT, PAEF_EXT + 4096); (PAEF_BLOCK + 16, PAEF_BLOCK + 24)] m1 m2
      /\ wmono psegsS m1 m2 /\ mem_inv psegsS m2 /\ stk psegsS m2 lo (usp - 1232)
      /\ rw_cells psegsS m2 (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 (zlength (sched_ext config)))]
      /\ (exists rest, length rest = (4096 - length (sched_ext config))%nat /\ rw_cells psegsS m2 PAEF_EXT [CB 4096 (map (Z_to_bv 8) (sched_ext config) ++ rest)]))
    (MS (mkR (Z_to_bv 64 S_T1_ENTRY) (Z_to_bv 64 (usp - 1232)) gp (Z_to_bv 64 RATP) t0 t1 t2
             (Z_to_bv 64 (t0_c0S L (to_bytes config))) s1
             (Z_to_bv 64 (if L <? 3 then 0 else A + 2 + 2)) (Z_to_bv 64 (if L <? 3 then 0 else L - 2)) y12 (Z_to_bv 64 PLz) a4 a5 a6 a7
             (Z_to_bv 64 (Z.shiftr (t0_c0S L (to_bytes config)) 2)) s3 (Z_to_bv 64 L) s5 s6 s7 s8 (Z_to_bv 64 (A + 2)) s10 s11 t3 t4 t5 t6)
        FR (Z_to_bv 64 S_AEF_EXTEND) fc None m1 (seg_rom psegsS)).
Proof.
  intros until m1. intros LT3 A0 AL2 L0 IL LO16 U0 U64 SEPX SEPS CLEN LEXT ST1 PB1 MI1 AEFc1 AEFd1.
  unfold S_T1_ENTRY, S_AEF_EXTEND. rewrite (proj2 (Z.ltb_lt L 3) LT3).
  eapply evt_mono; [eapply (aef_alloc_extend_null_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc m1 lo el ext);
      rewrite ?unsigned_lit by lia; [exact ST1| unfold AEF_EXTEND_DEPTH; lia| lia| exact AEFc1| exact AEFd1| exact MI1| reflexivity| reflexivity]|].
    cbv beta. intros ms2 PO. unfold aef_extend_post in PO. rewrite ?unsigned_lit in PO by lia.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m2 & -> & MU2 & WM2 & MI2 & ST2 & LC2 & EX2).
    rewrite (ret_pc_even (addr! (AddrPS.f_target_run + 0xa0))) by lia.
    exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, m2. split; [reflexivity|]. split; [exact MU2|]. split; [exact WM2|]. split; [exact MI2|].
    split; [exact ST2|]. rewrite sched_ext_shortS by (rewrite CLEN; lia). cbn [zlength length map app Z.of_nat]. split; [exact LC2|].
    exists ext. split; [rewrite LEXT; reflexivity| exact EX2].
Qed.

Lemma frag_T_extS_hi : forall (gp t0 t1 t2 s1 a4 a5 a6 a7 s3 s5 s6 s7 s8 s10 s11 t3 t4 t5 t6 y12 : word) (FR : bvmap 5 word) (fc : bv 32)
    (A L PLz lo usp : Z) (config : list Z) (el : word) (ext : list byte) (m1 : word -> option byte),
  3 <= L ->
  0 < A -> A + 2 + L < 2^64 -> 0 <= L -> AddrPS.img_hi <= lo -> lo + 16 <= usp - 1232 -> 0 <= usp - 1232 -> usp < 2^64 ->
  (A + 2 + L <= PAEF_EXT \/ PAEF_EXT + 4096 <= A + 2) -> A + 2 + L <= usp - 1232 - 16 ->
  length config = Z.to_nat L -> length ext = 4096%nat ->
  stk psegsS m1 lo (usp - 1232) -> u8ro psegsS m1 (A + 2) (to_bytes config) -> mem_inv psegsS m1 ->
  rw_cells psegsS m1 (PAEF_BLOCK + 16) [C8 el] -> rw_cells psegsS m1 PAEF_EXT [CB 4096 ext] ->
  evt psegsS (fun ms2 => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m2 : word -> option byte),
      ms2 = MS (mkR (Z_to_bv 64 S_T1_ENTRY) (Z_to_bv 64 (usp - 1232)) gp (Z_to_bv 64 RATP) t0' t1' t2'
                     (Z_to_bv 64 (t0_c0S L (to_bytes config))) s1 a0' a1' a2' a3' a4' a5' a6' a7'
                     (Z_to_bv 64 (Z.shiftr (t0_c0S L (to_bytes config)) 2)) s3 (Z_to_bv 64 L) s5 s6 s7 s8 (Z_to_bv 64 (A + 2)) s10 s11
                     t3' t4' t5' t6')
               FR (Z_to_bv 64 S_T1_ENTRY) fc None m2 (seg_rom psegsS)
      /\ munch [(usp - 1232 - AEF_EXTEND_DEPTH, usp - 1232); (PAEF_EXT, PAEF_EXT + 4096); (PAEF_BLOCK + 16, PAEF_BLOCK + 24)] m1 m2
      /\ wmono psegsS m1 m2 /\ mem_inv psegsS m2 /\ stk psegsS m2 lo (usp - 1232)
      /\ rw_cells psegsS m2 (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 (zlength (sched_ext config)))]
      /\ (exists rest, length rest = (4096 - length (sched_ext config))%nat /\ rw_cells psegsS m2 PAEF_EXT [CB 4096 (map (Z_to_bv 8) (sched_ext config) ++ rest)]))
    (MS (mkR (Z_to_bv 64 S_T1_ENTRY) (Z_to_bv 64 (usp - 1232)) gp (Z_to_bv 64 RATP) t0 t1 t2
             (Z_to_bv 64 (t0_c0S L (to_bytes config))) s1
             (Z_to_bv 64 (if L <? 3 then 0 else A + 2 + 2)) (Z_to_bv 64 (if L <? 3 then 0 else L - 2)) y12 (Z_to_bv 64 PLz) a4 a5 a6 a7
             (Z_to_bv 64 (Z.shiftr (t0_c0S L (to_bytes config)) 2)) s3 (Z_to_bv 64 L) s5 s6 s7 s8 (Z_to_bv 64 (A + 2)) s10 s11 t3 t4 t5 t6)
        FR (Z_to_bv 64 S_AEF_EXTEND) fc None m1 (seg_rom psegsS)).
Proof.
  intros until m1. intros GE3 A0 AL2 L0 IL LO16 U0 U64 SEPX SEPS CLEN LEXT ST1 PB1 MI1 AEFc1 AEFd1.
  unfold S_T1_ENTRY, S_AEF_EXTEND. rewrite (proj2 (Z.ltb_ge L 3) GE3).
  assert (SRC : bytes_at psegsS m1 (A + 2 + 2) (firstn (Z.to_nat (Z.min (L - 2) 4096)) (to_bytes (skipn 2 config)))).
    { apply bytes_at_firstnS. rewrite to_bytes_skipnS. replace (A + 2 + 2) with (A + 2 + Z.of_nat 2) by lia.
      apply bytes_at_skipnS; [| rewrite to_bytes_length, CLEN; lia]. unfold u8ro in PB1. exact PB1. }
    eapply evt_mono; [eapply (aef_alloc_extend_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc m1 lo el ext _ (A + 2 + 2) (L - 2));
      rewrite ?unsigned_lit by lia; [exact ST1| unfold AEF_EXTEND_DEPTH; lia| lia| exact AEFc1| exact AEFd1| exact SRC
      | rewrite length_firstn, to_bytes_length, length_skipn, CLEN; lia| lia| left; unfold AEF_EXTEND_DEPTH; lia| exact MI1| reflexivity| reflexivity| lia| lia| lia]|].
    cbv beta. intros ms2 PO. unfold aef_extend_post in PO. rewrite ?unsigned_lit in PO by lia.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m2 & -> & MU2 & WM2 & MI2 & ST2 & LC2 & EX2).
    rewrite (ret_pc_even (addr! (AddrPS.f_target_run + 0xa0))) by lia.
    exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, m2. split; [reflexivity|]. split; [exact MU2|]. split; [exact WM2|]. split; [exact MI2|].
    split; [exact ST2|].
    assert (ES : sched_ext config = firstn 4096 (skipn 2 config)) by (apply sched_ext_firstn_skipnS; rewrite CLEN; lia).
    assert (EL : zlength (sched_ext config) = Z.min (L - 2) 4096) by (rewrite ES; unfold zlength; rewrite length_firstn, length_skipn, CLEN; lia).
    rewrite EL. split; [exact LC2|].
    exists (skipn (Z.to_nat (Z.min (L - 2) 4096)) ext). split; [rewrite length_skipn, LEXT; unfold zlength in EL; lia|].
    rewrite ES.
    replace (map (Z_to_bv 8) (firstn 4096 (skipn 2 config))) with (firstn (Z.to_nat (Z.min (L - 2) 4096)) (to_bytes (skipn 2 config))); [exact EX2|].
    unfold to_bytes. rewrite <- firstn_map. rewrite (firstn_min_lenS 4096%nat). f_equal. rewrite length_map, length_skipn, CLEN. lia.
Qed.

Lemma frag_T_extS : forall (gp t0 t1 t2 s1 a4 a5 a6 a7 s3 s5 s6 s7 s8 s10 s11 t3 t4 t5 t6 y12 : word) (FR : bvmap 5 word) (fc : bv 32)
    (A L PLz lo usp : Z) (config : list Z) (el : word) (ext : list byte) (m1 : word -> option byte),
  0 < A -> A + 2 + L < 2^64 -> 0 <= L -> AddrPS.img_hi <= lo -> lo + 16 <= usp - 1232 -> 0 <= usp - 1232 -> usp < 2^64 ->
  (A + 2 + L <= PAEF_EXT \/ PAEF_EXT + 4096 <= A + 2) -> A + 2 + L <= usp - 1232 - 16 ->
  length config = Z.to_nat L -> length ext = 4096%nat ->
  stk psegsS m1 lo (usp - 1232) -> u8ro psegsS m1 (A + 2) (to_bytes config) -> mem_inv psegsS m1 ->
  rw_cells psegsS m1 (PAEF_BLOCK + 16) [C8 el] -> rw_cells psegsS m1 PAEF_EXT [CB 4096 ext] ->
  evt psegsS (fun ms2 => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m2 : word -> option byte),
      ms2 = MS (mkR (Z_to_bv 64 S_T1_ENTRY) (Z_to_bv 64 (usp - 1232)) gp (Z_to_bv 64 RATP) t0' t1' t2'
                     (Z_to_bv 64 (t0_c0S L (to_bytes config))) s1 a0' a1' a2' a3' a4' a5' a6' a7'
                     (Z_to_bv 64 (Z.shiftr (t0_c0S L (to_bytes config)) 2)) s3 (Z_to_bv 64 L) s5 s6 s7 s8 (Z_to_bv 64 (A + 2)) s10 s11
                     t3' t4' t5' t6')
               FR (Z_to_bv 64 S_T1_ENTRY) fc None m2 (seg_rom psegsS)
      /\ munch [(usp - 1232 - AEF_EXTEND_DEPTH, usp - 1232); (PAEF_EXT, PAEF_EXT + 4096); (PAEF_BLOCK + 16, PAEF_BLOCK + 24)] m1 m2
      /\ wmono psegsS m1 m2 /\ mem_inv psegsS m2 /\ stk psegsS m2 lo (usp - 1232)
      /\ rw_cells psegsS m2 (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 (zlength (sched_ext config)))]
      /\ (exists rest, length rest = (4096 - length (sched_ext config))%nat /\ rw_cells psegsS m2 PAEF_EXT [CB 4096 (map (Z_to_bv 8) (sched_ext config) ++ rest)]))
    (MS (mkR (Z_to_bv 64 S_T1_ENTRY) (Z_to_bv 64 (usp - 1232)) gp (Z_to_bv 64 RATP) t0 t1 t2
             (Z_to_bv 64 (t0_c0S L (to_bytes config))) s1
             (Z_to_bv 64 (if L <? 3 then 0 else A + 2 + 2)) (Z_to_bv 64 (if L <? 3 then 0 else L - 2)) y12 (Z_to_bv 64 PLz) a4 a5 a6 a7
             (Z_to_bv 64 (Z.shiftr (t0_c0S L (to_bytes config)) 2)) s3 (Z_to_bv 64 L) s5 s6 s7 s8 (Z_to_bv 64 (A + 2)) s10 s11 t3 t4 t5 t6)
        FR (Z_to_bv 64 S_AEF_EXTEND) fc None m1 (seg_rom psegsS)).
Proof.
  intros until m1. destruct (Z_lt_ge_dec L 3) as [LT3|GE3];
    [apply frag_T_extS_lo; exact LT3| apply frag_T_extS_hi; lia].
Qed.

Section FrTS.
  Context {rc : runConstT}.
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.

  

  Lemma frag_T_tailS :
    forall (ra : word)
      (sp : word)
      (gp : word)
      (s0 : word)
      (s1 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (m : mem)
      (st : PState)
      (LB : list block)
      (p : bptr)
      (A : Z)
      (cap : Z)
      (L : Z)
      (content : list Z)
      (AB : Z)
      (lo : Z)
      (errv : word)
      (bitmap : Z)
      (HP : RHEAP st LB m)
      (INB : In (p, A, cap) LB)
      (FBC : Forall (fun c : Z => 0 <= c < 256) content)
      (LC : zlength content <= cap)
      (CAP : cap <= 2 ^ 26)
      (L0 : 0 <= L)
      (L6 : 6 + L <= zlength content)
      (EBM : bitmap = hdr_bitmap L content)
      (AEFa : rw_cells psegsS m PAEF_BLOCK [C1 (Z_to_bv 8 1)])
      (AEFb : rw_cells psegsS m (PAEF_BLOCK + 4) [C4 (Z_to_bv 64 bitmap); C4 Startup_kit.z64])
      (p1 : list byte)
      (p2 : list byte)
      (LP1 : length p1 = 3%nat)
      (LP2 : length p2 = 3%nat)
      (HC : harness_cells m)
      (SYZ : SysZeroP.SYSZ m)
      (AUX : rauxv_ok m AB)
      (usp : Z)
      (Eusp : usp = bv_unsigned sp)
      (SAB : usp <= AB)
      (AB47 : AB <= 2 ^ 47)
      (CE : ATOP <= lo)
      (LO : lo <= usp - (1232 + 336 + 65536))
      (ERR : rw_cells psegsS m RERRNO [C4 errv])
      (UR : ~ RMallocE.rbrk_untried st)
      (FRM : frm0 fc)
      (SO : stdout_file m (ps_so st))
      (SP16 : usp mod 16 = 0)
      (AL : 140735332483072 <= ATOP)
      (R1 : 0 < A)
      (R2 : A mod 16 = 0)
      (R3 : 0 <= cap)
      (R4 : A + cap <= ATOP)
      (R5 : A + cap <= 65536 \/ AddrPS.img_hi <= A)
      (config : list Z)
      (Econfig : config = hdr_config L content)
      (payload : list Z)
      (Epayload : payload = hdr_payload L content)
      (c0 : Z)
      (Ec0 : c0 = nth 0 config 0)
      (SPR : 0 <= usp < 2 ^ 64)
      (LEN : length (DrvAgree.zbytes content) = length content)
      (CLEN : length config = Z.to_nat L)
      (PLEN : zlength payload = zlength content - 6 - L)
      (FBCF : Forall (fun b : Z => 0 <= b < 256) config)
      (FBP : Forall (fun b : Z => 0 <= b < 256) payload)
      (C0R : 0 <= c0 < 256)
      (CFGB : bytes_at psegsS m (A + 2) (to_bytes config))
      (PAYB : bytes_at psegsS m (A + 6 + L) (to_bytes payload))
      (m1 : mem)
      (scr : list byte)
      (zs : list Z)
      (line : list byte)
      (vjunk : list byte)
      (ZL : length zs = 21%nat)
      (SC : rw_cells psegsS m1 (usp - 1232) [CB 72 scr])
      (LN : rw_cells psegsS m1 (usp - 1232 + 240) [CB 240 line])
      (VJ : rw_cells psegsS m1 (usp - 1232 + 480) [CB 648 vjunk])
      (SV : rw_cells psegsS m1 (usp - 1232 + 1128) (saves_cells s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
      (MU1 : munch [(usp - 1232, usp)] m m1)
      (WM1 : wmono psegsS m m1)
      (T1f : forall (A1 : Z) (cs : list cell), rw_cells psegsS m A1 cs -> A1 + Z.of_nat (cells_size cs) <= usp - 1232 \/ usp <= A1 -> rw_cells psegsS m1 A1 cs)
      (u3 : word)
      (u4 : word)
      (u5 : word)
      (u6 : word)
      (m2 : mem)
      (MU2 : munch [(usp - 1232 - 16, usp - 1232); (PAEF_EXT, PAEF_EXT + 4096); (PAEF_BLOCK + 16, PAEF_BLOCK + 24)] m1 m2)
      (WM2 : wmono psegsS m1 m2)
      (ST2 : stk psegsS m2 lo (usp - 1232))
      (LC2 : rw_cells psegsS m2 (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 (zlength (sched_ext config)))])
      (rest : list byte)
      (LR2 : length rest = (4096 - length (sched_ext config))%nat)
      (EX2 : rw_cells psegsS m2 PAEF_EXT [CB 4096 (map (Z_to_bv 8) (sched_ext config) ++ rest)])
      (T2f : forall (A1 : Z) (cs : list cell), rw_cells psegsS m1 A1 cs -> disjoint_from [(usp - 1232 - 16, usp - 1232); (PAEF_EXT, PAEF_EXT + 4096); (PAEF_BLOCK + 16, PAEF_BLOCK + 24)] A1 (Z.of_nat (cells_size cs)) -> rw_cells psegsS m2 A1 cs)
      (EC0 : t0_c0S L (to_bytes config) = c0)
      (ESEED : t0_seedS L (to_bytes config) = seed_ofS (nth 1 config 0))
      (m3 : mem)
      (y5 : word)
      (y6 : word)
      (y7 : word)
      (y11 : word)
      (y12' : word)
      (y13' : word)
      (y14 : word)
      (y15 : word)
      (y16 : word)
      (y17 : word)
      (BD3 : rw_cells psegsS m3 (usp - 1232 + 72) (const_cellsS (t1_kS c0 (A + 2) L (t0_bandS zs (A + 6 + L) (zlength content - 6 - L) (t0_seedS L (to_bytes config)))) 0 (nth 18 (t0_bandS zs (A + 6 + L) (zlength content - 6 - L) (t0_seedS L (to_bytes config))) 0)))
      (STC3 : rw_cells psegsS m3 PDSL_STATICS (statics_cells (if 1 =? 0 then 1 else 0) (if 1 =? 0 then 0 else 1) p1 p2 0 0 0 0 (repeat (Z_to_bv 8 0) 48)))
      (UP3 : stdout_ptr_cells m3)
      (MU3 : munch [(usp - 1232 + 72, usp - 1232 + 240); (PDSL_STATICS, PDSL_STATICS + 8)] m2 m3)
      (WM3 : wmono psegsS m2 m3)
      (MI3 : mem_inv psegsS m3),
    exists (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (s : pslotsS), MS (mkR (Z_to_bv 64 S_T1_ENTRY) (Z_to_bv 64 (usp - 1232)) gp (Z_to_bv 64 RATP) y5 y6 y7 (Z_to_bv 64 16400) (Z_to_bv 64 PDSL_STATICS) Startup_kit.z64 y11 y12' y13' y14 y15 y16 y17 (Z_to_bv 64 (usp - 1232 + 1056)) (Z_to_bv 64 1) (Z_to_bv 64 L) (Z_to_bv 64 16) (Z_to_bv 64 S_FNV_PRIME) (Z_to_bv 64 255) (Z_to_bv 64 S_FNV_BASIS) (Z_to_bv 64 (A + 2)) s10 (Z_to_bv 64 (usp - 1232 + 672)) u3 u4 u5 u6) FR (Z_to_bv 64 S_REPEAT_HEAD) fc None m3 (seg_rom psegsS) = MS (hregsS {| ac_sp := usp - 1232; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_pay := A + 6 + L; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_k := t_sconst A L content config |} 0 x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31) FR' (Z_to_bv 64 S_REPEAT_HEAD) fc' None m' (seg_rom psegsS) /\ frm0 fc' /\ RepHeadPS {| ac_sp := usp - 1232; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_pay := A + 6 + L; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_k := t_sconst A L content config |} (init_dstate (zlib_targetS_e raw_malloc ps_so set_so_ps zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (bv_unsigned errv)) bitmap config payload) st m' /\ sprivS {| ac_sp := usp - 1232; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_pay := A + 6 + L; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_k := t_sconst A L content config |} s {| sv27 := s11; sv26 := s10; sv25 := s9; sv24 := s8; sv23 := s7; sv22 := s6; sv21 := s5; sv20 := s4; sv19 := s3; sv18 := s2; sv9 := s1; sv8 := s0; sv1 := ra |} m' /\ slots_invS {| ac_sp := usp - 1232; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_pay := A + 6 + L; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_k := t_sconst A L content config |} {| k_prog := payload; k_cfg := config; k_repeats := 1 + c0 mod 4; k_terse := Z.testbit c0 2; k_step_max := Z.shiftl 1024 (2 * ((c0 / 8) mod 4)) |} s /\ flags_slotsS s false /\ spctx_okS {| ac_sp := usp - 1232; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_pay := A + 6 + L; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_k := t_sconst A L content config |} {| k_prog := payload; k_cfg := config; k_repeats := 1 + c0 mod 4; k_terse := Z.testbit c0 2; k_step_max := Z.shiftl 1024 (2 * ((c0 / 8) mod 4)) |} /\ presS {| ac_sp := usp - 1232; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_pay := A + 6 + L; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_k := t_sconst A L content config |} (winSpS {| ac_sp := usp - 1232; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_pay := A + 6 + L; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_k := t_sconst A L content config |}) m m'.
  Proof using.
    intros ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m st LB p A cap L content AB lo errv bitmap HP INB FBC LC CAP L0 L6 EBM AEFa AEFb p1 p2 LP1 LP2 HC SYZ AUX usp Eusp SAB AB47 CE LO ERR UR FRM SO SP16 AL R1 R2 R3 R4 R5 config Econfig payload Epayload c0 Ec0 SPR LEN CLEN PLEN FBCF FBP C0R CFGB PAYB m1 scr zs line vjunk ZL SC LN VJ SV MU1 WM1 T1f u3 u4 u5 u6 m2 MU2 WM2 ST2 LC2 rest LR2 EX2 T2f EC0 ESEED m3 y5 y6 y7 y11 y12' y13' y14 y15 y16 y17 BD3 STC3 UP3 MU3 WM3 MI3.
    subst c0 payload config usp. set (usp := bv_unsigned sp) in *. set (config := hdr_config L content) in *.
    set (payload := hdr_payload L content) in *. set (c0 := nth 0 config 0) in *.
    assert (T3f : forall A1 cs, rw_cells psegsS m2 A1 cs -> disjoint_from [(usp - 1232 + 72, usp - 1232 + 240); (PDSL_STATICS, PDSL_STATICS + 8)] A1 (Z.of_nat (cells_size cs)) ->
              rw_cells psegsS m3 A1 cs).
    { intros A1 cs H D. eapply rw_cells_transport; [exact H| exact MU3| exact WM3| exact D]. }
     
    assert (HP1 : RHEAP st LB m1).
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU1| exact WM1|]. constructor; [left; cbn; lia| constructor]. }
    assert (HP2 : RHEAP st LB m2).
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP1| exact MU2| exact WM2|]. unfold rclient_write_ok, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP, PAEF_EXT, PAEF_BLOCK.
      constructor; [left; cbn; lia|]. constructor; [right; left; cbn; lia|]. constructor; [right; left; cbn; lia| constructor]. }
    assert (HP3 : RHEAP st LB m3).
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP2| exact MU3| exact WM3|]. unfold rclient_write_ok, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP, PDSL_STATICS.
      constructor; [left; cbn; lia|]. constructor; [right; left; cbn; lia| constructor]. }
     
    assert (EK : t1_kS c0 (A + 2) L (t0_bandS zs (A + 6 + L) (zlength content - 6 - L) (t0_seedS L (to_bytes config))) = t_sconst A L content config).
    { unfold t1_kS, t0_bandS, t_sconst. cbn [nth]. rewrite ESEED. reflexivity. }
    rewrite EK in BD3.
    unfold hregsS, slregs, wz. cbn [ac_sp ac_gp ac_cfg ac_pay ac_lo ac_ab ac_buf ac_lb ac_k]. rewrite (MState.Z_to_bv_bv_unsigned gp).
    eexists (Z_to_bv 64 S_T1_ENTRY), y5, y6, y7, y11, y12', y13', y14, y15, y16, y17, s10, u3, u4, u5, u6, FR, fc, m3,
            (PSLS 0 (nth 18 (t0_bandS zs (A + 6 + L) (zlength content - 6 - L) (t0_seedS L (to_bytes config))) 0)).
    split; [reflexivity|]. split; [exact FRM|].
    split.
    {  
      split; [| split; [| split]].
      - exists [CB 648 vjunk]. split; [| reflexivity].
        apply (T3f _ _ ltac:(apply (T2f _ _ VJ); cbn; unfold PAEF_EXT, PAEF_BLOCK; lia)). cbn. unfold PDSL_STATICS. lia.
      - exists 0, 1, p1, p2. cbn [Z.eqb] in STC3. repeat (split; [first [lia| assumption]|]). unfold PDSL_STATICS. exact STC3.
      - exact HP3.
      - cbn [d_sched32 d_alloc_n d_cfg d_prog d_t init_dstate fresh_dstate dtD_limits dtD_init zlib_targetS_e zt_init_e zt_errno zt_sys].
        unfold aef_cells, PAEF_BLOCK, PAEF_EXT, RERRNO, RATP.
        split. { split; [apply (T3f _ _ ltac:(apply (T2f _ _ ltac:(apply (T1f _ _ AEFa); dj)); dj)); dj|].
                 split; [apply (T3f _ _ ltac:(apply (T2f _ _ ltac:(apply (T1f _ _ AEFb); dj)); dj)); dj|].
                 split; [apply (T3f _ _ LC2); dj|].
                 exists rest. split; [exact LR2|]. apply (T3f _ _ EX2);
                   lazymatch goal with |- context [Z.of_nat (cells_size ?cs)] =>
                     let s := eval lazy in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with s end;
                   dj. }
        split. { eapply RDriver_ctx.stdout_file_munch; [| exact WM3| | ].
                 3: { eapply RDriver_ctx.stdout_file_munch; [| exact WM2| |].
                      3: { eapply RDriver_ctx.stdout_file_munch; [exact MU1| exact WM1| | exact SO]. intros a Ha. unfold RDriver_ctx.stdout_addr in Ha. cbn. lia. }
                      - exact MU2.
                      - intros a Ha. unfold RDriver_ctx.stdout_addr in Ha. cbn. unfold PAEF_EXT, PAEF_BLOCK. lia. }
                 - exact MU3.
                 - intros a Ha. unfold RDriver_ctx.stdout_addr in Ha. cbn. unfold PDSL_STATICS. lia. }
        assert (TB : forall A1 bs, bytes_at psegsS m A1 bs -> A <= A1 -> A1 + Z.of_nat (length bs) <= A + cap -> bytes_at psegsS m3 A1 bs).
        { intros A1 bs H B1 B2. eapply bytes_at_transport; [| exact MU3| cbn; unfold PDSL_STATICS; lia]. eapply bytes_at_transport; [| exact MU2| cbn; unfold PAEF_EXT, PAEF_BLOCK; lia].
          eapply bytes_at_transport; [exact H| exact MU1| cbn; lia]. }
        split; [apply (TB _ _ PAYB); [lia| rewrite to_bytes_length; unfold zlength in *; lia]|].
        split; [apply (TB _ _ CFGB); [lia| rewrite to_bytes_length, CLEN; unfold zlength in *; lia]|].
        cbn [ac_buf ac_cfg ac_pay ac_sp ac_lo ac_ab ac_lb blk_addr blk_size fst snd]. split; [lia|]. split; [unfold zlength; rewrite CLEN; lia|]. split; [rewrite PLEN; unfold zlength in *; lia|].
        split; [rewrite (MState.Z_to_bv_bv_unsigned errv); apply (T3f _ _ ltac:(apply (T2f _ _ ltac:(apply (T1f _ _ ERR); dj)); dj)); dj|].
        split; [exact UP3|].
        split. { unfold prelro_cells0, harness_cells, PRELRO_LO, PRELRO_HI in *. intros a Ha. rewrite <- (HC a Ha).
                 transitivity (m2 (wz a)); [apply MU3| transitivity (m1 (wz a)); [apply MU2| apply MU1]]; unfold wz; rewrite unsigned_lit by lia; cbn;
                 unfold PDSL_STATICS, PAEF_EXT, PAEF_BLOCK; lia. }
        split. { unfold TrampSysStmtS.sys_cells. eapply SysZeroP.SYSZ_munch; [exact MU3| exact WM3| |].
                 2: { eapply SysZeroP.SYSZ_munch; [exact MU2| exact WM2| |].
                      2: { eapply SysZeroP.SYSZ_munch; [exact MU1| exact WM1| | exact SYZ]. intros a Ha.
                           unfold SysZeroP.sysz_addr, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in Ha. cbn in Ha |- *. lia. }
                      intros a Ha. unfold SysZeroP.sysz_addr, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in Ha. cbn in Ha |- *.
                      unfold PAEF_EXT, PAEF_BLOCK. lia. }
                 intros a Ha. unfold SysZeroP.sysz_addr, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in Ha. cbn in Ha |- *.
                 unfold PDSL_STATICS. lia. }
        split; [apply sbufs_cellsS_any|].
        split; [unfold RMallocE.rbrk_untried in UR; exact UR|].
        split; [exact MI3|]. split; [eapply stk_transport_disjoint; [exact ST2| exact MU3| exact WM3| cbn; unfold PDSL_STATICS; lia]|].
        eapply rauxv_ok_frame; [| exact MU3| exact WM3| unfold RAUXV_CELL; constructor; [cbn; lia| constructor; [cbn; unfold PDSL_STATICS; lia| constructor]]].
        eapply rauxv_ok_frame; [| exact MU2| exact WM2| unfold RAUXV_CELL; constructor; [cbn; lia| constructor; [cbn; unfold PAEF_EXT; lia| constructor; [cbn; unfold PAEF_BLOCK; lia| constructor]]]].
        eapply rauxv_ok_frame; [exact AUX| exact MU1| exact WM1| unfold RAUXV_CELL; constructor; [cbn; lia| constructor]]. }
    split.
    {  
      split; [| split; [| split]].
      - exists scr. apply (T3f _ _ ltac:(apply (T2f _ _ SC); cbn; unfold PAEF_EXT, PAEF_BLOCK; lia)). cbn. unfold PDSL_STATICS. lia.
      - unfold SCONSTS, S_BAND_OFF. cbn [ps_af ps_rep]. exact BD3.
      - exists line. apply (T3f _ _ ltac:(apply (T2f _ _ LN); cbn; unfold PAEF_EXT, PAEF_BLOCK; lia)). cbn. unfold PDSL_STATICS. lia.
      - unfold sv_cellsS, S_SAVES_OFF. cbn [sv27 sv26 sv25 sv24 sv23 sv22 sv21 sv20 sv19 sv18 sv9 sv8 sv1].
        apply (T3f _ _ ltac:(apply (T2f _ _ SV); cbn; unfold PAEF_EXT, PAEF_BLOCK; lia)). cbn. unfold PDSL_STATICS. lia. }
    split.
    {  
      unfold slots_invS, t_sconst. cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed ac_k ac_cfg ac_pay k_prog k_cfg k_repeats k_terse k_step_max]. fold c0.
      split; [exact C0R|]. split; [reflexivity|]. split; [reflexivity|]. split; [symmetry; exact PLEN|]. split; [unfold zlength; rewrite CLEN; lia|].
      split. { unfold cfg_repeats. rewrite land3_mod4S by exact C0R. lia. }
      split; [apply cfg_terse_testbitS; exact C0R|]. split; [apply cfg_step_max_shiftlS; exact C0R| reflexivity]. }
    split; [reflexivity|].
    split.
    {  
      unfold spctx_okS, sactx_ok. cbn [ac_sp ac_lo ac_ab ac_buf ac_lb ac_cfg ac_pay ac_k pk_cfg t_sconst blk_addr blk_size fst snd k_prog k_cfg k_repeats k_terse k_step_max].
      unfold S_TR_FRAME, S_DS_FRAME, ARM_STACK_S.
      split. { split; [clear - SP16; Z.div_mod_to_equations; lia|]. split; [exact CE|]. split; [lia|]. split; [lia|]. split; [exact AB47| split; [exact INB| reflexivity]]. }
      split; [lia|]. split; [unfold zlength; rewrite CLEN; lia|]. split; [rewrite PLEN; unfold zlength in *; lia|]. split; [exact CAP|].
      split; [exact FBP|]. split; [exact FBCF|]. split; [pose proof (Z.mod_pos_bound c0 4 ltac:(lia)); lia|].
      rewrite <- cfg_step_max_shiftlS by exact C0R. pose proof (cfg_scale2_cases c0 C0R) as CC. unfold cfg_step_max.
      destruct CC as [E|[E|[E|E]]]; rewrite E; [left| right; left| right; right; left| right; right; right]; reflexivity. }
     
    eapply (presS_of_munch2 _ st [] m m3
              [(usp - 1232, usp); (usp - 1232 - 16, usp - 1232); (PAEF_EXT, PAEF_EXT + 4096); (PAEF_BLOCK + 16, PAEF_BLOCK + 24);
               (usp - 1232 + 72, usp - 1232 + 240); (PDSL_STATICS, PDSL_STATICS + 8)]);
      cbn [ac_lb ac_lo ac_sp]; [rewrite app_nil_r; exact HP| exact CE| lia| | eapply wmono_trans; [exact WM1| eapply wmono_trans; [exact WM2| exact WM3]]|].
    - eapply munch_trans; [eapply munch_weaken; [| exact MU1]|]; [unfold sub_fp; cbn [outside]; intros; lia|].
      eapply munch_trans; [eapply munch_weaken; [| exact MU2]| eapply munch_weaken; [| exact MU3]]; unfold sub_fp, PDSL_STATICS; cbn [outside]; intros; lia.
    - unfold PLIB_W_LO, PLIB_W_HI, PAEF_EXT, PAEF_BLOCK, PDSL_STATICS, S_TR_FRAME.
      constructor; [left; cbn; lia|]. constructor; [left; cbn; lia|]. constructor; [right; cbn; lia|]. constructor; [right; cbn; lia|].
      constructor; [left; cbn; lia|]. constructor; [right; cbn; lia| constructor].
  Qed.

  Lemma frag_T_proofS : frag_T_stmtS zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd.
  Proof.
    unfold frag_T_stmtS. intros until bitmap.
    intros HP INB BA FBC LC CAP L0 L6 EBM TRC SYZ AUX SAB AB47 ST CE LO ERR E0OK UR MEMI FRM SO TP SP16 A0 A1 A2 A3 EXK.
    cbv zeta. unfold S_TR_FRAME.
     
    pose proof ATOP_lo as AL. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INB) as (R1 & R2 & R3 & R4 & R5). cbn in R1, R2, R3, R4, R5.
    unfold PTARGET_RUN_STACK in LO.
    set (usp := bv_unsigned sp) in *.
    set (config := hdr_config L content). set (payload := hdr_payload L content). set (c0 := nth 0 config 0).
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. cbn in SPR. fold usp in SPR.
    assert (LEN : length (DrvAgree.zbytes content) = length content) by (unfold DrvAgree.zbytes; apply length_map).
    assert (CLEN : length config = Z.to_nat L) by (unfold config, hdr_config; rewrite length_firstn, length_skipn; unfold zlength in *; lia).
    assert (PLEN : zlength payload = zlength content - 6 - L) by (unfold payload, hdr_payload, zlength; rewrite length_skipn; unfold zlength in *; lia).
    assert (FBCF : Forall (fun b : Z => 0 <= b < 256) config) by (unfold config, hdr_config; apply Forall_firstn', Forall_skipn'; exact FBC).
    assert (FBP : Forall (fun b : Z => 0 <= b < 256) payload) by (unfold payload, hdr_payload; apply Forall_skipn'; exact FBC).
    assert (C0R : 0 <= c0 < 256).
    { unfold c0. destruct (le_lt_dec (length config) 0) as [LE|LT]; [rewrite nth_overflow by lia; lia| exact (proj1 (Forall_forall _ _) FBCF _ (nth_In _ _ LT))]. }
     
    assert (CFGB : bytes_at psegsS m (A + 2) (to_bytes config)).
    { unfold config, hdr_config. rewrite to_bytes_firstnS, to_bytes_skipnS, <- zbytes_to_bytesS. apply bytes_at_firstnS.
      replace (A + 2) with (A + Z.of_nat 2) by lia. apply bytes_at_skipnS; [exact BA| rewrite LEN; unfold zlength in *; lia]. }
    assert (PAYB : bytes_at psegsS m (A + 6 + L) (to_bytes payload)).
    { unfold payload, hdr_payload. rewrite to_bytes_skipnS, <- zbytes_to_bytesS.
      replace (A + 6 + L) with (A + Z.of_nat (Z.to_nat (6 + L))) by lia. apply bytes_at_skipnS; [exact BA| rewrite LEN; unfold zlength in *; lia]. }
    destruct TRC as (AEF0 & DSLC & UP & HC & _).
    destruct AEF0 as (AEFa & AEFb & (el & AEFc) & (ext & LEXT & AEFd)). destruct DSLC as (p1 & p2 & LP1 & LP2 & STC).
    subst a0 a1 a2 a3 tp. rewrite <- (MState.Z_to_bv_bv_unsigned sp). fold usp.
    unfold wz, PTARGET_RUN.
     
    eapply (tr_T0S _ usp lo (A + 2) L (A + 6 + L) (zlength content - 6 - L) (to_bytes config) m FR fc);
      [lia| lia| exact SP16| exact ST| lia| lia| unfold zlength in *; lia| lia| unfold zlength in *; lia| unfold zlength in *; lia
      | unfold u8ro; exact CFGB| rewrite to_bytes_length, CLEN; lia| left; unfold zlength in *; lia| exact MEMI|].
    intros m1 scr zs line vjunk y12 ZL SC BD LN VJ SV ST1 PB1 MU1 WM1 MI1.
     
    assert (T1f : forall A1 cs, rw_cells psegsS m A1 cs -> A1 + Z.of_nat (cells_size cs) <= usp - 1232 \/ usp <= A1 -> rw_cells psegsS m1 A1 cs).
    { intros A1 cs H D. eapply rw_cells_transport; [exact H| exact MU1| exact WM1| cbn; lia]. }
    assert (AEFc1 : rw_cells psegsS m1 (PAEF_BLOCK + 16) [C8 el]) by (apply (T1f _ _ AEFc); unfold PAEF_BLOCK; cbn; lia).
    assert (AEFd1 : rw_cells psegsS m1 PAEF_EXT [CB 4096 ext])
      by (apply (T1f _ _ AEFd);
          lazymatch goal with |- context [Z.of_nat (cells_size ?cs)] =>
            let s := eval lazy in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with s end;
          unfold PAEF_EXT; lia).
     
    assert (EXT : evt psegsS (fun ms2 => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m2 : word -> option byte),
        ms2 = MS (mkR (Z_to_bv 64 S_T1_ENTRY) (Z_to_bv 64 (usp - 1232)) gp (Z_to_bv 64 RATP) t0' t1' t2'
                       (Z_to_bv 64 (t0_c0S L (to_bytes config))) s1 a0' a1' a2' a3' a4' a5' a6' a7'
                       (Z_to_bv 64 (Z.shiftr (t0_c0S L (to_bytes config)) 2)) s3 (Z_to_bv 64 L) s5 s6 s7 s8 (Z_to_bv 64 (A + 2)) s10 s11
                       t3' t4' t5' t6')
                 FR (Z_to_bv 64 S_T1_ENTRY) fc None m2 (seg_rom psegsS)
        /\ munch [(usp - 1232 - AEF_EXTEND_DEPTH, usp - 1232); (PAEF_EXT, PAEF_EXT + 4096); (PAEF_BLOCK + 16, PAEF_BLOCK + 24)] m1 m2
        /\ wmono psegsS m1 m2 /\ mem_inv psegsS m2 /\ stk psegsS m2 lo (usp - 1232)
        /\ rw_cells psegsS m2 (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 (zlength (sched_ext config)))]
        /\ (exists rest, length rest = (4096 - length (sched_ext config))%nat /\ rw_cells psegsS m2 PAEF_EXT [CB 4096 (map (Z_to_bv 8) (sched_ext config) ++ rest)]))
      (MS (mkR (Z_to_bv 64 S_T1_ENTRY) (Z_to_bv 64 (usp - 1232)) gp (Z_to_bv 64 RATP) t0 t1 t2
               (Z_to_bv 64 (t0_c0S L (to_bytes config))) s1
               (Z_to_bv 64 (if L <? 3 then 0 else A + 2 + 2)) (Z_to_bv 64 (if L <? 3 then 0 else L - 2)) y12 (Z_to_bv 64 (zlength content - 6 - L)) a4 a5 a6 a7
               (Z_to_bv 64 (Z.shiftr (t0_c0S L (to_bytes config)) 2)) s3 (Z_to_bv 64 L) s5 s6 s7 s8 (Z_to_bv 64 (A + 2)) s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 S_AEF_EXTEND) fc None m1 (seg_rom psegsS))).
    { apply (frag_T_extS gp t0 t1 t2 s1 a4 a5 a6 a7 s3 s5 s6 s7 s8 s10 s11 t3 t4 t5 t6 y12 FR fc A L (zlength content - 6 - L) lo usp config el ext m1);
        [lia| unfold zlength in *; lia| lia| pose proof ATOP_lo; lia| lia| lia| lia
        | unfold PAEF_EXT; unfold zlength in *; lia| unfold zlength in *; lia
        | exact CLEN| exact LEXT| exact ST1| exact PB1| exact MI1| exact AEFc1| exact AEFd1]. }
     
    eapply evt_cut; [exact EXT|]. cbv beta. clear EXT.
    intros ms2 (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m2 & -> & MU2 & WM2 & MI2 & ST2 & LC2 & (rest & LR2 & EX2)).
    unfold AEF_EXTEND_DEPTH in MU2.
    assert (T2f : forall A1 cs, rw_cells psegsS m1 A1 cs ->
              disjoint_from [(usp - 1232 - 16, usp - 1232); (PAEF_EXT, PAEF_EXT + 4096); (PAEF_BLOCK + 16, PAEF_BLOCK + 24)] A1 (Z.of_nat (cells_size cs)) ->
              rw_cells psegsS m2 A1 cs).
    { intros A1 cs H D. eapply rw_cells_transport; [exact H| exact MU2| exact WM2| exact D]. }
    assert (EC0 : t0_c0S L (to_bytes config) = c0).
    { unfold t0_c0S, c0. destruct (Z.eqb_spec L 0) as [L00|L00].
      - rewrite nth_overflow by (rewrite CLEN; lia). reflexivity.
      - rewrite zbyte_at_to_bytes by (try exact FBCF; lia). unfold znth. cbn. reflexivity. }
    rewrite EC0.
    assert (ESEED : t0_seedS L (to_bytes config) = seed_ofS (nth 1 config 0)).
    { unfold t0_seedS, seed_ofS. destruct (Z.ltb_spec L 2) as [L2|L2].
      - rewrite nth_overflow by (rewrite CLEN; lia). rewrite Z.lxor_0_r. reflexivity.
      - rewrite zbyte_at_to_bytes by (try exact FBCF; lia). unfold znth. cbn [Z.ltb Z.to_nat Pos.to_nat].
        rewrite Z.lxor_comm. reflexivity. }
    assert (BD2 : rw_cells psegsS m2 (usp - 1232 + 72) (band_ofS (t0_bandS zs (A + 6 + L) (zlength content - 6 - L) (t0_seedS L (to_bytes config))))).
    { apply (T2f _ _ BD). unfold band_ofS. cbn. pose proof ATOP_lo as AL0. unfold PAEF_EXT, PAEF_BLOCK in *. lia. }
    assert (STC2 : rw_cells psegsS m2 PDSL_STATICS [C1 (Z_to_bv 8 1); CB 3 p1; C1 (Z_to_bv 8 0); CB 3 p2; C8 (wz 0); C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 48 (repeat (Z_to_bv 8 0) 48)]).
    { apply (T2f _ _ ltac:(apply (T1f _ _ STC); cbn; pose proof ATOP_lo; unfold PDSL_STATICS in *; lia)). cbn. unfold PAEF_EXT, PAEF_BLOCK, PDSL_STATICS. lia. }
    assert (UP2 : stdout_ptr_cells m2).
    { unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in UP |- *. destruct UP as [Ua Ub].
      split; [apply (T2f _ _ ltac:(apply (T1f _ _ Ua); cbn; lia)); cbn; unfold PAEF_EXT, PAEF_BLOCK; lia
             | apply (T2f _ _ ltac:(apply (T1f _ _ Ub); cbn; lia)); cbn; unfold PAEF_EXT, PAEF_BLOCK; lia]. }
    eapply (tr_T1S _ (usp - 1232) c0 (A + 2) L _ 1 0 0 0 0 0 p1 p2 (repeat (Z_to_bv 8 0) 48) m2 FR fc);
      [lia| lia| clear - SP16; Z.div_mod_to_equations; lia| exact C0R| lia| lia| lia| lia| exact LP1| exact LP2| apply repeat_length| exact BD2
      | unfold statics_cells, wz; unfold wz in STC2; exact STC2| exact UP2| exact MI2|].
    intros m3 y5 y6 y7 y11 y12' y13' y14 y15 y16 y17 BD3 STC3 UP3 MU3 WM3 MI3. apply evt_done. unfold PDSL_STATICS in MU3, STC3.
        exact (frag_T_tailS ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m st LB p A cap L content AB lo errv bitmap HP INB FBC LC CAP L0 L6 EBM AEFa AEFb p1 p2 LP1 LP2 HC SYZ AUX usp eq_refl SAB AB47 CE LO ERR UR FRM SO SP16 AL R1 R2 R3 R4 R5 config eq_refl payload eq_refl c0 eq_refl SPR LEN CLEN PLEN FBCF FBP C0R CFGB PAYB m1 scr zs line vjunk ZL SC LN VJ SV MU1 WM1 T1f u3 u4 u5 u6 m2 MU2 WM2 ST2 LC2 rest LR2 EX2 T2f EC0 ESEED m3 y5 y6 y7 y11 y12' y13' y14 y15 y16 y17 BD3 STC3 UP3 MU3 WM3 MI3).
  Qed.
End FrTS.
