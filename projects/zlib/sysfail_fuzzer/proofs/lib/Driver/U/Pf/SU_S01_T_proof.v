(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr Mem FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ExitKitUS RMallocE RMalloc_ifaceP SysZeroSU TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DriverD DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import AllocationControlWalk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame SUSpInv ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_tr_T.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_S01_T.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 


 
Fixpoint wr_rng_bSU (A : Z) (n : nat) : bool :=
  match n with
  | O => true
  | S n' => match seg_rom psegsUS (wa A), wview psegsUS (fun _ => None) (wa A) with
            | Some _, Some _ => wr_rng_bSU (A + 1) n'
            | _, _ => false
            end
  end.

Lemma wr_rng_bSU_bytes : forall n A, wr_rng_bSU A n = true ->
  forall i, (i < n)%nat -> seg_rom psegsUS (wa (A + Z.of_nat i)) <> None /\ wview psegsUS (fun _ => None) (wa (A + Z.of_nat i)) <> None.
Proof.
  induction n as [|n IH]; intros A H i Hi; [lia|].
  cbn [wr_rng_bSU] in H.
  destruct (seg_rom psegsUS (wa A)) as [r|] eqn:Er; [|discriminate].
  destruct (wview psegsUS (fun _ => None) (wa A)) as [w|] eqn:Ew; [|discriminate].
  destruct i as [|i].
  - rewrite Z.add_0_r, Er, Ew. split; discriminate.
  - replace (A + Z.of_nat (S i)) with ((A + 1) + Z.of_nat i) by lia. apply IH; [exact H| lia].
Qed.

Lemma wviewSU_any : forall m a, wview psegsUS (fun _ => None) a <> None -> wview psegsUS m a <> None.
Proof. intros m a H. unfold wview in *. destruct (m a); [discriminate| exact H]. Qed.

Lemma mrdSU_any : forall m a, seg_rom psegsUS a <> None -> mrd psegsUS m a <> None.
Proof. intros m a H. unfold mrd. destruct (m a); [discriminate| exact H]. Qed.

Lemma wr_rng_bSU_cells : forall n A m, wr_rng_bSU A n = true -> 0 <= A -> A + Z.of_nat n <= 2^64 ->
  exists bs, rw_cells psegsUS m A [CB n bs].
Proof.
  intros n A m H HA HB. pose proof (wr_rng_bSU_bytes n A H) as G.
  set (bs := map (fun i : nat => match mrd psegsUS m (wa (A + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end) (seq 0 n)).
  assert (LB : length bs = n) by (unfold bs; rewrite length_map, length_seq; reflexivity).
  exists bs. split; [split|].
  - cbn. split; [exact LB| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. split; [lia|]. split; [rewrite LB; lia|].
    intros i Hi. rewrite LB in Hi. unfold bs. rewrite nth_error_map, nth_error_seq.
    replace (i <? n)%nat with true by (symmetry; apply Nat.ltb_lt; lia). cbn [option_map]. replace (0 + i)%nat with i by lia.
    destruct (mrd psegsUS m (wa (A + Z.of_nat i))) eqn:E; [reflexivity|].
    exfalso. exact (mrdSU_any m _ (proj1 (G i Hi)) E).
  - cbn [cells_size csize]. rewrite Nat.add_0_r. split; [lia|]. split; [lia|].
    intros i Hi. replace i with (Z.of_nat (Z.to_nat i)) by lia.
    apply wviewSU_any. apply (proj2 (G (Z.to_nat i) ltac:(lia))).
Qed.

Lemma wr_rng_bSU_app : forall n1 n2 A, wr_rng_bSU A (n1 + n2) = (wr_rng_bSU A n1 && wr_rng_bSU (A + Z.of_nat n1) n2)%bool.
Proof.
  induction n1 as [|n1 IH]; intros n2 A.
  - cbn [Nat.add wr_rng_bSU andb]. rewrite Z.add_0_r. reflexivity.
  - cbn [Nat.add wr_rng_bSU].
    destruct (seg_rom psegsUS (wa A)); destruct (wview psegsUS (fun _ => None) (wa A)); try reflexivity.
    rewrite IH. replace (A + 1 + Z.of_nat n1) with (A + Z.of_nat (S n1)) by lia. reflexivity.
Qed.
Lemma wrSU_io_0 : wr_rng_bSU (SU_SC_IO) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wrSU_io_1 : wr_rng_bSU (SU_SC_IO + Z.of_nat 8192) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wrSU_io_2 : wr_rng_bSU (SU_SC_IO + Z.of_nat 8192 + Z.of_nat 8192) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wrSU_io_3 : wr_rng_bSU (SU_SC_IO + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wrSU_io_4 : wr_rng_bSU (SU_SC_IO + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192) 1 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wrSU_io : wr_rng_bSU SU_SC_IO (8192 + (8192 + (8192 + (8192 + 1))))%nat = true.
Proof. rewrite !wr_rng_bSU_app. rewrite wrSU_io_0, wrSU_io_1, wrSU_io_2, wrSU_io_3, wrSU_io_4. reflexivity. Qed.
Lemma wrSU_file_0 : wr_rng_bSU (SU_SC_FILE) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wrSU_file_1 : wr_rng_bSU (SU_SC_FILE + Z.of_nat 8192) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wrSU_file_2 : wr_rng_bSU (SU_SC_FILE + Z.of_nat 8192 + Z.of_nat 8192) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wrSU_file_3 : wr_rng_bSU (SU_SC_FILE + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wrSU_file_4 : wr_rng_bSU (SU_SC_FILE + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wrSU_file_5 : wr_rng_bSU (SU_SC_FILE + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wrSU_file_6 : wr_rng_bSU (SU_SC_FILE + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wrSU_file_7 : wr_rng_bSU (SU_SC_FILE + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wrSU_file : wr_rng_bSU SU_SC_FILE (8192 + (8192 + (8192 + (8192 + (8192 + (8192 + (8192 + 8192)))))))%nat = true.
Proof. rewrite !wr_rng_bSU_app. rewrite wrSU_file_0, wrSU_file_1, wrSU_file_2, wrSU_file_3, wrSU_file_4, wrSU_file_5, wrSU_file_6, wrSU_file_7. reflexivity. Qed.
Lemma wrSU_astr_0 : wr_rng_bSU (SU_SC_ASTR) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wrSU_astr_1 : wr_rng_bSU (SU_SC_ASTR + Z.of_nat 8192) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wrSU_astr_2 : wr_rng_bSU (SU_SC_ASTR + Z.of_nat 8192 + Z.of_nat 8192) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wrSU_astr_3 : wr_rng_bSU (SU_SC_ASTR + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wrSU_astr_4 : wr_rng_bSU (SU_SC_ASTR + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192) 7233 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wrSU_astr : wr_rng_bSU SU_SC_ASTR (8192 + (8192 + (8192 + (8192 + 7233))))%nat = true.
Proof. rewrite !wr_rng_bSU_app. rewrite wrSU_astr_0, wrSU_astr_1, wrSU_astr_2, wrSU_astr_3, wrSU_astr_4. reflexivity. Qed.
Lemma wrSU_win_0 : wr_rng_bSU (SU_SER_WIN) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wrSU_win_1 : wr_rng_bSU (SU_SER_WIN + Z.of_nat 8192) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wrSU_win_2 : wr_rng_bSU (SU_SER_WIN + Z.of_nat 8192 + Z.of_nat 8192) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wrSU_win_3 : wr_rng_bSU (SU_SER_WIN + Z.of_nat 8192 + Z.of_nat 8192 + Z.of_nat 8192) 8192 = true. Proof. vm_compute. reflexivity. Qed.
Lemma wrSU_win : wr_rng_bSU SU_SER_WIN (8192 + (8192 + (8192 + 8192)))%nat = true.
Proof. rewrite !wr_rng_bSU_app. rewrite wrSU_win_0, wrSU_win_1, wrSU_win_2, wrSU_win_3. reflexivity. Qed.

Lemma sbufs_cellsSU_any : forall m, sbufs_cellsSU m.
Proof.
  intros m. unfold sbufs_cellsSU.
  split; [|split; [|split]].
  - apply (wr_rng_bSU_cells 32769 SU_SC_IO m wrSU_io); unfold SU_SC_IO; vm_compute; discriminate.
  - apply (wr_rng_bSU_cells 65536 SU_SC_FILE m wrSU_file); unfold SU_SC_FILE; vm_compute; discriminate.
  - apply (wr_rng_bSU_cells 40001 SU_SC_ASTR m wrSU_astr); unfold SU_SC_ASTR; vm_compute; discriminate.
  - apply (wr_rng_bSU_cells 32768 SU_SER_WIN m wrSU_win); unfold SU_SER_WIN; vm_compute; discriminate.
Qed.

 
 
 
Lemma land3_mod4SU : forall c0, 0 <= c0 < 256 -> Z.land c0 3 = c0 mod 4.
Proof.
  intros c0 H. pose proof (byte_cases (fun c => Z.land c 3 =? c mod 4)%bool ltac:(vm_compute; reflexivity) c0 H) as E.
  apply Z.eqb_eq in E. exact E.
Qed.
Lemma cfg_terse_testbitSU : forall c0, 0 <= c0 < 256 -> cfg_terse c0 = zb (Z.testbit c0 2).
Proof.
  intros c0 H. pose proof (byte_cases (fun c => cfg_terse c =? zb (Z.testbit c 2))%bool ltac:(vm_compute; reflexivity) c0 H) as E.
  apply Z.eqb_eq in E. exact E.
Qed.
Lemma cfg_step_max_shiftlSU : forall c0, 0 <= c0 < 256 -> cfg_step_max c0 = Z.shiftl 1024 (2 * ((c0 / 8) mod 4)).
Proof.
  intros c0 H. pose proof (byte_cases (fun c => cfg_step_max c =? Z.shiftl 1024 (2 * ((c / 8) mod 4)))%bool ltac:(vm_compute; reflexivity) c0 H) as E.
  apply Z.eqb_eq in E. exact E.
Qed.

Lemma bytes_at_skipnSU : forall m A bs k, bytes_at psegsUS m A bs -> (k <= length bs)%nat -> bytes_at psegsUS m (A + Z.of_nat k) (skipn k bs).
Proof.
  intros m A bs k H Hk. rewrite <- (firstn_skipn k bs) in H. apply (proj1 (bytes_at_app psegsUS m A _ _)) in H. destruct H as [_ H].
  rewrite length_firstn, Nat.min_l in H by exact Hk. exact H.
Qed.
Lemma bytes_at_firstnSU : forall m A bs n, bytes_at psegsUS m A bs -> bytes_at psegsUS m A (firstn n bs).
Proof.
  intros m A bs n H. rewrite <- (firstn_skipn n bs) in H. apply (proj1 (bytes_at_app psegsUS m A _ _)) in H. destruct H as [H _]. exact H.
Qed.

Lemma to_bytes_firstnSU : forall n l, to_bytes (firstn n l) = firstn n (to_bytes l).
Proof. intros. unfold to_bytes. rewrite firstn_map. reflexivity. Qed.
Lemma to_bytes_skipnSU : forall n l, to_bytes (skipn n l) = skipn n (to_bytes l).
Proof. intros. unfold to_bytes. rewrite skipn_map. reflexivity. Qed.
Lemma zbytes_to_bytesSU : forall l, DrvAgree.zbytes l = to_bytes l.
Proof. reflexivity. Qed.

Lemma sched_ext_firstn_skipnSU : forall cfg : list Z, (2 <= length cfg)%nat -> sched_ext cfg = firstn 4096 (skipn 2 cfg).
Proof.
  intros cfg H. destruct cfg as [|a [|b e]]; cbn in H; try lia. unfold sched_ext. rewrite ltakeN_firstn. reflexivity.
Qed.
Lemma sched_ext_shortSU : forall cfg : list Z, (length cfg <= 2)%nat -> sched_ext cfg = [].
Proof.
  intros cfg H. destruct cfg as [|a [|b [|c e]]]; cbn in H; try lia; try reflexivity.
Qed.

Lemma firstn_min_lenSU : forall {A} (n : nat) (l : list A), firstn n l = firstn (Nat.min n (length l)) l.
Proof.
  intros A n l. destruct (Nat.le_gt_cases n (length l)) as [LE|GT].
  - rewrite Nat.min_l by exact LE. reflexivity.
  - rewrite Nat.min_r by lia. rewrite firstn_all, firstn_all2 by lia; reflexivity.
Qed.

Lemma zbyte_at_to_bytesSU : forall prog i, Forall (fun b => 0 <= b < 256) prog -> 0 <= i -> zbyte_at (to_bytes prog) i = znth prog i.
Proof.
  intros prog i FB Hi. unfold zbyte_at, to_bytes, znth. rewrite nth_error_map.
  destruct (Z.ltb_spec i 0); [lia|].
  destruct (nth_error prog (Z.to_nat i)) as [b|] eqn:E; cbn.
  - rewrite (nth_error_nth _ _ _ E). pose proof (proj1 (Forall_forall _ _) FB _ (nth_error_In _ _ E)) as R. cbn in R.
    apply unsigned_lit8. exact R.
  - apply nth_error_None in E. rewrite nth_overflow by lia. reflexivity.
Qed.

Lemma to_bytes_lengthSU : forall l, length (to_bytes l) = length l.
Proof. intros. unfold to_bytes. apply length_map. Qed.

 
Lemma tramp_extSU : forall (usp lo A L : Z) (config : list Z) (m1 : word -> option byte) (el : word) (ext : list byte) (FR : bvmap 5 word) (fc : bv 32)
    (gp tp t0 t1 t2 s1 y12 y13 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (c0v : Z),
  0 <= L -> length config = Z.to_nat L -> length ext = 4096%nat -> 0 < A -> A + 2 + L < 2^64 ->
  (A + 2 + L <= AddrUS.d_aef_ext \/ AddrUS.d_aef_ext + 4096 <= A) -> A + 2 + L <= lo -> lo <= usp - 1184 - 16 -> AddrUS.img_hi <= lo -> usp - 1184 < 2^64 ->
  stk psegsUS m1 lo (usp - 1184) ->
  rw_cells psegsUS m1 (PAEF_BLOCK + 16) [C8 el] -> rw_cells psegsUS m1 PAEF_EXT [CB 4096 ext] ->
  u8ro psegsUS m1 (A + 2) (to_bytes config) -> mem_inv psegsUS m1 ->
  evt psegsUS (fun ms2 => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m2 : word -> option byte),
      ms2 = MS (mkR (Z_to_bv 64 SU_T1_ENTRY) (Z_to_bv 64 (usp - 1184)) gp tp t0' t1' t2'
                     (Z_to_bv 64 c0v) s1 a0' a1' a2' a3' a4' a5' a6' a7'
                     s2 s3 (Z_to_bv 64 (A + 2)) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
               FR (Z_to_bv 64 SU_T1_ENTRY) fc None m2 (seg_rom psegsUS)
      /\ munch [(usp - 1184 - AEF_EXTEND_DEPTH, usp - 1184); (PAEF_EXT, PAEF_EXT + 4096); (PAEF_BLOCK + 16, PAEF_BLOCK + 24)] m1 m2 /\ wmono psegsUS m1 m2 /\ mem_inv psegsUS m2
      /\ stk psegsUS m2 lo (usp - 1184)
      /\ rw_cells psegsUS m2 (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 (zlength (sched_ext config)))]
      /\ (exists rest, length rest = (4096 - length (sched_ext config))%nat /\ rw_cells psegsUS m2 PAEF_EXT [CB 4096 (map (Z_to_bv 8) (sched_ext config) ++ rest)]))
    (MS (mkR (Z_to_bv 64 SU_T1_ENTRY) (Z_to_bv 64 (usp - 1184)) gp tp t0 t1 t2
             (Z_to_bv 64 c0v) s1
             (Z_to_bv 64 (if L <? 3 then 0 else A + 2 + 2)) (Z_to_bv 64 (if L <? 3 then 0 else L - 2)) y12 y13 a4 a5 a6 a7
             s2 s3 (Z_to_bv 64 (A + 2)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        FR (Z_to_bv 64 AddrUS.f_tramp_alloc_extend) fc None m1 (seg_rom psegsUS)).
Proof.
  intros until c0v. intros L0 CLEN LEXT A0 AL64 AEX ALO LOS LIMG SP64 ST1 AEFc1 AEFd1 PB1 MI1.
  change (Z_to_bv 64 AddrUS.f_tramp_alloc_extend) with (Z_to_bv 64 paef_extend_entry).
  destruct (Z.ltb_spec L 3) as [LT3|GE3].
  - eapply evt_mono; [eapply (aef_alloc_extend_null_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc m1 lo el ext);
      rewrite ?unsigned_lit by lia; [exact ST1| unfold AEF_EXTEND_DEPTH; lia| lia| exact AEFc1| exact AEFd1| exact MI1| reflexivity| reflexivity]|].
    cbv beta. intros ms2 PO. unfold aef_extend_post in PO. rewrite ?unsigned_lit in PO by lia.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m2 & -> & MU2 & WM2 & MI2 & ST2 & LC2 & EX2).
    rewrite (ret_pc_even SU_T1_ENTRY) by (unfold SU_T1_ENTRY; lia).
    exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, m2. split; [reflexivity|]. split; [exact MU2|]. split; [exact WM2|]. split; [exact MI2|].
    split; [exact ST2|]. rewrite sched_ext_shortSU by (rewrite CLEN; lia). cbn [zlength length map app Z.of_nat]. split; [exact LC2|].
    exists ext. split; [rewrite LEXT; reflexivity| exact EX2].
  - assert (SRC : bytes_at psegsUS m1 (A + 2 + 2) (firstn (Z.to_nat (Z.min (L - 2) 4096)) (to_bytes (skipn 2 config)))).
    { apply bytes_at_firstnSU. rewrite to_bytes_skipnSU. replace (A + 2 + 2) with (A + 2 + Z.of_nat 2) by lia.
      apply bytes_at_skipnSU; [| rewrite to_bytes_lengthSU, CLEN; lia]. unfold u8ro in PB1. exact PB1. }
    eapply evt_mono; [eapply (aef_alloc_extend_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc m1 lo el ext _ (A + 2 + 2) (L - 2));
      rewrite ?unsigned_lit by lia; [exact ST1| unfold AEF_EXTEND_DEPTH; lia| lia| exact AEFc1| exact AEFd1| exact SRC
      | rewrite length_firstn, to_bytes_lengthSU, length_skipn, CLEN; lia| unfold PAEF_EXT; unfold zlength in *; lia| left; unfold AEF_EXTEND_DEPTH; unfold zlength in *; lia| exact MI1| reflexivity| reflexivity| lia| lia| lia]|].
    cbv beta. intros ms2 PO. unfold aef_extend_post in PO. rewrite ?unsigned_lit in PO by lia.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m2 & -> & MU2 & WM2 & MI2 & ST2 & LC2 & EX2).
    rewrite (ret_pc_even SU_T1_ENTRY) by (unfold SU_T1_ENTRY; lia).
    exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, m2. split; [reflexivity|]. split; [exact MU2|]. split; [exact WM2|]. split; [exact MI2|].
    split; [exact ST2|].
    assert (ES : sched_ext config = firstn 4096 (skipn 2 config)) by (apply sched_ext_firstn_skipnSU; rewrite CLEN; lia).
    assert (EL : zlength (sched_ext config) = Z.min (L - 2) 4096) by (rewrite ES; unfold zlength; rewrite length_firstn, length_skipn, CLEN; lia).
    rewrite EL. split; [exact LC2|].
    exists (skipn (Z.to_nat (Z.min (L - 2) 4096)) ext). split; [rewrite length_skipn, LEXT; unfold zlength in EL; lia|].
    rewrite ES.
    replace (map (Z_to_bv 8) (firstn 4096 (skipn 2 config))) with (firstn (Z.to_nat (Z.min (L - 2) 4096)) (to_bytes (skipn 2 config))); [exact EX2|].
    unfold to_bytes. rewrite <- firstn_map. rewrite (firstn_min_lenSU 4096%nat). f_equal. rewrite length_map, length_skipn, CLEN. lia.
Qed.

Section FrTSU.
  Context {rc : runConstT}.
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.

  

  Lemma rephead_TSU : forall (st : PState) (LB : list block) (p : bptr) (A cap L AB lo usp gpz bitmap : Z) (k : suconst)
      (d : DS) (config payload : list Z) (errv : word) (m m1 m2 m3 : word -> option byte) (vjunk p1 p2 rest : list byte),
    d_sched32 d = bitmap -> d_alloc_n d = 0 -> d_cfg d = config -> d_prog d = payload ->
    DslZlibS.zt_errno (d_t d) = bv_unsigned errv -> DslZlibS.zt_sys (d_t d) = SysState.sys_zero ->
    AddrUS.img_hi <= lo -> lo + 1184 + 352 + 65536 <= usp -> usp < 2^64 -> usp <= AB -> A + cap <= lo -> (A + cap <= AddrUS.img_lo \/ AddrUS.img_hi <= A) -> 0 <= L ->
    zlength config = L -> zlength payload + 6 + L <= cap ->
    munch [(usp - 1184, usp)] m m1 -> wmono psegsUS m m1 ->
    munch [(usp - 1184 - 16, usp - 1184); (PAEF_EXT, PAEF_EXT + 4096); (PAEF_BLOCK + 16, PAEF_BLOCK + 24)] m1 m2 -> wmono psegsUS m1 m2 ->
    munch [(usp - 1184 + 64, usp - 1184 + 192); (PDSL_STATICS, PDSL_STATICS + 8)] m2 m3 -> wmono psegsUS m2 m3 ->
    rw_cells psegsUS m1 (usp - 1184 + 432) [CB 648 vjunk] ->
    length p1 = 3%nat -> length p2 = 3%nat ->
    rw_cells psegsUS m3 PDSL_STATICS (statics_cells 0 1 p1 p2 0 0 0 0 (repeat (Z_to_bv 8 0) 48)) ->
    RHEAP st LB m3 ->
    rw_cells psegsUS m PAEF_BLOCK [C1 (Z_to_bv 8 1)] -> rw_cells psegsUS m (PAEF_BLOCK + 4) [C4 (Z_to_bv 64 bitmap); C4 (Z_to_bv 64 0)] ->
    rw_cells psegsUS m2 (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 (zlength (sched_ext config)))] ->
    length rest = (4096 - length (sched_ext config))%nat -> rw_cells psegsUS m2 PAEF_EXT [CB 4096 (map (Z_to_bv 8) (sched_ext config) ++ rest)] ->
    stdout_file m (ps_so st) ->
    bytes_at psegsUS m (A + 6 + L) (to_bytes payload) -> bytes_at psegsUS m (A + 2) (to_bytes config) ->
    rw_cells psegsUS m RERRNO [C4 errv] ->
    stdout_ptr_cells m3 -> harness_cells m -> SysZeroSU.SYSZ m -> ~ RMallocE.rbrk_untried st -> mem_inv psegsUS m3 ->
    stk psegsUS m2 lo (usp - 1184) -> rauxv_ok m AB ->
    RepHeadPSU (ACTXSU (usp - SU_TR_FRAME) gpz (p, A, cap) LB (A + 6 + L) (A + 2) lo AB k) d st m3.
  Proof using.
    intros until rest. intros Esch Eal Ecf Epr Eer Esy LIMG LO SPR SAB HB4 HB5 L0 CLENZ PLENZ MU1 WM1 MU2 WM2 MU3 WM3 VJ LP1 LP2 STC3 HP3
      AEFa AEFb LC2 LR2 EX2 SO PAYB CFGB ERR UP3 UR SYZ NRB MI3 ST2 AUX.
    assert (T1f : forall A1 cs, rw_cells psegsUS m A1 cs -> A1 + Z.of_nat (cells_size cs) <= usp - 1184 \/ usp <= A1 -> rw_cells psegsUS m1 A1 cs).
    { intros A1 cs H D. eapply rw_cells_transport; [exact H| exact MU1| exact WM1| cbn; lia]. }
    assert (T2f : forall A1 cs, rw_cells psegsUS m1 A1 cs ->
              disjoint_from [(usp - 1184 - 16, usp - 1184); (PAEF_EXT, PAEF_EXT + 4096); (PAEF_BLOCK + 16, PAEF_BLOCK + 24)] A1 (Z.of_nat (cells_size cs)) ->
              rw_cells psegsUS m2 A1 cs).
    { intros A1 cs H D. eapply rw_cells_transport; [exact H| exact MU2| exact WM2| exact D]. }
    assert (T3f : forall A1 cs, rw_cells psegsUS m2 A1 cs ->
              disjoint_from [(usp - 1184 + 64, usp - 1184 + 192); (PDSL_STATICS, PDSL_STATICS + 8)] A1 (Z.of_nat (cells_size cs)) ->
              rw_cells psegsUS m3 A1 cs).
    { intros A1 cs H D. eapply rw_cells_transport; [exact H| exact MU3| exact WM3| exact D]. }
    unfold PAEF_BLOCK, PAEF_EXT, PDSL_STATICS, RERRNO in *.
    assert (CLEN : length config = Z.to_nat L) by (unfold zlength in CLENZ; lia).
        split; [| split; [| split]].
        - exists [CB 648 vjunk]. split; [| reflexivity]. cbn [ac_sp]. unfold SU_TR_FRAME, SU_V_OFF.
          apply (T3f _ _ ltac:(apply (T2f _ _ VJ); cbn; unfold PAEF_EXT, PAEF_BLOCK; lia)). cbn. unfold PDSL_STATICS. lia.
        - exists 0, 1, p1, p2. cbn [Z.eqb] in STC3. repeat (split; [first [lia| assumption]|]). unfold PDSL_STATICS. exact STC3.
        - exact HP3.
        - unfold BasePSU, aef_cells, PAEF_BLOCK, PAEF_EXT, RERRNO, RATP. rewrite ?Esch, ?Eal, ?Ecf, ?Epr, ?Eer, ?Esy.
          split. { split; [apply (T3f _ _ ltac:(apply (T2f _ _ ltac:(apply (T1f _ _ AEFa); cbn; lia)); cbn; lia)); cbn; lia|].
                   split; [apply (T3f _ _ ltac:(apply (T2f _ _ ltac:(apply (T1f _ _ AEFb); cbn; lia)); cbn; lia)); cbn; lia|].
                   split; [apply (T3f _ _ LC2); cbn; lia|].
                   exists rest. split; [exact LR2|]. apply (T3f _ _ EX2). change (Z.of_nat (cells_size _)) with 4096.
                   cbn [disjoint_from]. lia. }
          split. { destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6). exists flags, mode, tail, bufbytes.
                   split; [apply (T3f _ _ ltac:(apply (T2f _ _ ltac:(apply (T1f _ _ F1); cbn; lia)); cbn; lia)); cbn; lia|]. split; [exact F2|].
                   split; [apply (T3f _ _ ltac:(apply (T2f _ _ ltac:(apply (T1f _ _ F3); cbn; lia)); cbn; lia)); cbn; lia| auto]. }
          assert (TB : forall A1 bs, bytes_at psegsUS m A1 bs -> A <= A1 -> A1 + Z.of_nat (length bs) <= A + cap -> bytes_at psegsUS m3 A1 bs).
          { intros A1 bs H B1 B2. eapply bytes_at_transport; [| exact MU3| cbn; lia]. eapply bytes_at_transport; [| exact MU2| cbn; lia].
            eapply bytes_at_transport; [exact H| exact MU1| cbn; lia]. }
          split; [apply (TB _ _ PAYB); [lia| rewrite to_bytes_lengthSU; unfold zlength in *; lia]|].
          split; [apply (TB _ _ CFGB); [lia| rewrite to_bytes_lengthSU, CLEN; unfold zlength in *; lia]|].
          cbn [ac_buf ac_cfg ac_pay ac_sp ac_lo ac_ab ac_lb blk_addr blk_size fst snd]. split; [lia|]. split; [unfold zlength; rewrite CLEN; lia|]. split; [lia|].
          split; [rewrite (MState.Z_to_bv_bv_unsigned errv); apply (T3f _ _ ltac:(apply (T2f _ _ ltac:(apply (T1f _ _ ERR); cbn; lia)); cbn; lia)); cbn; lia|].
          split; [exact UP3|].
          split. { unfold prelro_cells0, harness_cells, PRELRO_LO, PRELRO_HI in *. intros a Ha. rewrite <- (UR a Ha).
                   transitivity (m2 (wz a)); [apply MU3| transitivity (m1 (wz a)); [apply MU2| apply MU1]]; unfold wz; rewrite unsigned_lit by lia; cbn; lia. }
          split. { unfold TrampSysStmtSU.sys_cells. fold (SysZeroSU.SYSZ m3).
                   eapply SysZeroSU.SYSZ_munch; [exact MU3| exact WM3| intros a Ha; unfold SysZeroSU.sysz_addr, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in Ha; cbn; lia|].
                   eapply SysZeroSU.SYSZ_munch; [exact MU2| exact WM2| intros a Ha; unfold SysZeroSU.sysz_addr, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in Ha; cbn; lia|].
                   eapply SysZeroSU.SYSZ_munch; [exact MU1| exact WM1| intros a Ha; unfold SysZeroSU.sysz_addr, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in Ha; cbn; lia| exact SYZ]. }
          split; [apply sbufs_cellsSU_any|].
          split; [unfold RMallocE.rbrk_untried in NRB; exact NRB|].
          split; [exact MI3|]. split; [unfold SU_TR_FRAME; eapply stk_transport_disjoint; [exact ST2| exact MU3| exact WM3| cbn; lia]|].
          eapply rauxv_ok_frame; [| exact MU3| exact WM3| unfold RAUXV_CELL; constructor; [cbn; lia| constructor; [cbn; lia| constructor]]].
          eapply rauxv_ok_frame; [| exact MU2| exact WM2| unfold RAUXV_CELL; constructor; [cbn; lia| constructor; [cbn; lia| constructor; [cbn; lia| constructor]]]].
          eapply rauxv_ok_frame; [exact AUX| exact MU1| exact WM1| unfold RAUXV_CELL; constructor; [cbn; lia| constructor]].
  Qed.

  Lemma frag_T_proofSU : SU_S01_T.frag_T_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd.
  Proof using.
    unfold SU_S01_T.frag_T_stmtSU. intros until bitmap.
    intros HP INB BA FBC LC CAP L0 L6 EBM TC1 SYZ AUX SAB AB47 ST CE LO ERR E0K NRB MEMI FRM SO TP SP16 A0 A1 A2 A3 EXK. cbv zeta.
    unfold PTARGET_RUN_STACK in LO.
    pose proof ATOP_lo as AL. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INB) as (R1 & R2 & R3 & R4 & R5). cbn in R1, R2, R3, R4, R5.
    set (usp := bv_unsigned sp) in *.
    set (config := hdr_config L content). set (payload := hdr_payload L content). set (c0 := nth 0 config 0).
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. cbn in SPR. fold usp in SPR.
    assert (SPF16 : (usp - 1184) mod 16 = 0) by (rewrite Zminus_mod, SP16; reflexivity).
    assert (LEN : length (DrvAgree.zbytes content) = length content) by (unfold DrvAgree.zbytes; apply length_map).
    assert (CLEN : length config = Z.to_nat L) by (unfold config, hdr_config; rewrite length_firstn, length_skipn; unfold zlength in *; lia).
    assert (PLEN : zlength payload = zlength content - 6 - L) by (unfold payload, hdr_payload, zlength; rewrite length_skipn; unfold zlength in *; lia).
    assert (FBCF : Forall (fun b : Z => 0 <= b < 256) config) by (unfold config, hdr_config; apply Forall_firstn', Forall_skipn'; exact FBC).
    assert (FBP : Forall (fun b : Z => 0 <= b < 256) payload) by (unfold payload, hdr_payload; apply Forall_skipn'; exact FBC).
    assert (C0R : 0 <= c0 < 256).
    { unfold c0. destruct (le_lt_dec (length config) 0) as [LE|LT]; [rewrite nth_overflow by lia; lia| exact (proj1 (Forall_forall _ _) FBCF _ (nth_In _ _ LT))]. }
    assert (CFGB : bytes_at psegsUS m (A + 2) (to_bytes config)).
    { unfold config, hdr_config. rewrite to_bytes_firstnSU, to_bytes_skipnSU, <- zbytes_to_bytesSU. apply bytes_at_firstnSU.
      replace (A + 2) with (A + Z.of_nat 2) by lia. apply bytes_at_skipnSU; [exact BA| rewrite LEN; unfold zlength in *; lia]. }
    assert (PAYB : bytes_at psegsUS m (A + 6 + L) (to_bytes payload)).
    { unfold payload, hdr_payload. rewrite to_bytes_skipnSU, <- zbytes_to_bytesSU.
      replace (A + 6 + L) with (A + Z.of_nat (Z.to_nat (6 + L))) by lia. apply bytes_at_skipnSU; [exact BA| rewrite LEN; unfold zlength in *; lia]. }
    destruct TC1 as (AEF0 & DSLC & UP & UR & _).
    destruct AEF0 as (AEFa & AEFb & (el & AEFc) & (ext & LEXT & AEFd)). destruct DSLC as (p1 & p2 & LP1 & LP2 & STC).
    subst a0 a1 a2 a3 tp. rewrite <- (MState.Z_to_bv_bv_unsigned sp). fold usp.
    change (wz PTARGET_RUN) with (Z_to_bv 64 SU_TARGET_RUN).
    unfold wz.
     
    eapply (tr_T0SU _ usp lo (A + 2) L (A + 6 + L) (zlength content - 6 - L) (to_bytes config) m FR fc);
      [lia| lia| exact SP16| exact ST| lia| lia| unfold zlength in *; lia| lia| unfold zlength in *; lia| unfold zlength in *; lia
      | unfold u8ro; exact CFGB| rewrite to_bytes_lengthSU, CLEN; lia| left; unfold zlength in *; lia| exact MEMI|].
    intros m1 scr zB line vjunk y12 y13 ZBL SC BD LN VJ SV ST1 PB1 MU1 WM1 MI1.
    unfold PAEF_BLOCK, PAEF_EXT, PDSL_STATICS, RERRNO, RATP, SU_AEF_EXTEND in *.
     
    assert (T1f : forall A1 cs, rw_cells psegsUS m A1 cs -> A1 + Z.of_nat (cells_size cs) <= usp - 1184 \/ usp <= A1 -> rw_cells psegsUS m1 A1 cs).
    { intros A1 cs H D. eapply rw_cells_transport; [exact H| exact MU1| exact WM1| cbn; lia]. }
    assert (AEFc1 : rw_cells psegsUS m1 (PAEF_BLOCK + 16) [C8 el]) by (apply (T1f _ _ AEFc); unfold PAEF_BLOCK; cbn; lia).
    assert (AEFd1 : rw_cells psegsUS m1 PAEF_EXT [CB 4096 ext]) by (apply (T1f _ _ AEFd); change (Z.of_nat (cells_size _)) with 4096; unfold PAEF_EXT; lia).
     
    eapply evt_cut; [eapply (tramp_extSU usp lo A L config m1 el ext FR fc gp (Z_to_bv 64 RMallocRep.RATP) t0 t1 t2 s1 y12 y13 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6);
      [lia| exact CLEN| exact LEXT| lia| unfold zlength in *; lia| unfold zlength in *; lia| unfold zlength in *; lia| lia| lia| lia
      | exact ST1| exact AEFc1| exact AEFd1| exact PB1| exact MI1]|]. cbv beta.
    intros ms2 (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m2 & -> & MU2 & WM2 & MI2 & ST2 & LC2 & (rest & LR2 & EX2)).
    unfold AEF_EXTEND_DEPTH in MU2. unfold PAEF_BLOCK, PAEF_EXT in MU2, LC2, EX2.
    assert (T2f : forall A1 cs, rw_cells psegsUS m1 A1 cs ->
              disjoint_from [(usp - 1184 - 16, usp - 1184); (PAEF_EXT, PAEF_EXT + 4096); (PAEF_BLOCK + 16, PAEF_BLOCK + 24)] A1 (Z.of_nat (cells_size cs)) ->
              rw_cells psegsUS m2 A1 cs).
    { intros A1 cs H D. eapply rw_cells_transport; [exact H| exact MU2| exact WM2| exact D]. }
    unfold PAEF_EXT, PAEF_BLOCK in T2f.
    assert (EC0 : t0_c0SU L (to_bytes config) = c0).
    { unfold t0_c0SU, c0. destruct (Z.eqb_spec L 0) as [L00|L00].
      - rewrite nth_overflow by (rewrite CLEN; lia). reflexivity.
      - rewrite zbyte_at_to_bytesSU by (try exact FBCF; lia). unfold znth. cbn. reflexivity. }
    assert (ESEED : t0_seedSU L (to_bytes config) = seed_ofSU (nth 1 config 0)).
    { unfold t0_seedSU, seed_ofSU. destruct (Z.ltb_spec L 2) as [L2|L2].
      - rewrite nth_overflow by (rewrite CLEN; lia). rewrite Z.lxor_0_r. reflexivity.
      - rewrite zbyte_at_to_bytesSU by (try exact FBCF; lia). unfold znth. cbn [Z.ltb Z.to_nat Pos.to_nat]. apply Z.lxor_comm. }
    set (zB2 := t0_bandSU zB (A + 6 + L) (zlength content - 6 - L) (t0_seedSU L (to_bytes config)) L) in *.
    assert (BD2 : rw_cells psegsUS m2 (usp - 1184 + 64) (band_ofSU zB2)).
    { apply (T2f _ _ BD). unfold band_ofSU. cbn. pose proof ATOP_lo as AL0. unfold PAEF_EXT, PAEF_BLOCK. lia. }
    assert (STC2 : rw_cells psegsUS m2 PDSL_STATICS [C1 (Z_to_bv 8 1); CB 3 p1; C1 (Z_to_bv 8 0); CB 3 p2; C8 (wz 0); C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 48 (repeat (Z_to_bv 8 0) 48)]).
    { apply (T2f _ _ ltac:(apply (T1f _ _ STC); cbn; pose proof ATOP_lo; unfold PDSL_STATICS; lia)). cbn. unfold PAEF_EXT, PAEF_BLOCK, PDSL_STATICS. lia. }
    assert (UP2 : stdout_ptr_cells m2).
    { unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in UP |- *. destruct UP as [Ua Ub].
      split; [apply (T2f _ _ ltac:(apply (T1f _ _ Ua); cbn; lia)); cbn; unfold PAEF_EXT, PAEF_BLOCK; lia| apply (T2f _ _ ltac:(apply (T1f _ _ Ub); cbn; lia)); cbn; unfold PAEF_EXT, PAEF_BLOCK; lia]. }
    rewrite EC0.
    eapply (tr_T1SU _ (usp - 1184) c0 (A + 2) zB2 1 0 0 0 0 0 p1 p2 (repeat (Z_to_bv 8 0) 48) m2 FR fc);
      [lia| lia| exact SPF16| exact C0R| lia| lia| lia| exact LP1| exact LP2| apply repeat_length| exact BD2
      | unfold statics_cells, wz; unfold wz in STC2; exact STC2| exact UP2| exact MI2|].
    intros m3 y11 y12' y13' y14 y15 BD3 STC3 UP3 MU3 WM3 MI3. apply evt_done. unfold PDSL_STATICS in MU3, STC3.
    assert (T3f : forall A1 cs, rw_cells psegsUS m2 A1 cs ->
              disjoint_from [(usp - 1184 + 64, usp - 1184 + 192); (PDSL_STATICS, PDSL_STATICS + 8)] A1 (Z.of_nat (cells_size cs)) ->
              rw_cells psegsUS m3 A1 cs).
    { intros A1 cs H D. eapply rw_cells_transport; [exact H| exact MU3| exact WM3| exact D]. }
    unfold PDSL_STATICS in T3f.
     
    assert (HP1 : RHEAP st LB m1).
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU1| exact WM1|]. constructor; [left; cbn; lia| constructor]. }
    assert (HP2 : RHEAP st LB m2).
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP1| exact MU2| exact WM2|]. unfold rclient_write_ok, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP, PAEF_EXT, PAEF_BLOCK.
      constructor; [left; cbn; lia|]. constructor; [right; left; cbn; lia|]. constructor; [right; left; cbn; lia| constructor]. }
    assert (HP3 : RHEAP st LB m3).
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP2| exact MU3| exact WM3|]. unfold rclient_write_ok, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP, PDSL_STATICS.
      constructor; [left; cbn; lia|]. constructor; [right; left; cbn; lia| constructor]. }
     
    assert (EK : t1_kSU c0 (A + 2) zB2 = t_sconstSU A L content config).
    { unfold zB2, t1_kSU, t0_bandSU, t_sconstSU. cbn [nth]. rewrite ESEED. reflexivity. }
    rewrite EK in BD3.
    exists (bv_unsigned s10).
    do 17 eexists. exists FR, fc, m3, (PSLSU 0).
    split.
    { unfold hregsSU, slregsSU, wz, SU_VH_END, SU_VH_OFF, SU_TR_FRAME. cbn [ac_sp ac_gp ac_cfg].
      rewrite !MState.Z_to_bv_bv_unsigned. fold usp. reflexivity. }
    split; [exact FRM|].
    split.
    {  
      cbn [Z.eqb] in STC3.
      assert (HB4 : A + cap <= lo) by lia. assert (HB5 : A + cap <= AddrUS.img_lo \/ AddrUS.img_hi <= A) by lia.
      eapply (rephead_TSU st LB p A cap L AB lo usp (bv_unsigned gp) bitmap (t_sconstSU A L content config) _ config payload errv m m1 m2 m3 vjunk p1 p2 rest);
        [reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
        | lia| lia| lia| lia| exact HB4| exact HB5| lia| unfold zlength; rewrite CLEN; lia| rewrite PLEN; unfold zlength in *; lia
        | exact MU1| exact WM1| exact MU2| exact WM2| exact MU3| exact WM3| exact VJ| exact LP1| exact LP2| exact STC3| exact HP3
        | exact AEFa| exact AEFb| exact LC2| exact LR2| exact EX2| exact SO| exact PAYB| exact CFGB| exact ERR| exact UP3| exact UR| exact SYZ
        | exact NRB| exact MI3| exact ST2| exact AUX]. }
    split.
    {  
      split; [| split; [| split]].
      - exists scr. cbn [ac_sp]. unfold SU_TR_FRAME. fold usp. apply (T3f _ _ ltac:(apply (T2f _ _ SC); cbn; unfold PAEF_EXT, PAEF_BLOCK; lia)). cbn. unfold PDSL_STATICS. lia.
      - unfold SUCONSTS. cbn [ps_af ac_sp ac_k]. unfold SU_TR_FRAME, SU_BAND_OFF. fold usp. exact BD3.
      - exists line. cbn [ac_sp]. unfold SU_TR_FRAME, SU_S_OFF. fold usp. apply (T3f _ _ ltac:(apply (T2f _ _ LN); cbn; unfold PAEF_EXT, PAEF_BLOCK; lia)). cbn. unfold PDSL_STATICS. lia.
      - unfold sv_cellsSU. cbn [sv27 sv26 sv25 sv24 sv23 sv22 sv21 sv20 sv19 sv18 sv9 sv8 sv1 ac_sp]. unfold SU_TR_FRAME, SU_SAVES_OFF. fold usp.
        apply (T3f _ _ ltac:(apply (T2f _ _ SV); cbn; unfold PAEF_EXT, PAEF_BLOCK; lia)). cbn. unfold PDSL_STATICS. lia. }
    split.
    {  
      unfold slots_invSU, t_sconstSU. cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed ac_k ac_cfg ac_pay k_prog k_cfg k_repeats k_terse k_step_max]. fold c0.
      split; [exact C0R|]. split; [reflexivity|]. split; [reflexivity|]. split; [symmetry; exact PLEN|]. split; [unfold zlength; rewrite CLEN; lia|].
      split. { unfold cfg_repeats. rewrite land3_mod4SU by exact C0R. lia. }
      split; [apply cfg_terse_testbitSU; exact C0R|]. split; [apply cfg_step_max_shiftlSU; exact C0R| reflexivity]. }
    split; [reflexivity|].
    split.
    {  
      unfold spctx_okSU, suactx_ok. cbn [ac_sp ac_lo ac_ab ac_buf ac_lb ac_cfg ac_pay ac_k pk_cfg blk_addr blk_size fst snd k_prog k_cfg k_repeats k_terse k_step_max t_sconstSU].
      unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME.
      split. { split; [exact SPF16|]. split; [exact CE|]. split; [lia|]. split; [lia|]. split; [exact AB47|]. split; [exact INB| reflexivity]. }
      split; [lia|]. split; [unfold zlength; rewrite CLEN; lia|]. split; [rewrite PLEN; unfold zlength in *; lia|]. split; [exact CAP|].
      split; [exact FBP|]. split; [exact FBCF|]. split; [pose proof (Z.mod_pos_bound c0 4 ltac:(lia)); lia|].
      rewrite <- cfg_step_max_shiftlSU by exact C0R. pose proof (cfg_scale2_cases c0 C0R) as CC. unfold cfg_step_max.
      destruct CC as [E|[E|[E|E]]]; rewrite E; [left| right; left| right; right; left| right; right; right]; reflexivity. }
     
    eapply presSU_trans; [| eapply presSU_trans].
    - eapply (presSU_of_munch2 _ st []); cbn [ac_lb ac_lo ac_sp]; [rewrite app_nil_r; exact HP| exact CE| unfold SU_TR_FRAME; lia| exact MU1| exact WM1|].
      constructor; [left; cbn; unfold SU_TR_FRAME; lia| constructor].
    - eapply (presSU_of_munch2 _ st []); cbn [ac_lb ac_lo ac_sp]; [rewrite app_nil_r; exact HP1| exact CE| unfold SU_TR_FRAME; lia| exact MU2| exact WM2|].
      unfold PLIB_W_LO, PLIB_W_HI, PAEF_EXT, PAEF_BLOCK. constructor; [left; cbn; unfold SU_TR_FRAME; lia|]. constructor; [right; cbn; lia|]. constructor; [right; cbn; lia| constructor].
    - eapply (presSU_of_munch2 _ st []); cbn [ac_lb ac_lo ac_sp]; [rewrite app_nil_r; exact HP2| exact CE| unfold SU_TR_FRAME; lia| exact MU3| exact WM3|].
      unfold PLIB_W_LO, PLIB_W_HI, PDSL_STATICS. constructor; [left; cbn; unfold SU_TR_FRAME; lia|]. constructor; [right; cbn; lia| constructor].
  Qed.
End FrTSU.
