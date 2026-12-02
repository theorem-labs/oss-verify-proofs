(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import F_memset F_memcpy Stdio_kit F_syscalls StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_pop_arg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Printf_mlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface F_printf_core F_vfprintf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_snfile F_sn_write F_fwritex_sn F_vfprintf_sn.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_snfile2L F_sn_write2L F_fwritex_sn2L F_vsnprintf ArgsOkD F_vfprintf_sn3L.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg Stdio_kit2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import StoreFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac lia ::= lia3.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Definition vsnprintfd_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (D n A VA : Z) (junk : list byte) (fmt : list Z) (slots : list word) (args : list parg) (ps : list (list Z)) (r : Z)
         (lo : Z) (canary : word),
    let q := bv_unsigned sp in
    a0 = Z_to_bv 64 D -> a1 = Z_to_bv 64 n -> a2 = Z_to_bv 64 A -> a3 = Z_to_bv 64 VA ->
    rw_cells psegsUS m D [CB (Z.to_nat n) junk] ->
    bytes_at psegsUS m A (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt -> pass1_ok fmt = true ->
    va_area m VA slots -> args_okd D n m lo q slots args ->
    printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] ->
    stk psegsUS m lo q -> (lo <= q - VSN_DEPTH) -> (GLOBALS_TOP <= lo) ->
    ssp_cells m canary -> mem_inv psegsUS m -> frm0 fc ->
    (65536 <= A) -> (A + zlength fmt <= STATIC_SPLIT) ->
    (1 <= n) -> (q <= D) -> (D + n <= 2^47) ->
    (q <= VA) -> (VA + 8 * zlength slots <= 2^64) ->
    (D + n <= VA \/ VA + 8 * zlength slots <= D) ->
    evt psegsUS (vsnprintf_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D n r (concat ps) lo canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 VSNPRINTF) fc None m (seg_rom psegsUS)).

Theorem vsnprintfd_proof : vsnprintfd_stmt.
Proof.
  unfold vsnprintfd_stmt. intros until canary. cbv zeta.
  intros -> -> -> -> DST BY HF P1 VAA AOK PP FPC ST LO GLO SSP MI FRM HA0 HA Hn HD HDhi HVA VAHI SEPD.
  unfold VSN_DEPTH, GLOBALS_TOP, STATIC_SPLIT, VSNPRINTF in *.
  pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
  pose proof (rw_cells_bound _ _ _ _ DST) as DB. cbn [cells_size csize Nat.add] in DB.
  pose proof (rw_CB_length _ _ _ _ DST) as LJ.
  pose proof (bytes_at_bound _ _ _ _ BY) as AB. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_core_common.zb_length fmt) as LZB. rewrite LZB in AB.
  pose proof (u64s_length slots) as LU. unfold va_area in VAA. unfold zlength in *.
  destruct SSP as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2. cbv delta [psegsUS] in SSP1, SSP2. fold psegsUS in SSP1, SSP2.
  pose proof (munch_refl [(lo, bv_unsigned sp); (D, D + n)]%Z m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  carve_frame 304%nat ST.
  do 5 zs. do 4 zs.
  zs. zs. zs. zs. zs.
  if_cases K1; zify_cond K1. { exfalso. rewrite ?unsigned_lit in K1 by lia. clear -K1 Hn. lia. }
  zs. zs. zs. zs. zs.
  replace (n <? n + -1) with false by (symmetry; apply Z.ltb_ge; lia).
  change (Z.land (Z.b2z false + -1) 18446744073709551615)%Z with 18446744073709551615%Z.
  replace (Z.land 18446744073709551615 (n + -1))%Z with (n + -1)%Z
    by (rewrite Z.land_comm; change 18446744073709551615%Z with (Z.ones 64); rewrite Z.land_ones, Z.mod_small by lia; reflexivity).
  zs. zs. zs. zs. zs.
  match goal with H : rw_cells _ _ (bv_unsigned sp + -304)%Z (CB 232 ?j :: _) |- _ => rename H into FRv; set (j0 := j) in FRv; clearbody j0 end.
  lazymatch type of FRv with rw_cells _ _ _ [_; _; _; CB 8 ?j; _; _; _; _; _; _] => set (j8 := j) in FRv; clearbody j8 end.
  apply (proj1 (rw_cells_app psegsUS _ _ [_] _)) in FRv. destruct FRv as [FZ FRv]. cbn [cells_size csize Nat.add app] in FRv.
  replace (bv_unsigned sp + -304 + Z.of_nat 232)%Z with (bv_unsigned sp + -72)%Z in FRv by lia.
  zs. eapply evt_cut.
  { eapply memset_spec; rewrite ?unsigned_lit by lia; [ | eassumption ]. cbn [Z.to_nat Pos.to_nat Pos.iter_op Nat.add]. exact FZ. }
  cbv beta. intros ms' P. unfold memset_post in P. rewrite !unsigned_lit in P by lia.
  destruct P as (x5 & x6 & x7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28 & x29 & x30 & x31 & m2 & -> & MUc & WMc & MI2 & FZ').
  clear FZ.
  lazymatch type of MUc with munch _ ?mm _ => transport_after_call psegsUS mm m2 MUc WMc; clear MUc WMc; try clear MI end.
  fix_ret.
  pose proof (rw_cells_recast3 _ _ _
    [C4 z64; C4 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64;
     C8 z64; C8 z64; C4 z64; C4 z64; C8 z64; C4 z64; C4 z64; C4 z64; C4 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64]
    FZ' ltac:(cbn [cells_wf cell_wf app]; repeat split) ltac:(vm_compute; reflexivity)) as FC. clear FZ'.
  do 10 zs.
  c4_eqv FC 20%nat (Z_to_bv 64 4294967295). c4_eqv FC 21%nat (Z_to_bv 64 4294967295).
  replace (bv_unsigned sp + -72)%Z with (bv_unsigned sp + -304 + 232)%Z in FC by lia.
  pose proof (u8arr_of_rw_cells _ _ _ _ _ DST) as DA. clear DST.
  pose proof (u8arr_store_ok psegsUS _ _ _ 0%Z (Z_to_bv 64 D) DA ltac:(rewrite LJ; lia) ltac:(unfold wa; f_equal; lia)) as SOK.
  zs. rewrite ?le1_zero. replace (Z_to_bv 64 D) with (wa (D + 0)) by (unfold wa; f_equal; lia).
  pose proof (u8arr_write psegsUS _ _ _ 0%Z (Z_to_bv 8 0) DA ltac:(rewrite LJ; lia)) as DA2. clear DA. store_done.
  pose proof (rw_cells_of_u8arr _ _ _ _ DA2) as DST. rewrite upd_length, LJ in DST. clear DA2.
  assert (DST1 : forall mm, rw_cells psegsUS mm D [CB (Z.to_nat n) (upd junk (Z.to_nat 0) (Z_to_bv 8 0))] ->
                            rw_cells psegsUS mm D [CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n + -1)) (skipn 1 junk)]).
  { intros mm HH. eapply rw_cells_recast3; [exact HH | cbn [cells_wf cell_wf length]; rewrite length_skipn, LJ; repeat split; lia |].
    cbn [cells_bytes cbytes app]. rewrite upd_firstn_skipn by (rewrite LJ; lia). change (firstn (Z.to_nat 0) junk) with (@nil byte). change (S (Z.to_nat 0)) with 1%nat. cbn [Datatypes.app]. rewrite app_nil_r. reflexivity. }
  apply DST1 in DST. clear DST1.
  zs. zs. zs.
  apply (proj1 (rw_cells_app psegsUS _ _ [_;_] _)) in FRv. destruct FRv as [CKC FRv]. cbn [cells_size csize Nat.add app] in FRv.
  replace (bv_unsigned sp + -72 + Z.of_nat 16)%Z with (bv_unsigned sp + -56)%Z in FRv by lia.
  pose proof vfprintf_sn_proof as VF. unfold vfprintf_sn_stmt in VF.
  zs. eapply evt_cut.
  { eapply VF with (Fp := bv_unsigned sp + -304) (D := D) (n0 := n + -1) (bufp := bv_unsigned sp + -49) (A := A) (VA := VA)
                   (junkD := skipn 1 junk) (fmt := fmt) (slots := slots) (args := args) (ps := ps) (r := r) (lo := lo) (canary := canary);
      clear VF; rewrite ?unsigned_lit by lia; unfold VF_FRAME, VF_DEPTH, PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT, SNB_OFF, SNSPAN, zlength.
    all: try reflexivity.
    all: try lia.
    all: first [ unfold snfile_cells; exact FC
               | eapply rwc_eq; [exact CKC | lia]
               | exact DST | exact BY | exact HF | exact P1 | exact VAA | exact PP | exact FPC
               | replace (n + -1 + 1)%Z with n by lia; eapply args_okd_relayout; [eapply args_okd_frame; [exact AOK | exact MU] | lia | lia | lia | lia | lia | lia | lia]
               | match goal with |- stk _ _ _ _ => assumption end
               | split; [exact SSP1 | exact SSP2] | exact FRM | assumption
               | match goal with |- ?g => idtac "VF-OPEN:" g end ]. }
  cbv beta. intros ms' P. clear VF.
  unfold vfprintf_sn_post in P. cbv zeta in P. rewrite !unsigned_lit in P by lia.
  destruct P as (y5 & y6 & y7 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y28 & y29 & y30 & y31 & Ft & fc' & modew & junkD' & m3 & -> & MUc & WMc & MI3 & FRM' & FOK & ST3 & SSP3 & FC3 & CK3 & DST3).
  clear FC CKC DST AOK VAA BY.
  lazymatch type of MUc with munch _ ?mm _ => transport_after_call psegsUS mm m3 MUc WMc; clear MUc WMc; try clear MI2 end.
  fix_ret.
  clear SSP1 SSP2. destruct SSP3 as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2. cbv delta [psegsUS] in SSP1, SSP2. fold psegsUS in SSP1, SSP2.
  zs. zs. zs. if_cases Kc; zify_cond Kc. { exfalso. clear -Kc. apply Kc. reflexivity. }
  do 7 zs.
  unfold snfile_cells in FC3.
  lazymatch goal with FJ : rw_cells _ ?mm (bv_unsigned sp + -304)%Z ?fcells, CK : rw_cells _ ?mm (bv_unsigned sp + -304 + 232)%Z ?ckcells,
                      FR : rw_cells _ ?mm (bv_unsigned sp + -56)%Z ?rest |- _ =>
    assert (FALL : rw_cells psegsUS mm (bv_unsigned sp + -304) (fcells ++ ckcells ++ rest));
    [ apply (proj2 (rw_cells_app psegsUS _ _ _ _)); split; [exact FJ|];
      apply (proj2 (rw_cells_app psegsUS _ _ _ _)); split; [cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact CK | lia] |];
      cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact FR | lia]
    | clear FJ CK FR ] end.
  cbn [app] in FALL.
  release_frame FALL ST3 (bv_unsigned sp).
  apply evt_done. unfold vsnprintf_post. cbv zeta. repeat (lazymatch goal with |- ex _ => eexists end).
  split; [cbv delta [mkR]; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI3|]. split; [exact FRM'|]. split; [exact FOK|].
  split; [exact ST3|].
  split; [split; [exact SSP1 | exact SSP2]|].
  replace (n - 1)%Z with (n + -1)%Z by lia. exact DST3.
Qed.

Definition vsnprintf3_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (D n : Z) (r : Z) (o : list Z) (junk : list byte) (lo : Z) (canary : word) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (m' : mem),
    let k := Z.min (zlength o) (n - 1) in
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             Ft (ret_pc ra) fc' None m' (seg_rom psegsUS)
    /\ munch [(lo, bv_unsigned sp); (D, D + n)] m m' /\ wmono psegsUS m m' /\ mem_inv psegsUS m'
    /\ frm0 fc'
    /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
    /\ stk psegsUS m' lo (bv_unsigned sp)
    /\ ssp_cells m' canary
    /\ rw_cells psegsUS m' D [CB (Z.to_nat k) (zb (firstn (Z.to_nat k) o)); CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n - 1 - k)) (skipn (Z.to_nat k) (skipn 1 junk))].

Definition vsnprintf3_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (D n A VA : Z) (junk : list byte) (fmt : list Z) (slots : list word) (args : list parg) (ps : list (list Z)) (r : Z)
         (lo : Z) (canary : word),
    let q := bv_unsigned sp in
    a0 = Z_to_bv 64 D -> a1 = Z_to_bv 64 n -> a2 = Z_to_bv 64 A -> a3 = Z_to_bv 64 VA ->
    rw_cells psegsUS m D [CB (Z.to_nat n) junk] ->
    bytes_at psegsUS m A (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt -> pass1_ok fmt = true ->
    va_area m VA slots -> args_okd D n m lo q slots args ->
    printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] ->
    stk psegsUS m lo q -> (lo <= q - VSN_DEPTH) -> (GLOBALS_TOP <= lo) ->
    ssp_cells m canary -> mem_inv psegsUS m -> frm0 fc ->
    (65536 <= A) -> (A + zlength fmt <= STATIC_SPLIT) ->
    (1 <= n) -> (0 < D /\ D + n <= AddrUS.img_lo) -> (D + n <= lo) -> (q <= 2^47) ->
    (q <= VA) -> (VA + 8 * zlength slots <= 2^64) ->
    evt psegsUS (vsnprintf3_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D n r (concat ps) junk lo canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 VSNPRINTF) fc None m (seg_rom psegsUS)).

Theorem vsnprintf3_proof : vsnprintf3_stmt.
Proof.
  unfold vsnprintf3_stmt. intros until canary. cbv zeta.
  intros -> -> -> -> DST BY HF P1 VAA AOK PP FPC ST LO GLO SSP MI FRM HA0 HA Hn HD HDlo HDhi HVA VAHI.
  unfold VSN_DEPTH, GLOBALS_TOP, STATIC_SPLIT, VSNPRINTF in *.
  pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
  pose proof (rw_cells_bound _ _ _ _ DST) as DB. cbn [cells_size csize Nat.add] in DB.
  pose proof (rw_CB_length _ _ _ _ DST) as LJ.
  pose proof (bytes_at_bound _ _ _ _ BY) as AB. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_core_common.zb_length fmt) as LZB. rewrite LZB in AB.
  pose proof (u64s_length slots) as LU. unfold va_area in VAA. unfold zlength in *.
  destruct SSP as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2. cbv delta [psegsUS] in SSP1, SSP2. fold psegsUS in SSP1, SSP2.
  pose proof (munch_refl [(lo, bv_unsigned sp); (D, D + n)]%Z m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  carve_frame 304%nat ST.
  do 5 zs. do 4 zs.
  zs. zs. zs. zs. zs.
  if_cases K1; zify_cond K1. { exfalso. rewrite ?unsigned_lit in K1 by lia. clear -K1 Hn. lia. }
  zs. zs. zs. zs. zs.
  replace (n <? n + -1) with false by (symmetry; apply Z.ltb_ge; lia).
  change (Z.land (Z.b2z false + -1) 18446744073709551615)%Z with 18446744073709551615%Z.
  replace (Z.land 18446744073709551615 (n + -1))%Z with (n + -1)%Z
    by (rewrite Z.land_comm; change 18446744073709551615%Z with (Z.ones 64); rewrite Z.land_ones, Z.mod_small by lia; reflexivity).
  zs. zs. zs. zs. zs.
  match goal with H : rw_cells _ _ (bv_unsigned sp + -304)%Z (CB 232 ?j :: _) |- _ => rename H into FRv; set (j0 := j) in FRv; clearbody j0 end.
  lazymatch type of FRv with rw_cells _ _ _ [_; _; _; CB 8 ?j; _; _; _; _; _; _] => set (j8 := j) in FRv; clearbody j8 end.
  apply (proj1 (rw_cells_app psegsUS _ _ [_] _)) in FRv. destruct FRv as [FZ FRv]. cbn [cells_size csize Nat.add app] in FRv.
  replace (bv_unsigned sp + -304 + Z.of_nat 232)%Z with (bv_unsigned sp + -72)%Z in FRv by lia.
  zs. eapply evt_cut.
  { eapply memset_spec; rewrite ?unsigned_lit by lia; [ | eassumption ]. cbn [Z.to_nat Pos.to_nat Pos.iter_op Nat.add]. exact FZ. }
  cbv beta. intros ms' P. unfold memset_post in P. rewrite !unsigned_lit in P by lia.
  destruct P as (x5 & x6 & x7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28 & x29 & x30 & x31 & m2 & -> & MUc & WMc & MI2 & FZ').
  clear FZ.
  lazymatch type of MUc with munch _ ?mm _ => transport_after_call psegsUS mm m2 MUc WMc; clear MUc WMc; try clear MI end.
  fix_ret.
  pose proof (rw_cells_recast3 _ _ _
    [C4 z64; C4 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64;
     C8 z64; C8 z64; C4 z64; C4 z64; C8 z64; C4 z64; C4 z64; C4 z64; C4 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64]
    FZ' ltac:(cbn [cells_wf cell_wf app]; repeat split) ltac:(vm_compute; reflexivity)) as FC. clear FZ'.
  do 10 zs.
  c4_eqv FC 20%nat (Z_to_bv 64 4294967295). c4_eqv FC 21%nat (Z_to_bv 64 4294967295).
  replace (bv_unsigned sp + -72)%Z with (bv_unsigned sp + -304 + 232)%Z in FC by lia.
  pose proof (u8arr_of_rw_cells _ _ _ _ _ DST) as DA. clear DST.
  pose proof (u8arr_store_ok psegsUS _ _ _ 0%Z (Z_to_bv 64 D) DA ltac:(rewrite LJ; lia) ltac:(unfold wa; f_equal; lia)) as SOK.
  zs. rewrite ?le1_zero. replace (Z_to_bv 64 D) with (wa (D + 0)) by (unfold wa; f_equal; lia).
  pose proof (u8arr_write psegsUS _ _ _ 0%Z (Z_to_bv 8 0) DA ltac:(rewrite LJ; lia)) as DA2. clear DA. store_done.
  pose proof (rw_cells_of_u8arr _ _ _ _ DA2) as DST. rewrite upd_length, LJ in DST. clear DA2.
  assert (DST1 : forall mm, rw_cells psegsUS mm D [CB (Z.to_nat n) (upd junk (Z.to_nat 0) (Z_to_bv 8 0))] ->
                            rw_cells psegsUS mm D [CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n + -1)) (skipn 1 junk)]).
  { intros mm HH. eapply rw_cells_recast3; [exact HH | cbn [cells_wf cell_wf length]; rewrite length_skipn, LJ; repeat split; lia |].
    cbn [cells_bytes cbytes app]. rewrite upd_firstn_skipn by (rewrite LJ; lia). change (firstn (Z.to_nat 0) junk) with (@nil byte). change (S (Z.to_nat 0)) with 1%nat. cbn [Datatypes.app]. rewrite app_nil_r. reflexivity. }
  apply DST1 in DST. clear DST1.
  zs. zs. zs.
  apply (proj1 (rw_cells_app psegsUS _ _ [_;_] _)) in FRv. destruct FRv as [CKC FRv]. cbn [cells_size csize Nat.add app] in FRv.
  replace (bv_unsigned sp + -72 + Z.of_nat 16)%Z with (bv_unsigned sp + -56)%Z in FRv by lia.
  pose proof vfprintf_sn3_proof as VF. unfold vfprintf_sn3_stmt in VF.
  zs. eapply evt_cut.
  { eapply VF with (Fp := bv_unsigned sp + -304) (D := D) (n0 := n + -1) (bufp := bv_unsigned sp + -49) (A := A) (VA := VA)
                   (junkD := skipn 1 junk) (fmt := fmt) (slots := slots) (args := args) (ps := ps) (r := r) (lo := lo) (canary := canary);
      clear VF; rewrite ?unsigned_lit by lia; unfold VF_FRAME, VF_DEPTH, PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT, SNB_OFF, SNSPAN, zlength.
    all: try reflexivity.
    all: try lia.
    all: first [ unfold snfile_cells; exact FC
               | eapply rwc_eq; [exact CKC | lia]
               | exact DST | exact BY | exact HF | exact P1 | exact VAA | exact PP | exact FPC
               | replace (n + -1 + 1)%Z with n by lia; eapply args_okd_relayout; [eapply args_okd_frame; [exact AOK | exact MU] | lia | lia | lia | lia | lia | lia | lia]
               | match goal with |- stk _ _ _ _ => assumption end
               | split; [exact SSP1 | exact SSP2] | exact FRM | assumption
               | match goal with |- ?g => idtac "VF-OPEN:" g end ]. }
  cbv beta. intros ms' P. clear VF.
  unfold vfprintf_sn3_post in P. cbv zeta in P. rewrite !unsigned_lit in P by lia.
  destruct P as (y5 & y6 & y7 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y28 & y29 & y30 & y31 & Ft & fc' & modew & m3 & -> & MUc & WMc & MI3 & FRM' & FOK & ST3 & SSP3 & FC3 & CK3 & DST3).
  clear FC CKC DST AOK VAA BY.
  lazymatch type of MUc with munch _ ?mm _ => transport_after_call psegsUS mm m3 MUc WMc; clear MUc WMc; try clear MI2 end.
  fix_ret.
  clear SSP1 SSP2. destruct SSP3 as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2. cbv delta [psegsUS] in SSP1, SSP2. fold psegsUS in SSP1, SSP2.
  zs. zs. zs. if_cases Kc; zify_cond Kc. { exfalso. clear -Kc. apply Kc. reflexivity. }
  do 7 zs.
  unfold snfile_cells in FC3.
  lazymatch goal with FJ : rw_cells _ ?mm (bv_unsigned sp + -304)%Z ?fcells, CK : rw_cells _ ?mm (bv_unsigned sp + -304 + 232)%Z ?ckcells,
                      FR : rw_cells _ ?mm (bv_unsigned sp + -56)%Z ?rest |- _ =>
    assert (FALL : rw_cells psegsUS mm (bv_unsigned sp + -304) (fcells ++ ckcells ++ rest));
    [ apply (proj2 (rw_cells_app psegsUS _ _ _ _)); split; [exact FJ|];
      apply (proj2 (rw_cells_app psegsUS _ _ _ _)); split; [cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact CK | lia] |];
      cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact FR | lia]
    | clear FJ CK FR ] end.
  cbn [app] in FALL.
  release_frame FALL ST3 (bv_unsigned sp).
  apply evt_done. unfold vsnprintf3_post. cbv zeta. repeat (lazymatch goal with |- ex _ => eexists end).
  split; [cbv delta [mkR]; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI3|]. split; [exact FRM'|]. split; [exact FOK|].
  split; [exact ST3|].
  split; [split; [exact SSP1 | exact SSP2]|].
  replace (n - 1)%Z with (n + -1)%Z by lia. exact DST3.
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_vsnprintf3.

Definition vsnprintf3L_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (D n A VA : Z) (junk : list byte) (fmt : list Z) (slots : list word) (args : list parg) (ps : list (list Z)) (r : Z)
         (lo : Z) (canary : word),
    let q := bv_unsigned sp in
    a0 = Z_to_bv 64 D -> a1 = Z_to_bv 64 n -> a2 = Z_to_bv 64 A -> a3 = Z_to_bv 64 VA ->
    rw_cells psegsUS m D [CB (Z.to_nat n) junk] ->
    bytes_at psegsUS m A (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt -> pass1_ok fmt = true ->
    va_area m VA slots -> args_okd D n m lo q slots args ->
    printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] ->
    stk psegsUS m lo q -> (lo <= q - VSN_DEPTH) -> (GLOBALS_TOP <= lo) ->
    ssp_cells m canary -> mem_inv psegsUS m -> frm0 fc ->
    (65536 <= A) -> (A + zlength fmt <= STATIC_SPLIT) ->
    (1 <= n) -> (GLOBALS_TOP <= D \/ (0 < D /\ D + n <= AddrUS.img_lo)) -> (D + n <= lo) -> (q <= 2^47) ->
    (q <= VA) -> (VA + 8 * zlength slots <= 2^64) ->
    evt psegsUS (vsnprintf3_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D n r (concat ps) junk lo canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 VSNPRINTF) fc None m (seg_rom psegsUS)).

Theorem vsnprintf3L_proof : vsnprintf3L_stmt.
Proof.
  unfold vsnprintf3L_stmt. intros until canary. cbv zeta.
  intros E0 E1 E2 E3 DST BY HF P1 VAA AOK PP FPC ST LO GLO SSP MI FRM HA0 HA Hn HD HDlo HDhi HVA VAHI.
  destruct HD as [HD | HD].
  - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_vsnprintf3.vsnprintf3_proof ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m D n A VA junk fmt slots args ps r lo canary
             E0 E1 E2 E3 DST BY HF P1 VAA AOK PP FPC ST LO GLO SSP MI FRM HA0 HA Hn HD HDlo HDhi HVA VAHI).
  - exact (vsnprintf3_proof ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m D n A VA junk fmt slots args ps r lo canary
             E0 E1 E2 E3 DST BY HF P1 VAA AOK PP FPC ST LO GLO SSP MI FRM HA0 HA Hn HD HDlo HDhi HVA VAHI).
Qed.
