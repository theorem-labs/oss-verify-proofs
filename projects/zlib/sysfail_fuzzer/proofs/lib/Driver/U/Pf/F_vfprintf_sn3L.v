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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_ifaceL F_printf_coreL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_snfile F_sn_write F_fwritex_sn.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_snfile2L F_sn_write2L F_fwritex_sn2L F_vfprintf_sn.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg Stdio_kit2.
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
Definition vfprintf_sn3_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (Fp D n0 bufp : Z) (r : Z) (o : list Z) (junkD : list byte) (lo : Z) (canary : word) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (modew : word) (m' : mem),
    let k := Z.min (zlength o) n0 in
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             Ft (ret_pc ra) fc' None m' (seg_rom psegsUS)
    /\ munch [(lo, bv_unsigned sp); (Fp, Fp + 248); (D, D + n0 + 1)] m m' /\ wmono psegsUS m m' /\ mem_inv psegsUS m'
    /\ frm0 fc'
    /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
    /\ stk psegsUS m' lo (bv_unsigned sp)
    /\ ssp_cells m' canary
    /\ rw_cells psegsUS m' Fp (snfile_cells (Z_to_bv 64 0) 0 0 0 bufp 0 modew (Fp + 232))
    /\ rw_cells psegsUS m' (Fp + 232) [C8 (Z_to_bv 64 (D + k)); C8 (Z_to_bv 64 (n0 - k))]
    /\ rw_cells psegsUS m' D [CB (Z.to_nat k) (zb (firstn (Z.to_nat k) o)); CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n0 - k)) (skipn (Z.to_nat k) junkD)].

Definition vfprintf_sn3_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (Fp D n0 bufp A VA : Z) (junkD : list byte) (fmt : list Z) (slots : list word) (args : list parg) (ps : list (list Z)) (r : Z)
         (lo : Z) (canary : word),
    a0 = Z_to_bv 64 Fp -> Fp = bv_unsigned sp -> a1 = Z_to_bv 64 A -> a2 = Z_to_bv 64 VA ->
    rw_cells psegsUS m Fp (snfile_cells (Z_to_bv 64 0) 0 0 0 bufp 0 (Z_to_bv 64 0) (Fp + 232)) ->
    rw_cells psegsUS m (Fp + 232) [C8 (Z_to_bv 64 D); C8 (Z_to_bv 64 n0)] ->
    rw_cells psegsUS m D [CB 1 [Z_to_bv 8 0]; CB (Z.to_nat n0) junkD] ->
    bytes_at psegsUS m A (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt -> pass1_ok fmt = true ->
    va_area m VA slots -> args_ok3 Fp (Fp - SNB_OFF) SNSPAN D (n0 + 1) m lo Fp (Fp - VF_FRAME) slots args ->
    printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] ->
    stk psegsUS m lo (bv_unsigned sp) -> (lo <= Fp - VF_DEPTH) -> (GLOBALS_TOP <= lo) ->
    ssp_cells m canary -> mem_inv psegsUS m -> frm0 fc ->
    (65536 <= A) -> (A + zlength fmt <= STATIC_SPLIT) ->
    (0 <= n0) -> (0 < bufp < 2^64) ->
    (0 < D /\ D + n0 + 1 <= AddrUS.img_lo) -> (D + n0 + 1 <= lo) -> (D + n0 + 1 <= 2^47) -> (Fp + 248 <= 2^47) ->
    (Fp + 248 <= VA) -> (VA + 8 * zlength slots <= 2^64) ->
    evt psegsUS (vfprintf_sn3_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F Fp D n0 bufp r (concat ps) junkD lo canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 VFPRINTF) fc None m (seg_rom psegsUS)).

Lemma vfsn3_epilogue :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    forall (F : bvmap 5 word),
    forall (fc : bv 32),
    forall (m : mem),
    forall (Fp D n0 bufp A VA : Z),
    forall (junkD : list byte),
    forall (fmt : list Z),
    forall (slots : list word),
    forall (args : list parg),
    forall (ps : list (list Z)),
    forall (r lo : Z),
    forall (canary : word),
    forall (EFp : Fp = bv_unsigned sp),
    forall (m0 m2 m'' m3 : mem),
    forall (BY : bytes_at psegsUS m3 A (zb fmt)),
    forall (HF : Forall (fun c : Z => 0 <= c < 256) fmt),
    forall (P1 : pass1_ok fmt = true),
    forall (PP : printf_pieces fmt args = Some (ps, r)),
    forall (FPC : fp_calls (length fmt) fmt args = []),
    forall (LO : lo <= Fp - 5552),
    forall (GLO : GLOBALS_TOP <= lo),
    forall (FRM : frm0 fc),
    forall (HA0 : 65536 <= A),
    forall (HA : A + Z.of_nat (length fmt) <= STATIC_SPLIT),
    forall (Hn0 : 0 <= n0),
    forall (Hbufp : 0 < bufp < 2 ^ 64),
    forall (HD : 0 < D /\ D + n0 + 1 <= AddrUS.img_lo),
    forall (HDlo : D + n0 + 1 <= lo),
    forall (HDhi : D + n0 + 1 <= 2 ^ 47),
    forall (HFhi : Fp + 248 <= 2 ^ 47),
    forall (HVA : Fp + 248 <= VA),
    forall (VAHI : VA + 8 * Z.of_nat (length slots) <= 2 ^ 64),
    forall (Rq : 0 <= bv_unsigned sp < 2 ^ 64),
    forall (AB : 0 <= A /\ A + Z.of_nat (length fmt) <= 2 ^ 64),
    forall (LZB : length (zb fmt) = length fmt),
    forall (LU : length (u64s slots) = (8 * length slots)%nat),
    forall (BD : 0 <= D /\ D + Z.of_nat (Datatypes.S (Z.to_nat n0 + 0)) <= 2 ^ 64),
    forall (LJD : length junkD = Z.to_nat n0),
    forall (MU : munch [(lo, bv_unsigned sp); (Fp, Fp + 248); (D, D + n0 + 1)] m m3),
    forall (WM : wmono psegsUS m m3),
    forall (LR : r = zlength (concat ps)),
    forall (LR0 : 0 <= r),
    forall (junk : list byte),
    let B : Z := bv_unsigned sp + -352 in
    forall (junk0 jB : list byte),
    forall (AP2 : rw_cells psegsUS m3 (bv_unsigned sp + -360) [C8 (Z_to_bv 64 VA)]),
    forall (jb jn : list byte),
    forall (x5 x6 x7 b1 b2 b3 b4 b5 b6 b7 x28 x29 x30 x31 x5' x6' x7' c1 c2 c3 c4 c5 c6 c7 x28' x29' x30' x31' mode' : word),
    forall (MIt : mem_inv psegsUS m''),
    forall (LJB : length jb = 80%nat),
    forall (VFL : Z.of_nat (cells_size [CB 168 jn; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 canary; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]) = 272),
    forall (y5 y6 y7 d1 d2 d3 d4 d5 d6 d7 y28 y29 y30 y31 : word),
    forall (Ft : bvmap 5 word),
    forall (fc' : bv 32),
    forall (apv : word),
    forall (MI3 : mem_inv psegsUS m3),
    forall (FRM' : frm0 fc'),
    forall (FOK : forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k),
    forall (ST3 : stk psegsUS m3 lo (bv_unsigned sp + -368)),
    forall (flushed buffered : list Z),
    forall (junkB junkD3 : list byte),
    forall (Eo : concat ps = flushed ++ buffered),
    forall (RNGo : Forall (fun c : Z => 0 <= c < 256) (concat ps)),
    forall (LBuf : Z.of_nat (length buffered) <= 80),
    forall (FC3 : rw_cells psegsUS m3 Fp [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 (Fp - 352 + 80)); C8 (Z_to_bv 64 (Fp - 352 + zlength buffered)); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 (Fp - 352)); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 SN_WRITE); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 (Fp - 352)); C8 (Z_to_bv 64 80); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 mode'; C4 (Z_to_bv 64 4294967295); C4 (Z_to_bv 64 4294967295); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 (Fp + 232)); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]),
    forall (BUF3 : rw_cells psegsUS m3 (Fp - 352) [CB (length buffered) (zb buffered); CB (80 - length buffered) junkB]),
    forall (k : Z),
    forall (Ek : k = Z.min (Z.of_nat (length flushed)) n0),
    forall (CK3 : rw_cells psegsUS m3 (Fp + 232) [C8 (Z_to_bv 64 (D + k)); C8 (Z_to_bv 64 (n0 - k))]),
    forall (DSTk : rw_cells psegsUS m3 D [CB (Z.to_nat k) (zb (firstn (Z.to_nat k) flushed))]),
    forall (VF3 : rw_cells psegsUS m3 (bv_unsigned sp + -272) [CB 168 jn; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 canary; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (VFL3 : Z.of_nat (cells_size [CB 168 jn; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 canary; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]) = 272),
    forall (SSP1 : rw_cells psegsUS m3 AddrUS.a___init_ssp_1 [C8 (Z_to_bv 64 AddrUS.d___stack_chk_guard)]),
    forall (SSP2 : rw_cells psegsUS m3 AddrUS.d___stack_chk_guard [C8 canary]),
    forall (APC3 : rw_cells psegsUS m3 (bv_unsigned sp + -368) [C8 apv]),
    forall (Hr : 0 <= r <= INT_MAX),
    forall (Hk : 0 <= k <= n0 /\ k <= Z.of_nat (length flushed)),
    forall (BD3 : 0 <= D /\ D + Z.of_nat (Z.to_nat k + Datatypes.S (Z.to_nat (n0 - k) + 0)) <= 2 ^ 64),
    forall (LBF : length buffered = length buffered),
    forall (Kb : bufp <> 0),
    forall (DREST1 : rw_cells psegsUS m3 (D + k) [CB (Datatypes.S (Z.to_nat (n0 - k))) (Z_to_bv 8 0 :: junkD3)]),
    forall (PEND : bytes_at psegsUS m3 (Fp - 352) (zb buffered)),
    forall (EJ3 : junkD3 = skipn (Z.to_nat k) junkD),
    forall ms' : machine_state, sn_write_post (Z_to_bv 64 (AddrUS.f_vfprintf + 0x128)) (Z_to_bv 64 (bv_unsigned sp + -368)) gp tp (Z_to_bv 64 Fp) (Z_to_bv 64 r) (Z_to_bv 64 AddrUS.d___stack_chk_guard) (Z_to_bv 64 1) (Z_to_bv 64 bufp) (Z_to_bv 64 (Z.land (bv_unsigned (sx32 (Z_to_bv 64 0))) 32)) s6 s7 s8 s9 s10 s11 Ft fc' Fp (D + k) (n0 - k) (Fp - 352) 0 0 (Z_to_bv 64 0) mode' (Fp - 352 + 80) 80 (zb buffered) [] (Datatypes.S (Z.to_nat (n0 - k))) (Z_to_bv 8 0 :: junkD3) lo m3 ms' -> evt psegsUS (vfprintf_sn3_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F Fp D n0 bufp r (concat ps) junkD lo canary m) ms'.
Proof.
  intros ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m Fp D n0 bufp A VA junkD fmt slots args ps r lo canary EFp m0 m2 m'' m3 BY HF P1 PP FPC LO GLO FRM HA0 HA Hn0 Hbufp HD HDlo HDhi HFhi HVA VAHI Rq AB LZB LU BD LJD MU WM LR LR0 junk B junk0 jB AP2 jb jn x5 x6 x7 b1 b2 b3 b4 b5 b6 b7 x28 x29 x30 x31 x5' x6' x7' c1 c2 c3 c4 c5 c6 c7 x28' x29' x30' x31' mode' MIt LJB VFL y5 y6 y7 d1 d2 d3 d4 d5 d6 d7 y28 y29 y30 y31 Ft fc' apv MI3 FRM' FOK ST3 flushed buffered junkB junkD3 Eo RNGo LBuf FC3 BUF3 k Ek CK3 DSTk VF3 VFL3 SSP1 SSP2 APC3 Hr Hk BD3 LBF Kb DREST1 PEND EJ3.
  unfold GLOBALS_TOP, STATIC_SPLIT in *.
  let v := eval vm_compute in (AddrUS.f_vfprintf + 0x128)%Z in change (AddrUS.f_vfprintf + 0x128)%Z with v.
  cbv beta. intros ms' P.
  unfold sn_write_post in P. cbv zeta in P. unfold SNB_OFF in P. rewrite ?unsigned_lit in P by lia.
  destruct P as (z5 & z6 & z7 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & z28 & z29 & z30 & z31 & m4 & -> & MUc & WMc & MI4 & ST4 & FC4 & CK4 & DST4 & PEND4 & _).
  clear FC3 CK3 DREST1 PEND.
  lazymatch type of MUc with munch _ ?mm _ => transport_after_call psegsUS mm m4 MUc WMc; clear MUc WMc end.
  fix_ret.
  unfold snfile_cells in FC4.
  do 3 zs. do 3 zs. do 3 zs.
  zs. zs. zs. zs. zs. zs. zs. zs. if_lit.
  replace (0 <? Fp - 352) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (Z.land (bv_swrap 32 (Z.b2z true + -1)) 18446744073709551615)%Z with 0%Z by (vm_compute; reflexivity).
  replace (Z.land (bv_swrap 32 (Z.b2z (Z.land (bv_unsigned (sx32 (Z_to_bv 64 0))) 32 <? 1) + -1)) 18446744073709551615)%Z with 0%Z by (vm_compute; reflexivity).
  replace (Z.land r 18446744073709551615)%Z with r by (change 18446744073709551615%Z with (Z.ones 64); rewrite Z.land_ones, Z.mod_small by (unfold INT_MAX in Hr; lia); reflexivity).
  rewrite !Z.lor_0_l.
  zs. zs. zs. if_cases Kc; zify_cond Kc. { exfalso. clear -Kc. apply Kc. reflexivity. }
  do 9 zs.
  lazymatch goal with A1 : rw_cells _ ?mm (bv_unsigned sp + -368)%Z _, A2 : rw_cells _ ?mm (bv_unsigned sp + -360)%Z _,
                      BU : rw_cells _ ?mm (Fp - 352)%Z [CB ?n1 ?bb1; CB ?n2 ?bb2], FR : rw_cells _ ?mm (bv_unsigned sp + -272)%Z ?rest |- _ =>
    assert (FALL : rw_cells psegsUS mm (bv_unsigned sp + -368) ([C8 apv] ++ [C8 (Z_to_bv 64 VA)] ++ [CB n1 bb1; CB n2 bb2] ++ rest));
    [ apply (proj2 (rw_cells_app psegsUS _ _ _ _)); split; [exact A1|];
      apply (proj2 (rw_cells_app psegsUS _ _ _ _)); split; [cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact A2 | lia] |];
      apply (proj2 (rw_cells_app psegsUS _ _ _ _)); split; [cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact BU | lia] |];
      cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact FR | lia]
    | clear A1 A2 BU FR ] end.
  cbn [app] in FALL.
  lazymatch goal with ST5 : stk _ _ lo (bv_unsigned sp + -368)%Z |- _ => release_frame FALL ST5 (bv_unsigned sp) end.
  lazymatch goal with H : rw_cells _ _ Fp (C4 (Z_to_bv 64 ?v) :: _) |- _ => replace v with 0%Z in H by (vm_compute; reflexivity); rename H into FC5 end.
  unfold zlength in CK4, DST4. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_core_common.zb_length, ?Z.add_0_r in CK4. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_core_common.zb_length, ?Z.add_0_r, ?app_nil_r in DST4.
  remember (Z.min (n0 - k) (Z.of_nat (length buffered))) as K' eqn:EK'.
  assert (HK' : 0 <= K' <= n0 - k /\ K' <= Z.of_nat (length buffered)) by (destruct (Z.min_spec (n0 - k) (Z.of_nat (length buffered))) as [[? E]|[? E]]; rewrite E in EK'; lia).
  assert (Ek' : Z.min (zlength (concat ps)) n0 = k + K').
  { rewrite Eo. unfold zlength. rewrite length_app, Nat2Z.inj_add.
    destruct (Z.min_spec (Z.of_nat (length flushed)) n0) as [[? E]|[? E]]; rewrite E in Ek;
    destruct (Z.min_spec (n0 - k) (Z.of_nat (length buffered))) as [[? E']|[? E']]; rewrite E' in EK';
    destruct (Z.min_spec (Z.of_nat (length flushed) + Z.of_nat (length buffered)) n0) as [[? E'']|[? E'']]; rewrite E''; lia. }
  apply evt_done. unfold vfprintf_sn3_post. cbv zeta. rewrite Ek'.
  lazymatch goal with D4 : rw_cells _ ?mm (D + k) _ |- _ =>
    exists z5, z6, z7; eexists; eexists; eexists; eexists; eexists; eexists; eexists; exists z28, z29, z30, z31, Ft, fc', mode', mm end.
  split; [cbv delta [mkR]; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact FRM'|]. split; [exact FOK|].
  split; [assumption|].
  split; [split; [exact SSP1 | exact SSP2]|].
  split; [unfold snfile_cells; exact FC5|].
  split. { eapply (fun HH => HH). replace (D + (k + K'))%Z with (D + k + K')%Z by lia. replace (n0 - (k + K'))%Z with (n0 - k - K')%Z by lia. exact CK4. }
  lazymatch goal with DK : rw_cells _ ?mm D [CB (Z.to_nat k) _] |- _ => rename DK into DSTk' end.
  replace (Z.to_nat (k + K')) with (Z.to_nat k + Z.to_nat K')%nat by (clear - Hk HK'; lia).
  rewrite Eo. rewrite zb_firstn, zb_app. rewrite (firstn_app_whole (Z.to_nat k) (Z.to_nat K') (zb flushed) (zb buffered)) by (rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_core_common.zb_length; lia).
  lazymatch goal with |- rw_cells _ _ D (?c1 :: ?rest) => change (c1 :: rest) with ([] ++ [c1] ++ rest) end.
  replace (CB (Z.to_nat k + Z.to_nat K') (firstn (Z.to_nat k) (zb flushed) ++ firstn (Z.to_nat K') (zb buffered)))
    with (CB (cells_size [CB (Z.to_nat k) (firstn (Z.to_nat k) (zb flushed)); CB (Z.to_nat K') (firstn (Z.to_nat K') (zb buffered))])
             (cells_bytes [CB (Z.to_nat k) (firstn (Z.to_nat k) (zb flushed)); CB (Z.to_nat K') (firstn (Z.to_nat K') (zb buffered))]))
    by (cbn [cells_size cells_bytes csize cbytes app]; rewrite Nat.add_0_r, app_nil_r; reflexivity).
  apply rw_cells_merge. cbn [app].
  apply (proj2 (rw_cells_app psegsUS _ _ [_] _)). split; [rewrite <- zb_firstn; exact DSTk'|]. cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r, Z2Nat.id by lia.
  replace (Z.to_nat (n0 - (k + K'))) with (Datatypes.S (Z.to_nat (n0 - k)) - Datatypes.S (Z.to_nat K'))%nat by (clear - HK'; lia).
  assert (ET : skipn (Z.to_nat k + Z.to_nat K') junkD = skipn (Datatypes.S (Z.to_nat K')) (Z_to_bv 8 0 :: junkD3))
    by (rewrite EJ3; cbn [skipn]; rewrite skipn_skipn; f_equal; lia).
  rewrite ET. exact DST4.
Qed.

Lemma vfsn3_from_pass1 :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word)
    (fc : bv 32)
    (m : mem)
    (Fp D n0 bufp A VA : Z)
    (junkD : list byte)
    (fmt : list Z)
    (slots : list word)
    (args : list parg)
    (ps : list (list Z))
    (r lo : Z)
    (canary : word)
    (EFp : Fp = bv_unsigned sp)
    (m0 : mem)
    (FC : rw_cells psegsUS m0 Fp [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 SN_WRITE); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 bufp); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 4294967295); C4 (Z_to_bv 64 4294967295); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 (Fp + 232)); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)])
    (CKC : rw_cells psegsUS m0 (Fp + 232) [C8 (Z_to_bv 64 D); C8 (Z_to_bv 64 n0)])
    (DST : rw_cells psegsUS m0 D [CB 1 [Z_to_bv 8 0]; CB (Z.to_nat n0) junkD])
    (BY : bytes_at psegsUS m0 A (zb fmt))
    (HF : Forall (fun c : Z => 0 <= c < 256) fmt)
    (P1 : pass1_ok fmt = true)
    (VAA : bytes_at psegsUS m0 VA (u64s slots))
    (AOK : args_ok3 Fp (Fp - 352) 600 D (n0 + 1) m lo Fp (Fp - 368) slots args)
    (PP : printf_pieces fmt args = Some (ps, r))
    (FPC : fp_calls (length fmt) fmt args = [])
    (LO : lo <= Fp - 5552)
    (GLO : GLOBALS_TOP <= lo)
    (SSP1 : rw_cells psegsUS m0 AddrUS.a___init_ssp_1 [C8 (Z_to_bv 64 AddrUS.d___stack_chk_guard)])
    (SSP2 : rw_cells psegsUS m0 AddrUS.d___stack_chk_guard [C8 canary])
    (MI : mem_inv psegsUS m0)
    (FRM : frm0 fc)
    (HA0 : 65536 <= A)
    (HA : A + Z.of_nat (length fmt) <= STATIC_SPLIT)
    (Hn0 : 0 <= n0)
    (Hbufp : 0 < bufp < 2 ^ 64)
    (HD : 0 < D /\ D + n0 + 1 <= AddrUS.img_lo)
    (HDlo : D + n0 + 1 <= lo)
    (HDhi : D + n0 + 1 <= 2 ^ 47)
    (HFhi : Fp + 248 <= 2 ^ 47)
    (HVA : Fp + 248 <= VA)
    (VAHI : VA + 8 * Z.of_nat (length slots) <= 2 ^ 64)
    (Rq : 0 <= bv_unsigned sp < 2 ^ 64)
    (AB : 0 <= A /\ A + Z.of_nat (length fmt) <= 2 ^ 64)
    (LZB : length (zb fmt) = length fmt)
    (LU : length (u64s slots) = (8 * length slots)%nat)
    (BD : 0 <= D /\ D + Z.of_nat (Datatypes.S (Z.to_nat n0 + 0)) <= 2 ^ 64)
    (LJD : length junkD = Z.to_nat n0)
    (MU : munch [(lo, bv_unsigned sp); (Fp, Fp + 248); (D, D + n0 + 1)] m m0)
    (WM : wmono psegsUS m m0)
    (MU1 : munch [(lo, Fp); (Fp, Fp + 232)] m m0)
    (PCALL : forall (Q : Z -> list Z -> machine_state -> Prop) (ms : machine_state), Monad.implM psegsUS (printf_model OUT_sn OUTFP_sn fmt args) [] Q ms -> evt psegsUS (Q r (concat ps)) ms)
    (LR : r = zlength (concat ps))
    (LR0 : 0 <= r)
    (junk : list byte)
    (STP : stk psegsUS m0 (bv_unsigned sp + -352) (bv_unsigned sp + -104))
    (ST : stk psegsUS m0 lo (bv_unsigned sp + -368))
    (junk0 jB : list byte)
    (FR : rw_cells psegsUS m0 (bv_unsigned sp + -368) [C8 (Z_to_bv 64 VA); C8 (Z_to_bv 64 VA); CB 248 jB; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 canary; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
  evt psegsUS (vfprintf_sn3_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F Fp D n0 bufp r (concat ps) junkD lo canary m) (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some a5) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 A)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (AddrUS.f_vfprintf + 0x68))) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 A)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (bv_unsigned sp + -272))) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some (Z_to_bv 64 Fp)) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 (bv_unsigned sp + -368))) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -368))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 AddrUS.d___stack_chk_guard)) TEmpty) (Some (Z_to_bv 64 0)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 (bv_unsigned sp + -104))) (TNode TEmpty (Some t5) TEmpty))))) F (Z_to_bv 64 AddrUS.f_printf_core) fc None m0 (seg_rom psegsUS)).
Proof.
  intros ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m Fp D n0 bufp A VA junkD fmt slots args ps r lo canary EFp m0 FC CKC DST BY HF P1 VAA AOK PP FPC LO GLO SSP1 SSP2 MI FRM HA0 HA Hn0 Hbufp HD HDlo HDhi HFhi HVA VAHI Rq AB LZB LU BD LJD MU WM MU1 PCALL LR LR0 junk STP ST junk0 jB FR.
  unfold STATIC_SPLIT, GLOBALS_TOP in *.
  pose proof printf_core1_proof as PC1. unfold printf_core1_stmt in PC1.
  eapply evt_cut.
  { eapply PC1; rewrite ?unsigned_lit by lia; unfold PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT, zlength;
      [ exact BY | exact HF | exact P1 | reflexivity | exact ST | lia | lia | lia
      | unfold ssp_cells, got_ssp, ssp_guard; split; [exact SSP1 | exact SSP2] | assumption | lia | lia | lia ]. }
  cbv beta. intros ms' P. clear PC1. unfold printf_core1_post in P.
  destruct P as (x5 & x6 & x7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28 & x29 & x30 & x31 & m' & -> & MUc & WMc & MIc & STc & SSPc).
  rewrite !unsigned_lit in MUc, STc by lia.
  lazymatch type of MUc with munch _ ?mm _ => transport_after_call psegsUS mm m' MUc WMc; clear MUc WMc; try clear MI end.
  fix_ret.
  clear SSP1 SSP2. destruct SSPc as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2. cbv delta [psegsUS] in SSP1, SSP2. fold psegsUS in SSP1, SSP2.
  zs. if_lit. zs. zs. if_lit. zs. zs. zs. zs. zs. zs. if_lit.
  do 10 zs.
  eapply evt_cut.
  { eapply towrite_sn; rewrite ?unsigned_lit by lia; [ unfold snfile_cells; exact FC | | lia | lia | lia | assumption ].
    first [ reflexivity | vm_compute; reflexivity | rewrite unsigned_lit by lia; reflexivity
          | match goal with |- ?g => idtac "TOWRITE-FLAGS:" g end; fail ]. }
  cbv beta. intros ms' P.
  destruct P as (x5' & x6' & x7' & c1 & c2 & c3 & c4 & c5 & c6 & c7 & x28' & x29' & x30' & x31' & mode' & m'' & -> & MUc & WMc & MIt & FCt).
  rewrite !unsigned_lit in MUc, FCt by lia. clear FC.
  replace (Z.land (bv_unsigned (sx32 (Z_to_bv 64 0))) 18446744073709551583)%Z with 0%Z in FCt by (vm_compute; reflexivity).
  lazymatch type of MUc with munch _ ?mm _ => transport_after_call psegsUS mm m'' MUc WMc; clear MUc WMc; try clear MIc end.
  fix_ret.
  zs. if_lit. do 6 zs.
  set (B := bv_unsigned sp + -352) in *.
  match goal with H : rw_cells _ ?mm (bv_unsigned sp + -368)%Z _ |- _ => rename H into FRv end.
  apply (rw_cells_split_CB psegsUS _ _ [_; _] 248 _ _ [80; 168]%nat) in FRv; [|reflexivity]. cbn [app mk_CB_cells] in FRv.
  apply (proj1 (rw_cells_app psegsUS _ _ [_] _)) in FRv. destruct FRv as [APC FRv]. cbn [cells_size csize Nat.add app] in FRv.
  apply (proj1 (rw_cells_app psegsUS _ _ [_] _)) in FRv. destruct FRv as [AP2 FRv]. cbn [cells_size csize Nat.add app] in FRv.
  apply (proj1 (rw_cells_app psegsUS _ _ [_] _)) in FRv. destruct FRv as [BUFc FRv]. cbn [cells_size csize Nat.add app] in FRv.
  replace (bv_unsigned sp + -368 + Z.of_nat 8 + Z.of_nat 8)%Z with B in BUFc by lia.
  replace (bv_unsigned sp + -368 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 80)%Z with (bv_unsigned sp + -272)%Z in FRv by lia.
  replace (bv_unsigned sp + -368 + Z.of_nat 8)%Z with (bv_unsigned sp + -360)%Z in AP2 by lia.
  match type of BUFc with rw_cells _ _ _ [CB 80 ?b] => set (jb := b) in BUFc end. clearbody jb.
  match type of FRv with rw_cells _ _ _ (CB 168 ?b :: _) => set (jn := b) in FRv end. clearbody jn.
  pose proof (rw_CB_length _ _ _ _ BUFc) as LJB.
  replace (Z_to_bv 64 VA) with (Z_to_bv 64 (VA + 8 * 0)) in APC by (f_equal; lia).
  lazymatch type of FRv with rw_cells _ ?mm _ ?vfr =>
    assert (VFL : Z.of_nat (cells_size vfr) = 272) by (cbn [cells_size csize Nat.add]; lia);
    assert (SNK : SINK_sn2 Fp D n0 vfr mode' (Z_to_bv 8 0 :: junkD) mm [])
  end.
  { exists (@nil Z), (@nil Z), jb. unfold SNB, SNCK, SNB_OFF. unfold zlength.
    change (@length Z (@nil Z)) with 0%nat. change (Z.of_nat 0) with 0. change (80 - 0)%nat with 80%nat.
    change (zb (@nil Z)) with (@nil byte). rewrite (Z.min_l 0 n0) by lia. change (Z.to_nat 0) with 0%nat. change (firstn 0 (@nil Z)) with (@nil Z).
    change (zb (@nil Z)) with (@nil byte). rewrite ?Z.add_0_r, ?Z.sub_0_r.
    split; [reflexivity|]. split; [apply Forall_nil|]. split; [lia|].
    split. { eapply (fun HH => HH). replace (Fp - 352)%Z with B by lia. exact FCt. }
    split. { apply (proj2 (rw_cells_app psegsUS _ _ [CB 0 []] [CB 80 jb])). split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_fwritex_sn.rw_cells_CB0; lia|]. cbn [cells_size csize Nat.add]. rewrite Z.add_0_r. replace (Fp - 352)%Z with B by lia. exact BUFc. }
    split.
    { cbv zeta. split; [exact CKC|].
      apply (proj2 (rw_cells_app psegsUS _ _ [CB 0 []] _)). split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_fwritex_sn.rw_cells_CB0; lia|]. cbn [cells_size csize Nat.add]. rewrite Z.add_0_r. cbn [skipn]. exact DST. }
    split; [cbn [length]; lia|].
    split. { replace (Fp - 272)%Z with (bv_unsigned sp + -272)%Z by lia. exact FRv. }
    split; [exact VFL|]. unfold GLOBALS_TOP. repeat (split; [lia|]). lia. }
  lazymatch type of SNK with SINK_sn2 _ _ _ ?vfr _ ?jd _ _ =>
    pose proof (printf_core_proof3L (list Z) Fp (SN_B Fp) SN_BS D (SN_DS n0) (SINK_sn2 Fp D n0 vfr mode' jd) (TOPOK_sn Fp) OUT_sn OUTFP_sn
                  (sn2_sink_frame Fp D n0 vfr mode' jd) (sn2_sink_flags Fp D n0 vfr mode' jd) (sn_topok Fp) (sn2_out Fp D n0 vfr mode' jd)) as PC2
  end.
  unfold printf_core_stmt3L in PC2.
  eapply evt_cut.
  { apply PCALL. eapply PC2 with (i := 0%Z) (slots := slots) (lo := lo) (VA := VA) (canary := canary);
      clear PC2; rewrite ?unsigned_lit by lia; unfold PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT, TOPOK_sn, SN_B, SN_BS, SN_DS, SNSPAN, SNB_OFF, VF_FRAME, zlength.
    all: try lia.
    all: first [ exact SNK | exact BY | exact HF | reflexivity | exact APC | exact VAA
               | cbn [skipn Z.to_nat]; replace (bv_unsigned sp + -368)%Z with (Fp - 368)%Z by lia; eapply args_ok3_vf; [exact AOK | lia | exact MU1]
               | rewrite FPC; apply Forall_nil
               | exact STc | split; [exact SSP1 | exact SSP2] | exact FRM | assumption
               | left; split; lia
               | unfold dst_okL; right; left; repeat split; lia
               | match goal with |- ?g => idtac "PC2-OPEN:" g end ]. }
  cbv beta. intros ms' P. clear PC2 PCALL MU1 VAA DST CKC AOK.
  unfold printf_core_post3 in P. rewrite !unsigned_lit in P by lia.
  destruct P as (y5 & y6 & y7 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y28 & y29 & y30 & y31 & Ft & fc' & apv & m3 & -> & MUc & WMc & MI3 & FRM' & FOK & ST3 & SNK3 & SSP3 & APC3 & Hr).
  unfold SR3, SN_B, SN_BS, SN_DS, SNSPAN, SNB_OFF in MUc. cbn [app] in MUc.
  clear SNK APC BUFc FRv FCt.
  lazymatch type of MUc with munch _ ?mm _ => transport_after_call psegsUS mm m3 MUc WMc; clear MUc WMc end.
  fix_ret.
  clear SSP1 SSP2. destruct SSP3 as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2. cbv delta [psegsUS] in SSP1, SSP2. fold psegsUS in SSP1, SSP2.
  destruct SNK3 as (flushed & buffered & junkB & Eo & RNGo & LBuf & FC3 & BUF3 & CKD3 & LJ3 & VF3 & VFL3 & _ & _ & _ & _ & _ & _).
  cbv zeta in CKD3. destruct CKD3 as [CK3 DST3]. unfold SNB, SNCK, SNB_OFF in FC3, BUF3, CK3, DST3.
  replace (Fp - 272)%Z with (bv_unsigned sp + -272)%Z in VF3 by lia.
  remember (Z.min (zlength flushed) n0) as k eqn:Ek.
  assert (Hk : 0 <= k <= n0 /\ k <= zlength flushed) by (unfold zlength in *; destruct (Z.min_spec (Z.of_nat (length flushed)) n0) as [[? E]|[? E]]; rewrite E in Ek; lia).
  set (junkD3 := skipn (Datatypes.S (Z.to_nat k)) (Z_to_bv 8 0 :: junkD)) in DST3.
  assert (EJ3 : junkD3 = skipn (Z.to_nat k) junkD) by reflexivity. clearbody junkD3.
  pose proof (rw_cells_bound _ _ _ _ DST3) as BD3. cbn [cells_size csize Nat.add] in BD3.
  pose proof (rw_CB_length _ _ _ _ (proj1 (proj1 (rw_cells_app psegsUS _ _ [_] _) BUF3))) as LBF. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_core_common.zb_length in LBF.
  unfold zlength in LBuf, Hk, Ek.
  unfold snfile_cells in FC3.
  zs. zs. zs. if_cases Kb; zify_cond Kb. { exfalso. rewrite ?unsigned_lit in Kb by lia. clear -Kb Hbufp. lia. }
  zs. zs. zs. zs. zs.
  rewrite (ret_pc_even SN_WRITE) by (first [unfold SN_WRITE; lia | reflexivity]).
  apply (proj1 (rw_cells_app psegsUS _ _ [_] _)) in DST3. destruct DST3 as [DSTk DREST]. cbn [cells_size csize Nat.add] in DREST. rewrite Nat.add_0_r in DREST.
  rewrite Z2Nat.id in DREST by lia.
  assert (DREST1 : rw_cells psegsUS m3 (D + k) [CB (Datatypes.S (Z.to_nat (n0 - k))) (Z_to_bv 8 0 :: junkD3)]).
  { change [CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n0 - k)) junkD3] with ([] ++ [CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n0 - k)) junkD3] ++ []) in DREST.
    apply rw_cells_merge in DREST. cbn [cells_size cells_bytes csize cbytes app] in DREST. rewrite Nat.add_0_r, app_nil_r in DREST.
    replace (1 + Z.to_nat (n0 - k))%nat with (Datatypes.S (Z.to_nat (n0 - k))) in DREST by lia. exact DREST. }
  clear DREST.
  pose proof (rw_cells_bytes_at' _ _ _ _ (proj1 (proj1 (rw_cells_app psegsUS _ _ [_] _) BUF3))) as PEND. cbn [cells_bytes cbytes app] in PEND. rewrite app_nil_r in PEND.
  replace (Fp - 352 + Z.of_nat (length buffered))%Z with (Fp - 352 + zlength (zb buffered))%Z in FC3 by (unfold zlength; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_core_common.zb_length; lia).
  eapply evt_cut.
  { eapply sn_write_spec2 with (Fp := Fp) (cs := D + k) (cn := n0 - k) (bufp := Fp - 352) (Sa := 0) (l := 0) (flags := Z_to_bv 64 0) (mode := mode')
                               (wend := Fp - 352 + 80) (bsz := 80) (pend := zb buffered) (bs := []) (junk := Z_to_bv 8 0 :: junkD3)
                               (dn := Datatypes.S (Z.to_nat (n0 - k))) (lo := lo);
      unfold SNB_OFF, GLOBALS_TOP, zlength; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_core_common.zb_length; rewrite ?unsigned_lit by lia; try reflexivity; try lia.
    all: first [ unfold snfile_cells; exact FC3 | exact CK3 | exact DREST1 | exact PEND | left; reflexivity | exact ST3 | assumption
               | unfold GLOBALS_TOP; split; [lia | split; [lia | left; lia]]
               | match goal with |- ?g => idtac "SNW-OPEN:" g end ]. }
  exact (vfsn3_epilogue ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m Fp D n0 bufp A VA junkD fmt slots args ps r lo canary EFp m0 m2 m'' m3 BY HF P1 PP FPC LO GLO FRM HA0 HA Hn0 Hbufp HD HDlo HDhi HFhi HVA VAHI Rq AB LZB LU BD LJD MU WM LR LR0 junk junk0 jB AP2 jb jn x5 x6 x7 b1 b2 b3 b4 b5 b6 b7 x28 x29 x30 x31 x5' x6' x7' c1 c2 c3 c4 c5 c6 c7 x28' x29' x30' x31' mode' MIt LJB VFL y5 y6 y7 d1 d2 d3 d4 d5 d6 d7 y28 y29 y30 y31 Ft fc' apv MI3 FRM' FOK ST3 flushed buffered junkB junkD3 Eo RNGo LBuf FC3 BUF3 k Ek CK3 DSTk VF3 VFL3 SSP1 SSP2 APC3 Hr Hk BD3 LBF Kb DREST1 PEND EJ3).
Qed.

Theorem vfprintf_sn3_proof : vfprintf_sn3_stmt.
Proof.
  unfold vfprintf_sn3_stmt. intros until canary. cbv zeta.
  intros -> EFp -> -> FC CKC DST BY HF P1 VAA AOK PP FPC ST LO GLO SSP MI FRM HA0 HA Hn0 Hbufp HD HDlo HDhi HFhi HVA VAHI.
  unfold VF_FRAME, VF_DEPTH, PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT, SNB_OFF, SNSPAN, VFPRINTF in *.
  pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
  pose proof (bytes_at_bound _ _ _ _ BY) as AB. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_core_common.zb_length fmt) as LZB. rewrite LZB in AB.
  pose proof (u64s_length slots) as LU. unfold va_area in VAA. unfold zlength in *.
  pose proof (rw_cells_bound _ _ _ _ DST) as BD. cbn [cells_size csize Nat.add] in BD.
  pose proof (rw_CB_length _ _ _ _ (proj2 (proj1 (rw_cells_app psegsUS _ _ [_] _) DST))) as LJD.
  destruct SSP as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2. cbv delta [psegsUS] in SSP1, SSP2. fold psegsUS in SSP1, SSP2.
  pose proof (munch_refl [(lo, bv_unsigned sp); (Fp, Fp + 248); (D, D + n0 + 1)]%Z m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  pose proof (munch_refl [(lo, Fp); (Fp, Fp + 232)]%Z m) as MU1.
  unfold snfile_cells in FC.
  assert (PCALL : forall Q ms, Monad.implM psegsUS (printf_model OUT_sn OUTFP_sn fmt args) [] Q ms -> evt psegsUS (Q r (concat ps)) ms).
  { intros Q ms H. unfold Monad.implM in H. rewrite (printf_model_sn fmt args ps r [] PP) in H. cbn [app] in H. exact H. }
  pose proof (printf_pieces_length _ _ _ _ PP) as LR. pose proof (zlength_nonneg (concat ps)) as LR0. rewrite <- LR in LR0.
  carve_frame 104%nat ST. rename FR into FRhi.
  destruct (stk_split psegsUS _ lo (bv_unsigned sp + -352) (bv_unsigned sp + -104) ST ltac:(lia)) as [ST' STP]. clear ST. rename ST' into ST.
  carve_frame 16%nat ST. rename FR into FRlo.
  do 4 zs. do 4 zs. do 4 zs. do 4 zs. do 3 zs. do 4 zs. do 3 zs.
  lazymatch type of STP with stk _ ?mm _ _ =>
    destruct (stk_carve psegsUS mm (bv_unsigned sp + -352) (bv_unsigned sp + -104) 248 STP ltac:(lia)) as [_ [jB FRb]] end.
  replace (bv_unsigned sp + -104 - Z.of_nat 248)%Z with (bv_unsigned sp + -352)%Z in FRb by lia.
  lazymatch type of FRlo with rw_cells _ ?mm _ ?cl => lazymatch type of FRhi with rw_cells _ _ _ ?ch =>
    assert (FR : rw_cells psegsUS mm (bv_unsigned sp + -368) (cl ++ ([CB 248 jB] ++ ch)))
      by (apply (proj2 (rw_cells_app psegsUS _ _ _ _)); split; [exact FRlo|]; cbn [cells_size csize Nat.add];
          replace (bv_unsigned sp + -368 + Z.of_nat 16)%Z with (bv_unsigned sp + -352)%Z by lia;
          apply (proj2 (rw_cells_app psegsUS _ _ _ _)); split; [exact FRb|]; cbn [cells_size csize Nat.add];
          replace (bv_unsigned sp + -352 + Z.of_nat 248)%Z with (bv_unsigned sp + -104)%Z by lia; exact FRhi) end end.
  cbn [app] in FR. clear FRlo FRb FRhi.
  exact (vfsn3_from_pass1 ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m Fp D n0 bufp A VA junkD fmt slots args ps r lo canary EFp m0 FC CKC DST BY HF P1 VAA AOK PP FPC LO GLO SSP1 SSP2 MI FRM HA0 HA Hn0 Hbufp HD HDlo HDhi HFhi HVA VAHI Rq AB LZB LU BD LJD MU WM MU1 PCALL LR LR0 junk STP ST junk0 jB FR).
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_vfprintf_sn3.

Definition vfprintf_sn3L_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (Fp D n0 bufp A VA : Z) (junkD : list byte) (fmt : list Z) (slots : list word) (args : list parg) (ps : list (list Z)) (r : Z)
         (lo : Z) (canary : word),
    a0 = Z_to_bv 64 Fp -> Fp = bv_unsigned sp -> a1 = Z_to_bv 64 A -> a2 = Z_to_bv 64 VA ->
    rw_cells psegsUS m Fp (snfile_cells (Z_to_bv 64 0) 0 0 0 bufp 0 (Z_to_bv 64 0) (Fp + 232)) ->
    rw_cells psegsUS m (Fp + 232) [C8 (Z_to_bv 64 D); C8 (Z_to_bv 64 n0)] ->
    rw_cells psegsUS m D [CB 1 [Z_to_bv 8 0]; CB (Z.to_nat n0) junkD] ->
    bytes_at psegsUS m A (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt -> pass1_ok fmt = true ->
    va_area m VA slots -> args_ok3 Fp (Fp - SNB_OFF) SNSPAN D (n0 + 1) m lo Fp (Fp - VF_FRAME) slots args ->
    printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] ->
    stk psegsUS m lo (bv_unsigned sp) -> (lo <= Fp - VF_DEPTH) -> (GLOBALS_TOP <= lo) ->
    ssp_cells m canary -> mem_inv psegsUS m -> frm0 fc ->
    (65536 <= A) -> (A + zlength fmt <= STATIC_SPLIT) ->
    (0 <= n0) -> (0 < bufp < 2^64) ->
    (GLOBALS_TOP <= D \/ (0 < D /\ D + n0 + 1 <= AddrUS.img_lo)) -> (D + n0 + 1 <= lo) -> (D + n0 + 1 <= 2^47) -> (Fp + 248 <= 2^47) ->
    (Fp + 248 <= VA) -> (VA + 8 * zlength slots <= 2^64) ->
    evt psegsUS (vfprintf_sn3_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F Fp D n0 bufp r (concat ps) junkD lo canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 VFPRINTF) fc None m (seg_rom psegsUS)).

Theorem vfprintf_sn3L_proof : vfprintf_sn3L_stmt.
Proof.
  unfold vfprintf_sn3L_stmt. intros until canary.
  intros E0 EFp E1 E2 FC CKC DST BY HF P1 VAA AOK PP FPC ST LO GLO SSP MI FRM HA0 HA Hn0 Hbufp HD HDlo HDhi HFhi HVA VAHI.
  destruct HD as [HD | HD].
  - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_vfprintf_sn3.vfprintf_sn3_proof ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m Fp D n0 bufp A VA junkD fmt slots args ps r lo canary
             E0 EFp E1 E2 FC CKC DST BY HF P1 VAA AOK PP FPC ST LO GLO SSP MI FRM HA0 HA Hn0 Hbufp HD HDlo HDhi HFhi HVA VAHI).
  - exact (vfprintf_sn3_proof ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m Fp D n0 bufp A VA junkD fmt slots args ps r lo canary
             E0 EFp E1 E2 FC CKC DST BY HF P1 VAA AOK PP FPC ST LO GLO SSP MI FRM HA0 HA Hn0 Hbufp HD HDlo HDhi HFhi HVA VAHI).
Qed.
