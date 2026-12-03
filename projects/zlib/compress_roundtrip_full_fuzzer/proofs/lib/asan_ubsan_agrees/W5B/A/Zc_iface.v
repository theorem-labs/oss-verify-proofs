(*                   , combined (B) 1.4 r1 (          s4;         b5's red l.94): the 3-way port of my ASan 1.4
   W5A/A/Zc_iface (6697efc8): zc_bound_eqn unfolds 1.4's saturating compressBound (Deflate.sat_bound64), and the
   uncompress2_z inflate returns are B 1.4's (        /        ). The entries are B's 1.4 wrappers (compress2        ,
   frame 32; uncompress2        , frame 64), as the stage's relocation already has them. *)
(* w5b-carry P4 (          ): W5B/A/Zc_iface.v from cmpb:B/Zc_iface.v, source md5                                 , moved md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* reloc-p4cfb 3c67f4b9970f3673b20051796150bf86 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.PropExec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.MState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Mem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Cells.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Exec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prelim.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Canon.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Stdio.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZApi.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZHarness.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZInst.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZApiL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZHarnessL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZApiC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZHarnessC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZInstC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_unwind_chain.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_libiface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Require Export OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtSymsB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A Require Import RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Notation bsegs := RtImageB.rtb_psegs.



(* w5b-carry P4: the RT text's asegs notation dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation symaddr x := ltac:(symaddr_of constr:((x)%Z)) (only parsing).

Definition e_compress2 : Z := 0x881f4.
Definition e_uncompress2 : Z := 0x9fc58.
Definition e_uncompress : Z := (symaddr (Symbols.Asan.s_send_tree + 0x984)%Z).
Definition e_check_failed : Z := 0x881f4.

Definition e_malloc_zc : Z := 0x578f4.
Definition e_free_zc : Z := 0x578f0.
Definition e_asan_memcpy_zc : Z := 0x565a0.
Definition e_calloc_zc : Z := (symaddr (Symbols.Asan.Sec.s_text + 0x22898)%Z).
Definition e_bcmp_zc : Z := 0x468ec.

Definition ZHC_RET_FUZZ : Z := 0x85350.
(*           (v6; the B twin of            ): the return of the target's jal uncompress2 in symbol + offset form,
   LLVMFuzzerTestOneInput + off = UB_rt_entry_mem.lmb_ret_u2 (was the same stale literal as RtM2DefsJKB.cf_u2's);
   ZHC_RET_FUZZ above checked SAME as target_run+0xcc (unchanged) *)
Definition ZHC_UNC_RA : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x7c0).
(*         B 1.4: the two inflate returns in B's 1.4 uncompress2_z (       , frame 160): `           ` at         /
           (img-asanubsan14.dis l.108627-      ); the stage copy kept 1.3.1's         /         *)
Definition ZHC_U2_INFL_RA1 : Z := 0x9fb60.
Definition ZHC_U2_INFL_RA2 : Z := 0x9fba4.

Definition ZC_VERSION_C : Z := (symaddr (Symbols.Asan.Sec.s_rodata + 0x10ea0)%Z).

Definition ZHC_DATA_A : Z := (symaddr (Symbols.Asan.s__ZN9libunwind13DwarfFDECacheINS_17LocalAddressSpaceEE14_initialBufferE + 0x500)%Z).
Definition ZHC_DATALEN_A : Z := (symaddr (Symbols.Asan.s__ZN9libunwind13DwarfFDECacheINS_17LocalAddressSpaceEE14_initialBufferE + 0x520)%Z).
Definition zhc_statics (m : mem) (D n : Z) : Prop :=
  rw_cells bsegs m ZHC_DATA_A [C8 (wz D)] /\ rw_cells bsegs m ZHC_DATALEN_A [C8 (wz n)].

Definition ZCA_BLK_COST : Z := 134217728.
Definition ZA_DEFL_COSTC : Z := 256.
Definition ZA_INFL_COSTC : Z := 4 * ZC_MAX + 64.
Definition ZHC_C2_COST : Z := 1 + (5 * ZCA_BLK_COST + 16) + (2 * ZC_MAX + 512) * ZA_DEFL_COSTC + ZA_END_COST.
Definition ZHC_U2_COST : Z := 1 + (ZCA_BLK_COST + 16) + 2 * (ZCA_BLK_COST + ZA_INFL_COSTC) + ZA_END_COST.

Definition ZHC_WRAP_STACK : Z := 0x1000 + ZA_STACK.

Section ZcBound.
Local Transparent the_zapiC the_zapi.
Lemma zc_bound_z_bound : forall n, zc_bound the_zapiC n = z_bound the_zapi n.
Proof. intros n. reflexivity. Qed.
Lemma zc_bound_eqn : forall n, 0 <= n <= ZC_MAX -> zc_bound the_zapiC n = n + n / 4096 + n / 16384 + 13.
Proof.
  intros n Hn. cbn [zc_bound the_zapiC ZApiInstC.zinstC]. unfold Deflate.compressBound_m, Deflate.sat_bound64.
  assert (E25 : Z.shiftr n 25 = 0) by (rewrite Z.shiftr_div_pow2 by lia; apply Z.div_small; unfold ZC_MAX in Hn; cbn; lia).
  rewrite E25, !Z.shiftr_div_pow2 by lia. unfold ZC_MAX in Hn.
  pose proof (Z.div_pos n (2 ^ 12) ltac:(lia) ltac:(lia)). pose proof (Z.div_pos n (2 ^ 14) ltac:(lia) ltac:(lia)).
  pose proof (Z.div_le_upper_bound n (2 ^ 12) n ltac:(lia) ltac:(nia)). pose proof (Z.div_le_upper_bound n (2 ^ 14) n ltac:(lia) ltac:(nia)).
  rewrite ZIface.wrap64_id by (change (2 ^ 64) with 18446744073709551616; lia).
  (* 1.4 saturates compressBound; the sum is at least n here, so it does not (       's ASan 1.4 proof, carried) *)
  match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end; [lia|].
  change (2 ^ 12) with 4096. change (2 ^ 14) with 16384. lia.
Qed.
End ZcBound.

Section ZcIface.
Variable RT : rt_sig.
Notation za := the_zapiC.

Definition zhc_env (Σ : rts RT) (m : mem) (sp : word) (lo need : Z) : Prop :=
  ART RT Σ m /\ mem_inv bsegs m /\ stk bsegs m lo (bv_unsigned sp)
  /\ rt_sp0 RT Σ - STACK_WIN <= lo /\ lo + need <= bv_unsigned sp
  /\ bv_unsigned sp + 16 <= USTACK_TOP /\ bv_unsigned sp mod 16 = 0 /\ bv_unsigned sp <= rt_sp0 RT Σ
  /\ (length (rt_frames RT Σ) <= 1)%nat /\ bv_unsigned sp <= rt_ceil RT Σ.

Definition zlen_cell (Σ : rts RT) (m : mem) (P v : Z) : Prop :=
  rw_cells bsegs m P [C8 (wz v)] /\ P mod 8 = 0 /\ acc bsegs m P 8
  /\ (exists f k, In (f, k) (rt_frames RT Σ) /\ f <= P /\ P + 8 <= f + fs_size k - 8).

Definition rcompress2_cpsA : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (C cl PL NI n lv : Z) (src oldc out : list Z) (tout rc : Z) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz C -> a1 = wz PL -> a2 = wz NI -> a3 = wz n -> a4 = wz lv -> tp = wz TP_A ->
  c2_pure za cl src lv = Some (out, tout, rc) ->
  bytes_at bsegs m C (to_bytes oldc) -> zlength oldc = cl -> 0 < C -> In (C, cl) (rt_live RT Σ) ->
  zlen_cell Σ m PL cl ->
  bytes_at bsegs m NI (to_bytes src) -> Forall (fun c => 0 <= c < 256) src -> zlength src = n -> 0 < NI -> in_chunk (rt_live RT Σ) NI n ->
  (NI + n <= C \/ C + cl <= NI) ->
  ZC_MIN - 3 <= n <= ZC_MAX - 3 -> cl = zc_bound za n -> 0 <= lv <= 9 ->
  zhc_env Σ m sp lo ZHC_WRAP_STACK -> LIB_A m ->
  Z.of_nat (length (rt_live RT Σ)) + 5 <= LIVE_MAX -> ZHC_C2_COST <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_compress2 m)))
    (fun c => exists (Σ' : rts RT),
       ASTA RT Σ' PMc (fun ms => exists m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint rc) m' ms
            /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m'
            /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) [(C, C + cl); (PL, PL + 8)] m m'
            /\ bytes_at bsegs m' C (to_bytes (zstore oldc 0 out)) /\ zlength out = tout /\ 0 <= tout <= cl
            /\ Forall (fun c => 0 <= c < 256) out
            /\ rw_cells bsegs m' PL [C8 (wz tout)] /\ LIB_A m') c
       /\ rt_live RT Σ' = rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ - ZHC_C2_COST <= rt_credit RT Σ').

Definition runcompress2_cpsA : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (U dlen PL C slen PS : Z) (src uc uout : list Z) (ulen rc : Z) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz U -> a1 = wz PL -> a2 = wz C -> a3 = wz PS -> tp = wz TP_A -> ra = wz ZHC_UNC_RA ->
  u2_pure za dlen src = Some (uout, ulen, rc) ->
  bytes_at bsegs m U (to_bytes uc) -> zlength uc = dlen -> 0 < U -> In (U, dlen) (rt_live RT Σ) ->
  zlen_cell Σ m PL dlen ->
  bytes_at bsegs m C (to_bytes src) -> Forall (fun c => 0 <= c < 256) src -> zlength src = slen -> 0 < C -> in_chunk (rt_live RT Σ) C slen ->
  (C + slen <= U \/ U + dlen <= C) ->
  rw_cells bsegs m PS [C8 (wz slen)] -> PS mod 8 = 0 -> bv_unsigned sp <= PS -> PS + 8 <= USTACK_TOP - 16 -> PS + 8 <= rt_ceil RT Σ ->
  0 < dlen <= zc_bound za (ZC_MAX - 3) -> 0 <= slen <= zc_bound za (ZC_MAX - 3) ->
  zhc_env Σ m sp lo ZHC_WRAP_STACK ->
  za_chain m sp s0 [ZHC_RET_FUZZ] ->
  Z.of_nat (length (rt_live RT Σ)) + 3 <= LIVE_MAX -> ZHC_U2_COST <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_uncompress2 m)))
    (fun c => exists (Σ' : rts RT) (slen' : Z),
       ASTA RT Σ' PMc (fun ms => exists m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint rc) m' ms
            /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m'
            /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) [(U, U + dlen); (PL, PL + 8); (PS, PS + 8)] m m'
            /\ bytes_at bsegs m' U (to_bytes (zstore uc 0 uout)) /\ zlength uout <= dlen /\ 0 <= ulen < 2^64
            /\ rw_cells bsegs m' PL [C8 (wz ulen)] /\ rw_cells bsegs m' PS [C8 (wz slen')]) c
       /\ rt_live RT Σ' = rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ - ZHC_U2_COST <= rt_credit RT Σ').

Definition runcompress_cpsA : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (U dlen PL C slen : Z) (src uc uout : list Z) (ulen rc : Z) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz U -> a1 = wz PL -> a2 = wz C -> a3 = wz slen -> tp = wz TP_A ->
  u2_pure za dlen src = Some (uout, ulen, rc) ->
  bytes_at bsegs m U (to_bytes uc) -> zlength uc = dlen -> 0 < U -> In (U, dlen) (rt_live RT Σ) ->
  zlen_cell Σ m PL dlen ->
  bytes_at bsegs m C (to_bytes src) -> Forall (fun c => 0 <= c < 256) src -> zlength src = slen -> 0 < C -> in_chunk (rt_live RT Σ) C slen ->
  (C + slen <= U \/ U + dlen <= C) ->
  0 < dlen <= zc_bound za (ZC_MAX - 3) -> 0 <= slen <= zc_bound za (ZC_MAX - 3) ->
  zhc_env Σ m sp lo (ZHC_WRAP_STACK + 16) ->
  za_chain m sp s0 [ZHC_RET_FUZZ] ->
  Z.of_nat (length (rt_live RT Σ)) + 3 <= LIVE_MAX -> ZHC_U2_COST <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_uncompress m)))
    (fun c => exists (Σ' : rts RT),
       ASTA RT Σ' PMc (fun ms => exists m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint rc) m' ms
            /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m'
            /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) [(U, U + dlen); (PL, PL + 8)] m m'
            /\ bytes_at bsegs m' U (to_bytes (zstore uc 0 uout)) /\ zlength uout <= dlen /\ 0 <= ulen < 2^64
            /\ rw_cells bsegs m' PL [C8 (wz ulen)]) c
       /\ rt_live RT Σ' = rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ - ZHC_U2_COST <= rt_credit RT Σ').

Section Needs.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).

Definition calloc_zc_contract : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (sz lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  1 <= sz <= zc_bound za ZC_MAX ->
  a0 = wz 1 -> a1 = wz sz -> tp = wz TP_A ->
  Z.of_nat (length (rt_live RT Σ)) < LIVE_MAX -> mcost sz <= rt_credit RT Σ ->
  ART RT Σ m -> mem_inv bsegs m -> call_ok RT Σ m sp lo -> unwind_ch m ra s0 sp ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_calloc_zc m)))
    (fun c => exists (Σ' : rts RT) (p : Z),
       ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz p) fc m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m' /\ rt_pres (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) m m'
         /\ wr_at bsegs m' p sz /\ acc bsegs m' p sz
         /\ bytes_at bsegs m' p (repeat (Z_to_bv 8 0) (Z.to_nat sz))) c
       /\ rt_live RT Σ' = (p, sz) :: rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ' = rt_credit RT Σ - mcost sz /\ 0 < p /\ p mod 16 = 0 /\ p + sz < USTACK_TOP).

Definition malloc_zc_contract : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (sz lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  1 <= sz <= ZC_MAX ->
  a0 = wz sz -> tp = wz TP_A ->
  Z.of_nat (length (rt_live RT Σ)) < LIVE_MAX -> mcost sz <= rt_credit RT Σ ->
  ART RT Σ m -> mem_inv bsegs m -> call_ok RT Σ m sp lo -> unwind_ch m ra s0 sp ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_malloc_zc m)))
    (malloc_post RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc sz lo m).

Definition free_zc_contract : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (p n lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  In (p, n) (rt_live RT Σ) -> a0 = wz p -> tp = wz TP_A ->
  ART RT Σ m -> mem_inv bsegs m -> call_ok RT Σ m sp lo -> unwind_ch m ra s0 sp ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_free_zc m)))
            (free_post RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc p lo m).

Definition bcmp_zc_icontract : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (p1 p2 : Z) (l1 l2 : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz p1 -> a1 = wz p2 -> a2 = wz (Z.of_nat (length l1)) -> tp = wz TP_A ->
  length l2 = length l1 -> 0 < Z.of_nat (length l1) < 2^26 ->
  bytes_at bsegs m p1 l1 -> bytes_at bsegs m p2 l2 ->
  checked_src RT Σ m sp lo p1 (Z.of_nat (length l1)) -> checked_src RT Σ m sp lo p2 (Z.of_nat (length l1)) ->
  ART RT Σ m -> mem_inv bsegs m -> call_ok RT Σ m sp lo ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_bcmp_zc m)))
    (fun c => exists v, icpt_post RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v fc lo 0 0 m
                (fun _ => v = wz 0 <-> l1 = l2) c).

Definition stderr_var_acc_zc : Prop := forall (Σ : rts RT) (m : mem), ART RT Σ m -> acc bsegs m STDERR_VAR 8.

Record zc_needs : Prop := mkZcNeeds {
  zcn_calloc : calloc_zc_contract;
  zcn_malloc : malloc_zc_contract;
  zcn_free : free_zc_contract;
  zcn_bcmp : bcmp_zc_icontract;
  zcn_memcpy : memcpy_icontract RT e_asan_memcpy_zc;
  zcn_memset : memset_icontract RT e_asan_memset;
  zcn_smalloc1 : stack_malloc_contract RT 1;
  zcn_smalloc2 : stack_malloc_contract RT 2;
  zcn_stderr : stderr_var_acc_zc
}.
End Needs.

End ZcIface.
