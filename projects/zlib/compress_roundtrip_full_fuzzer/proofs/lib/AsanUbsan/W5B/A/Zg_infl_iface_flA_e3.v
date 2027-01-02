(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): W5B/A/Zg_infl_iface_flA_e3.v from W5A/A/Zg_infl_iface_flA_e3.v, stage md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* B twin (pc-inflate,           ;           s2): A's AMEND-6 text (        ) by the B carry (                     ) plus ONE edit, the window allocation's trace head         ->         (UB_rt_alloc.rtb_zalloc_ret1; B SITE_TRACES [       ;        ],                l.102). The A addresses in the comments below are A's. *)
(** * W5B.A.Zg_infl_iface_flA_e3 — AMEND-6 (            ,           ;           s2 / s4, g-residue's F4 note of        item 2): the laid text below (                                ) word for word with its charge cut to the window term alone, in two lines: the pre's need [mcost (i_wszPA fl inp is aout) <= rt_credit RT Σ] and the post's credit conjunct [rt_credit RT Σ - (if wants then mcost (i_wszPA fl inp is aout) else 0) <= rt_credit RT Σ'] lose ZA_INFLATE_COSTG (zlength inp) aout. Under the runtime-model fix (              's           ,                                            W5A/A/RT_ifaceVF.stack_malloc_contractVF                                  and W5A/A/RT_ifaceF.stack_malloc_contractF                                 , the fake-frame contracts with no credit clause; RT_state keeps its text) a fake frame costs no credit, so a call spends credit only on the window's malloc. Supersedes AMEND-1 .. AMEND-5 (none laid). The laid header follows.
    W5B.A.Zg_infl_iface_flA_e3 — FREEZE-ERRATUM-3 (pc-inflate,           ;             , the MR_fd        (i) of           /       ): the e2 text below (W5A/A/Zg_infl_iface_flA_e1.v, md5                                 , locked) word for word with ONE premise changed: the class of PMc, [vmgrow_stable PMc] (W5A/A/RT_vmgrow) for [fdfs_only PMc], so every callee inside the call may be a V-class contract (RT_ifaceV / RT_ifaceVI). [fdfs_only] implies [vmgrow_stable] (RT_vmgrow.fdfs_vmgrow), so this statement is the stronger one for its prover and the weaker premise for its caller. Plus the Require of RT_vmgrow. NEW. The e2 header follows.
    W5B.A.Zg_infl_iface_flA_e1 —         FREEZE-ERRATUM-1 (pc-inflate,           ; g-residue        fit finding,
                s1 /        s1): the region form at the ROUND-TRIP allocator words.

    The locked text W5A/A/Zg_infl_iface_flA.v (                                , never edited) states the window
    allocation's trace head as ZA_UPDW_RA (       ): zlib zcalloc tail-calls malloc, so malloc returns into inflate.
    That is the c14 tier, the streams of uncompress2 (inflate call sites returning to         /        ). The
    round trip's streaming call (returning to        ) runs on a stream whose allocator words are the harness's
    rt_zalloc / rt_zfree (        /        ), and rt_zalloc calls malloc from         (ZL2W UB_rt_alloc.rtb_zalloc_ret1)
    without a frame record, so that trace starts         then the frames above inflate.
    [inflate_cpsG_rgR] is the locked inflate_cpsG_rg word for word with that ONE premise changed: the trace head
    ZA_UPDW_RA ->        . It is proved by the A inflate TWIN at the round-trip words (       , tool output of
    pc-inflate                       ). Census of the inflate call sites (                               on the RT
    ASan ELF         ,           s1): exactly 3, returning to         (this text, the twin) and         /        
    (the locked text, the c14 tier). NEW.
    r2 (g-residue        fit catch): at         the only trace is [       ;        ] (RT_iface SITE_TRACES), so the
    caller chain below ra is EMPTY; the r1 word za_chain (ras <> [] /\ uw_chain ..) made the premise false. The chain
    premise is now uw_chain USTACK_TOP m (bv_unsigned sp) (bv_unsigned s0) ras, whose [] case is fp_stop sp s0.
    Also r2 (the same catch, point 3): the live list is stated up to Permutation, pre and post, because at the
    round-trip call the stream chunks need not head the runtime live list (other chunks may be allocated after
    them). The locked rg keeps the equation form for the uncompress2 sites. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.Bytes ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.ZApi ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.Inflate ubsan_halts.Z.HarnessSmall
  ubsan_halts.Z.ZApiInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_unwind_chain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zg_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zg_infl_iface_flA.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
#[local] Transparent the_zapi.

Section StmtsRgR.
Variable RT : rt_sig.

Section ApiRgR.
Variable R : zrepsA.

(** inflate(strm, fl), 0 <= fl <= 6, in REGION form, at any 64-bit totals, on a stream with the round-trip allocator
    words (the window allocation's trace starts         at B) *)
Definition inflate_cpsG_rgR : Prop :=
  forall (fl : Z) (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (S P Q As : Z) (w : option Z) (base : list (Z * Z)) (inp old : list Z) (is : IS za)
         (aout : Z) (p1 p2 : list byte) (lo : Z),
  0 <= fl <= 6 ->
  vmgrow_stable PMc -> mat_stable PMc ->
  a0 = wz S -> a1 = wz fl -> tp = wz TP_A ->
  rw_cells asegs m S (zs_pub P (zlength inp) (i_total_in za is) Q aout (i_total_out za is) p1 p2) ->
  zr_iA R m S (i_chunksN w As (i_wszA is)) is -> Permutation (rt_live RT Σ) (i_chunksN w As (i_wszA is) ++ base) ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo ->
  (exists ras, In (0x85474 :: bv_unsigned ra :: ras) SITE_TRACES /\ uw_chain USTACK_TOP m (bv_unsigned sp) (bv_unsigned s0) ras) ->
  bytes_at asegs m P (to_bytes inp) -> Forall (fun c => 0 <= c < 256) inp ->
  (P = 0 /\ zlength inp = 0 \/ 0 < P /\ in_chunk base P (zlength inp)) ->
  bytes_at asegs m Q (to_bytes old) -> zlength old = aout -> 0 < Q -> in_chunk base Q aout ->
  (Q + aout <= P \/ P + zlength inp <= Q) ->
  0 <= i_total_in za is < 2^64 -> zlength inp < 2^31 -> 0 <= aout < 2^31 -> 0 <= i_total_out za is < 2^64 ->
  let wants := i_wantsPA_fl fl inp is aout w in
  Z.of_nat (length (rt_live RT Σ)) + 1 <= LIVE_MAX ->
  mcost (i_wszPA fl inp is aout) <= rt_credit RT Σ ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_inflate m)))
    (fun cf => exists (Σ' : rts RT) (w' : option Z) (p1' p2' : list byte) (ni' : Z),
       let '(is', ai', ao', bs, rc) := zi_inflatePA fl inp is aout true in
       ASTA RT Σ' PMc (fun ms => exists m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint rc) m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp)
              ([(S, S + ZS_SIZEOF); (Q, Q + aout)] ++ map (fun c => (fst c, fst c + snd c)) (i_chunksN w As (i_wszA is))) m m'
         /\ rw_cells asegs m' S (zs_pub ni' ai' (i_total_in za is') (Q + zlength bs) ao' (i_total_out za is') p1' p2')
         /\ ni' = P + (zlength inp - ai')
         /\ zr_iA R m' S (i_chunksN w' As (i_wszA is')) is'
         /\ bytes_at asegs m' Q (to_bytes (zstore old 0 bs))) cf
       /\ (if wants then exists Aw, w' = Some Aw else w' = w)
       /\ Permutation (rt_live RT Σ') (i_chunksN w' As (i_wszA is') ++ base) /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ rt_credit RT Σ - (if wants then mcost (i_wszPA fl inp is aout) else 0) <= rt_credit RT Σ').
End ApiRgR.
End StmtsRgR.
