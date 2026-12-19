(* CLONE at zlib DEFAULT allocator words, haR -> haI in code only (pc-inflate                         ,                  (R)): from W5AR/G/Z_trees_iface.v md5                                 ; global table               (6 hits); per-file table -. Comments below are the source's, unchanged. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_trees_iface.v md5                                  *)
(* w5a-carry (            ): A/Z_trees_iface.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta c653216b18583a4885e3aac065485685 *)
(* [comment removed for export] *)

(* Modified by Theorem Labs, 2026-12. Share the stream return and frame rules. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Stream Require ReturnFrame.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA Arr RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState Trees SendModel RefFlushBlk13.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition ZA_TR_INIT : Z := (symaddr Symbols.Asan.s__tr_init).
Definition ZA_INIT_BLOCK : Z := (symaddr Symbols.Asan.s_init_block).
Definition ZA_TR_FLUSH_BITS : Z := (symaddr Symbols.Asan.s__tr_flush_bits).
Definition ZA_TR_FLUSH_BLOCK : Z := (symaddr Symbols.Asan.s__tr_flush_block).
Definition ZA_BUILD_TREE : Z := (symaddr Symbols.Asan.s_build_tree).
Definition ZA_COMPRESS_BLOCK : Z := (symaddr Symbols.Asan.s_compress_block).
Definition ZA_SEND_TREE : Z := (symaddr Symbols.Asan.s_send_tree).

Definition ZA_TRINIT_STACK : Z := 16 + RT_STACK.
Definition ZA_TRFBITS_STACK : Z := 16.
Definition ZA_TRFB_STACK : Z := 1024 + RT_STACK.

Definition ZA_TRFB_COST : Z := 3.

Definition fb_buf_ok (buf : option Z) (len : Z) : Prop :=
  match buf with Some off => 0 <= off /\ off + len <= 65536 | None => True end.

Section Stmts.
Variable RT : rt_sig.

Definition tr_init_cpsA : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (L : dlay) (wsG hsG lbG : Z) (s : deflate_state) (lo : Z),
  vmgrow_stable PMc -> mat_stable PMc -> a0 = wz (dl_As L) -> tp = wz TP_A ->
  DSTiAGs haI asegs m L s wsG hsG lbG -> denvAG RT Σ m L wsG hsG lbG (bv_unsigned sp) lo -> lo + ZA_TRINIT_STACK <= bv_unsigned sp ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_TR_INIT m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
            [(lo, bv_unsigned sp); (dl_As L, dl_As L + DS_SIZE)] 0 m
            (fun _ m' => DSTAGs haI asegs m' L (tr_init s) wsG hsG lbG)).

Definition tr_flush_bits_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : fcsr0)
    (L : dlay) (wsG hsG lbG : Z) (s : deflate_state) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ ReturnFrame.post
       (ReturnFrame.direct outside munch (fun _ _ _ H => H)
         [(lo, bv_unsigned sp); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + (4 * lbG))] m m'
         (wmono asegs m m') (mem_inv asegs m'))
       (stk asegs m' lo (bv_unsigned sp) /\
        DSTAGs haI asegs m' L (tr_flush_bits s) wsG hsG lbG).

Definition tr_flush_bits_stmtA : Prop :=
  forall (Σ : rts RT) (L : dlay) (wsG hsG lbG : Z) (s : deflate_state) (lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  DSTAGs haI asegs m L s wsG hsG lbG -> mem_inv asegs m -> client_consts m ->
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> (forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ)) ->
  stk asegs m lo (bv_unsigned sp) -> lo + ZA_TRFBITS_STACK <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP ->
  BINV (4 * lbG) s -> ds_pending (tr_flush_bits s) <= (4 * lbG) ->
  a0 = wz (dl_As L) ->
  evt asegs (tr_flush_bits_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L wsG hsG lbG s lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ZA_TR_FLUSH_BITS) fc None m (seg_rom asegs)).

Definition tr_flush_block_cpsA : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (L : dlay) (wsG hsG lbG : Z) (s : deflate_state) (buf : option Z) (len last lo : Z),
  vmgrow_stable PMc -> mat_stable PMc -> tp = wz TP_A ->
  a0 = wz (dl_As L) -> a1 = wz (match buf with Some off => dl_Aw L + off | None => 0 end) -> a2 = wz len -> a3 = wz last ->
  DREPAGs haI asegs m L s wsG hsG lbG -> denvAG RT Σ m L wsG hsG lbG (bv_unsigned sp) lo -> lo + ZA_TRFB_STACK <= bv_unsigned sp -> ZA_TRFB_COST <= rt_credit RT Σ ->
  BINV (4 * lbG) s -> fb_safe s buf len last -> fb_buf_okG wsG buf len -> 0 <= len < 2^64 -> 0 <= last <= 1 ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_TR_FLUSH_BLOCK m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
            [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + (4 * lbG))] ZA_TRFB_COST m
            (fun _ m' => DREPAGs haI asegs m' L (tr_flush_block s buf len last) wsG hsG lbG)).

End Stmts.
