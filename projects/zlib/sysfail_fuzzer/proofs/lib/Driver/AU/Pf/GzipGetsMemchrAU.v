(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzGetsM GzGrowS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_factsRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallInstAhSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface I_strnlen Stdio_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a CalleeF6a AsanMemset6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Module H := AMalloc_iface.
Local Notation wz := (Z_to_bv 64).
Local Notation link := (wz (AddrAUS.f_gzgets+476)).
Local Notation count xs := (Z.of_nat (length xs)).

Definition result src xs :=
  match GzGetsM.eol_index xs 0 with Some i=>src+i | None=>0 end.

Lemma search src xs n :
  n=count xs -> 0<n -> Forall (fun b=>0<=b<256) xs ->
  memchr_res src 10 n (to_bytes xs)=result src xs /\
  memchr_ok src 10 n (to_bytes xs) /\ 0<I_strnlen.hitlen 10 n (to_bytes xs)<=n.
Proof.
  intros -> positive ranged. assert (size:length (to_bytes xs)=length xs) by apply length_map.
  unfold memchr_res, memchr_ok, I_strnlen.hitlen, result.
  assert (all_bytes:firstn (Z.to_nat (count xs)) (to_bytes xs)=to_bytes xs).
  { rewrite Nat2Z.id,<-size. apply firstn_all. }
  rewrite !all_bytes.
  rewrite gzgets_siteP_factsRep.eol_find by exact ranged.
  destruct (GzGetsM.eol_index xs 0) as [i|] eqn:index; cbn [option_map].
  - pose proof (GzGrowS_proof.eol_index_range xs 0 i index) as bounds.
    rewrite Z2Nat.id by lia. rewrite size. intuition lia.
  - rewrite size. intuition lia.
Qed.

Section Native.
Context {rc:runConstT}.
Variable AI:H.AMallocIface.

Theorem run L R st blocks m src n xs lo sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  H.AHEAP AI L R st blocks m -> mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp) ->
  ATOP+4096<=lo -> lo<=bv_unsigned sp-2208 -> bv_unsigned sp<=2^47 ->
  0<src -> src+n<=lo -> n=count xs -> 0<n -> Forall (fun b=>0<=b<256) xs ->
  bytes_at psegsAUS m src (to_bytes xs) -> shz psegsAUS m src n -> Callee6a.asan_win m src n ->
  rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) -> rng R lo (bv_unsigned sp-lo) ->
  rng R src n -> CalleeF6a.win_shad_rng R src n ->
  evtF psegsAUS R (fun ms=>exists u0 u1 u2 x1 x2 x3 x4 x5 x6 x7 u3 u4 u5 u6 mx,
    ms=MS (mkR link sp gp tp u0 u1 u2 s0 s1 (wz (result src xs)) x1 x2 x3 x4 x5 x6 x7
        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6) fr link fc None mx (seg_rom psegsAUS) /\
    munch [(bv_unsigned sp-2208,bv_unsigned sp)] m mx /\ wmono psegsAUS m mx /\
    mem_inv psegsAUS mx /\ stk psegsAUS mx lo (bv_unsigned sp) /\
    bytes_at psegsAUS mx src (to_bytes xs) /\ H.AHEAP AI L R st blocks mx)
    (MS (mkR link sp gp tp t0 t1 t2 s0 s1 (wz src) (wz 10) (wz n) a3 a4 a5 a6 a7
         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         fr (wz AddrAUS.f___interceptor_trampoline_memchr) fc None m (seg_rom psegsAUS)).
Proof.
  intros hp valid stack floor depth ceiling source below size positive ranged data shadow
    (app & width & win) Rimg Rstack Rsrc Rshadow.
  destruct (search src xs n size positive ranged) as (answer & ok & hit).
  pose proof (GzCallInstAhSAU.gzc_aheap_envA AI L R st blocks m hp) as env.
  destruct env as (got & _ & base & initialized & layout & _ & _ & real & _).
  assert (top:src+n+8<=2^47) by (unfold amem_rng,SHB,HIGHMEM_LO in app;lia).
  assert (nword:bv_unsigned (wz n)=n) by (apply unsigned_lit;lia).
  assert (sword:bv_unsigned (wz src)=src) by (apply unsigned_lit;lia).
  assert (nbytes:count (to_bytes xs)=n) by (unfold to_bytes;rewrite length_map;lia).
  pose proof (AsanMemset6a.am_app_blk src n ltac:(lia) app) as block.
  pose proof (AsanMemset6a.am_unpoisoned_of_shz m src n ltac:(lia) positive ltac:(lia) shadow) as clean.
  destruct (AsanMemset6a.am_win m src n ltac:(lia) positive top win)
    as ((low & high & alow & ahigh & nonneg & endhi) & writable).
  pose proof (I_strnlen.memchr_i_spec R link sp gp tp t0 t1 t2 s0 s1 (wz src) (wz 10) (wz n)
    a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc m lo (to_bytes xs)
    (64*(src/64)) (64*((src+n+63)/64))) as native.
  cbv zeta in native. rewrite sword,nword,nbytes in native.
  change (bv_unsigned (wz 10) mod 256) with 10 in native.
  set (used:=I_strnlen.hitlen 10 n (to_bytes xs)) in *.
  assert (end_used:src+used<=64*((src+n+63)/64)) by lia.
  specialize (native valid stack depth ltac:(pose proof (@ATOP_lo rc);unfold Shadow.KHIGH;lia)
    got base initialized layout real data ok (or_introl below) source
    (Shadow.app_blk_sub src (src+n) src (src+used) block ltac:(lia) ltac:(lia) ltac:(lia))
    (Shadow.unpoisoned_sub m src (src+n) src (src+used) clean ltac:(lia) ltac:(lia))
    ltac:(lia) (conj low (conj end_used (conj alow (conj ahigh (conj nonneg endhi)))))
    writable Rimg Rstack Rsrc Rshadow).
  zstep. eapply evtF_mono;[exact native|].
  intros ms (u0 & u1 & u2 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & u3 & u4 & u5 & u6 & mx &
    -> & writes & mono & valid' & stack' & data').
  exists u0,u1,u2,x1,x2,x3,x4,x5,x6,x7,u3,u4,u5,u6,mx. rewrite answer.
  rewrite ret_pc_even by (first [split;apply Z.leb_le || apply Z.ltb_lt;reflexivity|reflexivity]).
  split;[reflexivity|]. refine (conj writes (conj mono (conj valid' (conj stack' (conj data' _))))).
  eapply H.AI_frame;[exact hp|exact writes|exact mono|].
  constructor;[|constructor]. cbn [fst snd]. left;left;lia.
Qed.
End Native.
