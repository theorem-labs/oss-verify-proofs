(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5N (                  , N4: inflate at every window 8..15 and the header window 0): copy of                  md5                                 ; module paths of the copied set moved to W5N (                  ). N4's window edits are marked [N4]. *)
(* W5N at 1.4 (pc-inflate           , round B inflate class,                      ): diff3 merge of live W5N (       's N4 edits) with             's 1.4 W5R port over their common W5R base. *)
(* unit-d           , W5 §1 (         ): inflateInit2_ on a harness stream, windowBits 15, as the harness calls it
   (rt_iinit_spec's ZIInit). The stream's zalloc / zfree are rt_zalloc / rt_zfree, so the state's ZALLOC reaches
   rt_zalloc (Zs_rtz.rtz_alloc).

   The machine implements M1's allocation and junk pick, [iinit_progR] = zalloc_s 7176 then mpick 7176 (RtMSpec's
   inflateInit2 arm before its iwb_okb test, verbatim over Zs_rtz's primed effects): M1's pick is the state block's
   junk as the machine leaves it. The post is W5's inflateInit post (IREPq / IREL / ATY / PATIq at iinit_of (orc junk))
   at that junk and the block M1 names.

   zlib 1.4 RE-WALK (unit-d           ,                  (b); base:             's round-4 replay          of live
           ). In the 1.4 round-trip image inflateInit2_ is at         (        is 1.4's inflateReset). Like 1.4's
   inflateInit_ (W5R Z_iinit.iinit_block14), it checks zalloc / zfree before carving its frame, zeroes the new state
   past its first 8 bytes (memset(state + 8, 0, 7168)), stores strm, mode = HEAD and strm->state, decodes windowBits
   (15: wrap = reqwrap = 5, wbits = reqbits = 15, four word stores), and calls inflateReset (Z_ireset2.ireset14_spec).
   The model's 1.4 s_pre no longer reads the allocator's bytes (zmemzero), so [iinit_of (orc junk)] is the same state
   for every junk ([iinit_of_orc_any]); the fresh state is W5R Z_iinit.iinit_IST14's, read at the zeroed copy jkz.
   The statement (inflateInit2_stmtR, iinitR_post) is the 1.3.1 text at 1.4's sizes, unchanged by this walk. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Stdio ubsan_halts.Spec.Prog ubsan_halts.Spec.ZTarget ubsan_halts.Spec.Target ubsan_halts.Spec.ZApi
  ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.MallocP.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Drv_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.F_fwrite.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Z_img.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_iinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_ireset2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_iinit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zs_rtz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5P.P.F_memset.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.RefInflateSafeTY ubsan_halts.Z.RefInflateInit1
  ubsan_halts.Z.RefInflateInit_run ubsan_halts.Z.ZApiInst. From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib
    Require Import ubsan_halts.ZG.ZTaintI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Transparent the_zapi.

Local Notation MP := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.M PState).

Definition Z_INFLATEINIT2_ : Z := (symaddr Symbols.Plain.s_inflateInit2_).
Definition PC_II2_RET : Z := (symaddr (Symbols.Plain.s_inflateInit2_ + 0x80)%Z).

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** M1's inflateInit2 arm before its windowBits test: the state through rt_zalloc, then its junk *)
Definition iinit_progR : MP (zgptr * list Z) :=
  Monad.mbind (zalloc_s' 7176) (fun p => Monad.mbind (Monad.mpick 7176) (fun j => Monad.mret (p, j))).

(* [1.4: at the zalloc call s1 holds strm and s2 windowBits; s0 is the caller's] *)
Definition ii2_at_zalloc (S lo : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte) (jstate : word) (jrest : list byte)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (wz PC_II2_RET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0 (wz S) (wz 0) (wz 1) (wz 7176) a3 a4 a5 a6 a7
                  (wz 15) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz Z_ZCALLOC) fc None m' (seg_rom psegs)
    /\ rw_cells psegs m' (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]
    /\ stk psegs m' lo (bv_unsigned sp + -32)
    /\ rw_cells psegs m' S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 jstate; C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 24 jrest])
    /\ munch [(lo, bv_unsigned sp); (S, S + 112)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'.

(** inflateInit2_'s entry to rt_zalloc's entry: the version / size / stream checks, zalloc != 0 and zfree != 0 (the
    harness's stream; 1.4 tests them before the frame), the frame, and ZALLOC(strm, 1, 7176) *)
Lemma iinit2_to_zalloc : forall (S lo : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo ->
  rw_cells psegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 24 jrest]) ->
  bv_unsigned sp <= S -> S + 112 < 2^63 ->
  mem_inv psegs m ->
  evt psegs (ii2_at_zalloc S lo ni ai ti no ao to p1 p2 jstate jrest ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (wz 15) (wz A_ZVERSION) (wz ZS_SIZEOF) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz Z_INFLATEINIT2_) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK LO1 LO2 ZS SPS S63 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp); (S, S + 112)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold zs_pub in ZS. cbn [app] in ZS. unfold Z_ZCALLOC, Z_ZCFREE in ZS.
  unfold Z_INFLATEINIT2_, A_ZVERSION, ZS_SIZEOF. carve_frame 32%nat STK.
  (* [li a4,-6; beqz version; li a5,112; bne size; lbu version[0]; li a3,'1'; bne; beqz strm] *)
  zs. zs. br_false. zs. zs. br_false. do 2 zs. zs. br_false. zs. br_false.
  (* [ld zalloc; sd msg = 0; bnez zalloc] *)
  do 2 zs. zs. br_true.
  (* [the frame; mv s2,a1; ld zfree; bnez zfree] *)
  do 7 zs. zs. br_true.
  (* [mv s1,a0; ld opaque; 7176; li a1,1; jalr zalloc] *)
  do 6 zs.
  apply evt_done. unfold ii2_at_zalloc. do 13 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact STK|]. split; [unfold zs_pub, Z_ZCALLOC, Z_ZCFREE; cbn [app]; exact ZS|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(* [the head's bytes 8..168 right after the memset, one cell per access width of inflateInit2_'s stores (four word
    stores at 16 / 20 / 64 / 68) and of inflateReset: ireset14_pre's cells past strm, at zero] *)
Definition hz_tail2 : list cell :=
  [C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C8 (wz 0);
   C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0)].

(** rt_zalloc's return (the state at A) to inflateInit2_'s return: the memset, the state's first fields, the
    windowBits decode at 15, inflateReset, Z_OK. The post is W5R Z_iinit's ii_block_post14 (inflateInit_'s). *)
Lemma iinit2_block14 : forall (S A lo : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte) (jstate : word) (jrest junk : list byte)
    (ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s1 s2 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegs m (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
  stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 128 -> (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo ->
  rw_cells psegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 jstate; C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 24 jrest]) ->
  rw_cells psegs m A [CB (Z.to_nat 7176) junk] ->
  bv_unsigned sp <= S -> S + 112 < 2^63 -> 0 < A -> A + 7176 <= lo ->
  mem_inv psegs m ->
  evt psegs (ii_block_post14 S A lo ni ai no ao p1 p2 jrest ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_II2_RET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0 (wz S) (wz A) a1 a2 a3 a4 a5 a6 a7 (wz 15) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_II2_RET) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 LO2 ZS WJ SPS S63 A0 A1 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp); (S, S + 112); (A, A + 7176)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold zs_pub in ZS. cbn [app] in ZS. unfold Z_ZCALLOC, Z_ZCFREE in ZS.
  (* [the strm's last 24 bytes: data_type (inflateReset stores it), its pad, adler, reserved] *)
  apply (rw_cells_split_CB psegs m S [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti); C8 (wz no); C4 (wz ao); CB 4 p2; C8 (wz to); C8 (wz 0); C8 jstate; C8 (wz (symaddr Symbols.Plain.s_rt_zalloc)); C8 (wz (symaddr Symbols.Plain.s_rt_zfree)); C8 (wz 0)]
           24 jrest [] [4; 4; 8; 8]%nat) in ZS; [|reflexivity]. cbn [app mk_CB_cells] in ZS.
  (* [the fresh block: its first 8 bytes (strm goes there) and the 7168 the memset clears] *)
  assert (LJ : length junk = Z.to_nat 7176) by exact (proj1 (proj1 (proj1 WJ))).
  assert (WJ' : rw_cells psegs m A [CB (length junk) junk]) by (rewrite LJ; exact WJ).
  pose proof (cb_subZ m A junk 8 7168 WJ' ltac:(lia) ltac:(lia) ltac:(rewrite LJ; lia)) as C8r.
  pose proof (cb_subZ m A junk 0 8 WJ' ltac:(lia) ltac:(lia) ltac:(rewrite LJ; lia)) as C8l. rewrite Z.add_0_r in C8l. change (Z.to_nat 8) with 8%nat in C8l.
  clear WJ WJ'.
  assert (E32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply unsigned_lit; lia).
  (* [beqz state; mv s0,a0; a0 = state + 8; a2 = 7 << 10; a1 = 0; jal memset] *)
  unfold PC_II2_RET. zs. br_false.
  do 6 zs.
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    eapply evt_cut; [eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.F_memset.memset_callZ with (D := A + 8) (C := 0) (N := 7168); [exact C8r| eassumption| lia| lia| lia| lia] | post_call segs mm] end.
  change (0 mod 256) with 0 in POST.
  lazymatch type of POST with rw_cells _ ?mm _ _ => rename mm into mz end.
  (* [the cleared bytes: head 8..168, lens, work, codes, tail] *)
  assert (POST' : rw_cells psegs mz (A + 8) [CB (length (repeat (Z_to_bv 8 0) (Z.to_nat 7168))) (repeat (Z_to_bv 8 0) (Z.to_nat 7168))])
    by (rewrite repeat_length; exact POST).
  pose proof (cb_subZ mz (A + 8) _ 0 160 POST' ltac:(lia) ltac:(lia) ltac:(rewrite repeat_length; lia)) as HZ.
  pose proof (cb_subZ mz (A + 8) _ 160 640 POST' ltac:(lia) ltac:(lia) ltac:(rewrite repeat_length; lia)) as ZL0.
  pose proof (cb_subZ mz (A + 8) _ 800 576 POST' ltac:(lia) ltac:(lia) ltac:(rewrite repeat_length; lia)) as ZW0.
  pose proof (cb_subZ mz (A + 8) _ 1376 5776 POST' ltac:(lia) ltac:(lia) ltac:(rewrite repeat_length; lia)) as ZC0.
  pose proof (cb_subZ mz (A + 8) _ 7152 16 POST' ltac:(lia) ltac:(lia) ltac:(rewrite repeat_length; lia)) as ZT.
  clear POST POST'.
  rewrite Z.add_0_r in HZ.
  replace (A + 8 + 160) with (A + 168) in ZL0 by lia. replace (A + 8 + 800) with (A + 808) in ZW0 by lia.
  replace (A + 8 + 1376) with (A + 1384) in ZC0 by lia. replace (A + 8 + 7152) with (A + 7160) in ZT by lia.
  assert (HZ8 : rw_cells psegs mz (A + 8) hz_tail2).
  { eapply rw_cells_recast; [exact HZ| unfold hz_tail2; cbn [cells_wf cell_wf]; repeat split| vm_compute; reflexivity]. }
  assert (ZL : rw_cells psegs mz (A + 168) [CB (Z.to_nat 640) (repeat (Z_to_bv 8 0) (Z.to_nat 640))]).
  { eapply rw_cells_recast; [exact ZL0| cbn [cells_wf cell_wf]; rewrite repeat_length; repeat split| vm_compute; reflexivity]. }
  assert (ZW : rw_cells psegs mz (A + 808) [CB (Z.to_nat 576) (repeat (Z_to_bv 8 0) (Z.to_nat 576))]).
  { eapply rw_cells_recast; [exact ZW0| cbn [cells_wf cell_wf]; rewrite repeat_length; repeat split| vm_compute; reflexivity]. }
  assert (ZC : rw_cells psegs mz (A + 1384) [CB (Z.to_nat 5776) (repeat (Z_to_bv 8 0) (Z.to_nat 5776))]).
  { eapply rw_cells_recast; [exact ZC0| cbn [cells_wf cell_wf]; rewrite repeat_length; repeat split| vm_compute; reflexivity]. }
  assert (GT : rw_cells psegs mz (A + 7160) [C8 (wz 0); C4 (wz 0); C4 (wz 0)]).
  { eapply rw_cells_recast; [exact ZT| cbn [cells_wf cell_wf]; repeat split| vm_compute; reflexivity]. }
  clear HZ ZL0 ZW0 ZC0 ZT.
  unfold hz_tail2 in HZ8.
  (* [mv a2,s1; strm->state = state; mode HEAD; ld zalloc / zfree; state->strm = strm; state->mode; li a0,-2;
      beqz zalloc] *)
  do 9 zs. zs. br_false.
  (* [windowBits 15: mv a1,s2; bltz; li a5,48; srlw; bgeu 48; and 15; wrap = 0 + 5; a5 = 15 - 8; li a6,8;
      bltu 8 (taken)] *)
  zs. zs. br_false. do 2 zs. zs. br_false. do 4 zs. zs. br_true.
  (* [wrap, reqwrap, wbits, reqbits] *)
  do 4 zs.
  (* [the head as inflateReset reads it] *)
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (GA : rw_cells psegs mm A (ireset14_pre S)) end.
  { unfold ireset14_pre.
    change [C8 (wz S); C4 (wz 16180); C4 (wz 0); C4 (wz 5); C4 (wz 5); C8 (wz 0); C4 (wz 0); C4 (wz 0);
            C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 (wz 15); C4 (wz 15); C8 (wz 0); C4 (wz 0); C4 (wz 0);
            C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C8 (wz 0);
            C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0)]
      with ([C8 (wz S)] ++ [C4 (wz 16180); C4 (wz 0); C4 (wz 5); C4 (wz 5); C8 (wz 0); C4 (wz 0); C4 (wz 0);
            C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 (wz 15); C4 (wz 15); C8 (wz 0); C4 (wz 0); C4 (wz 0);
            C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C8 (wz 0);
            C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0)]).
    apply rw_cells_app. split; [exact C8l|]. cbn [cells_size csize]. replace (A + Z.of_nat (8 + 0)) with (A + 8) by lia.
    eapply rw_cells_recast; [exact HZ8| cbn [cells_wf cell_wf]; repeat split|
      vm_compute; repeat (apply f_equal2; [apply bv_eq; reflexivity|]); reflexivity]. }
  clear C8l HZ8.
  (* [mv a0,a2; jal inflateReset] *)
  do 2 zs.
  eapply evt_cut.
  { eapply (ireset14_spec S A lo ni ai ti no ao to p1 p2 (firstn 4 jrest) (firstn 4 (skipn 4 jrest))
              (firstn 8 (skipn 4 (skipn 4 jrest))) (firstn 8 (skipn 8 (skipn 4 (skipn 4 jrest)))));
      [rewrite E32; exact STK| rewrite E32; lia| exact LO2| unfold zs_pub, Z_ZCALLOC, Z_ZCFREE; cbn [app]; exact ZS| exact GA| exact GT
      | rewrite E32; lia| exact S63| exact A0| exact A1| eassumption]. }
  intros ms' PO. unfold ireset14_post_st in PO.
  destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MUc & WMc & MIc & STK' & ZS' & GA' & GT').
  rewrite E32 in *. clear ZS GA GT STK.
  lazymatch type of MUc with munch _ ?mm _ => transport_after_call psegs mm m' MUc WMc end. clear MUc WMc.
  replace (ret_pc (wz (symaddr (Symbols.Plain.s_inflateInit2_ + 0x13c)%Z))) with (wz (symaddr (Symbols.Plain.s_inflateInit2_ + 0x13c)%Z)) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
  (* [beqz a0 (Z_OK: taken); li a4,0; j; the frame's loads; mv a0,a4; ret] *)
  zs. br_true. do 2 zs. do 5 zs.
  release_frame FR STK' (bv_unsigned sp).
  do 2 zs.
  apply evt_done. unfold ii_block_post14. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK'|].
  split; [exact ZS'|]. split; [exact GA'|]. split; [exact GT'|]. split; [exact ZL|]. split; [exact ZW| exact ZC].
Qed.

(* [1.4: the model's s_pre zeroes the state (zmemzero) and never reads the allocator's bytes] *)
Lemma iinit_of_orc_any : forall j1 j2 : list byte, iinit_of (orc j1) = iinit_of (orc j2).
Proof. intros j1 j2. unfold iinit_of, s_pre. reflexivity. Qed.

Definition iinitR_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S ni ai no ao : Z) (p1 p2 : list byte) (lo B : Z) (canary : word) (m : mem)
    (r : zgptr * list Z) (s' : PState) : machine_state -> Prop :=
  let '((p, A), j) := r in
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' (junk : list byte),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ j = map bv_unsigned junk /\ length junk = 7176%nat
    /\ lx_post_env m m' s s' (iblocks None 0 p A) LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
    /\ a0 = wint Z_OK
    /\ rw_cells psegs m' S (zs_pub ni ai 0 no ao 0 p1 p2)
    /\ IREPq m' (Z_irep.mkIL S A 0 0 0) (iinit_of (orc junk)) (iz_z (i_init the_zapi))
    /\ IREL (iinit_of (orc junk)) (i_init the_zapi) /\ ATY (iinit_of (orc junk)) /\ PATIq (iinit_of (orc junk)).

(** inflateInit2_(strm, 15, version, 112) on a stream run_init set up *)
Definition inflateInit2_stmtR : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte)
         (lo B : Z) (errv canary : word),
  lx_env m s [] LB sp tp B lo errv canary ->
  rw_cells psegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 24 jrest]) ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_INFLATEINIT_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S -> a1 = wz 15 -> a2 = wz A_ZVERSION -> a3 = wz ZS_SIZEOF ->
  implM psegs iinit_progR s
        (iinitR_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_INFLATEINIT2_) fc None m (seg_rom psegs)).

(* W5R Z_iinit's 1.4 ired14 / iinit_red, verbatim (Ltacs local to that file) *)
Local Ltac ired14 := cbn [w_s w_c w_r is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk is_reqwrap is_reqbits ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret iset_mode iset_last iset_wrap iset_havedict iset_flags iset_dmax iset_check iset_total iset_head iset_wbits iset_wsize iset_whave iset_wnext iset_window iset_window_blk iset_hold iset_bits iset_length iset_offset iset_extra iset_lencode iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen iset_ndist iset_have iset_next iset_lens iset_work iset_codes iset_sane iset_back iset_was iset_self_blk iset_reqwrap iset_reqbits icset_input icset_next_in icset_avail_in icset_outbuf icset_next_out icset_avail_out icset_total_in icset_total_out icset_adler icset_data_type icset_msg irset_next irset_have irset_put irset_left irset_hold irset_bits irset_in irset_out irset_ret wset_s wset_c wset_r].

Local Ltac iinit_red :=
  unfold iinit_of, ireset_s, s_pre, is_of_oracle, lay_ref;
  cbn [lay_mode lay_last lay_wrap lay_havedict lay_flags lay_dmax lay_check lay_total lay_head lay_wbits lay_wsize lay_whave lay_wnext lay_window lay_hold lay_bits
       lay_length lay_offset lay_extra lay_lencode lay_distcode lay_lenbits lay_distbits lay_ncode lay_nlen lay_ndist lay_have lay_next lay_lens lay_work lay_codes
       lay_sane lay_back lay_was il_S il_As il_Aw il_NI il_NO win_addr cp_addr];
  ired14; change (ir2_wrap MAX_WBITS) with 5; change (ir2_wb MAX_WBITS) with 15.

Section INIT2.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis HFRAME : RHEAP_frame_stmt.
  Hypothesis HBR : RHEAP_block_range_stmt.
  Hypothesis HND : RHEAP_blocks_nodup_stmt.
  Hypothesis HBD : RHEAP_blocks_disjoint_stmt.
  Local Notation rtz_allocH := (rtz_alloc MALLOC HBR HFRAME).

  Theorem inflateInit2_proofR : inflateInit2_stmtR.
  Proof.
    unfold inflateInit2_stmtR. intros until canary. intros ENV ZS SIF LOSP SP16 FRM0 -> -> -> ->.
    pose proof ENV as E0. unfold lx_env in E0. destruct E0 as (HP & LXS & ZLS & SEW & SSP & AUX & SPB & B63 & STK & LOC & LOG & ERR & TP & MI).
    destruct SIF as (SF1 & SF2 & SF3). unfold ZS_SIZEOF in SF2. unfold Z_INFLATEINIT_STACK, RMALLOC_STACK in LOSP. unfold GLOBALS_TOP in LOG.
    pose proof alloc_ceiling_range as CR.
    eapply implM_evt; [exact (iinit2_to_zalloc S lo ni ai ti no ao to p1 p2 jmsg jstate jrest ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                               STK ltac:(lia) ltac:(lia) ZS SF1 ltac:(lia) MI)|].
    intros ms1 (t0' & t1' & t2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & -> & FR & STK1 & ZS1 & MU1 & WM1 & MI1).
    assert (E32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply unsigned_lit; lia).
    assert (ENV1 : lx_env m1 s [] LB (wz (bv_unsigned sp + -32)) tp B lo errv canary).
    { eapply (lx_env_munch [(lo, bv_unsigned sp); (S, S + 112)] m m1 s [] LB sp (wz (bv_unsigned sp + -32)) tp B lo errv canary HFRAME ENV MU1 WM1 MI1);
        [rewrite E32; exact STK1| rewrite E32; lia| |].
      - constructor; [|constructor; [|constructor]]; unfold rclient_write_ok; cbn [fst snd]; left; lia.
      - intros a Ha. cbn [outside]. repeat split; lia. }
    (* the state: rt_zalloc(opaque, 1, 7176) *)
    unfold iinit_progR.
    eapply (rtz_allocH _ _ (wz PC_II2_RET) (wz (bv_unsigned sp + -32)) gp tp t0' t1' t2' s0 (wz S) (wz 0) (wz 1) (wz 7176) a3' a4' a5' a6' a7'
              (wz 15) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F fc m1 s [] LB 1 7176 lo B errv canary);
      [ exact ENV1 | rewrite E32; unfold RMALLOC_STACK; lia | reflexivity | reflexivity | lia | lia | lia | ].
    intros p A junk st' m2 errv2 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 ENV2 HPR EFA ESO RBR WJ.
    change (rtz_n 1 7176) with 7176 in ENV2, RBR, WJ.
    rewrite E32 in HPR. cbn [app] in HPR.
    pose proof ENV2 as (HP2 & _ & _ & _ & _ & AUX2 & _ & _ & STK2 & _ & _ & ERR2 & _ & MI2). rewrite E32 in STK2.
    cbv beta.
    assert (LJ : length junk = 7176%nat).
    { pose proof WJ as [[WF _] _]. cbn [cells_wf cell_wf] in WF. destruct WF as [WF _]. exact WF. }
    (* M1's pick of the state's junk: the machine's *)
    eapply implM_pick with (bs := map bv_unsigned junk).
    rewrite (fit_id 7176 (map bv_unsigned junk)) by (rewrite length_map; exact LJ).
    apply implM_ret.
    replace (ret_pc (wz PC_II2_RET)) with (wz PC_II2_RET) by (symmetry; apply ret_pc_even; [unfold PC_II2_RET; lia| reflexivity]).
    assert (AGC : forall A0 n, bv_unsigned sp + -32 <= A0 -> 0 <= n -> A0 + n <= 2^64 -> Z_dview.agree_on A0 (A0 + n) m1 m2).
    { intros A0 n H1 H2 H3 a Ha. apply HPR; [lia|]. left. lia. }
    apply (Z_dview.rw_cells_agree m1 m2) in FR; [|apply AGC; cbn [cells_size csize Nat.add]; lia].
    apply (Z_dview.rw_cells_agree m1 m2) in ZS1; [|apply AGC; unfold zs_pub; cbn [app cells_size csize Nat.add]; lia].
    assert (BLB : forall b, In b LB -> blk_addr b + blk_size b <= lo /\ 0 < blk_addr b).
    { intros b Hb. pose proof (HBR _ _ _ b HP Hb) as (Q1 & Q2 & Q3 & Q4 & Q5). lia. }
    assert (PRES1 : lx_pres LB (bv_unsigned sp) [(S, S + ZS_SIZEOF)] m m1).
    { apply (lx_pres_of_munch LB (bv_unsigned sp) _ [(lo, bv_unsigned sp); (S, S + 112)] m m1 MU1 WM1).
      intros a (NX & HC). cbn [rin_ivs fst snd] in NX. unfold ZS_SIZEOF in NX. cbn [outside].
      destruct HC as [H|[(b & Hb & Hr)|[H _]]]; [| pose proof (BLB _ Hb)|]; repeat split; lia. }
    assert (PRES2 : lx_pres LB (bv_unsigned sp) [(S, S + ZS_SIZEOF)] m1 m2).
    { apply lx_pres_of_heap_pres. eapply rheap_pres_weaken; [exact HPR| lia| auto]. }
    destruct RBR as (RB1 & RB2 & RB3 & RB4 & RB5).
    assert (BOK : blk_ok A 7176) by (unfold blk_ok; repeat split; try assumption; lia).
    assert (A1 : A + 7176 <= lo) by lia.
    assert (SEPB : forall b, In b LB -> blk_addr b + blk_size b <= A \/ A + 7176 <= blk_addr b).
    { intros b Hb. pose proof (heap_sep st' [(p, A, 7176)] LB m2 (p, A, 7176) b HND HBD HP2 (or_introl eq_refl) Hb) as X. cbn [blk_addr blk_size fst snd] in X. lia. }
    assert (LJ' : length junk = Z.to_nat 7176) by (rewrite LJ; reflexivity).
    (* 1.4: inflateInit2_ zeroes the state past byte 8, decodes windowBits and calls inflateReset (iinit2_block14) *)
    eapply evt_mono; [exact (iinit2_block14 S A lo ni ai ti no ao to p1 p2 jstate jrest junk ra sp gp tp u0 u1 u2 s0 b1 b2 b3 b4 b5 b6 b7
                                s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 s1 s2 F fc m2 FR STK2 ltac:(lia) ltac:(lia) ZS1 WJ SF1 ltac:(lia) RB1 A1 MI2)|].
    clear WJ.
    intros ms' (v0 & v1 & v2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & m' & -> & MU' & WM' & MI' & STK' & ZS' & GA' & GT' & ZL & ZW & ZC).
    (* the fresh state is read at jkz = the block's first 8 junk bytes followed by zeros; the model's state is the
       same at every junk *)
    remember (sub junk (Z.to_nat 0) (Z.to_nat 8) ++ repeat (Z_to_bv 8 0) (Z.to_nat 7168)) as jkz eqn:Ejkz.
    assert (HZz : forall k, 8 <= Z.of_nat k < 7176 -> nth k jkz (Z_to_bv 8 0) = Z_to_bv 8 0).
    { intros k Hk. subst jkz. rewrite app_nth2.
      - apply nth_repeat.
      - rewrite sub_length; [lia| rewrite LJ'; lia]. }
    pose proof (iinit_IST14 m' S A 0 0 jkz HZz GA' GT' ZL ZW ZC BOK) as HIST.
    rewrite (iinit_of_orc_any jkz junk) in HIST.
    apply rw_cells_app in ZS'. destruct ZS' as [ZPUB ZPRIV]. unfold zs_pub in ZPRIV. cbn [cells_size csize Nat.add] in ZPRIV.
    unfold iinitR_post. cbv beta iota. exists v0, v1, v2, (wz 0), c1, c2, c3, c4, c5, c6, c7, v3, v4, v5, v6, F, fc, m', junk.
    split; [reflexivity|]. split; [reflexivity|]. split; [exact LJ|].
    change (Zlib_iface.iblocks None 0 p A) with [(p, A, 7176)].
    split; [|split; [|split; [|split]]].
    + unfold lx_post_env. split.
      { exists errv2. eapply (lx_env_munch _ m2 m' st' [(p, A, 7176)] LB (wz (bv_unsigned sp + -32)) sp tp B lo errv2 canary HFRAME ENV2 MU' WM' MI' STK'); [lia| |].
        - constructor; [|constructor; [|constructor; [|constructor]]]; unfold rclient_write_ok; cbn [fst snd].
          + left; lia.
          + left; lia.
          + right; right. exists (p, A, 7176). split; [left; reflexivity|]. cbn [blk_addr blk_size fst snd]. lia.
        - intros a Ha. cbn [outside]. repeat split; lia. }
      split; [exact FRM0|]. split; [|split; assumption].
      eapply lx_pres_trans; [exact PRES1|]. eapply lx_pres_trans; [exact PRES2|].
      apply (lx_pres_of_munch LB (bv_unsigned sp) _ _ m2 m' MU' WM').
      intros a (NX & HC). cbn [rin_ivs fst snd] in NX. unfold ZS_SIZEOF in NX. cbn [outside].
      destruct HC as [H|[(b & Hb & Hr)|[H _]]]; [| pose proof (BLB _ Hb); pose proof (SEPB _ Hb)|]; repeat split; lia.
    + unfold wint, Z_OK. reflexivity.
    + exact ZPUB.
    + destruct zi_init_z as (EMSG & EADL & _ & _).
      split; [|exact HIST].
      (* [1.4: inflateReset stores data_type = 0; its pad and reserved stay the strm's junk] *)
      pose proof (proj1 (proj1 ZPRIV)) as WF. cbn [cells_wf cell_wf] in WF. destruct WF as (_ & _ & _ & _ & _ & _ & L1 & _ & L2 & _).
      destruct (le8_of_bytes (firstn 8 (skipn 8 (skipn 4 (skipn 4 jrest))))) as (zrs & _ & Ers); [exact L2|].
      exists (wz 0), (firstn 4 (skipn 4 jrest)), (wz zrs). cbn [il_S].
      change (i_init the_zapi) with zi_init.
      eapply rw_cells_recast; [exact ZPRIV| |].
      * unfold izs_priv_cells. cbn [cells_wf cell_wf]. repeat split. exact L1.
      * unfold izs_priv_cells. cbn [cells_bytes cbytes il_As]. rewrite EMSG, EADL. change (imsg_ptr MSG_NULL) with 0.
        rewrite Ers. reflexivity.
    + change (i_init the_zapi) with zi_init.
      split; [apply IREL_init|]. split.
      { unfold ATY. iinit_red. split; [apply ty16_init|]. split; [apply ty16_init| apply ty32_init]. }
      left; unfold PATIq0. iinit_red. split; [right; left; reflexivity|].   (* [N6] PATIq0; [N7] raw's 0 first *) split; [left; lia|].   (* [N4] *) split; [reflexivity|].
      split; [right; split; [reflexivity| left; reflexivity]|]. split; [unfold HEAD, FLAGS, HCRC; lia|]. split; [left; reflexivity|]. split; [left; reflexivity|].
      intros i Hi. unfold arr_make in Hi. rewrite arr_len_init in Hi. lia.
  Qed.
End INIT2.
End WithCeiling0.
