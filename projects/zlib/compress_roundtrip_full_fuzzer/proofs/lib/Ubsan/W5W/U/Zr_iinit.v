(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [14] W5W at zlib 1.4 (pc-inflate           , the init pair;           s5): inflateInit2_ of the 1.4 UBSan
   round-trip image (RtImageU; listing gd/w/v14/img/14-ubsan.dis) at        , windowBits 15. RE-WALKED, not merged:
   the 1.4 U code differs from plain 1.4 (W5N/P/Zr_iinit dd170806) after the ZALLOC. The 1.4 U code: a 48-byte frame
   (ra, s0..s3; 8 bytes of pad at its bottom), li s0,-6, the version / size / stream checks, the stream alignment
   trap ([U]), zalloc / zfree tests, ZALLOC(opaque, 1, 7176) with 7176 kept in s0 (return to        ); then
   memset(state, 0, 7176) on the WHOLE block (the plain build clears state + 8 only), the state alignment trap ([U]),
   strm->state, state->strm, mode = HEAD, and inflateReset2(strm, windowBits) at         (       's W5W
   Z_ireset2.ireset2_spec, from ireset_pre: the head with strm, HEAD and zeros); it returns Z_OK to        .
   The block after the ZALLOC is        's W5W Z_iinit.iinit_block14 (inflateInit_) at inflateInit2_'s registers; its
   post is that file's ii_block_post14. The top-level composition is W5N 1.4's (rtz_allocH at 7176, iinit_IST14 at
   the zeroed copy jkz, iinit_of_orc_any). PATIq keeps bk_ok ([U]). Edits marked [14]. *)
(* W5W (pc-inflate           , the UBSan bridge,                s1): the U twin of                  md5                                 , by
   hand. inflateInit2_ of the UBSan round-trip image (RtImageU) at         on a harness stream, windowBits 15. The U code
   is the plain code with two alignment traps: strm & 7 (before strm->zalloc is read) and state & 7 (after ZALLOC), each
   a bne to the unimp at        , and the windowBits register x8 set after the version / size / stream checks. The
   first trap is discharged by strm_in_frame (U: S mod 8 = 0), the second by rblock_range (A mod 16 = 0). The other
   U changes: the image is RtImageU's, the allocator words are rt_zalloc         / rt_zfree        , the heap floor is
          , and PATIq carries bk_ok (        W5W/U/Z_irep). Edits marked [U]. *)
(* W5N (                  , N4: inflate at every window 8..15 and the header window 0): copy of                  md5                                 ; module paths of the copied set moved to W5N (                  ). N4's window edits are marked [N4]. *)
(* unit-d           , W5 §1 (         ): inflateInit2_ on a harness stream, windowBits 15, as the harness calls it
   (rt_iinit_spec's ZIInit). The stream's zalloc / zfree are rt_zalloc / rt_zfree, so the state's ZALLOC reaches
   rt_zalloc (Zs_rtz.rtz_alloc).

   The machine implements M1's allocation and junk pick, [iinit_progR] = zalloc_s 7176 then mpick 7176 (RtMSpec's
   inflateInit2 arm before its iwb_okb test, verbatim over Zs_rtz's primed effects): M1's pick is the state block's
   junk as the machine leaves it. The post is W5's inflateInit post (IREPq / IREL / ATY / PATIq at iinit_of (orc junk))
   at that junk and the block M1 names. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Drv_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.F_fwrite.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zh_kit.
(* [14] W5U/U/Z_img is not imported (1.4: no GOT read), as in        's W5W Z_iinit *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_iinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Z_ireset2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Z_iinit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.U.Zs_rtz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.UU_rt_cur.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5U.U.F_memset.   (* [14] memset_callZ
  at        , as        's W5W Z_iinit *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.RefInflateSafeTY ubsan_halts.Z.RefInflateInit1
  ubsan_halts.Z.RefInflateInit_run ubsan_halts.Z.ZApiInst. From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib
    Require Import ubsan_halts.ZG.ZTaintI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Local Notation psegs := RtImageU.rtu_psegs.   (* [U] *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Transparent the_zapi.

Local Notation MP := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.M PState).

Definition Z_INFLATEINIT2_ : Z := (symaddr Symbols.Ubsan.s_inflateInit2_).   (* [U][14] *)
Definition PC_II2_RET : Z := (symaddr (Symbols.Ubsan.s_inflateInit2_ + 0x74)%Z).   (* [U][14] the return from ZALLOC *)

(* [U] the alignment trap tests: andi x12, x, 7 then bne x12, x0 *)
Local Ltac trap_false K :=
  if_cases K; zify_cond K;
  try (rewrite ?unsigned_lit in K by lia; rewrite ?UU_rt_cur.land7_mod8 in K by lia; exfalso; lia).

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** M1's inflateInit2 arm before its windowBits test: the state through rt_zalloc, then its junk *)
Definition iinit_progR : MP (zgptr * list Z) :=
  Monad.mbind (zalloc_s' 7176) (fun p => Monad.mbind (Monad.mpick 7176) (fun j => Monad.mret (p, j))).

(* [14][U] at the zalloc call: s0 = 7176 (the size, kept for the memset), s2 = strm, s3 = windowBits; s1 is the
   caller's; the frame (48 bytes) saves s3 / s2 / s1 / s0 / ra above 8 bytes of pad *)
Definition ii2_at_zalloc (S lo : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte) (jstate : word) (jrest : list byte)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' fj,
    ms' = MS (mkR (wz PC_II2_RET) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz 7176) s1 (wz 0) (wz 1) (wz 7176) a3 a4 a5 a6 a7
                  (wz S) (wz 15) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz Z_ZCALLOC) fc None m' (seg_rom psegs)
    /\ rw_cells psegs m' (bv_unsigned sp + -48) [CB 8 fj; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ stk psegs m' lo (bv_unsigned sp + -48)
    /\ rw_cells psegs m' S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 jstate; C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 24 jrest])
    /\ munch [(lo, bv_unsigned sp); (S, S + 112)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'.

(** inflateInit2_'s entry to rt_zalloc's entry: the frame, the version / size / stream checks, the stream's alignment
    trap ([U]), zalloc != 0 and zfree != 0 (the harness's stream), and ZALLOC(opaque, 1, 7176) *)
Lemma iinit2_to_zalloc : forall (S lo : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> 0x40000 <= lo ->
  rw_cells psegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 24 jrest]) ->
  bv_unsigned sp <= S -> S + 112 < 2^63 -> S mod 8 = 0 ->
  mem_inv psegs m ->
  evt psegs (ii2_at_zalloc S lo ni ai ti no ao to p1 p2 jstate jrest ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (wz 15) (wz A_ZVERSION) (wz ZS_SIZEOF) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz Z_INFLATEINIT2_) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK LO1 LO2 ZS SPS S63 S8 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp); (S, S + 112)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold zs_pub in ZS. cbn [app] in ZS. unfold Z_ZCALLOC, Z_ZCFREE in ZS.
  unfold Z_INFLATEINIT2_, A_ZVERSION, ZS_SIZEOF. carve_frame 48%nat STK.
  (* [14] add sp,-48; sd ra / s0 / s1 / s2 / s3 *)
  do 6 zs.
  (* [14] li s0,-6; beqz version; li a4,112; bne size; lbu version[0]; li a3,'1'; bne; beqz strm *)
  zs. zs. br_false. zs. zs. br_false. zs. zs. zs. br_false. zs. br_false.
  (* [U] the stream alignment trap: and a2,a0,7; bnez *)
  zs. zs. trap_false KS.
  (* [14] ld zalloc; sd msg = 0; beqz zalloc *)
  zs. zs. zs. br_false.
  (* [14] mv s3,a1 (windowBits); ld zfree; beqz zfree *)
  zs. zs. zs. br_false.
  (* [14] mv s2,a0; ld opaque; lui a1,2; addw s0 = 7176; li a1,1; mv a2,s0; jalr zalloc *)
  do 7 zs.
  apply evt_done. unfold ii2_at_zalloc. do 14 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact STK|]. split; [unfold zs_pub, Z_ZCALLOC, Z_ZCFREE; cbn [app]; exact ZS|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** [14] rt_zalloc's return (the state at A) to inflateInit2_'s return: memset(A, 0, 7176), the state's alignment
    trap ([U]), strm->state, state->strm, mode = HEAD, inflateReset2 at 15, Z_OK. The post is        's W5W
    Z_iinit.ii_block_post14 (inflateInit_'s). *)
Lemma iinit2_block14 : forall (S A lo : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte) (jstate : word) (jrest junk fj : list byte)
    (ra sp gp tp t0 t1 t2 x9 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s0 s1 s2 s3 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegs m (bv_unsigned sp + -48) [CB 8 fj; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  stk psegs m lo (bv_unsigned sp + -48) -> lo <= bv_unsigned sp - 128 -> 0x40000 <= lo ->
  rw_cells psegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 jstate; C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 24 jrest]) ->
  rw_cells psegs m A [CB (Z.to_nat 7176) junk] ->
  bv_unsigned sp <= S -> S + 112 < 2^63 -> 0 < A -> A + 7176 <= lo ->
  mem_inv psegs m ->
  S mod 8 = 0 -> A mod 16 = 0 ->   (* [U] the trap here and U ireset2_spec *)
  evt psegs (ii_block_post14 S A lo ni ai no ao p1 p2 jrest ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_II2_RET) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz 7176) x9 (wz A) a1 a2 a3 a4 a5 a6 a7 (wz S) (wz 15) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_II2_RET) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 LO2 ZS WJ SPS S63 A0 A1 MI SM AM.
  pose proof (munch_refl [(lo, bv_unsigned sp); (S, S + 112); (A, A + 7176)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold zs_pub in ZS. cbn [app] in ZS.
  (* [the strm's last 24 bytes: data_type (inflateReset stores it), its pad, adler, reserved] *)
  apply (rw_cells_split_CB psegs m S [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti); C8 (wz no); C4 (wz ao); CB 4 p2; C8 (wz to); C8 (wz 0); C8 jstate; C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0)]
           24 jrest [] [4; 4; 8; 8]%nat) in ZS; [|reflexivity]. cbn [app mk_CB_cells] in ZS.
  unfold Z_ZCALLOC, Z_ZCFREE in ZS.
  assert (E48 : bv_unsigned (wz (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply unsigned_lit; lia).
  assert (AL : Z.land A 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2^3) with 8; lia).
  (* [14]                  (A <> 0) *)
  unfold PC_II2_RET. zs. br_false.
  (* [14] mv s1,a0; li a1,0; mv a2,s0; jal memset: the U build clears the whole block, memset(A, 0, 7176) *)
  do 4 zs.
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    eapply evt_cut; [eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.F_memset.memset_callZ with (D := A) (C := 0) (N := 7176);
                     [exact WJ| eassumption| lia| lia| lia| lia] | post_call segs mm] end.
  change (0 mod 256) with 0 in POST.
  lazymatch type of POST with rw_cells _ ?mm _ _ => rename mm into mz end.
  (* [the cleared block: head 0..168 (one C8 for strm's slot, then hz_tail), lens, work, codes, trailer] *)
  assert (POST' : rw_cells psegs mz A [CB (length (repeat (Z_to_bv 8 0) (Z.to_nat 7176))) (repeat (Z_to_bv 8 0) (Z.to_nat 7176))])
    by (rewrite repeat_length; exact POST).
  pose proof (cb_subZ mz A _ 0 8 POST' ltac:(lia) ltac:(lia) ltac:(rewrite repeat_length; lia)) as H0.
  pose proof (cb_subZ mz A _ 8 160 POST' ltac:(lia) ltac:(lia) ltac:(rewrite repeat_length; lia)) as HZ.
  pose proof (cb_subZ mz A _ 168 640 POST' ltac:(lia) ltac:(lia) ltac:(rewrite repeat_length; lia)) as ZL0.
  pose proof (cb_subZ mz A _ 808 576 POST' ltac:(lia) ltac:(lia) ltac:(rewrite repeat_length; lia)) as ZW0.
  pose proof (cb_subZ mz A _ 1384 5776 POST' ltac:(lia) ltac:(lia) ltac:(rewrite repeat_length; lia)) as ZC0.
  pose proof (cb_subZ mz A _ 7160 16 POST' ltac:(lia) ltac:(lia) ltac:(rewrite repeat_length; lia)) as ZT.
  clear POST POST'.
  rewrite Z.add_0_r in H0.
  assert (H08 : rw_cells psegs mz A [C8 (wz 0)]).
  { eapply rw_cells_recast; [exact H0| cbn [cells_wf cell_wf]; repeat split| vm_compute; reflexivity]. }
  assert (HZ8 : rw_cells psegs mz (A + 8) hz_tail).
  { eapply rw_cells_recast; [exact HZ| unfold hz_tail; cbn [cells_wf cell_wf]; repeat split| vm_compute; reflexivity]. }
  assert (ZL : rw_cells psegs mz (A + 168) [CB (Z.to_nat 640) (repeat (Z_to_bv 8 0) (Z.to_nat 640))]).
  { eapply rw_cells_recast; [exact ZL0| cbn [cells_wf cell_wf]; rewrite repeat_length; repeat split| vm_compute; reflexivity]. }
  assert (ZW : rw_cells psegs mz (A + 808) [CB (Z.to_nat 576) (repeat (Z_to_bv 8 0) (Z.to_nat 576))]).
  { eapply rw_cells_recast; [exact ZW0| cbn [cells_wf cell_wf]; rewrite repeat_length; repeat split| vm_compute; reflexivity]. }
  assert (ZC : rw_cells psegs mz (A + 1384) [CB (Z.to_nat 5776) (repeat (Z_to_bv 8 0) (Z.to_nat 5776))]).
  { eapply rw_cells_recast; [exact ZC0| cbn [cells_wf cell_wf]; rewrite repeat_length; repeat split| vm_compute; reflexivity]. }
  assert (GT : rw_cells psegs mz (A + 7160) [C8 (wz 0); C4 (wz 0); C4 (wz 0)]).
  { eapply rw_cells_recast; [exact ZT| cbn [cells_wf cell_wf]; repeat split| vm_compute; reflexivity]. }
  clear H0 HZ ZL0 ZW0 ZC0 ZT.
  unfold hz_tail in HZ8.
  (* [14]                                    ->state; bnez a2 (UBSan: the state is aligned) *)
  do 3 zs. rewrite AL. br_false.
  (* [14] mv a0,s2; mv a1,s3; lui / add a2 = HEAD; sd strm -> state->strm; sw HEAD -> mode; jal inflateReset2 *)
  do 7 zs.
  (* [14] the head as inflateReset2 reads it: strm, HEAD, every other byte 0 *)
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (GA : rw_cells psegs mm A (ireset_pre S)) end.
  { unfold ireset_pre.
    change [C8 (wz S); C4 (wz 16180); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0);
            C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0);
            C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C8 (wz 0);
            C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0)]
      with ([C8 (wz S)] ++ [C4 (wz 16180); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0);
            C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0);
            C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C8 (wz 0);
            C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0)]).
    apply rw_cells_app. split; [exact H08|]. cbn [cells_size csize]. replace (A + Z.of_nat (8 + 0)) with (A + 8) by lia.
    eapply rw_cells_recast; [exact HZ8| cbn [cells_wf cell_wf]; repeat split|
      vm_compute; repeat (apply f_equal2; [apply bv_eq; reflexivity|]); reflexivity]. }
  clear H08 HZ8.
  eapply evt_cut.
  { eapply (ireset2_spec S A lo ni ai ti no ao to p1 p2 (firstn 4 jrest) (firstn 4 (skipn 4 jrest))
              (firstn 8 (skipn 4 (skipn 4 jrest))) (firstn 8 (skipn 8 (skipn 4 (skipn 4 jrest)))));
      [rewrite E48; exact STK| rewrite E48; lia| exact LO2| unfold zs_pub, Z_ZCALLOC, Z_ZCFREE; cbn [app]; exact ZS| exact GA| exact GT
      | rewrite E48; lia| exact S63| exact A0| exact A1| assumption| exact SM| exact AM]. }
  intros ms' PO. unfold ireset2_post in PO.
  destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MUc & WMc & MIc & STK' & ZS' & GA' & GT').
  rewrite E48 in *. clear ZS GA GT STK.
  lazymatch type of MUc with munch _ ?mm _ => transport_after_call psegs mm m' MUc WMc end. clear MUc WMc.
  (* [14] inflateReset2 returns to        ; beqz a0 (Z_OK) ->                           ; 5 ld; add sp; ret *)
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_inflateInit2_ + 0xb0)%Z))) with (wz (symaddr (Symbols.Ubsan.s_inflateInit2_ + 0xb0)%Z)) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
  zs. br_true. zs. do 6 zs.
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

(* [14] W5N 1.4's ired14 / iinit_red, verbatim (Ltacs local to that file) *)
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
                               STK ltac:(lia) ltac:(lia) ZS SF1 ltac:(lia) SF3 MI)|].
    intros ms1 (t0' & t1' & t2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & fj & -> & FR & STK1 & ZS1 & MU1 & WM1 & MI1).
    assert (E48 : bv_unsigned (wz (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply unsigned_lit; lia).
    assert (ENV1 : lx_env m1 s [] LB (wz (bv_unsigned sp + -48)) tp B lo errv canary).
    { eapply (lx_env_munch [(lo, bv_unsigned sp); (S, S + 112)] m m1 s [] LB sp (wz (bv_unsigned sp + -48)) tp B lo errv canary HFRAME ENV MU1 WM1 MI1);
        [rewrite E48; exact STK1| rewrite E48; lia| |].
      - constructor; [|constructor; [|constructor]]; unfold rclient_write_ok; cbn [fst snd]; left; lia.
      - intros a Ha. cbn [outside]. repeat split; lia. }
    (* the state: rt_zalloc(opaque, 1, 7176) *)
    unfold iinit_progR.
    eapply (rtz_allocH _ _ (wz PC_II2_RET) (wz (bv_unsigned sp + -48)) gp tp t0' t1' t2' (wz 7176) s1 (wz 0) (wz 1) (wz 7176) a3' a4' a5' a6' a7'
              (wz S) (wz 15) s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F fc m1 s [] LB 1 7176 lo B errv canary);
      [ exact ENV1 | rewrite E48; unfold RMALLOC_STACK; lia | reflexivity | reflexivity | lia | lia | lia | ].
    intros p A junk st' m2 errv2 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 ENV2 HPR EFA ESO RBR WJ.
    change (rtz_n 1 7176) with 7176 in ENV2, RBR, WJ.
    rewrite E48 in HPR. cbn [app] in HPR.
    pose proof ENV2 as (HP2 & _ & _ & _ & _ & AUX2 & _ & _ & STK2 & _ & _ & ERR2 & _ & MI2). rewrite E48 in STK2.
    cbv beta.
    assert (LJ : length junk = 7176%nat).
    { pose proof WJ as [[WF _] _]. cbn [cells_wf cell_wf] in WF. destruct WF as [WF _]. exact WF. }
    (* M1's pick of the state's junk: the machine's *)
    eapply implM_pick with (bs := map bv_unsigned junk).
    rewrite (fit_id 7176 (map bv_unsigned junk)) by (rewrite length_map; exact LJ).
    apply implM_ret.
    replace (ret_pc (wz PC_II2_RET)) with (wz PC_II2_RET) by (symmetry; apply ret_pc_even; [unfold PC_II2_RET; lia| reflexivity]).
    assert (AGC : forall A0 n, bv_unsigned sp + -48 <= A0 -> 0 <= n -> A0 + n <= 2^64 -> W5U.U.Z_dview.agree_on A0 (A0 + n) m1 m2).
    { intros A0 n H1 H2 H3 a Ha. apply HPR; [lia|]. left. lia. }
    apply (W5U.U.Z_dview.rw_cells_agree m1 m2) in FR; [|apply AGC; cbn [cells_size csize Nat.add]; lia].
    apply (W5U.U.Z_dview.rw_cells_agree m1 m2) in ZS1; [|apply AGC; unfold zs_pub; cbn [app cells_size csize Nat.add]; lia].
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
    (* [14] 1.4 U: inflateInit2_ zeroes the whole state and calls inflateReset2 (iinit2_block14) *)
    eapply evt_mono; [exact (iinit2_block14 S A lo ni ai ti no ao to p1 p2 jstate jrest junk fj ra sp gp tp u0 u1 u2 s1 b1 b2 b3 b4 b5 b6 b7
                                s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 s0 s1 s2 s3 F fc m2 FR STK2 ltac:(lia) ltac:(lia) ZS1 WJ SF1 ltac:(lia) RB1 A1 MI2 SF3 RB2)|].   (* [U] SF3: S mod 8 = 0; RB2: A mod 16 = 0 *)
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
      { exists errv2. eapply (lx_env_munch _ m2 m' st' [(p, A, 7176)] LB (wz (bv_unsigned sp + -48)) sp tp B lo errv2 canary HFRAME ENV2 MU' WM' MI' STK'); [lia| |].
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
      (* [U] PATIq = (PATIq0 \/ PATIqh) /\ bk_ok; the initial back is -1 *)
      unfold PATIq. split; [left|].
      { unfold PATIq0. iinit_red. split; [right; left; reflexivity|].   (* [N6] PATIq0; [N7] raw's 0 first *) split; [left; lia|].   (* [N4] *) split; [reflexivity|].
        split; [right; split; [reflexivity| left; reflexivity]|]. split; [unfold HEAD, FLAGS, HCRC; lia|]. split; [left; reflexivity|]. split; [left; reflexivity|].
        intros i Hi. unfold arr_make in Hi. rewrite arr_len_init in Hi. lia. }
      unfold bk_ok. iinit_red. pose proof (bkmax_range HEAD). lia.
  Qed.
End INIT2.
End WithCeiling0.
