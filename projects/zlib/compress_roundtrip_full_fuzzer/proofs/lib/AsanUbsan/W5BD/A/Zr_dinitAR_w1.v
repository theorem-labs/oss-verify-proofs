(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BD clone (                         ,                       ): W5BR/A/Zr_dinitAR_w1.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR B carry, first pass (mmap-port           ,                     ): W5AR/A/Zr_dinitAR_w1.v md5                                  *)
(* B14 combined 1.4 (                       ): from the b5 copy, re-pointed at the 1.4 combined deflateInit2_
   (       , 1.3.1's code shifted by +0x124 up to the state's ZALLOC).  The walks' scripts are 1.3.1's except: the
   window fall-through [li a3, 9] is at         (558144); the state's ZALLOC takes its size 5968 from s3
   (addw s3; mv a2, s3: one more step), return        .  The registers the later code reads moved: the shadow of
   strm + 64 is in s8 (was s3), the wrap in s6 (was s5), the shadow of strm + 80 in s5 (was s8), the window bits in
   s7 (was s6), and s3 = 5968.  The default allocator arms form zcalloc / zcfree pc-relatively (no GOT load); the
   round trip's nonzero zalloc / zfree skip them.  arw1d from        , arw1b from        .
   W5BD (zlib's default allocator words): the default arms ARE taken, with the same step count as 1.3.1's GOT form;
   1.3.1's GOT premise [ro_cells ..         ..] of arw1b / arw1 is DROPPED (1.4 reads no GOT cell here:        's
              GOT-slot-gone row), as in my ASan 1.4 W5AD edition. *)
(** * W5AR.A.Zr_dinitAR_w1 — deflateInit2_ on the ASan round-trip image (RtImageA,        ) from its entry to the
      state's allocation, at every accepted setting (mmap-port,           ; the ASan carry's deflate gap classes 1 + 2,
      road (B), step 3)

    gzio's W5A/A/Zg_dinitGA.di_w1 / di_w1b (deflateInit_'s fixed arguments, zlib's default zcalloc) re-walked from
    deflateInit2_'s own entry with every argument symbolic: the version and stream-size checks, [strm->msg = Z_NULL],
    the round trip's nonzero zalloc / zfree (the default arms not taken), level -1 -> 6, the three windowBits arms
    (raw        , zlib, gzip), the parameter checks, and the state's [ZALLOC(strm, 1, 5968)]: an indirect call to
    rt_zalloc (       ), return        .
    - [arw1d]: the common tail from         (the level / method / memLevel / window checks, the frame's saves, the
      call), at any effective level [lv], window [w], zlib flag [f] and wrap [wr] the arms can leave;
    - [arw1b]: from         (after version[0]'s shadow check): the remaining checks, the stream's allocator words,
      level -1 -> 6 and the three windowBits arms (the raw arm walked at each of its seven windows);
    - [arw1]: from the entry: the frame, the 13 saves and version[0]'s shadow check (both shadow arms).
    NEW. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.B.Z_bkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.P.ZAr_dinit_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.A.ZAr_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
#[local] Existing Instance default_allocator.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | solve_load_shlit ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Notation wz := (Z_to_bv 64).

Local Ltac ck3 := zstep; zstep; zstep.
Local Ltac sl := zstep; if_false.
Local Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit, ?signed_wz in K by lia; [exfalso; lia | clear K].
(** a branch the context's facts decide: both arms opened, the impossible one closed by lia, exactly one left *)
Local Ltac brD := let K := fresh "K" in if_cases K; zify_cond K; try (exfalso; lia); [ try clear K ].
(** a branch decided by a proof [tac] of its condition's value (where zify_cond's normal form loses the wrap) *)
Local Ltac take_false_by tac :=
  lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    replace c with false by (symmetry; tac); cbv_concl_iota end.
Local Ltac take_true_by tac :=
  lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    replace c with true by (symmetry; tac); cbv_concl_iota end.


Lemma wint_wz : forall x, wint x = wz x.
Proof.
  intros x. unfold wint. apply bv_eq. rewrite !unsigned_lit_wrap. apply Zmod_mod.
Qed.

Section W1.
Variables (S lo sp : Z) (lva wba ml st V : Z) (gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Variables (ni ai ti no ao to : Z) (p1 p2 : list byte) (p3 : list byte) (adl resv : word).
Hypothesis LO : lo + 176 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis RS : 0 < S /\ S mod 8 = 0 /\ S + 112 <= 2^47 /\ ZA_SEGTOP <= S /\ S + 112 <= lo.
Hypothesis SEP9 : S + 112 <= shad S \/ shad S + 14 <= S.
Hypothesis HV : 0 < V /\ V + 8 <= ZA_SEGTOP /\ V mod 8 = 0.
Hypothesis HSET : dset_okAR lva wba ml st.

(** at rt_zalloc's entry for the state: ra =        , a1 = 1, a2 = 5968 (sizeof deflate_state, also in s3); the
    callee-saved registers deflateInit2_'s later code reads (strm + 48 / + 64 / + 80, their shadows, the wrap, the
    window bits, the shadow base; 1.4's allocation: s3 = 5968, s4 = strm + 80, s5 its shadow, s6 the wrap, s7 the window
    bits, s8 the shadow of strm + 64); the frame holds strategy / level / memLevel / strm *)
Definition arw1_postR (lv w wr : Z) (ra tp t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (jstate dt : word) : machine_state -> Prop :=
  fun ms => exists (m1 : mem) (x5 x6 x7 x10 x13 x14 x15 x16 x17 : word) (j0 j1 j2 j3 j4 : list byte),
      ms = MS (mkR (wz DI_RA1R) (wz (sp + -176)) gp tp x5 x6 x7 (wz (S + 48)) (wz (S + 64)) x10 (wz 1) (wz 5968)
                   x13 x14 x15 x16 x17 s2 (wz 5968) (wz (S + 80)) (wz (Z.shiftr (S + 80) 3 + SHB)) (wz wr) (wz (w9R w))
                   (wz (Z.shiftr (S + 64) 3 + SHB)) s9 (wz SHB) (wz (Z.shiftr (S + 48) 3 + SHB)) t3 t4 t5 t6)
              F (wz ZG_ZALLOC) fc None m1 (seg_rom asegs)
      /\ munch [(lo, sp); (S, S + 112)] me m1 /\ wmono asegs me m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo (sp + -176)
      /\ rw_cells asegs m1 (sp + -176)
           (dfr_frame j0 j1 j2 j3 j4 (wz st) (wz lv) (wz ml) (wz S) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells asegs m1 S (zs_rawRJ ni ai ti no ao to p1 p2 jstate dt p3 adl resv) /\ zsh asegs m1 S 14.

(** the common tail from         *)
Lemma arw1d : forall (lv w f wr : Z) (ra tp x6 x7 x10 t3 t4 t5 t6 : word) F fc (me m0 : mem) (jstate dt : word)
    (j0 j1 j2 j3 j4 j5 j6 j7 j8 : list byte),
  0 <= lv <= 9 -> 8 <= w <= 15 -> (f = 0 \/ f = 1) -> (w = 8 -> f = 1) -> 0 <= wr <= 2 -> 1 <= ml <= 9 -> 0 <= st <= 4 ->
  munch [(lo, sp); (S, S + 112)] me m0 -> wmono asegs me m0 -> mem_inv asegs m0 -> stk asegs m0 lo (sp + -176) ->
  rw_cells asegs m0 (sp + -176) [CB 8 j0; CB 8 j1; CB 8 j2; CB 8 j3; CB 8 j4; CB 8 j5; CB 8 j6; CB 8 j7; CB 8 j8;
                                 C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  zsh asegs m0 S 14 -> rw_cells asegs m0 S (zs_rawRJ ni ai ti no ao to p1 p2 jstate dt p3 adl resv) ->
  evt asegs (arw1_postR lv w wr ra tp t3 t4 t5 t6 F fc me jstate dt)
    (MS (mkR ra (wz (sp + -176)) gp tp (wz S) x6 x7 (wz (S + 48)) (wz (S + 64)) x10 (wz lv) (wz 8) (wz w) (wz ml) (wz st)
             (wz f) (wz 4) s2 s3 s4 s5 (wz wr) s7 (wz (Z.shiftr (S + 64) 3 + SHB)) s9 (wz SHB) (wz (Z.shiftr (S + 48) 3 + SHB))
             t3 t4 t5 t6)
        F (wz (symaddr (Symbols.AsanUbsan.s_deflateInit2_ + 0x148))) fc None m0 (seg_rom asegs)).
Proof using LO LOS SPH RS SEP9 HV.
  intros until j8. intros HLV' HW HF HW8 HWR HML HST MU WM MI STK FR ZSH ZS.
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR. pose proof RS as (RS1 & RS2 & RS3 & RS4 & RS5). unfold ZA_SEGTOP in RS4.
  assert (EU176 : bv_unsigned (wz (sp + -176)) = sp + -176) by (apply unsigned_lit; lia).
  assert (EUlv : bv_unsigned (wz lv) = lv) by (apply unsigned_lit; lia).
  assert (EUw : bv_unsigned (wz w) = w) by (apply unsigned_lit; lia).
  assert (EUf : bv_unsigned (wz f) = f) by (apply unsigned_lit; lia).
  assert (EUml : bv_unsigned (wz ml) = ml) by (apply unsigned_lit; lia).
  assert (EUst : bv_unsigned (wz st) = st) by (apply unsigned_lit; lia).
  unfold arw1_postR, DI_RA1R, ZG_ZALLOC, al_zalloc, al_zalloc_init, default_allocator, dfr_frame.
  unfold zs_rawRJ, zs_pub in ZS |- *. cbn [app] in ZS |- *. unfold ZG_ZALLOC, al_zalloc, al_zalloc_init,
    default_allocator, ZG_ZFREE, al_zfree, al_zfree_init, default_allocator in ZS |- *.
  zhide.
  (* level <= 9; method == 8 *)
  zstep. zstep. brD. zstep. zstep. if_false.
  (* memLevel in 1 .. 9 (addiw a2, a4, -10; bltu a2, -9) *)
  zstep. zstep. zstep. rewrite (swrap32_small (ml + -10)) by lia.
  assert (EUml10 : bv_unsigned (wz (ml + -10)) = ml + -10 + 2^64) by (rewrite unsigned_lit_wrap; lia).
  take_false_by ltac:(unfold bv_ltu; rewrite EUml10; change (bv_unsigned (wz (-9))) with 18446744073709551607; apply Z.ltb_ge; lia).
  (* windowBits in 8 .. 15 (andi a2, a3, -8) *)
  zstep. zstep. zstep. rewrite (land_m8R w) by lia. if_false.
  (* windowBits == 8 only at the zlib wrap; B: [bne a3, a7] then [li a3, 9] (the 8 -> 9 fix, which A does after the
     state's zalloc), then the [beqz] on the zlib-wrap test *)
  zstep. zstep. zstep. zstep.
  if_cases K8; zify_cond K8; rewrite ?unsigned_lit in K8 by lia.
  (* the fall-through arm (w = 8) is at [li a3, 9] (1.4:         = 558144) *)
  all: try (lazymatch goal with |- evt _ _ (MS _ _ (wz 558144) _ _ _ _) => zstep end).
  all: zstep; rewrite (lor_w8R w f) by lia; if_false.
  (* zalloc's shadow again; the frame keeps memLevel / level / strategy / strm *)
  all: zstep; sl; zs; zs; zs; zs.
  (* opaque (strm + 80): its shadow; ZALLOC(opaque, 1, 5968) through strm->zalloc (B: [ld a3, 0(s1)], s1 = strm + 64);
     1.4: mv s7, a3; addw s3, a1, 1872; mv a2, s3 (one more step than 1.3.1) *)
  all: zstep; ck3; sl.
  all: zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep.
  all: apply evt_done; do 15 eexists.
  all: split; [unfold w9R; first [ rewrite (proj2 (Z.eqb_eq w 8)) by lia | rewrite (proj2 (Z.eqb_neq w 8)) by lia ]; reflexivity|].
  all: split; [exact MU|]; split; [exact WM|]; split; [assumption|]; split; [assumption|].
  all: split; [exact FR|]; split; [exact ZS| assumption].
Qed.

(** from         (after version[0]'s shadow check) *)
Lemma arw1b : forall (ra tp x6 x7 t3 t4 t5 t6 : word) F fc (me m0 : mem) (jmsg jstate dt : word)
    (j0 j1 j2 j3 j4 j5 j6 j7 j8 : list byte),
  munch [(lo, sp); (S, S + 112)] me m0 -> wmono asegs me m0 -> mem_inv asegs m0 -> stk asegs m0 lo (sp + -176) ->
  rw_cells asegs m0 (sp + -176) [CB 8 j0; CB 8 j1; CB 8 j2; CB 8 j3; CB 8 j4; CB 8 j5; CB 8 j6; CB 8 j7; CB 8 j8;
                                 C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  zsh asegs m0 S 14 -> rw_cells asegs m0 S (zs_rawR ni ai ti no ao to p1 p2 jmsg jstate dt p3 adl resv) ->
  ro_cells asegs m0 V [C1 (Z_to_bv 8 49)] ->
  evt asegs (arw1_postR (eff_levelAR lva) (arm_w wba) (arm_wrap wba) ra tp t3 t4 t5 t6 F fc me jstate dt)
    (MS (mkR ra (wz (sp + -176)) gp tp (wz S) x6 x7 s0 s1 (wz (-6)) (wz lva) (wz 8) (wz wba) (wz ml) (wz st) (wz V) (wz 112)
             s2 s3 s4 s5 s6 s7 s8 s9 (wz SHB) s11 t3 t4 t5 t6)
        F (wz (symaddr (Symbols.AsanUbsan.s_deflateInit2_ + 0x60))) fc None m0 (seg_rom asegs)).
Proof using LO LOS SPH RS SEP9 HV HSET.
  intros until j8. intros MU WM MI STK FR ZSH ZS VBY.
  pose proof HSET as (HARM & HML & HLV & HST).
  pose proof HV as (HV0 & HV1 & HV8). unfold ZA_SEGTOP in HV1.
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR. pose proof RS as (RS1 & RS2 & RS3 & RS4 & RS5). unfold ZA_SEGTOP in RS4.
  assert (EU176 : bv_unsigned (wz (sp + -176)) = sp + -176) by (apply unsigned_lit; lia).
  assert (EUlva : bv_unsigned (wz lva) = lva mod 2^64) by apply unsigned_lit_wrap.
  assert (ESlva : bv_signed (wz lva) = lva) by (apply signed_wz; lia).
  assert (ARMR : -15 <= wba <= 31) by (destruct HARM as [?|[?|?]]; lia).
  assert (EUwba : bv_unsigned (wz wba) = wba mod 2^64) by apply unsigned_lit_wrap.
  assert (ESwba : bv_signed (wz wba) = wba) by (apply signed_wz; lia).
  assert (EUml : bv_unsigned (wz ml) = ml) by (apply unsigned_lit; lia).
  assert (EUst : bv_unsigned (wz st) = st) by (apply unsigned_lit; lia).
  unfold zs_rawR, zs_pub in ZS. cbn [app] in ZS. unfold ZG_ZALLOC, al_zalloc, al_zalloc_init, default_allocator,
    ZG_ZFREE, al_zfree, al_zfree_init, default_allocator in ZS.
  zhide.
  (* stream_size == 112; version[0] == '1'; strm != Z_NULL *)
  zstep. zstep. if_false.
  zstep. zstep. zstep. if_false.
  zstep. zstep. brF.
  (* B: strm's 8-byte alignment check (UBSan), as P4's di_w1b *)
  zstep. al8 S. gF.
  (* strm->msg = Z_NULL (shadow of strm + 48) *)
  zstep. ck3. sl. zs.
  (* zalloc (strm + 64) is 0: the default arm, strm->zalloc = zcalloc (1.4: auipc; add,        ), strm->opaque = 0 *)
  zstep. ck3. sl. zstep. zstep. brF.
  zstep. sl. zstep. zstep. zstep. zs.
  ck3. sl. zs.
  (* zfree (strm + 72) is 0: the default arm, strm->zfree = zcfree (1.4: auipc; add,        ) *)
  zstep. ck3. sl. zstep. zstep. brF. zstep. sl. zstep. zstep. zs.
  (* level == Z_DEFAULT_COMPRESSION ? *)
  zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (ZSJ : rw_cells asegs mm S (zs_rawRJ ni ai ti no ao to p1 p2 jstate dt p3 adl resv))
      by (unfold zs_rawRJ, zs_pub, ZG_ZALLOC, al_zalloc, al_zalloc_init, default_allocator, ZG_ZFREE, al_zfree,
        al_zfree_init, default_allocator; cbn [app]; exact ZS) end.
  clear ZS.
  destruct (Z.eqb_spec lva (-1)) as [LV1 | LVN].
  - rewrite LV1. if_false. zstep. zstep.
    destruct (arm_ok_cases wba HARM) as [(AW & AX & AR) | [(AW & AX & AR) | (AW & AX & AR)]].
    + assert (WC : wba = -15 \/ wba = -14 \/ wba = -13 \/ wba = -12 \/ wba = -11 \/ wba = -10 \/ wba = -9) by lia.
      rewrite AX, AW. destruct WC as [E|[E|[E|[E|[E|[E|E]]]]]]; rewrite E.
      all: if_true; zstep; zstep; if_false; zstep; zstep; zstep; zstep; zstep; if_true.
      all: eapply (arw1d 6 _ 0 0); try eassumption; lia.
    + brD. zstep. zstep. zstep. zstep. brD. zstep. zstep. brD.
      rewrite AX, AW. eapply (arw1d 6 wba 1 1); try eassumption; lia.
    + brD. zstep. zstep. zstep. zstep. brD. zstep. zstep. zstep. zstep. zstep. brD.
      rewrite AX, AW. rewrite (swrap32_small (wba + -16)) by lia.
      eapply (arw1d 6 (wba - 16) 0 2); try eassumption; lia.
  - brD. zstep.
    replace (eff_levelAR lva) with lva by (unfold eff_levelAR; destruct (Z.eqb_spec lva (-1)); [contradiction| reflexivity]).
    destruct (arm_ok_cases wba HARM) as [(AW & AX & AR) | [(AW & AX & AR) | (AW & AX & AR)]].
    + assert (WC : wba = -15 \/ wba = -14 \/ wba = -13 \/ wba = -12 \/ wba = -11 \/ wba = -10 \/ wba = -9) by lia.
      rewrite AX, AW. destruct WC as [E|[E|[E|[E|[E|[E|E]]]]]]; rewrite E.
      all: if_true; zstep; zstep; if_false; zstep; zstep; zstep; zstep; zstep; if_true.
      all: eapply (arw1d lva _ 0 0); try eassumption; lia.
    + brD. zstep. zstep. zstep. zstep. brD. zstep. zstep. brD.
      rewrite AX, AW. eapply (arw1d lva wba 1 1); try eassumption; lia.
    + brD. zstep. zstep. zstep. zstep. brD. zstep. zstep. zstep. zstep. zstep. brD.
      rewrite AX, AW. rewrite (swrap32_small (wba + -16)) by lia.
      eapply (arw1d lva (wba - 16) 0 2); try eassumption; lia.
Qed.

(** from deflateInit2_'s entry *)
Lemma arw1 : forall (ra tp t0 t1 t2 t3 t4 t5 t6 : word) F fc (me : mem) (jmsg jstate dt : word) (vb : byte),
  stk asegs me lo sp -> mem_inv asegs me -> client_consts me ->
  ro_cells asegs me (shad V) [C1 vb] -> (bv_unsigned vb = 0 \/ 0 < bv_unsigned vb < 8) ->
  ro_cells asegs me V [C1 (Z_to_bv 8 49)] ->
  zsh asegs me S 14 -> rw_cells asegs me S (zs_rawR ni ai ti no ao to p1 p2 jmsg jstate dt p3 adl resv) ->
  evt asegs (arw1_postR (eff_levelAR lva) (arm_w wba) (arm_wrap wba) ra tp t3 t4 t5 t6 F fc me jstate dt)
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) (wint lva) (wz 8) (wint wba) (wz ml) (wz st) (wz V) (wz ZS_SIZEOF)
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ZA_DEFLATEINIT2_) fc None me (seg_rom asegs)).
Proof using LO LOS SPH RS SEP9 HV HSET.
  intros until vb. intros STK MI CC VB VBOK VBY ZSH ZS. unfold ZA_DEFLATEINIT2_, ZS_SIZEOF in *.
  rewrite !wint_wz.
  pose proof HV as (HV0 & HV1 & HV8). unfold ZA_SEGTOP in HV1. pose proof (shad_range V ltac:(lia)) as SRV. unfold SHB, K_HIGH_SHADOW_hi in SRV.
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR. pose proof RS as (RS1 & RS2 & RS3 & RS4 & RS5). unfold ZA_SEGTOP in RS4.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia). assert (EU176 : bv_unsigned (wz (sp + -176)) = sp + -176) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(lo, sp); (S, S + 112)] me) as MU. pose proof (wmono_refl asegs me) as WM.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  apply boxR in VBOK.
  unfold zs_rawR, zs_pub in ZS. cbn [app] in ZS. unfold ZG_ZALLOC, al_zalloc, al_zalloc_init, default_allocator,
    ZG_ZFREE, al_zfree, al_zfree_init, default_allocator in ZS.
  carve_frame 176%nat STK.
  apply (rw_cells_split_CB asegs _ _ [] 176 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.
  (*        : the frame and the 13 saves *)
  do 14 zstep.
  (* t0 = strm; a0 = Z_VERSION_ERROR; version == Z_NULL? *)
  zstep. zstep. zstep. brF.
  (* the shadow base, then version[0]'s shadow *)
  zstep. zstep. clear G1. zstep.
  zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (VBR : ov_read_bytes asegs mm (wz (Z.shiftr V 3 + SHB)) 1 = Some [vb])
      by (apply (ro_cells_read_at asegs mm (shad V) [C1 vb] 0%nat (C1 vb) 1); [exact VB| reflexivity| reflexivity| unfold wa, shad; f_equal; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; lia]) end.
  zstep. clear VBR VB. apply unboxR in VBOK. assert (BB : bv_unsigned vb < 128) by lia. rewrite (sxb_small vb) by lia. zstep.
  assert (ZSR : rw_cells asegs m S (zs_rawR ni ai ti no ao to p1 p2 jmsg jstate dt p3 adl resv))
    by (unfold zs_rawR, zs_pub, ZG_ZALLOC, al_zalloc, al_zalloc_init, default_allocator, ZG_ZFREE, al_zfree,
      al_zfree_init, default_allocator; cbn [app]; exact ZS).
  clear ZS.
  destruct VBOK as [H0 | H1].
  - rewrite H0. if_false.
    eapply arw1b; eassumption.
  - ifT. zstep. rewrite (Zland7_mod8R V) by lia. zstep. ifT_s.
    eapply arw1b; eassumption.
Qed.

End W1.
